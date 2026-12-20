#!/usr/bin/env python3
"""Ursa Major performance measurement (docs/performance.md).

  perf.py run     [--target T] [--only W,...] [-n REPS] [--out FILE.json]
  perf.py report  FILE.json [--platform P,...] [--md FILE.md]
  perf.py compare BASE.json NEW.json

`run` builds every workload of suite.json in these variants (--variants),

  sw-gcc    gcc -O2, CPU only                (realistic baseline)
  sw-ccomp  ccomp -fno-hardware, CPU only    (the verified baseline)
  hw        ccomp -fhardware-functions=...   (the HW/SW program, verified)
  hw-fast   the same with -fhw-fast          (chained units with a memory
                                              port: not yet verified)

and runs them on a target (targets.json) with the ursa-run runner,
interleaving variants in a random order, REPS times each after one
warm-up. Every run's output must equal the sw-ccomp run's, or the run is
marked invalid. The hardware units' counters (URSA_STATS, format
ursa-stats-1: starts, upcalls, cycles, MMIO reads and writes, simulation
time) are recorded with each run.

`report` prints medians with bootstrap 95% confidence intervals, speedups
against both software baselines, the counters, and, for simulator runs,
the estimated time on the platforms of platforms.json.

`compare` puts two result files side by side (e.g. the simulator against
a board, or two compiler versions).
"""

import argparse
import datetime
import hashlib
import json
import os
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
FUZZ = os.path.join(ROOT, "ursa", "tests", "fuzz")
sys.path.insert(0, FUZZ)
import corpus  # noqa: E402  (the fuzzing corpus: programs, sources, flags)

VARIANTS = ["sw-gcc", "sw-ccomp", "hw", "hw-fast"]
# ccomp flags of the hardware variants (hw-*: experiments, not run by default)
HW_FLAGS = {"hw": [], "hw-fast": ["-fhw-fast"],
            "hw-inline": ["-fhw-inline"], "hw-fast-inline": ["-fhw-fast", "-fhw-inline"],
            "hw-fast-inlineloops": ["-fhw-fast", "-fhw-inline", "-fhw-inline-loops"],
            "hw-fast-nomem": ["-fhw-fast", "-fno-hw-memport"],
            "hw-fast-chain": ["-fhw-fast", "-fno-hw-memport", "-fhw-branches=0"],
            "hw-fast-mem": ["-fhw-fast", "-fhw-chain=0", "-fhw-branches=0"]}


def hw_variants(vs):
    return [v for v in vs if v in HW_FLAGS]


def expand(v):
    if isinstance(v, str):
        return os.path.expandvars(v.replace("$ROOT", ROOT))
    if isinstance(v, list):
        return [expand(x) for x in v]
    return v


def load(name):
    with open(os.path.join(HERE, name)) as f:
        return json.load(f)


def sh(cmd, cwd=None, timeout=1800, env=None):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=timeout, env=env)
        return p.returncode, (p.stdout + p.stderr).decode(errors="replace")
    except subprocess.TimeoutExpired:
        return "timeout", ""


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ------------------------------------------------------------------ targets

class LocalTarget:
    """This machine; hardware units run as Cuttlesim models."""

    def __init__(self, name, cfg):
        self.name, self.cfg = name, cfg
        # URSA_PERF_CCOMP overrides the configured compiler (dune's @perf)
        self.ccomp = os.environ.get("URSA_PERF_CCOMP") or expand(cfg["ccomp"])
        self.gcc = expand(cfg.get("gcc", "gcc"))
        self.ccomp_flags = expand(cfg.get("ccomp_flags", []))
        self.runner = None

    # -- building (always on this machine; cross tools for a board)
    def corpora(self):
        return os.environ.get("URSA_CORPORA", os.path.join(FUZZ, "corpora"))

    def sources(self, prog):
        base = os.path.join(self.corpora(), prog.repo)
        return [os.path.join(base, s) for s in prog.srcs]

    def incs(self, prog):
        base = os.path.join(self.corpora(), prog.repo)
        out = []
        for i in prog.incs:
            out += ["-I", os.path.join(base, i)]
        return out

    def build(self, prog, variant, hw, work):
        os.makedirs(work, exist_ok=True)
        exe = os.path.join(work, "prog")
        if variant == "sw-gcc":
            portable = [f for f in prog.cflags if f.startswith(("-D", "-U", "-I", "-std"))]
            cmd = [self.gcc, "-O2", "-w"] + self.incs(prog) + portable
        else:
            flag = ["-fno-hardware"] if variant == "sw-ccomp" else \
                ["-fhardware-functions=" + ",".join(hw), "-fno-hardware-verilog"] + HW_FLAGS[variant]
            cmd = [self.ccomp] + self.ccomp_flags + self.incs(prog) + prog.cflags + flag
        rc, log = sh(cmd + self.sources(prog) + ["-o", exe] + prog.ldflags, cwd=work)
        if rc != 0:
            raise RuntimeError(f"{variant} build failed:\n{log[-3000:]}")
        return exe

    def build_runner(self, work):
        exe = os.path.join(work, "ursa-run")
        rc, log = sh([expand(self.cfg.get("cc_runner", "gcc")), "-O2", "-o", exe,
                      os.path.join(HERE, "runner", "ursa-run.c")])
        if rc != 0:
            raise RuntimeError("cannot build ursa-run:\n" + log)
        self.runner = exe

    # -- running
    def rundir(self, prog, work):
        return os.path.join(self.corpora(), prog.repo, prog.rundir) if prog.rundir else work

    def run(self, exe, prog, prefix, work):
        """One run; returns the runner's record with out/stats attached."""
        cmd = [self.runner, "-n", "1", "-C", self.rundir(prog, work), "-p", prefix]
        if self.cfg.get("meter"):
            cmd += ["-m", expand(self.cfg["meter"])]
        rc, out = sh(cmd + ["--", exe] + prog.args)
        return self.collect(out, prefix)

    def collect(self, out, prefix):
        rec = json.loads([l for l in out.splitlines() if l.startswith("{")][-1])
        with open(prefix + ".0.out", "rb") as f:
            rec["out_sha"] = hashlib.sha256(f.read()).hexdigest()
        sp = prefix + ".0.stats.json"
        rec["stats"] = json.load(open(sp)) if os.path.exists(sp) else None
        return rec


class SSHTarget(LocalTarget):
    """A board: build here (cross tools), run there with ursa-run over ssh.
    The board's MMIO runtime replaces the simulated bus and writes the same
    URSA_STATS file.  (Not yet exercised on a board.)"""

    def __init__(self, name, cfg):
        super().__init__(name, cfg)
        self.host = expand(cfg["host"])
        self.rdir = expand(cfg.get("remote_dir", "/tmp/ursa-perf"))
        if not self.host:
            raise RuntimeError(f"target {name}: no host (set it in targets.json)")

    def ssh(self, cmd):
        return sh(["ssh", self.host, cmd])

    def build_runner(self, work):
        super().build_runner(work)
        self.ssh(f"mkdir -p {shlex.quote(self.rdir)}")
        sh(["scp", "-q", self.runner, f"{self.host}:{self.rdir}/ursa-run"])

    def run(self, exe, prog, prefix, work):
        rname = hashlib.sha256(exe.encode()).hexdigest()[:12]
        rexe, rpre = f"{self.rdir}/{rname}", f"{self.rdir}/{os.path.basename(prefix)}"
        sh(["scp", "-q", exe, f"{self.host}:{rexe}"])
        rdir = self.rdir
        if prog.rundir:   # input files of the program
            rdir = f"{self.rdir}/data-{rname}"
            sh(["rsync", "-a", self.rundir(prog, work) + "/", f"{self.host}:{rdir}/"])
        pre = " ".join(shlex.quote(x) for x in expand(self.cfg.get("run_prefix", [])))
        meter = f"-m {shlex.quote(expand(self.cfg['meter']))}" if self.cfg.get("meter") else ""
        rc, out = self.ssh(f"{pre} {self.rdir}/ursa-run -n 1 -C {shlex.quote(rdir)} "
                           f"-p {shlex.quote(rpre)} {meter} -- {rexe} "
                           + " ".join(shlex.quote(a) for a in prog.args))
        for suffix in (".0.out", ".0.stats.json"):
            sh(["scp", "-q", f"{self.host}:{rpre}{suffix}", prefix + suffix])
        return self.collect(out, prefix)


def make_target(name):
    cfg = load("targets.json")["targets"].get(name)
    if cfg is None:
        raise SystemExit(f"unknown target {name}")
    return {"local": LocalTarget, "ssh": SSHTarget}[cfg["kind"]](name, cfg)


# ------------------------------------------------------------------ run

def cpu_model():
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor()


def git_commit():
    rc, out = sh(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"])
    return out.strip() if rc == 0 else "?"


def cmd_run(args):
    variants = args.variants.split(",")
    if "sw-ccomp" not in variants:
        variants = ["sw-ccomp"] + variants  # the reference output
    target = make_target(args.target)
    suite = load("suite.json")["workloads"]
    if args.only:
        keep = args.only.split(",")
        suite = [w for w in suite if w["name"] in keep]
    progs = {p.name: p for p in corpus.programs()}
    rng = random.Random(args.seed)
    tmp = tempfile.mkdtemp(prefix="ursa-perf-")
    target.build_runner(tmp)
    meta = {"date": datetime.datetime.now().isoformat(timespec="seconds"),
            "target": args.target, "target_config": target.cfg, "commit": git_commit(),
            "host_cpu": cpu_model(), "host": platform.platform(), "reps": args.reps,
            "seed": args.seed, "ccomp_sha256": sha256_file(target.ccomp), "variants": variants}
    results = []
    for w in suite:
        prog = progs[w["program"]]
        entry = {"workload": w["name"], "program": w["program"], "hw": w["hw"],
                 "role": w.get("role", "kernel"), "variants": {}}
        print(f"{w['name']}: building", flush=True)
        exes = {}
        try:
            for v in variants:
                exes[v] = target.build(prog, v, w["hw"], os.path.join(tmp, w["name"], v))
        except RuntimeError as e:
            entry["error"] = str(e)
            print(f"  {e}", flush=True)
            results.append(entry)
            continue
        runs = {v: [] for v in variants}
        ref = None
        order = [(r, v) for r in range(-1, args.reps) for v in variants]
        # warm-up (rep -1) first, then the repetitions in a random order
        warm = [x for x in order if x[0] < 0]
        rest = [x for x in order if x[0] >= 0]
        rng.shuffle(rest)
        for rep, v in warm + rest:
            prefix = os.path.join(tmp, w["name"], v, f"r{rep + 1}")
            rec = target.run(exes[v], prog, prefix, os.path.join(tmp, w["name"], v))
            if v == "sw-ccomp" and ref is None:
                ref = (rec["rc"], rec["out_sha"])
            if rep >= 0:
                runs[v].append(rec)
        for v in variants:
            for rec in runs[v]:
                rec["valid"] = (rec["rc"], rec["out_sha"]) == ref and rec["signal"] == 0
            entry["variants"][v] = {"runs": runs[v]}
        bad = sum(not r["valid"] for v in variants for r in runs[v])
        med = {v: statistics.median([r["ns"] for r in runs[v]]) / 1e6 for v in variants}
        print(f"  " + "  ".join(f"{v} {med[v]:.2f} ms" for v in variants)
              + (f"  ({bad} INVALID runs)" if bad else ""), flush=True)
        results.append(entry)
    out = args.out or os.path.join(HERE, "results",
                                   f"{args.target}-{datetime.date.today().isoformat()}.json")
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w") as f:
        json.dump({"format": "ursa-perf-1", "meta": meta, "results": results}, f, indent=1)
    print(f"results: {out}")
    if not args.keep:
        shutil.rmtree(tmp, ignore_errors=True)
    return 0


# ------------------------------------------------------------------ statistics

def bootstrap_ci(xs, stat=statistics.median, n=2000, seed=0):
    if len(xs) < 2:
        return (xs[0], xs[0]) if xs else (float("nan"), float("nan"))
    rng = random.Random(seed)
    vals = sorted(stat([rng.choice(xs) for _ in xs]) for _ in range(n))
    return vals[int(0.025 * n)], vals[int(0.975 * n) - 1]


def unit_totals(stats):
    keys = ["starts", "resumes", "upcalls", "cycles", "mmio_reads", "mmio_writes", "sim_ns",
            "mem_loads", "mem_stores", "mem_stall_cycles"]
    tot = {k: 0 for k in keys}
    for u in (stats or {}).get("units", []):
        for k in keys:
            tot[k] += u.get(k, 0)
    return tot


def modeled_ns(rec, plat):
    """Estimated time of a simulator run on a platform (platforms.json)."""
    t = unit_totals(rec["stats"])
    cpu = rec["ns"] - t["sim_ns"]
    cycles = t["cycles"] + t["mem_loads"] * plat.get("mem_load_cycles", 0)
    return (plat["cpu_scale"] * cpu + cycles * 1000.0 / plat["fpga_mhz"]
            + (t["mmio_reads"] + t["mmio_writes"]) * plat["mmio_ns"])


def summarize(entry, platforms):
    s = {}
    for v, d in entry["variants"].items():
        runs = [r for r in d["runs"] if r["valid"]]
        if not runs:
            s[v] = None
            continue
        ns = [r["ns"] / 1e6 for r in runs]
        s[v] = {"median_ms": statistics.median(ns), "ci_ms": bootstrap_ci(ns),
                "n": len(runs), "invalid": len(d["runs"]) - len(runs),
                "units": unit_totals(runs[0]["stats"]) if runs[0]["stats"] else None,
                "model_ms": {}}
        if runs[0]["stats"] and runs[0]["stats"].get("target") == "cuttlesim":
            for pn, p in platforms.items():
                s[v]["model_ms"][pn] = statistics.median([modeled_ns(r, p) / 1e6 for r in runs])
    return s


def fmt_ms(x):
    return f"{x:.3f}" if x < 10 else f"{x:.1f}"


def cmd_report(args):
    data = json.load(open(args.file))
    plats = load("platforms.json")["platforms"]
    if args.platform:
        plats = {k: v for k, v in plats.items() if k in args.platform.split(",")}
    m = data["meta"]
    vs = m.get("variants", ["sw-gcc", "sw-ccomp", "hw"])
    hws = hw_variants(vs)
    lines = [f"# Ursa Major performance: target `{m['target']}`", "",
             f"{m['date']}, commit `{m['commit']}`, {m['reps']} runs per variant, "
             f"CPU: {m['host_cpu']}.", "",
             "Wall time per run (ms): median [bootstrap 95% CI]. Speedup = "
             "software time / HW-SW time (> 1: the HW/SW program is faster).", "",
             "| workload | hardware | " + " | ".join(vs) + " | "
             + " | ".join(f"{h} speedup vs ccomp | vs gcc" for h in hws) + " |",
             "|---|---|" + "---|" * (len(vs) + 2 * len(hws))]
    detail = ["", "## Hardware units: counters (one run) and estimated platform time", "",
              "| workload | variant | calls | upcalls | cycles | MMIO r+w | MMIO per call | memory port loads+stores | simulation ms | "
              + " | ".join(f"est. {p} ms (speedup vs ccomp on that CPU)" for p in plats) + " |",
              "|---|---|---|---|---|---|---|---|---|" + "---|" * len(plats)]
    for e in data["results"]:
        if "error" in e:
            lines.append(f"| {e['workload']} | {', '.join(e['hw'])} | build error |" + " |" * (len(vs) + 2 * len(hws) - 1))
            continue
        s = summarize(e, plats)
        def cell(v):
            x = s.get(v)
            if x is None:
                return "no valid runs"
            lo, hi = x["ci_ms"]
            inv = f" ({x['invalid']} invalid)" if x["invalid"] else ""
            return f"{fmt_ms(x['median_ms'])} [{fmt_ms(lo)}, {fmt_ms(hi)}]{inv}"
        def speed(base, h):
            if s.get(base) is None or s.get(h) is None:
                return "-"
            return f"{s[base]['median_ms'] / s[h]['median_ms']:.3g}"
        role = " (control)" if e["role"] == "control" else ""
        lines.append(f"| {e['workload']}{role} | {', '.join(e['hw'])} | "
                     + " | ".join(cell(v) for v in vs) + " | "
                     + " | ".join(f"{speed('sw-ccomp', h)} | {speed('sw-gcc', h)}" for h in hws) + " |")
        for h in hws:
            u = s[h]["units"] if s.get(h) else None
            if not u:
                continue
            calls = u["starts"]
            mm = u["mmio_reads"] + u["mmio_writes"]
            est = " | ".join(f"{fmt_ms(s[h]['model_ms'][p])} ({plats[p]['cpu_scale'] * s['sw-ccomp']['median_ms'] / s[h]['model_ms'][p]:.3g})"
                             if p in s[h]["model_ms"] and s.get("sw-ccomp") else "-" for p in plats)
            detail.append(f"| {e['workload']} | {h} | {calls} | {u['upcalls']} | {u['cycles']} | {mm} | "
                          f"{mm / calls if calls else 0:.1f} | {u['mem_loads'] + u['mem_stores']} | "
                          f"{u['sim_ns'] / 1e6:.2f} | {est} |")
    text = "\n".join(lines + detail) + "\n"
    if plats:
        text += "\nPlatforms (platforms.json): " + "; ".join(
            f"`{k}`: {v['desc']}" for k, v in plats.items()) + ".\n"
    if args.md:
        with open(args.md, "w") as f:
            f.write(text)
    print(text)
    return 0


def cmd_compare(args):
    a, b = json.load(open(args.base)), json.load(open(args.new))
    plats = load("platforms.json")["platforms"]
    sa = {e["workload"]: summarize(e, plats) for e in a["results"] if "error" not in e}
    sb = {e["workload"]: summarize(e, plats) for e in b["results"] if "error" not in e}
    print(f"| workload | variant | {a['meta']['target']} ({a['meta']['commit']}) ms | "
          f"{b['meta']['target']} ({b['meta']['commit']}) ms | ratio |")
    print("|---|---|---|---|---|")
    for w in sa:
        if w not in sb:
            continue
        for v in [v for v in sa[w] if v in sb[w]]:
            x, y = sa[w].get(v), sb[w].get(v)
            if x and y:
                print(f"| {w} | {v} | {fmt_ms(x['median_ms'])} | {fmt_ms(y['median_ms'])} | "
                      f"{y['median_ms'] / x['median_ms']:.3g} |")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--target", default="local-sim")
    r.add_argument("--only", default="")
    r.add_argument("-n", "--reps", type=int, default=10)
    r.add_argument("--seed", type=int, default=1)
    r.add_argument("--variants", default=",".join(VARIANTS))
    r.add_argument("--out", default="")
    r.add_argument("--keep", action="store_true", help="keep the build directory")
    p = sub.add_parser("report")
    p.add_argument("file")
    p.add_argument("--platform", default="")
    p.add_argument("--md", default="")
    c = sub.add_parser("compare")
    c.add_argument("base")
    c.add_argument("new")
    args = ap.parse_args()
    return {"run": cmd_run, "report": cmd_report, "compare": cmd_compare}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
