#!/usr/bin/env python3
"""Run Ursa Major and other HLS compilers on the same kernels (README.md).

Every tool compiles the same two files per kernel: kernel.c (the corpus
source, unchanged, included) and driver.c (NCALLS calls of the top
function, then a checksum). The checksum must match gcc's.

  python3 compare.py run [--tools t1,t2] [--kernels k1,k2] [--out FILE]
  python3 compare.py report FILE

Tools (paths from the environment; see README.md):
  ursa-*   ccomp (URSA_FLAGS) (URSA_CCOMP, default: the dune build)
  bambu                               PandA Bambu (BAMBU_HLS: its usr/ directory)
  vericert                            Vericert (VERICERT: its binary)
Simulators come from the OSS CAD Suite (OSS_CAD: its directory).
"""

import argparse, datetime, json, os, re, shutil, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CORPORA = os.environ.get("URSA_CORPORA", os.path.join(ROOT, "ursa", "tests", "fuzz", "corpora"))
BUILD = os.path.join(ROOT, "_build", "default", "dist")
NCALLS = int(os.environ.get("NCALLS", "8"))
MEM_LATENCY = os.environ.get("URSA_MEM_LATENCY", "2")   # Bambu's default external read latency

# Ursa Major configurations (README.md): the verified compiler, the
# -fhw-fast baseline (one load in flight), and the optimizations, cumulative.
OPT = ["-fhw-fast", "-fhw-sched", "-fhw-load-ports=4", "-fhw-store-ports=2", "-fhw-local-mem", "-fhw-partition=64", "-fhw-fpu"]
VER = ["-fhw-fast", "-fhw-sched", "-fhw-load-ports=4", "-fhw-unroll", "-fhw-narrow"]
VER1 = ["-fhw-fast", "-fhw-sched", "-fhw-load-ports=1", "-fhw-unroll=250", "-fhw-narrow", "-fhw-simp", "-fhw-cut-loops", "-fhw-bind", "-fhw-chain=12"]
INL = ["-fhw-inline", "-fhw-inline-loops", "-fhw-inline-size=2000"]
URSA_FLAGS = {
    "ursa-hw": [],
    "ursa-fast": ["-fhw-fast", "-fhw-memport", "-fhw-load-ports=1"],
    "ursa-opt": OPT,
    "ursa-opt-inl": OPT + INL,
    "ursa-opt-glob": OPT + ["-fhw-local-globals"],
    "ursa-opt-glob-inl": OPT + ["-fhw-local-globals"] + INL,
}
URSA_FLAGS_NARROW = {k + "-n": v + ["-fhw-narrow"] for k, v in URSA_FLAGS.items() if k != "ursa-hw"}
# experiments (not run by default): one optimization at a time
URSA_EXTRA = {
    # the verified optimizations (UrsaFastEnd.ursa_fast_correct)
    "ursa-ver": VER,
    "ursa-ver-inl": VER + INL,
    # the same with the one memory port that the board's wrapper has; synthesized
    # with that wrapper (UNIT_top.v). The options were chosen on these same kernels (README.md)
    "ursa-one": VER1,
    "ursa-one-inl": VER1 + INL,
    # the same two, but the cycles are counted in the printed Verilog with its wrapper, not in the C++ model, which makes
    # memory accesses in fewer cycles.  -ahead: four loads in a cycle, asked for before the first is
    # answered (ursa-hwgen -ahead), and a memory that takes 8 reads at a time
    "ursa-bus": VER1,
    "ursa-bus-4": [f.replace("ports=1", "ports=4") for f in VER1],
    "ursa-bus-ahead": [f.replace("ports=1", "ports=4") for f in VER1],
    "ursa-lp4": ["-fhw-memport", "-fhw-load-ports=4"],
    "ursa-sched": ["-fhw-memport", "-fhw-sched", "-fhw-load-ports=4"],
    "ursa-lmem": ["-fhw-memport", "-fhw-sched", "-fhw-load-ports=4", "-fhw-local-mem"],
    # chaining depth budget (Fmax against cycles)
    "ursa-opt-n-c4": OPT + ["-fhw-narrow", "-fhw-chain=4"],
    "ursa-opt-n-c12": OPT + ["-fhw-narrow", "-fhw-chain=12"],
    "ursa-unr": OPT + ["-fhw-unroll"],
    "ursa-unr-inl": OPT + INL + ["-fhw-unroll"],
    "ursa-unr-glob-inl": OPT + ["-fhw-local-globals"] + INL + ["-fhw-unroll"],
}
# Bambu: default (data the top function owns in on-chip memories), and
# with every object in external memory, as Ursa Major's units have it
BAMBU_FLAGS = {"bambu": [], "bambu-ext": ["--memory-allocation-policy=NO_BRAM"]}
# the memory answers a read after 10 cycles, as URSA_MEM_LATENCY=10
BAMBU_EXTRA = {"bambu-ext-10": BAMBU_FLAGS["bambu-ext"] + ["--mem-delay-read=10"]}
TOOLS = ["gcc"] + list(URSA_FLAGS) + list(BAMBU_FLAGS) + ["vericert"]
URSA_FLAGS.update(URSA_EXTRA)
BAMBU_FLAGS.update(BAMBU_EXTRA)
URSA_FLAGS.update(URSA_FLAGS_NARROW)
# Lattice ECP5 (open flow: Yosys + nextpnr), placed out of context (no I/O pads:
# the accelerators' ports would not fit the package's pins, and on a board they
# connect to the SoC, not to pins)
SYNTH_DEVICE = ["--85k", "--package", "CABGA381", "--out-of-context"]
PNR_OPTIONS = ["--router", "router2", "--router2-alt-weights"]
SEEDS = os.environ.get("SEEDS", "1 9 5").split()


def sh(cmd, cwd=None, env=None, timeout=3600):
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout)
        return p.returncode, p.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def checksum(out):
    m = re.findall(r"checksum (\d+)", out)
    return int(m[-1]) if m else None


def kdir(k):
    return os.path.join(HERE, "kernels", k["name"])


def incs(k):
    return ["-I", os.path.join(CORPORA, k["src"]), "-I", kdir(k)]


def srcs(k):
    return [os.path.join(kdir(k), "kernel.c"), os.path.join(kdir(k), "driver.c")]


# -- gcc: the reference checksum

def run_gcc(k, work):
    exe = os.path.join(work, "ref")
    rc, log = sh(["gcc", "-O2", "-w", f"-DNCALLS={NCALLS}"] + incs(k) + k["cflags"] + srcs(k) + ["-o", exe, "-lm"])
    if rc:
        return {"error": "build: " + log[-2000:]}
    rc, out = sh([exe])
    return {"checksum": checksum(out)}


# -- Ursa Major: the simulator's counters (URSA_STATS)

def run_ursa(tool, k, work):
    ccomp = os.environ.get("URSA_CCOMP", os.path.join(BUILD, "bin", "ccomp"))
    stdlib = os.path.join(os.path.dirname(os.path.dirname(ccomp)), "lib", "compcert")
    exe = os.path.join(work, "prog")
    bus, ahead = tool.startswith("ursa-bus"), {"URSA_AHEAD": "1"} if tool.endswith("-ahead") else {}
    benv = dict(os.environ, **ahead)
    if bus:
        vr = sh(["verilator", "--getenv", "VERILATOR_ROOT"])[1].strip()
        benv.update(CPATH=vr + "/include:" + vr + "/include/vltstd", URSA_VERILATOR=os.path.join(ROOT, "ursa", "board", "ursa_fpu_sim.v"))
    cmd = [ccomp, "-stdlib", stdlib, "-fall", f"-DNCALLS={NCALLS}", "-fhardware-functions=" + k["top"]] + \
          ([] if bus else ["-fno-hardware-verilog"]) + URSA_FLAGS[tool] + incs(k) + k["cflags"] + srcs(k) + ["-o", exe, "-lm"]
    rc, log = sh(cmd, cwd=work, env=benv)
    if rc:
        return {"error": "build: " + log[-2000:]}
    stats = os.path.join(work, "stats.json")
    env = dict(os.environ, URSA_STATS=stats, URSA_MEM_LATENCY=MEM_LATENCY, URSA_READS="8" if ahead else "1")
    rc, out = sh([exe], cwd=work, env=env)
    if rc:
        return {"error": f"run: rc={rc} " + out[-2000:]}
    u = json.load(open(stats))["units"][0]
    n = u["starts"] or 1
    syn = {}
    if SYNTH:
        vdir = os.path.join(work, "verilog")
        os.makedirs(vdir, exist_ok=True)
        rc, log = sh([ccomp, "-stdlib", stdlib, "-fall", "-fhardware-functions=" + k["top"]] + URSA_FLAGS[tool]
                     + incs(k) + k["cflags"] + ["-c", srcs(k)[0], "-o", os.path.join(vdir, "k.o")], cwd=vdir, env=dict(os.environ, **ahead))
        vs = [os.path.join(dp, f) for dp, _, fs in os.walk(vdir) for f in fs
              if f.startswith("ursa_") and f.endswith(".v")]
        tops = [f for f in vs if f.endswith("_top.v")]
        vs = [f for f in vs if f not in tops]
        if rc == 0 and tops and tool.startswith(("ursa-one", "ursa-bus")):
            if "ursa_fpu fpu(" in open(tops[0]).read():
                syn = {"synth_error": "needs a floating-point core, which is not part of the wrapper"}
            else:
                syn = synth(tops[:1], os.path.basename(tops[0])[:-2], work)
        elif rc == 0 and vs:
            bus = os.path.join(work, "unit_bus.v")
            kirs = [os.path.join(vdir, f) for f in os.listdir(vdir) if f.endswith(".kir")]
            sh([sys.executable, os.path.join(HERE, "ursa_bus.py"), vs[0], bus] + kirs[:1])
            top = os.path.basename(vs[0])[:-2]
            syn = synth([bus], top, work)
        else:
            syn = {"synth_error": log[-500:]}
    return dict(syn, **{"checksum": checksum(out), "calls": u["starts"],
            "cycles_per_call": u["cycles"] / n,
            "upcalls_per_call": u["upcalls"] / n,
            "mmio_per_call": (u["mmio_reads"] + u["mmio_writes"]) / n,
            "mem_loads_per_call": u.get("mem_loads", 0) / n,
            "upcall_kinds": u.get("upcall_kinds")})


# -- Bambu: co-simulation with Verilator; per-call start|end times

def bambu_env():
    h = os.environ.get("BAMBU_HLS")
    if not h:
        return None
    oss = os.environ.get("OSS_CAD")
    env = dict(os.environ)
    path = [os.path.join(h, "bin"), os.path.join(h, "compilers", "clang-16", "bin")]
    if oss:
        path.append(os.path.join(oss, "bin"))
    env["PATH"] = ":".join(path + [env.get("PATH", "")])
    env["BAMBU_HLS"] = h
    env["BAMBU_HLS_BACKEND_PATH"] = h   # no vendor backends: any existing directory
    # the testbench needs the libstdc++ shipped with Bambu
    env["LD_LIBRARY_PATH"] = ":".join([os.path.join(h, "lib", "panda"), os.path.join(h, "lib32"),
                                        env.get("LD_LIBRARY_PATH", "")])
    return env


def run_bambu(tool, k, work):
    env = bambu_env()
    if env is None:
        return {"error": "BAMBU_HLS not set"}
    d = kdir(k)
    cmd = [os.path.join(env["BAMBU_HLS"], "bin", "bambu"), os.path.join(d, "kernel.c"),
           "--top-fname=" + k["top"], "--generate-tb=" + os.path.join(d, "driver.c"),
           "--simulate", "--simulator=VERILATOR", "-O2", "-m64", f"-DNCALLS={NCALLS}",
           "-I" + os.path.join(CORPORA, k["src"]), "-I" + d] + k["cflags"] + BAMBU_FLAGS[tool]
    if k.get("bambu_param_size"):
        cmd.append("--tb-param-size=" + k["bambu_param_size"])
    rc, log = sh(cmd, cwd=work, env=env)
    open(os.path.join(work, "bambu.log"), "w").write(log)
    if rc:
        return {"error": "bambu: " + "\n".join(l for l in log.splitlines() if "rror" in l)[-2000:]}
    tb = os.path.join(work, "HLS_output", "simulation", "testbench.log")
    out = open(tb).read() if os.path.exists(tb) else ""
    times = open(os.path.join(work, "bambu_time_simulation.txt")).read()
    period = 2.0
    calls = [tuple(map(int, c.split("|"))) for c in times.split("\n")[0].strip(",").split(",") if "|" in c]
    cyc = [(e - s) / period for s, e in calls]
    res = {"checksum": checksum(out), "calls": len(cyc),
           "cycles_per_call": sum(cyc) / len(cyc) if cyc else None}
    m = re.search(r"Estimated max frequency \(MHz\): ([\d.]+)", log)
    if m:
        res["fmax_mhz_est"] = float(m.group(1))
    m = re.search(r"Total estimated area: (\d+)", log)
    if m:
        res["area_est"] = int(m.group(1))
    if SYNTH:
        res.update(synth([os.path.join(work, k["top"] + ".v"), os.path.join(work, "panda_libtech.v")],
                         k["top"], work))
    return res


# -- synthesis: Yosys (synth_ecp5) + nextpnr-ecp5, the same flow for every tool

def synth(files, top, work):
    oss = os.environ.get("OSS_CAD")
    if not oss:
        return {"synth_error": "OSS_CAD not set"}
    b = os.path.join(oss, "bin")
    js = os.path.join(work, "synth.json")
    rc, log = sh([os.path.join(b, "yosys"), "-q", "-p",
                  f"read_verilog -defer -sv {' '.join(files)}; hierarchy -top {top}; "
                  f"synth_ecp5 -top {top} -json {js}"], cwd=work, timeout=7200)
    if rc:
        return {"synth_error": "yosys: " + log[-500:]}
    cells = {}
    for c in json.load(open(js))["modules"][top]["cells"].values():
        cells[c["type"]] = cells.get(c["type"], 0) + 1
    syn = {"yosys_cells": {t: cells.get(t, 0) for t in ("LUT4", "CCU2C", "TRELLIS_FF", "MULT18X18D", "DP16KD")}}
    if os.environ.get("SYNTH_NOPNR"):   # area only (Yosys), no place and route
        return syn
    # every tool with the same seeds and the same router settings; the clock is
    # the median over the seeds that route
    res, clocks, log = syn, {}, ""
    for seed in SEEDS:
        rc, log = sh([os.path.join(b, "nextpnr-ecp5")] + SYNTH_DEVICE + PNR_OPTIONS
                     + ["--json", js, "--freq", "100", "--timing-allow-fail", "--seed", seed],
                     cwd=work, timeout=int(os.environ.get("PNR_TIMEOUT", "1800")))
        fm = re.findall(r"Max frequency for clock '[^']*': ([\d.]+) MHz", log)
        clocks[seed] = float(fm[-1]) if fm and not rc else None
        open(os.path.join(work, f"pnr-{seed}.log"), "w").write(log)
        for key, pat in [("luts", r"Total LUT4s:\s+(\d+)"), ("ffs", r"Total DFFs:\s+(\d+)"),
                         ("dsp", r"MULT18X18D:\s+(\d+)"), ("bram", r"DP16KD:\s+(\d+)")]:
            m = re.findall(pat, log)
            if m:
                res[key] = int(m[-1])
    res["fmax_mhz_by_seed"] = clocks
    routed = [f for f in clocks.values() if f]
    if routed:
        res["fmax_mhz"] = statistics.median(routed)
    else:
        res["synth_error"] = "nextpnr: no seed routes: " + log[-500:]
    return res


# -- Vericert: whole program (main) to Verilog, simulated with Icarus

def run_vericert(k, work):
    """Vericert compiles whole programs (main, everything inlined), so the
    kernel and driver are one file; per-call cycles are the difference
    between NCALLS calls and none."""
    vc = os.environ.get("VERICERT")
    oss = os.environ.get("OSS_CAD")
    if not vc or not oss:
        return {"error": "VERICERT or OSS_CAD not set"}
    d = kdir(k)
    allc = os.path.join(work, "all.c")
    open(allc, "w").write(f'#include "{d}/kernel.c"\n#undef main\n#include "{d}/driver.c"\n')
    cyc = {}
    for n in (0, NCALLS):
        # preprocessed as CompCert does (no GNU extensions in the system headers)
        ccomp = os.environ.get("URSA_CCOMP", os.path.join(BUILD, "bin", "ccomp"))
        stdlib = os.path.join(os.path.dirname(os.path.dirname(ccomp)), "lib", "compcert")
        rc, pp = sh([ccomp, "-stdlib", stdlib, "-E", "-P", "-DRETURN_CHECKSUM", f"-DNCALLS={n}"]
                    + incs(k) + k["cflags"] + [allc])
        if rc:
            return {"error": "preprocess: " + pp[-1000:]}
        # TACLeBench marks entry points with a pragma Vericert's parser rejects
        src = os.path.join(work, f"p{n}.c")
        open(src, "w").write("\n".join(l for l in pp.splitlines() if not l.startswith("#pragma")) + "\n")
        v = os.path.join(work, f"p{n}.v")
        rc, log = sh([vc, src, "-o", v], cwd=work, timeout=1800)
        if rc or not os.path.exists(v):
            return {"error": "vericert: " + log.strip()[-1000:]}
        vvp = os.path.join(work, f"p{n}.vvp")
        rc, log = sh([os.path.join(oss, "bin", "iverilog"), "-o", vvp, v], cwd=work)
        if rc:
            return {"error": "iverilog: " + log[-1000:]}
        rc, out = sh([os.path.join(oss, "bin", "vvp"), vvp], cwd=work, timeout=7200)
        c = re.findall(r"cycles: (\d+)", out)
        r = re.findall(r"finished: (-?\d+)", out)
        if not c or not r:
            return {"error": "simulation: " + out[-1000:]}
        cyc[n] = (int(c[-1]), int(r[-1]) & 0xffffffff)
    return {"checksum": cyc[NCALLS][1], "calls": NCALLS,
            "cycles_per_call": (cyc[NCALLS][0] - cyc[0][0]) / NCALLS}


RUNNERS = {"gcc": run_gcc, "vericert": run_vericert}
SYNTH = False


def run(args):
    ks = json.load(open(os.path.join(HERE, "kernels.json")))["kernels"]
    if args.kernels:
        ks = [k for k in ks if k["name"] in args.kernels.split(",")]
    tools = args.tools.split(",") if args.tools else TOOLS
    if "gcc" not in tools:
        tools = ["gcc"] + tools
    res = {"date": datetime.date.today().isoformat(), "ncalls": NCALLS,
           "ursa_mem_latency": MEM_LATENCY, "results": []}
    tmp = tempfile.mkdtemp(prefix="ursa-cmp-")
    for k in ks:
        e = {"kernel": k["name"], "top": k["top"], "tools": {}}
        for t in tools:
            work = os.path.join(tmp, k["name"], t)
            os.makedirs(work, exist_ok=True)
            r = (run_ursa(t, k, work) if t in URSA_FLAGS else
                 run_bambu(t, k, work) if t in BAMBU_FLAGS else RUNNERS[t](k, work))
            ref = e["tools"].get("gcc", {}).get("checksum")
            if t != "gcc" and "checksum" in r:
                r["correct"] = r["checksum"] == ref
            e["tools"][t] = r
            print(f"{k['name']:10} {t:14} " + (r["error"].splitlines()[0][:100] if "error" in r else
                  f"cycles/call {r.get('cycles_per_call')}  correct {r.get('correct', '-')}"), flush=True)
        res["results"].append(e)
    out = args.out or os.path.join(HERE, "results", f"{res['date']}.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    json.dump(res, open(out, "w"), indent=1)
    print("results:", out)
    if not args.keep:
        shutil.rmtree(tmp, ignore_errors=True)
    else:
        print("work:", tmp)
    report(out)


def report(path):
    d = json.load(open(path))
    tools = [t for t in TOOLS if t != "gcc"]
    print(f"\nCycles per call of the top function ({d['ncalls']} calls; Ursa memory latency {d['ursa_mem_latency']}):\n")
    print("| kernel | " + " | ".join(tools) + " |")
    print("|---|" + "---|" * len(tools))
    for e in d["results"]:
        cells = []
        for t in tools:
            r = e["tools"].get(t)
            if r is None:
                cells.append("")
            elif "error" in r:
                cells.append("fails")
            else:
                c = r.get("cycles_per_call")
                s = f"{c:.0f}" if c is not None else "?"
                if r.get("correct") is False:
                    s += " (wrong)"
                if t.startswith("ursa") and r.get("upcalls_per_call"):
                    s += f" ({r['upcalls_per_call']:.0f} upcalls)"
                cells.append(s)
        print(f"| {e['kernel']} | " + " | ".join(cells) + " |")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--tools")
    r.add_argument("--kernels")
    r.add_argument("--out")
    r.add_argument("--keep", action="store_true")
    r.add_argument("--synth", action="store_true", help="also synthesize (ECP5: Yosys + nextpnr)")
    p = sub.add_parser("report")
    p.add_argument("file")
    a = ap.parse_args()
    global SYNTH
    SYNTH = getattr(a, "synth", False)
    run(a) if a.cmd == "run" else report(a.file)


if __name__ == "__main__":
    main()
