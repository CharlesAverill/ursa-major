#!/usr/bin/env python3
"""Differential fuzzing of Ursa Major on real C code.

For every program of the corpus (crypto, flight / space software, signal
processing, ... -- see corpus.py) that the unmodified CompCert compiles:

  1. build the all-software reference  (ccomp -fno-hardware)
  2. list the functions it defines      (nm)
  3. for each *configuration* -- a set of functions moved to hardware with
     -fhardware-functions=f,g,... -- build the HW/SW program (hardware
     functions run on the Cuttlesim model of their Koika unit), run it, and
     compare stdout and exit status with the reference.

Configurations (--mode):
  each    one configuration per function (localizes bugs)          [default]
  all     every eligible function in hardware at once
  random  --samples random subsets (seeded with --seed)

Outcomes: PASS; MISMATCH (a bug: different output/exit status);
HWFAIL (Ursa Major could not build the configuration: an unsupported
feature, reported with the reason); HWTIMEOUT / CRASH; SKIP (CompCert itself
cannot compile or run the program).

OpenSSL (--openssl): OpenSSL 3.6 is built once with ccomp (ccomp-gcc.sh);
each configuration moves one libcrypto function to hardware, recompiles
only its object, relinks one of OpenSSL's self-test programs and compares
its output (see openssl.py).

usage: fuzz.py [--fetch] [--mode each|all|random] [--only NAME,...]
               [--domain D,...] [-j N] [--report FILE.json] [--max-funcs N]
               [--openssl]
"""

import argparse
import concurrent.futures as cf
import json
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
import corpus  # noqa: E402
import openssl  # noqa: E402

CCOMP = os.environ.get("CCOMP", os.path.join(ROOT, "_build", "default", "dist", "bin", "ccomp"))
STDLIB = os.environ.get("STDLIB", os.path.join(ROOT, "_build", "default", "dist", "lib", "compcert"))
HWGEN = os.environ.get("URSA_HWGEN",
                       os.path.join(ROOT, "_build", "default", "ursa", "hwgen", "hwgen.exe"))
CORPORA = os.environ.get("URSA_CORPORA", os.path.join(HERE, "corpora"))


# ---------------------------------------------------------------- fetching

def fetch(repos, verbose=True):
    os.makedirs(CORPORA, exist_ok=True)
    for name, (url, sha) in repos.items():
        d = os.path.join(CORPORA, name)
        if os.path.isdir(os.path.join(d, ".git")):
            cur = subprocess.run(["git", "-C", d, "rev-parse", "HEAD"],
                                 capture_output=True, text=True).stdout.strip()
            if cur == sha:
                continue
        if verbose:
            print(f"fetching {name} @ {sha[:10]}", flush=True)
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(d)
        for cmd in (["git", "init", "-q"],
                    ["git", "remote", "add", "origin", url],
                    ["git", "fetch", "-q", "--depth", "1", "origin", sha],
                    ["git", "checkout", "-q", "FETCH_HEAD"]):
            subprocess.run(cmd, cwd=d, check=True)


def apply_patches(repos):
    """Apply patches/<repo>.patch to the corpus checkouts (idempotent).
    They fix undefined behaviour in the benchmarks themselves, e.g.
    TACLeBench's rijndael, written for a 32-bit long, which writes past
    16-byte buffers on x86-64 (docs/fuzzing.md)."""
    for name in repos:
        patch = os.path.join(HERE, "patches", name + ".patch")
        d = os.path.join(CORPORA, name)
        if not (os.path.isfile(patch) and os.path.isdir(d)):
            continue
        applied = subprocess.run(["git", "apply", "--reverse", "--check", patch],
                                 cwd=d, capture_output=True).returncode == 0
        if not applied:
            subprocess.run(["git", "apply", patch], cwd=d, check=True)


# ---------------------------------------------------------------- building

def run(cmd, cwd, timeout, env=None):
    # in a process group of its own, killed whole on timeout: the build
    # (make, ccomp, ursa-hwgen, the C++ compiler) must not outlive it
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env=env, start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = p.communicate()
        return "timeout", out or b"", err or b""


def sources(prog):
    base = os.path.join(CORPORA, prog.repo)
    return [os.path.join(base, s) for s in prog.srcs]


def ccomp_cmd(prog, extra):
    base = os.path.join(CORPORA, prog.repo)
    incs = []
    for i in prog.incs:
        incs += ["-I", os.path.join(base, i)]
    return [CCOMP, "-stdlib", STDLIB] + incs + prog.cflags + extra


def hw_flags():
    """Extra ccomp flags of the HW/SW builds (--hw-flags; through the
    environment, so that worker processes see them)."""
    return os.environ.get("URSA_FUZZ_HW_FLAGS", "").split()


def build(prog, work, hw, timeout):
    """hw: None (software) or a list of function names."""
    os.makedirs(work, exist_ok=True)
    flag = ["-fno-hardware"] if hw is None else \
        ["-fhardware-functions=" + ",".join(hw)] + hw_flags() + \
        ([] if os.environ.get("URSA_VERILATOR") else ["-fno-hardware-verilog"])   # only the C++ model is wanted
    env = dict(os.environ, URSA_HWGEN=HWGEN)
    rc, out, err = run(ccomp_cmd(prog, flag) + sources(prog) + ["-o", "prog"] + prog.ldflags,
                       work, timeout, env)
    return rc, (out + err).decode(errors="replace")


def execute(prog, work, timeout):
    cwd = os.path.join(CORPORA, prog.repo, prog.rundir) if prog.rundir else work
    rc, out, err = run([os.path.join(work, "prog")] + prog.args, cwd, timeout)
    return rc, out, err.decode(errors="replace")


def defined_functions(prog, work):
    """Names of the functions defined by the program (except main)."""
    names = []
    os.makedirs(work, exist_ok=True)
    for src in sources(prog):
        obj = os.path.join(work, os.path.basename(src) + ".o")
        rc, _, _ = run(ccomp_cmd(prog, ["-fno-hardware", "-c"]) + [src, "-o", obj], work, 300)
        if rc != 0:
            continue
        p = subprocess.run([os.environ.get("URSA_NM", "nm"), "--defined-only", obj], capture_output=True, text=True)
        for line in p.stdout.splitlines():
            parts = line.split()
            if len(parts) == 3 and parts[1] in ("T", "t") and parts[2] != "main" \
                    and not parts[2].startswith(("__ursa", "$")):
                names.append(parts[2])
    return sorted(set(names))


def hw_failure_reason(log):
    for line in log.splitlines():
        if "error" in line.lower() or "rejected" in line.lower() or "unsupported" in line.lower():
            return line.strip()[:300]
    return log.strip().splitlines()[-1][:300] if log.strip() else "?"


# ---------------------------------------------------------------- one program

def test_config(prog, ref, hw, work, args):
    rc, log = build(prog, work, hw, args.build_timeout)
    if rc == "timeout":
        return {"hw": hw, "outcome": "HWFAIL", "reason": "build timeout"}
    if rc != 0:
        return {"hw": hw, "outcome": "HWFAIL", "reason": hw_failure_reason(log)}
    t0 = time.time()
    erc, out, err = execute(prog, work, args.run_timeout)
    dt = time.time() - t0
    nunits = sum(open(os.path.join(work, f)).read().count("(design")
                 for f in os.listdir(work) if f.endswith(".kir"))
    res = {"hw": hw, "units": nunits, "time": round(dt, 2)}
    if os.environ.get("URSA_VERILATOR"):   # does the program really have the Verilog of its units?
        res["verilated"] = sum(open(os.path.join(d, f)).read().count("(Verilog, Verilator)") for d, _, fs in os.walk(work) for f in fs if f == "ursa_sim.cpp")
        if res["verilated"] < nunits:
            res.update(outcome="HWFAIL", reason="%d of %d units run on their Verilog" % (res["verilated"], nunits))
            return res
    if erc == "timeout":
        res.update(outcome="HWTIMEOUT")
    elif erc == ref["rc"] and out == ref["out"]:
        res.update(outcome="PASS")
    elif isinstance(erc, int) and erc < 0:
        res.update(outcome="CRASH", reason=f"signal {-erc}; " + err.strip()[-300:])
    else:
        res.update(outcome="MISMATCH",
                   reason=f"exit {erc} vs {ref['rc']}; stdout {len(out)} vs {len(ref['out'])} bytes; "
                   + err.strip()[-300:])
    if res["outcome"] != "PASS" and args.keep:
        res["work"] = work
    else:
        shutil.rmtree(work, ignore_errors=True)
    return res


def test_program(prog, args, pool):
    tmp = tempfile.mkdtemp(prefix="ursa-fuzz-" + prog.name.replace("/", "-") + "-")
    result = {"name": prog.name, "domain": prog.domain, "desc": prog.desc, "configs": []}
    rc, log = build(prog, os.path.join(tmp, "sw"), None, args.build_timeout)
    if rc != 0:
        result.update(status="SKIP", reason="CompCert: " + hw_failure_reason(log))
        return result, tmp
    erc, out, err = execute(prog, os.path.join(tmp, "sw"), args.run_timeout)
    if erc == "timeout" or (isinstance(erc, int) and erc < 0):
        result.update(status="SKIP", reason=f"software run: {erc}")
        return result, tmp
    ref = {"rc": erc, "out": out}
    funcs = defined_functions(prog, os.path.join(tmp, "nm"))
    if args.max_funcs and len(funcs) > args.max_funcs:
        funcs = random.Random(prog.name).sample(funcs, args.max_funcs)
    result.update(status="RUN", functions=len(funcs), ref_exit=erc, ref_bytes=len(out))
    if args.mode == "each":
        configs = [[f] for f in funcs]
    elif args.mode == "all":
        configs = [["*"]]
    else:
        rnd = random.Random(args.seed ^ hash(prog.name) & 0xffff)
        configs = [sorted(rnd.sample(funcs, rnd.randint(1, len(funcs))))
                   for _ in range(args.samples)] if funcs else []
    futs = [pool.submit(test_config, prog, ref, hw, os.path.join(tmp, f"hw{i}"), args)
            for i, hw in enumerate(configs)]
    result["configs"] = [f.result() for f in futs]
    return result, tmp


def test_openssl(target, args, pool):
    domain, test, srcs = target
    name = "openssl/" + test
    tmp = tempfile.mkdtemp(prefix="ursa-fuzz-openssl-" + test + "-")
    result = {"name": name, "domain": domain, "desc": "OpenSSL 3.6 libcrypto, checked by test/" + test,
              "configs": []}
    ref = openssl.reference(test)
    if ref is None or ref["rc"] != 0:
        result.update(status="SKIP", reason="software self-test fails or is nondeterministic")
        return result, tmp
    jobs = [(src, fn) for src in srcs for fn in openssl.functions_of(src)]
    if args.max_funcs and len(jobs) > args.max_funcs:
        jobs = random.Random(name).sample(jobs, args.max_funcs)
    result.update(status="RUN", functions=len(jobs), ref_exit=ref["rc"], ref_bytes=len(ref["out"]))
    futs = [pool.submit(openssl.test_config, test, src, fn, ref, os.path.join(tmp, f"hw{i}"),
                        args.build_timeout)
            for i, (src, fn) in enumerate(jobs)]
    result["configs"] = [f.result() for f in futs]
    return result, tmp


# ---------------------------------------------------------------- reporting

def summarize(results):
    tot = {}
    for r in results:
        if r["status"] == "SKIP":
            tot["SKIP"] = tot.get("SKIP", 0) + 1
            continue
        for c in r["configs"]:
            tot[c["outcome"]] = tot.get(c["outcome"], 0) + 1
    return tot


def print_program(r):
    if r["status"] == "SKIP":
        print(f"  SKIP  {r['name']:<28} {r['reason'][:100]}", flush=True)
        return
    counts = {}
    for c in r["configs"]:
        counts[c["outcome"]] = counts.get(c["outcome"], 0) + 1
    s = " ".join(f"{k}={v}" for k, v in sorted(counts.items()))
    label = "BUG " if counts.get("MISMATCH") or counts.get("CRASH") else \
        "OK  " if set(counts) <= {"PASS"} else "FAIL"      # HWFAIL, HWTIMEOUT
    print(f"  {label}"
          f"  {r['name']:<28} [{r['domain']}] {r['functions']} functions: {s}", flush=True)
    for c in r["configs"]:
        if c["outcome"] in ("MISMATCH", "CRASH", "HWTIMEOUT", "HWFAIL"):
            print(f"        {c['outcome']} hw={','.join(c['hw'])}: {c.get('reason', '')[:200]}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--fetch", action="store_true", help="download the corpus (pinned commits)")
    ap.add_argument("--fetch-only", action="store_true")
    ap.add_argument("--mode", choices=["each", "all", "random"], default="each")
    ap.add_argument("--samples", type=int, default=5)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--only", default="", help="comma-separated program names (prefix match)")
    ap.add_argument("--domain", default="", help="comma-separated domains")
    ap.add_argument("--smoke", action="store_true", help="the small subset used by `dune test`")
    ap.add_argument("--max-funcs", type=int, default=0)
    ap.add_argument("-j", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--build-timeout", type=int, default=600)
    ap.add_argument("--run-timeout", type=int, default=300)
    ap.add_argument("--keep", action="store_true", help="keep work dirs of failing configurations")
    ap.add_argument("--report", default="")
    ap.add_argument("--hw-flags", default="",
                    help="extra ccomp flags of the HW/SW builds, e.g. -fhw-fast (unverified units)")
    ap.add_argument("--openssl", action="store_true",
                    help="fuzz OpenSSL's libcrypto against its self-tests instead of the corpus")
    args = ap.parse_args()
    if args.hw_flags:
        os.environ["URSA_FUZZ_HW_FLAGS"] = args.hw_flags

    if args.fetch or args.fetch_only:
        fetch({"openssl": openssl.REPO} if args.openssl else corpus.REPOS)
        if args.fetch_only:
            return 0
    if args.openssl:
        return main_openssl(args)
    apply_patches(corpus.REPOS)
    progs = corpus.programs()
    if args.smoke:
        progs = [p for p in progs if p.name in corpus.SMOKE]
    if args.only:
        pre = args.only.split(",")
        progs = [p for p in progs if any(p.name.startswith(x) for x in pre)]
    if args.domain:
        ds = args.domain.split(",")
        progs = [p for p in progs if p.domain in ds]
    missing = sorted({p.repo for p in progs if not os.path.isdir(os.path.join(CORPORA, p.repo))})
    if missing:
        print(f"corpus not downloaded ({', '.join(missing)}): run fuzz.py --fetch", file=sys.stderr)
        return 2

    print(f"Ursa Major differential fuzzing: {len(progs)} programs, mode {args.mode}", flush=True)
    results = []
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=args.j) as pool, \
         cf.ThreadPoolExecutor(max_workers=max(1, args.j // 2)) as outer:
        futs = [outer.submit(test_program, p, args, pool) for p in progs]
        for f in futs:
            r, tmp = f.result()
            if not args.keep:
                shutil.rmtree(tmp, ignore_errors=True)
            results.append(r)
            print_program(r)
    tot = summarize(results)
    print(f"\nTotal ({time.time() - t0:.0f}s): " + ", ".join(f"{k} {v}" for k, v in sorted(tot.items())))
    if args.report:
        with open(args.report, "w") as fh:
            json.dump({"mode": args.mode, "totals": tot, "programs": results}, fh, indent=1)
    return 0 if set(tot) == {"PASS"} else 1      # also when nothing was tested


def main_openssl(args):
    os.environ.setdefault("CCOMP", CCOMP)
    os.environ.setdefault("URSA_HWGEN", HWGEN)
    os.environ["CCOMP_ARGS"] = (os.environ.get("CCOMP_ARGS", "") + " -stdlib " + STDLIB).strip()
    if not openssl.ensure_built():
        print("OpenSSL not available: run fuzz.py --openssl --fetch", file=sys.stderr)
        return 2
    targets = openssl.TARGETS
    if args.only:
        pre = args.only.split(",")
        targets = [t for t in targets if any(("openssl/" + t[1]).startswith(x) for x in pre)]
    print(f"Ursa Major differential fuzzing: OpenSSL, {len(targets)} self-tests, mode each", flush=True)
    results, t0 = [], time.time()
    with cf.ThreadPoolExecutor(max_workers=args.j) as pool:
        for t in targets:
            r, tmp = test_openssl(t, args, pool)
            if not args.keep:
                shutil.rmtree(tmp, ignore_errors=True)
            results.append(r)
            print_program(r)
    tot = summarize(results)
    print(f"\nTotal ({time.time() - t0:.0f}s): " + ", ".join(f"{k} {v}" for k, v in sorted(tot.items())))
    if args.report:
        with open(args.report, "w") as fh:
            json.dump({"mode": "openssl", "totals": tot, "programs": results}, fh, indent=1)
    return 0 if set(tot) == {"PASS"} else 1      # also when nothing was tested


if __name__ == "__main__":
    sys.exit(main())
