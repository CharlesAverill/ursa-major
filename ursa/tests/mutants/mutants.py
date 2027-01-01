#!/usr/bin/env python3
"""How many faults in the board wrapper do the tests find?  (docs/evaluation.md §11)

usage: mutants.py DIR RESULTS.json [-j N] [--only ID,...] [--jitter N]
  DIR is what build.sh made.  Each fault of DIR/faults.json is put into the wrapper
  of every unit, and the tests of ursa/tests/verilog.sh run on the generated
  Verilog, in the same order, until one fails: the unit tests in its four
  settings (six with URSA_HOLD), then its programs of the fuzzing corpus.  An interrupted run goes on
  where it was.  Two controls come first: fault "none" is the wrapper as it is, and has to pass,
and readA with its branches swapped has to fail (else the tests don't run the wrapper at all).

  killed     a test fails: wrong output, wrong exit status, or it does not end
  rejected   ursa-hwgen's own checks refuse the wrapper (UrsaWrapper.wrap_ok),
             or it does not become a circuit
  survived   every test passes
needs verilator in PATH; env: CCOMP, STDLIB, URSA_CORPORA as for verilog.sh (which sets the rest, as is done here); TIMEOUT, seconds for one test's run (default 20; the right wrapper has to pass with it)"""
import argparse, concurrent.futures as cf, glob, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = os.path.dirname(HERE)
FAST = "-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll -fhw-sched -fhw-narrow"
SMALL = FAST + " -fhw-simp -fhw-cut-loops -fhw-bind -fhw-chain=12"
FIRST = ["memory", "loops", "reentrant"]     # these use most of the wrapper
UNITS = sorted(glob.glob(TESTS + "/unit/*.c"), key=lambda t: (os.path.basename(t)[:-2] not in FIRST, t))
CORPUS = "crypto/sha256,crypto/aes,dsp/fir2dim,compcert/chomp"

def suite():
    # the setting that finds most comes first: the order changes only the time
    for flags, hold in (("-fhw-fast", ""), ("-fhw-fast", "8"), (FAST, ""), (SMALL, ""), (SMALL, "8"), ("", "")):
        for t in UNITS:
            yield "%s [%s]%s" % (os.path.basename(t), flags, " hold " + hold if hold else ""), ["sh", TESTS + "/difftest.sh", t, *flags.split()], hold
    for flags in (FAST, SMALL):
        for p in CORPUS.split(","):
            yield "%s [%s]" % (p, flags), ["python3", TESTS + "/fuzz/fuzz.py", "--mode", "each", "-j", "1", "--hw-flags=" + flags, "--only", p], ""

def one(fault, hwgen, jitter):
    env = {**os.environ, "URSA_HWGEN": hwgen, "URSA_JITTER": str(jitter), "TIMEOUT": os.environ.get("TIMEOUT", "20")}
    env.pop("URSA_MUTANT", None)
    if fault != "none":
        env["URSA_MUTANT"] = fault
    t0, n = time.time(), 0
    for name, cmd, hold in suite():
        n += 1
        env.pop("URSA_HOLD", None)
        if hold:
            env["URSA_HOLD"] = hold
        try:
            p = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=1500)
            out, bad = p.stdout + p.stderr, p.returncode != 0
        except subprocess.TimeoutExpired:
            out, bad = "FAIL: does not end", True
        if bad:
            line = next((l for l in out.splitlines() if "FAIL" in l), out[-300:])
            status = "rejected" if re.search(r"no wrapper for this unit|does not convert", out) else "killed"
            return {"id": fault, "status": status, "by": name, "tests": n, "how": line[:200], "s": round(time.time() - t0)}
    return {"id": fault, "status": "survived", "tests": n, "s": round(time.time() - t0)}

def simulate_verilog():
    """As verilog.sh: without URSA_VERILATOR the programs run on the C++ model, which has no wrapper."""
    vr = subprocess.run(["verilator", "--getenv", "VERILATOR_ROOT"], capture_output=True, text=True, check=True).stdout.strip()
    os.environ["CPATH"] = vr + "/include:" + vr + "/include/vltstd"
    os.environ["URSA_VERILATOR"] = os.path.join(os.path.dirname(TESTS), "board", "ursa_fpu_sim.v")
    os.environ.setdefault("URSA_MEM_LATENCY", "2")

def main():
    a = argparse.ArgumentParser(); a.add_argument("dir"); a.add_argument("out"); a.add_argument("-j", type=int, default=3)
    a.add_argument("--only"); a.add_argument("--jitter", type=int, default=1); a = a.parse_args()
    faults = json.load(open(a.dir + "/faults.json")); desc = {f["id"]: f for f in faults}
    simulate_verilog()
    bad = next(f["id"] for f in faults if f["definition"] == "readA" and f["fault"] == "branches swapped")
    done = {r["id"]: r for r in json.load(open(a.out))["faults"]} if os.path.exists(a.out) else {}
    todo = [i for i in (a.only.split(",") if a.only else ["none"] + [f["id"] for f in faults]) if i not in done]
    def save():
        tmp = a.out + ".tmp"
        json.dump({"format": "ursa-mutants-1", "jitter": a.jitter, "faults": sorted(done.values(), key=lambda r: [int(x) if x.isdigit() else -1 for x in r["id"].split(".")])}, open(tmp, "w"), indent=0)
        os.replace(tmp, a.out)
    hwgen = os.path.abspath(a.dir) + "/ursa-hwgen"
    if "none" in todo:
        done["none"] = one("none", hwgen, a.jitter); todo.remove("none"); save(); print(done["none"], flush=True)
        if done["none"]["status"] != "survived":
            sys.exit("the wrapper without a fault fails: %s" % done["none"])
    r = one(bad, hwgen, a.jitter)
    if r["status"] != "killed":
        sys.exit("the tests do not notice fault %s, which breaks every load: %s" % (bad, r))
    print("control", r, flush=True)
    with cf.ThreadPoolExecutor(a.j) as ex:
        for r in (f.result() for f in cf.as_completed([ex.submit(one, i, hwgen, a.jitter) for i in todo])):
            done[r["id"]] = {**desc.get(r["id"], {}), **r}
            save()
            print(r["id"], desc.get(r["id"], {}).get("definition"), r["status"], r.get("by", ""), r["s"], flush=True)

main()
