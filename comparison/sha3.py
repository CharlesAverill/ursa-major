#!/usr/bin/env python3
"""The SHA-3 chain (ursa/tests/unit/sha3chain.c) with Bambu: cycles per hash,
and the clock and LUTs on an ECP5, for a few settings of its scheduler.

  BAMBU_HLS=.../usr OSS_CAD=.../oss-cad-suite python3 comparison/sha3.py

Ursa's numbers are in docs/performance.md.  The cycles per hash are the
difference between runs of 101 and 1 hashes, so calls don't count.
"""
import os, re, sys, tempfile
import polybench
from polybench import HERE, bambu_env, sh, synth

SRC = os.path.join(HERE, "..", "ursa", "tests", "unit", "sha3chain.c")
TB = """#include <stdio.h>
#include <stdint.h>
uint64_t chain(uint64_t, uint64_t, uint64_t, uint64_t, uint32_t);
int main(void) { printf("hash %%016llx\\n", (unsigned long long) chain(0, 0, 0, 0, %d)); return 0; }
"""
# Bambu's test bench does not know the size of the array that sha3_chain
# writes to: return the words instead.
TOP = """
uint64_t chain(uint64_t h0, uint64_t h1, uint64_t h2, uint64_t h3, uint32_t n)
{ uint64_t h[4]; sha3_chain(h0, h1, h2, h3, n, h); return h[0] ^ h[1] ^ h[2] ^ h[3]; }
"""
# name -> flags; the period is the scheduler's target, in ns
RUNS = {f"bambu {o} {p} ns": [o, f"--clock-period={p}"] for o in ("-O2", "-O3") for p in (10, 20)}


def cycles(flags, n, work):
    env = bambu_env()
    k, tb = os.path.join(work, "k.c"), os.path.join(work, "tb.c")
    open(k, "w").write(open(SRC).read().replace("__attribute((hardware))", "").split("static void print(")[0].replace("void sha3_chain", "static void sha3_chain") + TOP)
    open(tb, "w").write(TB % n)
    rc, log = sh([os.path.join(env["BAMBU_HLS"], "bin", "bambu"), k, "--top-fname=chain", "--generate-tb=" + tb,
                  "--simulate", "--simulator=VERILATOR", "-m64"] + flags, cwd=work, env=env, timeout=3600)
    t = os.path.join(work, "bambu_time_simulation.txt")
    if rc or not os.path.exists(t):
        sys.exit("bambu: " + log[-2000:])
    out = open(os.path.join(work, "HLS_output", "simulation", "testbench.log")).read()
    s, e = map(int, open(t).read().split("\n")[0].strip(",").split(",")[0].split("|"))
    return (e - s) / 2, re.findall(r"hash (\w+)", out)[-1:]


def main():
    print("| | cycles per hash | clock (MHz) | µs per hash | LUTs | FFs |\n|---|---|---|---|---|---|")
    for name, flags in RUNS.items():
        with tempfile.TemporaryDirectory(prefix="ursa-sha3-") as a, tempfile.TemporaryDirectory(prefix="ursa-sha3-") as b:
            c1, h1 = cycles(flags, 1, a)
            c101, h101 = cycles(flags, 101, b)
            v = os.path.join(b, "all.v")   # with Bambu's library
            open(v, "w").write("\n".join(open(os.path.join(b, f)).read() for f in ("panda_libtech.v", "chain.v")))
            r = synth(v, "chain", b)
        per = (c101 - c1) / 100
        if "fmax_mhz" in r:
            print(f"| {name} | {per:.1f} | {r['fmax_mhz']} | {per / r['fmax_mhz']:.2f} | {r['luts']} | {r['ffs']} |", flush=True)
        else:
            print(f"| {name} | {per:.1f} | {r['synth_error'][:80]} | | | |", flush=True)
        print("  hashes", h1, h101, file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
