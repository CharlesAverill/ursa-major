#!/usr/bin/env python3
"""Ursa Major and Vericert on Vericert's own benchmarks: the PolyBench/C
programs that its authors adapted (benchmarks/polybench-syn: integers,
small arrays, division by a software loop).

  python3 polybench.py [--only gemm,lu] [--out results/FILE.json]
  python3 polybench.py --report results/FILE.json     (a table in Markdown)
    env: VERICERT       the vericert driver
         VERICERT_SRC   a checkout of github.com/ymherklotz/vericert
         OSS_CAD        the OSS CAD Suite (Icarus Verilog)
         URSA_CCOMP     ccomp (default: _build/default/dist/bin/ccomp)
         BAMBU_HLS      optional: Bambu, for reference

Vericert puts a whole program in hardware, with its arrays in on-chip
memory. So the whole program is one unit for Ursa too (its main, with
everything inlined), and the cycles are those of the whole program. All
results are checked against gcc.

Ursa's arrays are in the CPU's memory: a load takes URSA_MEM_LATENCY
cycles (LATENCY below; Vericert's memory answers in the next cycle).
Ursa's simulator answers all the loads of a cycle together. '1 port'
charges them one after the other: cycles - stalls + loads * latency.

--synth places and routes both designs for the same FPGA (Lattice ECP5,
Yosys and nextpnr): Vericert's main as it is; Ursa's unit in its board
wrapper, which has the register bus and the memory interface as well.
"""

import argparse, json, os, re, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from compare import bambu_env, sh

LATENCY = 1
VER = "-fhw-fast -fhw-inline -fhw-inline-loops -fhw-inline-size=4000 -fhw-sched -fhw-narrow".split()
# Verified options only. A depth of 7 keeps two multiplications, which count
# 4 each, out of one cycle.
URSA = {"ursa-ver": VER + ["-fhw-load-ports=4", "-fhw-chain=7"]}
SYNTH = False
SEEDS, PNR_LIMIT = (1, 9, 5, 3, 7, 11), 720
PNR_FLAGS = []   # --alt-weights: other costs in the router, for every compiler
# Vericert schedules by default; -fif-conv makes hyperblocks. Both are verified.
VERICERT = {"vericert": [], "vericert-ifconv": ["-fif-conv"]}


def wrap(src, work):
    """The program with its main renamed, and a main that prints the result."""
    f = os.path.join(work, "prog.c")
    open(f, "w").write(f'#define main bench_main\n#include "{src}"\n#undef main\n'
                       'int printf(const char *, ...);\n'
                       'int main(void) { printf("result %u\\n", (unsigned) bench_main()); return 0; }\n')
    return f


# synth_ecp5 without its "share" pass. It merges operators that are never
# active in the same state, and the merged ones then form long paths that
# cannot occur but limit the clock (gemm: 13.5 instead of 26.4 MHz).
FLOW = """read_verilog -defer -sv {v}
hierarchy -top {top}
synth_ecp5 -top {top} -run begin:coarse
proc -latches error; check; flatten; tribuf -logic; deminout; opt_expr; check; opt_clean; opt -nodffe -nosdff
fsm; opt; wreduce; peepopt; opt_clean
techmap -map +/cmp2lut.v -D LUT_WIDTH=4; opt_expr; opt_clean
techmap -map +/mul2dsp.v -map +/lattice/dsp_map_18x18.v -D DSP_A_MAXWIDTH=18 -D DSP_B_MAXWIDTH=18 \
  -D DSP_A_MINWIDTH=2 -D DSP_B_MINWIDTH=2 -D DSP_NAME=$__MUL18X18
chtype -set $mul t:$__soft_mul
alumacc; opt; memory -nomap; opt_clean
synth_ecp5 -top {top} -run map_ram: -json {js}
"""


def synth(v, top, work):
    b, js = os.path.join(os.environ["OSS_CAD"], "bin"), os.path.join(work, "syn.json")
    ys = os.path.join(work, "syn.ys")
    open(ys, "w").write(FLOW.format(v=v, top=top, js=js))
    rc, log = sh([os.path.join(b, "yosys"), "-q", ys], cwd=work, timeout=1800)
    if rc:
        return {"synth_error": "yosys: " + log[-300:]}
    # Some designs route with one placement and not with another: the first
    # seed that finishes in PNR_LIMIT seconds counts, for every compiler.
    for seed in SEEDS:
        rc, log = sh([os.path.join(b, "nextpnr-ecp5"), "--85k", "--package", "CABGA381", "--out-of-context", "--json", js,
                      "--router", "router2", "--freq", "100", "--timing-allow-fail", "--seed", str(seed)] + PNR_FLAGS,
                     cwd=work, timeout=PNR_LIMIT)
        if rc == 0:
            break
    f = re.findall(r"Max frequency for clock '[^']*': ([\d.]+) MHz", log)
    if rc or not f:
        return {"synth_error": "nextpnr: " + log[-300:]}
    num = lambda k: int(re.search(k + r":\s+(\d+)", log).group(1))
    return {"seed": seed, "fmax_mhz": float(f[-1]), "luts": num("Total LUT4s"), "ffs": num("Total DFFs"),
            "brams": num("DP16KD"), "dsps": num("MULT18X18D")}


def result(out):
    m = re.findall(r"result (\d+)", out)
    return int(m[-1]) if m else None


def run_gcc(src, work):
    exe = os.path.join(work, "gcc")
    rc, log = sh(["gcc", "-O2", "-w", "-fwrapv", "-DSYNTHESIS", wrap(src, work), "-o", exe])
    return {"result": result(sh([exe])[1])} if rc == 0 else {"error": log[-500:]}


def run_ursa(flags, src, work):
    ccomp = os.environ.get("URSA_CCOMP", os.path.join(HERE, "..", "_build", "default", "dist", "bin", "ccomp"))
    stdlib = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(ccomp))), "lib", "compcert")
    exe, stats = os.path.join(work, "prog"), os.path.join(work, "stats.json")
    rc, log = sh([ccomp, "-stdlib", stdlib, "-fall", "-DSYNTHESIS", "-fhardware-functions=bench_main"]
                 + ([] if SYNTH else ["-fno-hardware-verilog"]) + flags + [wrap(src, work), "-o", exe], cwd=work, timeout=1800)
    if rc:
        return {"error": "build: " + log[-500:]}
    rc, out = sh([exe], cwd=work, env=dict(os.environ, URSA_STATS=stats, URSA_MEM_LATENCY=str(LATENCY)))
    if rc:
        return {"error": f"run: {rc} " + out[-500:]}
    u = json.load(open(stats))["units"][0]
    if u["upcalls"]:   # work on the CPU, which the cycles would not count
        return {"error": f"{u['upcalls']} upcalls"}
    syn = {}
    if SYNTH:
        d = os.path.join(work, "prog.ursa")
        v = os.path.join(d, next(f for f in os.listdir(d) if f.endswith("_top.v")))
        top = re.findall(r"^module (\w+)", open(v).read(), re.M)[-1]
        syn = synth(v, top, work)
    return {**syn, "result": result(out), "cycles": u["cycles"], "loads": u["mem_loads"], "stores": u["mem_stores"],
            "cycles_1port": u["cycles"] - u["mem_stall_cycles"] + u["mem_loads"] * LATENCY}


def run_vericert(flags, src, work):
    if src.endswith("adi.c"):   # as in the benchmarks' Makefile
        flags = flags + ["-O0", "-finline"]
    v, vvp = os.path.join(work, "prog.v"), os.path.join(work, "prog.vvp")
    rc, log = sh([os.environ["VERICERT"], "-DSYNTHESIS"] + flags + [src, "-o", v], cwd=work, timeout=1800)
    if rc or not os.path.exists(v):
        return {"error": "vericert: " + log.strip()[-500:]}
    b = os.path.join(os.environ["OSS_CAD"], "bin")
    rc, log = sh([os.path.join(b, "iverilog"), "-o", vvp, v], cwd=work)
    if rc:
        return {"error": "iverilog: " + log[-500:]}
    rc, out = sh([os.path.join(b, "vvp"), vvp], cwd=work, timeout=3600)
    c, r = re.findall(r"cycles: (\d+)", out), re.findall(r"finished: (-?\d+)", out)
    if not c or not r:
        return {"error": "simulation: " + out[-500:]}
    return {**(synth(v, "main", work) if SYNTH else {}), "result": int(r[-1]) & 0xffffffff, "cycles": int(c[-1])}


def run_bambu(src, work):
    env = bambu_env()
    if env is None:
        return {"error": "BAMBU_HLS not set"}
    k, tb = os.path.join(work, "k.c"), os.path.join(work, "tb.c")
    open(k, "w").write(f'#define main bench_main\n#include "{src}"\n')
    open(tb, "w").write('#include <stdio.h>\nint bench_main(void);\n'
                        'int main(void) { printf("result %u\\n", (unsigned) bench_main()); return 0; }\n')
    rc, log = sh([os.path.join(env["BAMBU_HLS"], "bin", "bambu"), k, "--top-fname=bench_main",
                  "--generate-tb=" + tb, "--simulate", "--simulator=VERILATOR", "-O2", "-m64", "-DSYNTHESIS"],
                 cwd=work, env=env, timeout=1800)
    t = os.path.join(work, "bambu_time_simulation.txt")
    if rc or not os.path.exists(t):
        return {"error": "bambu: " + "\n".join(l for l in log.splitlines() if "rror" in l)[-500:]}
    out = open(os.path.join(work, "HLS_output", "simulation", "testbench.log")).read()
    s, e = map(int, open(t).read().split("\n")[0].strip(",").split(",")[0].split("|"))
    return {"result": result(out), "cycles": (e - s) // 2}


def report(res):
    def cell(x, k="cycles"):
        if "error" in x:
            return "fails"
        c = f"{x[k]:,}"
        return c + (f" ({x[k] / x['fmax_mhz']:,.0f} µs)" if "fmax_mhz" in x else "")
    print("| program | Ursa | Ursa, 1 port | Vericert | Vericert `-fif-conv` | Bambu |\n|---|---|---|---|---|---|")
    for n, r in res.items():
        u = r["ursa-ver"]
        print(f"| {n} | {cell(u)} | {cell(u, 'cycles_1port')} | {cell(r['vericert'])} | {cell(r['vericert-ifconv'])} | {cell(r['bambu'])} |")
    for t in ("vericert", "vericert-ifconv", "bambu"):
        for k in ("cycles", "cycles_1port"):
            for what, time in (("cycles", False), ("time", True)):
                q = [(r[t]["cycles"] / (r[t]["fmax_mhz"] if time else 1)) / (r["ursa-ver"][k] / (r["ursa-ver"]["fmax_mhz"] if time else 1))
                     for r in res.values() if "error" not in r[t] and "error" not in r["ursa-ver"]
                     and (not time or ("fmax_mhz" in r[t] and "fmax_mhz" in r["ursa-ver"]))]
                if q:
                    print(f"{t} / ursa {k}, {what}: geometric mean {statistics.geometric_mean(q):.2f}, "
                          f"{min(q):.2f} to {max(q):.2f} ({len(q)} programs)")


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--only", default="")
    a.add_argument("--out")
    a.add_argument("--synth", action="store_true")
    a.add_argument("--no-bambu", action="store_true")
    a.add_argument("--report")
    a.add_argument("--small", action="store_true", help="Ursa with -fhw-simp -fhw-cut-loops -fhw-chain=12: about half the LUTs")
    a.add_argument("--alt-weights", action="store_true", help="nextpnr --router2-alt-weights, for every compiler")
    a = a.parse_args()
    if a.report:
        return report(json.load(open(a.report))["results"])
    global SYNTH
    SYNTH = a.synth
    if a.small:
        URSA["ursa-ver"] = VER + ["-fhw-load-ports=4", "-fhw-simp", "-fhw-cut-loops", "-fhw-chain=12"]
    if a.alt_weights:
        PNR_FLAGS.append("--router2-alt-weights")
    root = os.path.join(os.environ["VERICERT_SRC"], "benchmarks", "polybench-syn")
    names = open(os.path.join(root, "benchmark-list-master")).read().split()
    if a.only:
        names = [n for n in names if os.path.basename(n) in a.only.split(",")]
    res = {}
    for n in sorted(names, key=os.path.basename):
        src, r = os.path.join(root, n + ".c"), {}
        jobs = [("gcc", run_gcc, None)] + [(t, run_ursa, f) for t, f in URSA.items()] \
            + [(t, run_vericert, f) for t, f in VERICERT.items()] + ([] if a.no_bambu else [("bambu", run_bambu, None)])
        for t, run, f in jobs:
            with tempfile.TemporaryDirectory(prefix="ursa-pb-") as w:
                r[t] = run(src, w) if f is None else run(f, src, w)
            if t != "gcc" and "error" not in r[t] and r[t]["result"] != r["gcc"].get("result"):
                r[t]["error"] = f"wrong result {r[t]['result']}, not {r['gcc'].get('result')}"
        res[os.path.basename(n)] = r
        print(f"{os.path.basename(n):15}" + "  ".join(
            f"{t} {str(r[t].get('cycles')) + ('@%.0f' % r[t]['fmax_mhz'] if 'fmax_mhz' in r[t] else '') if 'error' not in r[t] else 'FAIL ' + r[t]['error'].splitlines()[0][:60]}"
            for t in r if t != "gcc"), flush=True)
        if a.out:
            json.dump({"latency": LATENCY, "ursa": URSA["ursa-ver"], "pnr": PNR_FLAGS, "results": res}, open(a.out, "w"), indent=1)


if __name__ == "__main__":
    main()
