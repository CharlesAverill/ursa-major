#!/usr/bin/env python3
"""ursa/tests/unit/sha3log.c and sha3events.c: check them against hashlib and
measure them.  KERNEL=sha3events chooses the second, KERNEL=slhdsa the chains
of SLH-DSA (ursa/tests/unit/slhdsa.c).  Default: sha3log.

usage: sha3log.py check|cycles|pnr|sw [-DORDINARY]
       sha3log.py estimate MHZ < OUTPUT_OF_cycles
  check   the generated Verilog's hashes against hashlib, at random timing
  cycles  clock cycles and bus accesses of the generated Verilog in Verilator,
          the stalls of the memory included
  pnr     clock and area on an ECP5-85k, for each seed (12 minutes at most)
  estimate  time per hash and speedup against the A53: 150 ns per bus access,
          1768 cycles of OpenSSL's assembly per hash at 1.33 GHz.  The CPU's
          work for an upcall is left out on both sides
  sw      instructions per hash of gcc -O3 for AArch64, in QEMU
env: KERNEL, CCOMP, STDLIB, URSA_HWGEN, URSA_VERILATOR and CPATH as in tests/verilog.sh,
CHAIN (-fhw-chain, default 16), EXTRA (more options, default "-fhw-simp -fhw-cut-loops"), OSS_CAD and SEEDS (pnr), CROSS_CC (sw; default aarch64-linux-gnu-gcc -static)"""
import hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
KERNEL = os.environ.get("KERNEL", "sha3log")
EVENTS = KERNEL == "sha3events"
CHAINS = KERNEL == "slhdsa"
SRC = ROOT / f"ursa/tests/unit/{KERNEL}.c"
FLAGS = "-fhw-fast -fhw-load-ports=1 -fhw-sched".split() + ["-fhw-chain=" + os.environ.get("CHAIN", "16")] + \
    os.environ.get("EXTRA", "-fhw-simp -fhw-cut-loops").split()
SEEDS = tuple(map(int, os.environ.get("SEEDS", "1,9,5,3,7,11").split(",")))

def reference(n, ticks, every=1):
    h, out, words = bytes(32), [], 1 if EVENTS else 4
    for i in range(n):
        rec = b"".join(((words * i + j + 1) * 0x9E3779B97F4A7C15 % 2**64).to_bytes(8, "little") for j in range(words))
        h = hashlib.sha3_256(h + rec).digest()
        for _ in range(ticks - 1):
            h = hashlib.sha3_256(h).digest()
        if (i + 1) % every == 0:
            out.append(h.hex())
    return "\n".join(out + [h.hex()]) + "\n"

def chains(length, steps, keys=1):
    """FIPS 205, algorithm 5, with F = SHAKE256(PK.seed || ADRS || M, 128 bits)."""
    word, out = lambda i, m: (i * m % 2**64).to_bytes(8, "little"), []
    head = b"".join(word(i + 1, 0xD1B54A32D192ED03) for i in range(4))
    for j in range(keys):
        for i in range(length):
            m = b"".join(word(2 * length * j + 2 * i + w + 1, 0x9E3779B97F4A7C15) for w in range(2))
            for k in range(steps):
                m = hashlib.shake_256(head + bytes(4) + b"".join(x.to_bytes(4, "big") for x in (j, i, k)) + m).digest(16)
            out.append(m.hex())
    return "\n".join(out) + "\n"

def build(work, defs):
    subprocess.run([os.environ["CCOMP"], "-stdlib", os.environ["STDLIB"], *FLAGS, *defs, str(SRC), "-o", "log"],
                   cwd=work, check=True, capture_output=True)

def run(work, args, **env):
    return subprocess.run(["./log", *map(str, args)], cwd=work, check=True, capture_output=True, text=True,
                          env={**os.environ, **{k: str(v) for k, v in env.items()}}).stdout

def check(work, defs):
    for args in ((35, 15, 2), (3, 1, 1), (1, 40, 2)) if CHAINS else ((12, 4, 3), (7, 1, 1), (3, 40, 2), (20, 2, 50)):
        args = args[:2] if EVENTS else args
        ok = run(work, args, URSA_MEM_LATENCY=5, URSA_JITTER=args[0]) == (chains if CHAINS else reference)(*args)
        print(*args, "ok" if ok else "WRONG", flush=True)

def cycles(work, defs):
    """Cycles: a call with n records has a fixed part and a part per record."""
    print("latency records ticks every: cycles upcalls reads writes", flush=True)
    grid = [(l, 40, t, 1000) for l in (2, 10, 20, 40) for t in ((1, 4) if defs else (1, 4, 16, 64))]
    if not defs:
        grid += [(20, 40, t, e) for t in (1, 16) for e in (1, 4, 10)] + [(20, n, 16, 1000) for n in (1, 4, 10)]
    if EVENTS:
        grid = [(l, 40, t, 1) for l in (2, 40) for t in (1, 4, 6, 10, 16, 64, 256)]
    if CHAINS:
        grid = [(l, 35, 15, 1) for l in (2, 10, 20, 40)]
    for l, n, t, e in grid:
        run(work, (n, t, "q") if EVENTS else (n, t, e, "q"), URSA_MEM_LATENCY=l, URSA_STATS=work + "/st")
        u = json.load(open(work + "/st"))["units"][0]
        print(l, n, t, str(e) + ":", u["cycles"], u["upcalls"], u["mmio_reads"], u["mmio_writes"], flush=True)

def pnr(work, defs):
    oss = os.environ["OSS_CAD"] + "/bin/"
    top = next(Path(work).glob("*.ursa/*_top.v"))
    mod = re.findall(r"^module (\w+_top)", top.read_text(), re.M)[-1]
    subprocess.run([oss + "yosys", "-q", "-p", f"read_verilog -defer -sv {top}; hierarchy -top {mod}; "
                    f"synth_ecp5 -top {mod} -json {work}/syn.json"], check=True)
    for seed in SEEDS:
        try:
            p = subprocess.run([oss + "nextpnr-ecp5", "--85k", "--package", "CABGA381", "--out-of-context", "--json",
                                work + "/syn.json", "--router", "router2",
                                "--router2-alt-weights", "--freq", "100", "--timing-allow-fail",
                                "--seed", str(seed)], capture_output=True, text=True, timeout=720).stderr
            mhz = re.findall(r"Max frequency for clock.*?: ([\d.]+) MHz", p)
            print("seed", seed, mhz[-1:], re.findall(r"Total (?:LUT4s|DFFs): *\d+", p), flush=True)
        except subprocess.TimeoutExpired:
            print("seed", seed, "not routed in 12 minutes", flush=True)

def sw(work, defs):
    cc = os.environ.get("CROSS_CC", "aarch64-linux-gnu-gcc -static").split()
    for opt in ([], ["-DORDINARY"]):
        subprocess.run([*cc, "-O3", "-mcpu=cortex-a53", "-Dhardware=noinline", *opt, str(SRC), "-o", "sw"], cwd=work, check=True)
        def count(*a):
            p = subprocess.Popen(["qemu-aarch64", "-singlestep", "-d", "nochain,exec", "./sw", *map(str, a), "9999", "q"],
                                 cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            return sum(1 for l in p.stderr if l.startswith(b"Trace"))
        a, b, c = count(5, 1), count(25, 1), count(5, 21)
        print(*opt, "instructions per record with one hash:", (b - a) / 20, " per further hash:", (c - a) / 100, flush=True)

def estimate(mhz):
    print("latency records ticks every: us/hash speedup")
    for line in sys.stdin:
        if not line[0].isdigit():
            continue
        l, n, t, e, cyc, up, rd, wr = map(int, line.replace(":", "").split())
        # a call reads the status once and after each of 4 stores, an upcall 8
        # registers (sha3events: 7); more reads are
        # polls while the unit runs, which its cycles include
        rd = min(rd, 1 + 2 * n if CHAINS else 5 + 7 * up if EVENTS else 5 + 8 * up)
        us = (cyc / mhz + 0.15 * (rd + wr)) / (n * t)
        print(l, n, t, "%d:" % e, "%.2f %.2f" % (us, 1768 / 1330 / us))

if __name__ == "__main__":
    if sys.argv[1] == "estimate":
        sys.exit(estimate(float(sys.argv[2])))
    with tempfile.TemporaryDirectory() as w:
        if sys.argv[1] != "sw":
            build(w, sys.argv[2:])
        globals()[sys.argv[1]](w, sys.argv[2:])
