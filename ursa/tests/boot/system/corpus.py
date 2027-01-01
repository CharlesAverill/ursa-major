#!/usr/bin/env python3
"""The programs of tacle-bench on the whole system of sys.v: a 64-bit CPU that is not ours, with one function at a time as a circuit.

  corpus.py CPU.v [--per N] [--seed K] [--only NAME] [--flags=-fhw-fast]      CPU.v: the core without a data cache (run.sh)

For each configuration the program runs twice in the same simulation: all in software, and with the circuit.  What main returns and all
global variables at the end have to be the same.  The memory's wait cycles are chosen at random.  Programs with floating point are left
out, since the CPU has none.  Needs verilator, riscv64-linux-gnu-gcc and a build for RISC-V (DIST)."""
import argparse, glob, json, os, random, re, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); U = os.path.abspath(H + "/../../.."); ISA = U + "/isa"
D = os.environ.get("DIST", U + "/../_build/default/dist-riscv64"); G = os.environ.get("URSA_TOOLPREFIX_RISCV64", "riscv64-linux-gnu-")
a = argparse.ArgumentParser(); a.add_argument("cpu"); a.add_argument("--per", type=int, default=6); a.add_argument("--seed", type=int, default=1); a.add_argument("--only"); a.add_argument("--break", dest="brk", action="store_true", help="change one operator in the unit or its wrapper: the test should notice most of these"); a.add_argument("--flags", default="-fhw-fast")
a.add_argument("--corpus", default=U + "/tests/fuzz/corpora/tacle-bench/bench"); A = a.parse_args(); A.cpu = os.path.abspath(A.cpu)
E = dict(os.environ, URSA_HWGEN=D + "/bin/ursa-hwgen", URSA_NM=G + "nm"); R = random.Random(A.seed); W = tempfile.mkdtemp(prefix="ursa-system."); print("in", W, flush=True)
GC = "-O1 -march=rv64g -mabi=lp64d -mcmodel=medany -ffreestanding -fno-pic -fno-stack-protector -c".split()
def sh(c, cwd=None, t=600):
    try: p = subprocess.run(c, cwd=cwd, env=E, capture_output=True, text=True, timeout=t); return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired: return -1, "timeout"
def need(c, cwd=None):
    r, o = sh(c, cwd)
    if r: raise RuntimeError(o[-600:])
def link(d, name, objs):
    need([G + "ld", "-T", ISA + "/link.ld", "-o", name + ".elf", W + "/start.o", *objs, D + "/lib/compcert/libcompcert.a"], d); need([G + "objcopy", "-O", "binary", name + ".elf", name + ".img"], d)
    s = {}
    for l in sh([G + "nm", "-S", name + ".elf"], d)[1].splitlines():
        w = l.split()
        if len(w) == 4: s[w[3]] = (int(w[0], 16), int(w[1], 16), w[2])
        elif len(w) == 3: s[w[2]] = (int(w[0], 16), 0, w[1])
    return s
def globals_(d, f, s):
    m = open(d + "/" + f, "rb").read(); return {n: m[x - 0x80000000:x - 0x80000000 + z] for n, (x, z, k) in s.items() if z and k in "bBdDsSrRgG" and n != "ursa_units" and not n.startswith(("__stringlit", "ISA_"))}
def points(s, v):
    """what an address is in this binary: a symbol and an offset (the two binaries have things at different addresses)"""
    for n, (x, z, _) in s.items():
        if z and x <= v < x + z: return n, v - x
def same(b1, b2, s1, s2):
    """the same bytes, or 8 of them that are the address of the same thing"""
    if len(b1) != len(b2): return False
    for i in range(0, len(b1), 8):
        w1, w2 = b1[i:i + 8], b2[i:i + 8]
        if w1 != w2:
            p = points(s1, int.from_bytes(w1, "little")) if len(w1) == 8 else None
            if p is None or p != points(s2, int.from_bytes(w2, "little")): return False
            global moved; moved += 1
    return True
moved = 0
need([G + "as", "-march=rv64g", "-mabi=lp64d", "-o", W + "/start.o", ISA + "/start.s"]); need([G + "gcc", *GC, U + "/board/ursa_mmio.c", "-o", W + "/mmio.o"])
tot = dict(same=0, idle=0, wrong=0, other=0); rows = []
for p in sorted(glob.glob(A.corpus + "/kernel/*/") + glob.glob(A.corpus + "/sequential/*/")):
    n = os.path.basename(p[:-1]); src = glob.glob(p + "*.c")
    if len(src) != 1 or (A.only and n != A.only): continue
    d = f"{W}/{n}"; os.mkdir(d); cc = [D + "/bin/ccomp", "-fall", "-I", p]
    try:
        need([*cc, "-fno-hardware", "-S", src[0], "-o", "soft.s"], d); asm = open(d + "/soft.s").read()
        if re.search(r"^\s*f(?!ence)[a-z]+[.\w]*\s", asm, re.M): print(n, "has floating point", flush=True); continue
        need([G + "as", "-march=rv64g", "-mabi=lp64d", "-o", "soft.o", "soft.s"], d); open(d + "/none.c", "w").write("void abort(void) { for (;;) ; }\n"); need([G + "gcc", *GC, "none.c", "-o", "none.o"], d); ss = link(d, "soft", ["soft.o", "none.o"])
    except RuntimeError as e: print(n, "not built as software:", str(e)[-200:].replace("\n", " "), flush=True); continue
    fs = [f for f in re.findall(r"^\s*\.type\s+(\w+),\s*@function", asm, re.M) if f != "main"]
    for f in sorted(R.sample(fs, min(A.per, len(fs)))):
        c = f"{d}/{f}"; os.mkdir(c); L = R.randrange(13)
        try:
            need([*cc, *A.flags.split(), "-fhardware-functions=" + f, "-S", src[0], "-o", "p.s"], c); top = glob.glob(c + "/*.ursa/*_top.v")
            if not top: tot["other"] += 1; print(n, f, "no circuit", flush=True); continue
            if A.brk:
                t = open(top[0]).read(); ops = [(m.start(), m[0]) for m in re.finditer(r" (?:\+|-|&|==|<) ", t)]; x, o = R.choice(ops)
                open(top[0], "w").write(t[:x] + {" + ": " - ", " - ": " + ", " & ": " | ", " == ": " != ", " < ": " >= "}[o] + t[x + len(o):])
            u = os.path.basename(top[0])[:-6]; need([G + "as", "-march=rv64g", "-mabi=lp64d", "-o", "p.o", "p.s"], c)
            open(c + "/units.c", "w").write("struct { int id; volatile unsigned long *base; } ursa_units[] = { { 0x%s, (void *) 0x10000000 }, { 0, 0 } }; void abort(void) { for (;;) ; }\n" % u.split("_")[-1]); need([G + "gcc", *GC, "units.c", "-o", "units.o"], c)
            hs = link(c, "hard", ["p.o", W + "/mmio.o", "units.o"])
            need(["verilator", "--cc", "--exe", "--build", "-O3", "-Wno-fatal", "-Wno-lint", "--Mdir", "o", "--top-module", "sys", f"+define+UNIT={u}_top", H + "/sys.v", top[0], A.cpu, H + "/sys.cpp", "-CFLAGS", "-O2"], c)
        except RuntimeError as e: tot["other"] += 1; print(n, f, "not built:", str(e)[-160:].replace("\n", " "), flush=True); continue
        r1, o1 = sh(["o/Vsys", d + "/soft.img", str(L), "%x" % ss["tohost"][0], "soft.mem"], c, 120); r2, o2 = sh(["o/Vsys", "hard.img", str(L), "%x" % hs["tohost"][0], "hard.mem"], c, 120)
        if r1: tot["other"] += 1; print(n, f, "the software did not end in time", flush=True); continue
        num = lambda o, k: int(re.search(k + r" (\d+)", o)[1])
        if r2: tot["wrong"] += 1; print(n, f, f"WRONG: no end, {L} waits; the software ended", flush=True); continue
        g1, g2 = globals_(c, "soft.mem", ss), globals_(c, "hard.mem", hs); bad = [x for x in g1 if x in g2 and not same(g1[x], g2[x], ss, hs)] + [x for x in g1 if x not in g2]
        ok = num(o1, "result") == num(o2, "result") and not bad; k = "wrong" if not ok else "same" if num(o2, "the driver's reads") else "idle"; tot[k] += 1
        rows.append(dict(program=n, function=f, waits=L, outcome=k, software=num(o1, ","), circuit=num(o2, ","), starts=num(o2, ", writes"), loads=num(o2, "the unit's loads"), stores=num(o2, ", stores"), globals=len(g1), differ=bad))
        print(n, f, k.upper() if k == "wrong" else k, f"{L} waits, {num(o1, ',')} cycles in software, {num(o2, ',')} with the circuit; {len(g1)} globals", *bad, flush=True)
        for x in glob.glob(c + "/*.mem"): os.remove(x)
print(tot, "pointers at another address:", moved); json.dump(rows, open(W + "/rows.json", "w"), indent=0); sys.exit(1 if tot["wrong"] else 0)
