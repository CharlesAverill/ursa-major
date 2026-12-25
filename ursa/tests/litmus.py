#!/usr/bin/env python3
"""Are the barriers of ursa/board/ursa_barriers.h the ones that a unit's run
needs?  Asks herd7 with the CPU's own memory model (AArch64, RISC-V).

One shape per way in which the CPU's accesses and the unit's can cross.  The
unit is a second observer that does its accesses in order.  The registers are
ordinary memory here: device memory has more order and not less, so what is
forbidden here is forbidden there.  For the same reason `o` and `i` of RISC-V's
fences are written as `w` and `r` (herd7 has no I/O space).

Each shape has to be impossible with the barrier, and possible without it and
with each weaker one: then the barrier is needed.

usage: litmus.py    (needs herd7; HERD7 names it; skipped without it)

Passed with herdtools7 7.59 on OCaml 4.14 (2026-12-25).  7.56.3 on OCaml 5.5
cannot parse RISC-V, not even its own tests.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
HERD = os.environ.get("HERD7", "herd7")
TEXT = open(os.path.join(HERE, "..", "board", "ursa_barriers.h")).read()


def macro(cpu, name):
    part = TEXT[TEXT.index("defined(%s)" % cpu):]
    return re.search(r'#define %s "([^"]*)"' % name, part).group(1)


# registers: 0..3 results, 9 the constant 1, 8 the constant 2; x data, y the unit's register
CPU = {
    "AArch64": dict(
        macro="__aarch64__", full="dmb sy", ld="LDR W{r},[X{a}]", st="STR W{r},[X{a}]", li="MOV W{r},#{n}", x=5, y=6, reg="X{}",
        weaker={"URSA_BEFORE_COMMAND": ["", "dmb oshst", "dmb oshld"], "URSA_AFTER_STATUS": ["", "dmb oshst"]}),
    "RISCV": dict(
        macro="__riscv", full="fence rw,rw", ld="lw x{r},0(x{a})", st="sw x{r},0(x{a})", li="ori x{r},x0,{n}", x=5, y=6, reg="x{}",
        weaker={"URSA_BEFORE_COMMAND": ["", "fence w,o", "fence r,o"], "URSA_AFTER_STATUS": ["", "fence i,r", "fence i,w"]}),
}

# The CPU's program, the unit's, and the outcome that a sequential memory rules out.
# B is the barrier under test, F the unit's order.
SHAPES = {
    "URSA_BEFORE_COMMAND": {
        "the unit misses a store of the CPU": (["St x 9", "B", "St y 9"], ["Ld 0 y", "F", "Ld 1 x"], "1:{0}=1 /\\ 1:{1}=0"),
        "the CPU sees a store of the unit too early": (["Ld 0 x", "B", "St y 9"], ["Ld 0 y", "F", "St x 9"], "0:{0}=1 /\\ 1:{0}=1"),
        "a store of the CPU overwrites the unit's": (["St x 9", "B", "St y 9"], ["Ld 0 y", "F", "St x 8"], "1:{0}=1 /\\ x=1"),
    },
    "URSA_AFTER_STATUS": {
        "the CPU misses a store of the unit": (["Ld 0 y", "B", "Ld 1 x"], ["St x 9", "F", "St y 9"], "0:{0}=1 /\\ 0:{1}=0"),
        "the unit sees a store of the CPU too early": (["Ld 0 y", "B", "St x 9"], ["Ld 0 x", "F", "St y 9"], "0:{0}=1 /\\ 1:{0}=1"),
        "a store of the unit overwrites the CPU's": (["Ld 0 y", "B", "St x 8"], ["St x 9", "F", "St y 9"], "0:{0}=1 /\\ x=1"),
    },
}


def fence(cpu, text):
    if cpu == "RISCV":
        return re.sub(r"[io]", lambda m: {"i": "r", "o": "w"}[m.group()], text[6:]).join(["fence ", ""]) if text else ""
    return text.upper()


def code(cpu, prog, barrier):
    c, out = CPU[cpu], [CPU[cpu]["li"].format(r=9, n=1), CPU[cpu]["li"].format(r=8, n=2)]
    for i in prog:
        if i in ("B", "F"):
            t = fence(cpu, barrier if i == "B" else c["full"])
            out += [t] if t else []
        else:
            op, a, b = i.split()
            loc, r = (a, b) if op == "St" else (b, a)
            out.append(c["st" if op == "St" else "ld"].format(r=r if r in "89" else 1 + int(r), a=c[loc]))
    return out


def allowed(cpu, shape, barrier):
    c, (p, u, cond) = CPU[cpu], shape
    a, b = code(cpu, p, barrier), code(cpu, u, "")
    n = max(len(a), len(b))
    rows = "\n".join(" %-22s | %-22s ;" % r for r in zip(a + [""] * (n - len(a)), b + [""] * (n - len(b))))
    init = " ".join("%d:%s=%s;" % (t, c["reg"].format(c[v]), v) for t in (0, 1) for v in "xy")
    text = "%s T\n{ %s }\n P0 | P1 ;\n%s\nexists (%s)\n" % (cpu, init, rows, cond.format(c["reg"].format(1), c["reg"].format(2)))
    with tempfile.TemporaryDirectory() as w:
        f = os.path.join(w, "T.litmus")
        open(f, "w").write(text)
        r = subprocess.run([HERD, f], capture_output=True, text=True)
    m = re.search(r"^Observation T (\w+) (\d+) (\d+)", r.stdout, re.M)
    if not m or r.returncode or int(m[2]) + int(m[3]) == 0:
        sys.exit("litmus.py: herd7 failed on\n" + text + r.stdout + r.stderr)
    return m[1] != "Never"


def main():
    if not shutil.which(HERD):
        print("litmus.py: no herd7, skipped")
        return 0
    bad = 0
    for cpu, c in CPU.items():
        for name, shapes in SHAPES.items():
            b = macro(c["macro"], name)
            for what, s in shapes.items():
                ok = not allowed(cpu, s, b)
                bad += not ok
                print(f"{cpu:8} {b:11} {what}: {'impossible' if ok else 'POSSIBLE'}")
            for w in c["weaker"][name]:
                holes = [k for k, s in shapes.items() if allowed(cpu, s, w)]
                bad += not holes
                print(f"{cpu:8} {w or 'nothing':11} is not enough: {len(holes)} of {len(shapes)} possible" + ("" if holes else ": IT IS ENOUGH"))
    print("FAIL" if bad else "PASS")
    return bad > 0


sys.exit(main())
