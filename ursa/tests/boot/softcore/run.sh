#!/bin/sh
# The boot loader's check as software on VexRiscv, a small RISC-V core, in cycles.  All in simulation (docs/boot.md).
#   run.sh VEX.v [KECCAK.S]
# VEX.v: the core, from Vex.scala: in a copy of this directory, VEXRISCV=clone-of-SpinalHDL/VexRiscv sbt "runMain Vex ."
# KECCAK.S: keccakf1600/keccakf1600_asm.S of Ko-/riscvcrypto (CC0), for the hash in assembly.
# Needs verilator and riscv64-linux-gnu-gcc.  The core has no caches: its memory answers in the next cycle, always.
set -eu
here=$(cd "$(dirname "$0")" && pwd); vex=$(realpath "$1"); asm=${2:+$(realpath "$2")}; g=${URSA_TOOLPREFIX_RISCV64:-riscv64-linux-gnu-}
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; cd "$w"
python3 -I - "$here" <<'P'
import sys
h = sys.argv[1]; s = open(h + "/../../../isa/boot.c").read(); call = "ots_chain(w, id_words, qi, digest[i]);"
assert s.count(call) == 1
mark = "*(volatile uint32_t *)0xF0000000u = %d;"   # the test bench counts between these
s = s.replace(call, "{ " + mark % 1 + " " + call + " " + mark % 2 + " }")
i = s.index("__attribute((hardware))"); j = s.index("/* ---------- SHAKE256, software")
open("c.c", "w").write(s[:i] + s[i:].replace("__attribute((hardware))", "__attribute__((noinline))"))
open("asm.c", "w").write(s[:i] + open(h + "/chain_asm.c").read() + s[j:])
P
cc() { o=$1; shift; "${g}gcc" -O2 -march=rv32im -mabi=ilp32 -ffreestanding -nostdlib -static -fno-pic -fno-stack-protector -fno-tree-loop-distribute-patterns -Wl,-m,elf32lriscv -I "$here/../../../isa" "$@" "$here/shim.c" "$here/start.s" -T "$here/link.ld" -o "$o.elf"; "${g}objcopy" -O binary "$o.elf" "$o.bin"; }
verilator --cc --exe --build -O3 -Wno-fatal -Wno-lint --top-module VexRiscv --Mdir sim "$vex" "$here/tb.cpp" -CFLAGS -O2 >log 2>&1 || { tail log; exit 1; }
cc c c.c; echo "C, gcc -O2:"; ./sim/VVexRiscv c.bin
[ -z "$asm" ] || { cc asm asm.c "$asm"; echo "the hash in assembly:"; ./sim/VVexRiscv asm.bin; }
