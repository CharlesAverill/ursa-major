#!/bin/sh
# CompCert's assembly semantics next to RISC-V's official simulator: run.sh CCOMP FILE.c...   one program of one file each
#   CCOMP: from build.sh.  SAIL: sail_riscv_sim (github.com/riscv/sail-riscv, a release).  LIMIT: instructions of the machine for each program (12000000)
set -eu
here=$(cd "$(dirname "$0")" && pwd); d=$(cd "$here/../.." && pwd)/_build/default/dist-riscv64; g=${URSA_TOOLPREFIX_RISCV64:-riscv64-linux-gnu-}; c=$1; shift
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; "${g}gcc" -march=rv64gc -mabi=lp64d -c "$here/start.s" -o "$w/start.o"; st=0
for f in "$@"; do
  p=$w/p; ISA_LABELS=1 ISA_SAVE=$p.bin "$c" -conf "$d/share/compcert.ini" -stdlib "$d/lib/compcert" -fall -fno-hardware -S "$f" -o "$p.s" >"$w/log" 2>&1 || { echo "$f: not compiled"; head -3 "$w/log"; st=1; continue; }
  "${g}as" -march=rv64gc -mabi=lp64d -o "$p.o" "$p.s"; "${g}ld" -T "$here/link.ld" -o "$p.elf" "$w/start.o" "$p.o" "$d/lib/compcert/libcompcert.a" >"$w/log" 2>&1 || { echo "$f: not linked"; head -3 "$w/log"; st=1; continue; }
  "${g}nm" "$p.elf" >"$p.nm"; "${g}objcopy" -O binary "$p.elf" "$p.img"
  echo "$f:"; "${SAIL:?}" --inst-limit "${LIMIT:-12000000}" --trace-instr --trace-gpr --trace-mem "$p.elf" 2>/dev/null | grep '^\[\|^x\|^mem\[W' | ISA_RUN=$p.bin ISA_SYMS=$p.nm ISA_IMAGE=$p.img "$c" | sed 's/^/  /' >"$w/out"; cat "$w/out"
  grep -q SAME "$w/out" || st=1
done
exit $st
