#!/bin/sh
# Is the binary of a program laid out as run_ok (riscv-coq/Program.v) asks?  laid.sh CCOMP FILE.c...
#   CCOMP: from build.sh with MIT and RVP.  The check is proved (riscv-coq/Check.v, check_ok).  No compressed instructions.
#   UNITS=1: with circuits, next to the access functions of board/ursa_mmio.c (placed_in, riscv-coq/Riscv.v).  FLAGS: more options, such as -fhw-fast.
set -eu
here=$(cd "$(dirname "$0")" && pwd); d=${DIST:-$(cd "$here/../.." && pwd)/_build/default/dist-riscv64}; g=${URSA_TOOLPREFIX_RISCV64:-riscv64-linux-gnu-}; c=$1; shift
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; "${g}gcc" -march=rv64g -mabi=lp64d -c "$here/start.s" -o "$w/start.o"; st=0; p=$w/p; hw=-fno-hardware; o=
gc() { "${g}gcc" -O1 -march=rv64g -mabi=lp64d -mcmodel=medany -ffreestanding -fno-pic -fno-stack-protector -c "$@"; }
if [ -n "${UNITS:-}" ]; then
  hw=; o="$w/mmio.o $w/units.o"; export URSA_HWGEN="$d/bin/ursa-hwgen" URSA_NM="${g}nm"; gc "$here/../board/ursa_mmio.c" -o "$w/mmio.o"
  # where the units are does not matter here: nothing runs
  echo 'struct { int id; volatile unsigned long *base; } ursa_units[1]; void abort(void) { for (;;) ; }' >"$w/units.c"; gc "$w/units.c" -o "$w/units.o"
fi
for f in "$@"; do
  f=$(realpath "$f")
  (cd "$w"; ISA_LABELS=1 ISA_SAVE=$p.bin "$c" -conf "$d/share/compcert.ini" -stdlib "$d/lib/compcert" -fall $hw ${FLAGS:-} -S "$f" -o "$p.s")
  "${g}as" -march=rv64g -mabi=lp64d -o "$p.o" "$p.s"; "${g}ld" -T "$here/link.ld" -o "$p.elf" "$w/start.o" "$p.o" $o "$d/lib/compcert/libcompcert.a"
  "${g}nm" "$p.elf" >"$p.nm"; "${g}objcopy" -O binary "$p.elf" "$p.img"
  echo "$f:"; ISA_LAID=1 ISA_RUN=$p.bin ISA_SYMS=$p.nm ISA_IMAGE=$p.img "$c" </dev/null || st=1
done
exit $st
