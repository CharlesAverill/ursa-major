#!/bin/sh
# The boot loader on a whole system, in a simulation of Verilog (docs/boot.md): a 64-bit CPU that is not ours, our driver, wrapper and circuit, and one memory.
#   run.sh NODCACHE.v DCACHE.v [WAITS...]     after `dune build @riscv64`; needs verilator and riscv64-linux-gnu-gcc
# The two files are VexiiRiscv (github.com/SpinalHDL/VexiiRiscv, tried at ecbe1e1), without and with a data cache:
#   sbt "runMain vexiiriscv.Generate --xlen 64 --with-rvm --with-mul --with-div --with-fetch-l1 --fetch-l1-sets 64 --fetch-l1-ways 4 --fetch-l1-mem-data-width-min 64 --fetch-wishbone
#        --lsu-wishbone --with-btb --with-ras --with-gshare --allow-bypass-from 0 --reset-vector 2147483648"
#   and for the second also  --with-lsu-l1 --lsu-l1-sets 64 --lsu-l1-ways 4 --lsu-l1-mem-data-width-min 64 --lsu-l1-wishbone
# The CPU next to a circuit has no data cache: the theorem asks that both see the same memory.  The one that has all in software has a data cache.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../../.." && pwd); n=$(realpath "$1"); c=$(realpath "$2"); shift 2; waits=${*:-0 10}
d=${DIST:-$root/_build/default/dist-riscv64}; g=${URSA_TOOLPREFIX_RISCV64:-riscv64-linux-gnu-}; export URSA_HWGEN="$d/bin/ursa-hwgen" URSA_NM="${g}nm"
w=$(mktemp -d); echo "in $w"; cd "$w"; isa=$root/ursa/isa; lib=$d/lib/compcert/libcompcert.a
as() { "${g}as" -march=rv64g -mabi=lp64d -o "$1" "$2"; }
gc() { "${g}gcc" -O1 -march=rv64g -mabi=lp64d -mcmodel=medany -ffreestanding -fno-pic -fno-stack-protector -c "$@"; }
image() { o=$1; shift; "${g}ld" -T "$isa/link.ld" -o "$o.elf" "$@" "$lib"; "${g}objcopy" -O binary "$o.elf" "$o.img"; }
sim() { m=$1; shift; verilator --cc --exe --build -O3 -Wno-fatal -Wno-lint --Mdir "$m" "$@" -CFLAGS -O2 >"$m.log" 2>&1 || { tail "$m.log"; exit 1; }; }
as start.o "$isa/start.s"; gc "$root/ursa/board/ursa_mmio.c" -o mmio.o
# all in software; the end is a store at 0x10000000
sed 's/^	slli a0, a0, 1/	li t0, 0x10000000\n	sd a0, 0(t0)\n&/' "$isa/start.s" >end.s; as end.o end.s
"$d/bin/ccomp" -fall -fno-hardware -I "$isa" -S "$isa/boot.c" -o soft.s; as soft.o soft.s; image soft end.o soft.o; sim s_soft --top-module sw "$here/sw.v" "$c" "$here/sw.cpp"
for l in $waits; do echo "software, $l wait cycles: $(./s_soft/Vsw soft.img "$l")"; done
# with circuits: each of the six signatures; the first is right (42), the others are not (13)
for opt in -fhw-fast ""; do for t in 0 1 2 3 4 5; do
  k=unit${opt:-_default}.$t; mkdir "$k"; sed "s/tests\[0\]/tests[$t]/g" "$isa/boot.c" >"$k/boot.c"
  (cd "$k"; "$d/bin/ccomp" -fall $opt -I "$isa" -S boot.c -o p.s; as p.o p.s)
  top=$(echo "$k"/boot.ursa/*_top.v); u=$(basename "$top" _top.v)
  echo "struct { int id; volatile unsigned long *base; } ursa_units[] = { { 0x${u##*_}, (void *) 0x10000000 }, { 0, 0 } }; void abort(void) { for (;;) ; }" >"$k/units.c"; gc "$k/units.c" -o "$k/units.o"
  image "$k/boot" start.o "$k/p.o" mmio.o "$k/units.o"; h=$("${g}nm" "$k/boot.elf" | sed -n 's/ [a-zA-Z] tohost$//p')
  ls=$waits; [ $t = 0 ] || ls=3
  sim "s_$k" --top-module sys "+define+UNIT=${u}_top" "$here/sys.v" "$top" "$n" "$here/sys.cpp"
  for l in $ls; do echo "circuits (${opt:-default}), signature $t, $l wait cycles: $("./s_$k/Vsys" "$k/boot.img" "$l" "$h")"; done
done; done
