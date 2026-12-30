#!/bin/sh
# The RISC-V compiler with the check (IsaCheck.ml): build.sh DIR    writes DIR/compcertoc/ccomp
# After `dune build @riscv64`: it copies that build of CompCert, and changes the copy only (check.patch).
#   needs riscv64-linux-gnu-gcc
# MIT=DIR2 RVP=DIR3: with the proved check of a binary's layout as well (riscv-coq/Check.v, laid.sh).  DIR2: clones as in riscv-coq/build.sh; DIR3: its KEEP.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd); t=$root/_build/ursa-compcertoc-riscv64; g=${URSA_TOOLPREFIX_RISCV64:-riscv64-linux-gnu-}
[ -f "$t/compcertoc/riscV/Asm.vo" ] || { echo "no RISC-V build in $t: dune build @riscv64"; exit 1; }
mkdir -p "$1"; d=$(cd "$1" && pwd); [ ! -e "$d/compcertoc" ] || { echo "$d/compcertoc is there already"; exit 1; }
cp -a "$t/compcertoc" "$d/"; mkdir "$d/ursa"; cp -r "$root/ursa/ocaml" "$root/ursa/arch" "$d/ursa/"; cp "$here/IsaCheck.ml" "$d/compcertoc/driver/"
cd "$d/compcertoc"; patch -s -p1 <"$here/check.patch"
mit=""
if [ -n "${MIT:-}" ]; then
  patch -s -p1 <"$here/riscv-coq/laid.patch"; mit="-R $MIT/riscv-coq/src/riscv riscv -Q $MIT/coqutil/src/coqutil coqutil -Q $RVP RVP"
  sed -i 's/^From Coq Require DecidableClass\.$/Require RVP.Check.\n&/; s/^   Memory.Mem.loadbytes Memory.Mem.support/   RVP.Check.check_all RVP.Check.fours RVP.Check.check_instr\n&/' extraction/extraction.v
fi
menhir=$(ocamlfind query menhirLib 2>/dev/null || true); [ -n "$menhir" ] || menhir=$(dirname "$(command -v menhir)")/../lib/menhirLib
mk() { make CC="${g}gcc -mabi=lp64d" CASM="${g}gcc" CASMRUNTIME="${g}gcc -mabi=lp64d -c" CLINKER="${g}gcc" CPREPRO="${g}gcc" ARCHIVER="${g}ar rcs" "$@"; }
touch extraction/extraction.v
mk URSA_COQINCLUDES="-R $t/ursa/theories-oc compcert.ursa -Q $root/_build/default/koika/coq Koika $mit" extraction >"$d/log" 2>&1 || { tail -20 "$d/log"; exit 1; }
sh "$root/ursa/build/clean-extraction.sh" extraction >/dev/null
# the two halves of a symbol's address: the high one is all of it
sed -i 's/^let high_half = fun _ _ _ -> assert false/let high_half = fun ge s o -> Genv.symbol_address ge s o/; s/^let low_half = fun _ _ _ -> assert false/let low_half = fun _ _ _ -> Integers.Ptrofs.zero/' extraction/Asm.ml
rm -f .depend.extr
mk -j4 MENHIR_DIR="$menhir" URSA_OCAMLDIRS="$d/ursa/ocaml $d/ursa/arch/riscV" ccomp >>"$d/log" 2>&1 || { tail -20 "$d/log"; exit 1; }
echo "$d/compcertoc/ccomp"
