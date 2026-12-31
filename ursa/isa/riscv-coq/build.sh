#!/bin/sh
# CompCert's RISC-V instructions against riscv-coq, MIT's model of the instruction set: build.sh DIR
# DIR has clones of github.com/mit-plv/riscv-coq and github.com/mit-plv/coqutil, built (make -C coqutil; make -C riscv-coq spec).
#   tested with riscv-coq 1653243a4921a0528871d67ebef8fa6b1afe66bf
#           and coqutil   0e4c21de0917a63a6ea1ce38b51bfb9625ed75f1
# After `dune build @riscv64-proof`.  Not a part of dune build.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd); d=$(cd "$1" && pwd); t=${TREE:-$root/_build/ursa-compcertoc-riscv64}/ursa/theories-oc
# KEEP=DIR2: leave the compiled files there, for ../build.sh
if [ -n "${KEEP:-}" ]; then mkdir -p "$KEEP"; w=$(cd "$KEEP" && pwd); else w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; fi; cp "$here"/*.v "$w"; printf 'Require Import RVP.Program RVP.Check.\nPrint Assumptions run_ok.\nPrint Assumptions check_ok.\n' >"$w/Ax.v"; printf 'Require Import RVP.Choose.\nPrint Assumptions riscv_runs.\n' >"$w/Ax2.v"
cd "$t"; a=$(grep -v '^-arg\|\.v$' _CoqProject | tr '\n' ' ')
for f in Words Real Instr Mem MemInstr Branch Step Call Frame Rest Equal Program Check Ax View Board Stitch Follow Riscv Choose Ax2; do
  # shellcheck disable=SC2086
  rocq c -q $a -R "$d/riscv-coq/src/riscv" riscv -Q "$d/coqutil/src/coqutil" coqutil -Q "$w" RVP -w -all "$w/$f.v" >"$w/$f.out" 2>&1 || { cat "$w/$f.out"; exit 1; }
done
cat "$w/Ax.out"; cp "$w/Ax.out" "$w/out"
grep '^[A-Za-z_.]* *:' "$w/out" | grep -v '^Axioms:\|sig_not_dec\|sig_forall_dec\|functional_extensionality_dep\|Axioms.proof_irr\|Classical_Prop.classic' && { echo "an axiom that was not expected"; exit 1; }
# riscv_runs is about the whole compiler: the axioms that ../../build/build-compcertoc.sh allows for ursa_processor
{ cat "$root/ursa/build/allowed-axioms.txt"; printf 'Axioms\nHWCoalesce.coalesce\nHWFast.cut\nHWInline.hw_inline_set\nHWRename.rename\nHWSched.schedule\nHWUnroll.unroll\nHWStub.mmio_read_ident\nHWStub.mmio_write_ident\nHWStub.unit_id_of\nUrsaCompiler.is_hardware_function\nClassicalEpsilon.constructive_indefinite_description\n'; } | sort -u >"$w/allowed"
x=$(grep "^[A-Za-z][A-Za-z0-9_.']* *:" "$w/Ax2.out" | sed 's/ *:.*//' | sort -u | comm -23 - "$w/allowed"); [ -z "$x" ] || { echo "riscv_runs: not expected: $x"; exit 1; }
grep -q "^Classical_Prop.classic" "$w/Ax2.out" || { echo "no list of axioms for riscv_runs"; exit 1; }
echo "PASS riscv-coq: run_ok, for the instructions of laid_instr (Program.v); check_ok (Check.v); riscv_runs, next to the units (Choose.v)"
