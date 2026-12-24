#!/bin/sh
# Is the board wrapper's Verilog (ursa/hwgen/board.ml) the state machine of
# the proofs (UrsaAdapterFsm.step)?  The wrapper is text that OCaml prints,
# so this is tested: the unit of board/loads.c runs in Icarus Verilog with
# a memory of random timing, and Rocq compares every clock cycle (all the
# registers of the wrapper, the words of the unit's port, the clock enable,
# and what is on the memory's bus) with the function that the theorems are
# about.  A wrapper with one answer is also compared with
# UrsaOneAnswer.step1.
#
# usage: board.sh [seeds, default "1 2 3"]
#   needs iverilog; skipped without it.
#   env: THEORIES, a directory with the compiled theories and _CoqProject
#        (default: _build/ursa-compcertoc/ursa/theories-oc);
#        CCOMP, STDLIB, URSA_HWGEN as in verilog.sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
command -v iverilog >/dev/null || { echo "board.sh: no iverilog, skipped"; exit 0; }
dist=$root/_build/default/dist
CCOMP=${CCOMP:-$dist/bin/ccomp} STDLIB=${STDLIB:-$dist/lib/compcert}
export URSA_HWGEN=${URSA_HWGEN:-$dist/bin/ursa-hwgen}
THEORIES=${THEORIES:-$root/_build/ursa-compcertoc/ursa/theories-oc}
flags=$(grep '^-[RQ]' "$THEORIES/_CoqProject" | awk -v d="$THEORIES" '{ if (substr($2,1,1) != "/") $2 = d "/" $2; print }' | tr '\n' ' ')
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-board.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$here/board/loads.c" .
# With one load port a cycle has one load, and the wrapper keeps one answer for
# all of them (board.ml, single), but not if a request is there twice.
# -DTWICE: the same request several times in a cycle, which ccomp does not make
# (cosim.py same).
# -DNONE: a unit without loads and stores.  It has the same wrapper, and runs
# only while the CPU waits.
for conf in "2 -DSAME" "1 -DSAME" "1 -DTWICE" "2 -DTWICE" "1 -DNONE"; do
ports=${conf% *}; export DEFS=${conf#* }
for reread in false true; do
  [ $reread = true ] && export URSA_REREAD=1 || export URSA_REREAD=0
  "$CCOMP" -stdlib "$STDLIB" -I"$here/../include" -fhw-fast -fhw-load-ports=$ports $DEFS loads.c -o loads
  if [ "$DEFS" = -DTWICE ]; then
    python3 "$here/board/cosim.py" same < loads.kir > twice.kir
    rm -r loads.ursa
    "$URSA_HWGEN" twice.kir -o loads.ursa $([ $reread = true ] || echo -no-reread)
  fi
  v=$(ls loads.ursa/*_top.v)
  one=$(grep -c 'reg\[63:0\] answer' "$v" || true)
  [ "$one" = "$([ "$conf" = "1 -DSAME" ] && echo 1 || echo 0)" ] || { echo "FAIL: one answer: $one"; exit 1; }
  for hold in 4096 8; do   # 8: the CPU gets BUSY now and then
    sed "s/held <= 16'd4096/held <= 16'd$hold/" "$v" > w.v
    for seed in ${1:-1 2 3}; do
      python3 "$here/board/cosim.py" gen w.v "$seed" $hold > tb.v
      iverilog -g2012 -o tb.vvp tb.v w.v
      vvp tb.vvp > trace
      python3 "$here/board/cosim.py" check w.v trace $hold $reread > Cosim.v
      echo "== load ports $ports $DEFS, reread $reread, hold $hold, seed $seed: (cycles that differ, the first), (cycles, [idle; read; write; next; resume], unit clocked, CPU answered)"
      # shellcheck disable=SC2086
      rocq c -q $flags -w -all Cosim.v > out 2>&1 || { cat out; echo "FAIL"; exit 1; }
      grep -v "^     : " out
    done
  done
done
done
