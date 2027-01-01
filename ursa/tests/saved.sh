#!/bin/sh
# Does a circuit touch a stack slot with a return address, a saved register or
# the link between frames?  The theorems for real memory assume that it does
# not (docs/isa-check.md).  saved.h looks at every access; x86-64 only.
#   usage: saved.sh [LOG]    the unit tests, and programs in which it happens
#   env: as for difftest.sh.  With URSA_VERILATOR set as in verilog.sh, the
#   accesses are those on the bus of the generated Verilog.
# For the corpus: URSA_WATCH=.../saved.h URSA_WATCH_LOG=LOG fuzz.py --hw-flags=-fhw-fast
for v in CCOMP STDLIB URSA_HWGEN; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
[ "$(uname -m)" = x86_64 ] && command -v objdump >/dev/null || { echo "saved.sh: x86-64 with objdump only, skipped"; exit 0; }
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd)
export CCOMP=${CCOMP:-$root/_build/default/dist/bin/ccomp} STDLIB=${STDLIB:-$root/_build/default/dist/lib/compcert} URSA_HWGEN=${URSA_HWGEN:-$root/_build/default/dist/bin/ursa-hwgen}
export URSA_WATCH=$here/saved.h; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; st=0
many="-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll -fhw-sched -fhw-narrow"
# the control: below the array are the saved registers and the link, above it the return address
for flags in "-fhw-fast" "$many"; do for def in "" -DSTORE; do for k in -2 -1 5 0 3; do
  case $k in 0|3) want=0 ;; *) want=86 ;; esac
  # shellcheck disable=SC2086
  (cd "$w" && "$CCOMP" -stdlib "$STDLIB" $flags $def -DK=$k "$here/saved_bad.c" -o bad) >"$w/log" 2>&1 || { cat "$w/log"; st=1; continue; }
  "$w/bad" >/dev/null 2>&1; got=$?
  [ $got = $want ] && echo "PASS control $def K=$k (exit $got) [$flags]" || { echo "FAIL control $def K=$k: exit $got, not $want [$flags]"; st=1; }
done; done; done
export URSA_WATCH_LOG=${1:-$w/all}
for flags in "-fhw-fast" "$many"; do
  # shellcheck disable=SC2086
  for t in "$here"/unit/*.c; do sh "$here/difftest.sh" "$t" $flags || st=1; done
done
awk '{a+=$2; s+=$4; h+=$14} END {printf "%d runs, %d accesses by circuits, %d on the stack, %d to saved registers\n", NR, a, s, h; exit !(a > 0 && h == 0)}' "$URSA_WATCH_LOG" || st=1
exit $st
