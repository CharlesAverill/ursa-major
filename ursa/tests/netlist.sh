#!/bin/sh
# Is the Verilog that ursa-hwgen prints the circuit of the theorems?  For the
# units of the unit tests and their wrappers (ursa/hwgen/check_verilog.py).
# Fails if one differs; one that yosys can't decide in time (large products) is only reported.
#
# usage: netlist.sh [file.c ...]     needs yosys in PATH; skipped without it
#   env: CCOMP, STDLIB, URSA_HWGEN (default: _build/default/dist); LIMIT, seconds per module (60)
set -u
for v in CCOMP STDLIB URSA_HWGEN; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
here=$(cd "$(dirname "$0")" && pwd); dist=$(cd "$here/../.." && pwd)/_build/default/dist
CCOMP=${CCOMP:-$dist/bin/ccomp} STDLIB=${STDLIB:-$dist/lib/compcert} URSA_HWGEN=${URSA_HWGEN:-$dist/bin/ursa-hwgen}
export URSA_HWGEN
command -v yosys >/dev/null && command -v yosys-abc >/dev/null || { echo "netlist.sh: no yosys, skipped"; exit 0; }
[ $# -gt 0 ] || set -- "$here"/unit/*.c
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT; st=0
fast="-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll -fhw-sched -fhw-narrow -fhw-simp -fhw-cut-loops -fhw-bind -fhw-chain=12"
for flags in "-fhw-fast" "$fast" "$fast -ahead"; do
  # -ahead is an option of ursa-hwgen
  ahead=; case $flags in *" -ahead") ahead=-ahead; flags=${flags% -ahead} ;; esac
  for t in "$@"; do
    d=$work/$(basename "$t" .c); rm -rf "$d"; mkdir "$d"; src=$(cd "$(dirname "$t")" && pwd)/$(basename "$t")
    # shellcheck disable=SC2086
    (cd "$d" && "$CCOMP" -stdlib "$STDLIB" $flags "$src" -c -o /dev/null) >"$d/cc" 2>&1 || { cat "$d/cc"; exit 1; }
    for k in "$d"/*.kir; do
      "$URSA_HWGEN" $ahead -designs "$k" -o "$d/out" >"$d/gen" 2>&1 || { cat "$d/gen"; exit 1; }
    done
    python3 "$here/../hwgen/check_verilog.py" "$d/out" -t "${LIMIT:-60}" >"$d/res"; r=$?
    echo "$(basename "$t") [$flags${ahead:+ $ahead}]: $(grep -c ': same' "$d/res") same"; grep -v ': same' "$d/res"
    [ $r = 1 ] && st=1
  done
done
exit $st
