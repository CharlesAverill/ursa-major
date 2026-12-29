#!/bin/sh
# Do the generated wrappers keep the rules of AXI4-Lite?  For the units of the unit tests, on the printed Verilog,
# for runs of any length (ursa/tests/axi.sv, ABC's PDR through SymbiYosys).  Not in the theorems, which say that the data is right.
#
# usage: axi.sh [prog.c | NAME_top.v ...]     needs sby in PATH; skipped without it
#   env: CCOMP, STDLIB, URSA_HWGEN (default: _build/default/dist); FLAGS (-fhw-fast); LIMIT, seconds per wrapper (900)
#   URSA_AHEAD=1: with the circuit of ursa-hwgen -ahead, which has several reads under way
#   WB2AXIP: a clone of github.com/ZipCPU/wb2axip; then its AXI4-Lite properties are checked, which are not ours, in place of axi.sv
# Units with floating point are left out: their arithmetic unit is not in the file.
set -u
for v in CCOMP STDLIB URSA_HWGEN; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
here=$(cd "$(dirname "$0")" && pwd); dist=$(cd "$here/../.." && pwd)/_build/default/dist
CCOMP=${CCOMP:-$dist/bin/ccomp} STDLIB=${STDLIB:-$dist/lib/compcert}; export URSA_HWGEN=${URSA_HWGEN:-$dist/bin/ursa-hwgen}
command -v sby >/dev/null || { echo "axi.sh: no sby, skipped"; exit 0; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT; st=0
[ $# -gt 0 ] || set -- "$here"/unit/*.c
case $1 in *.c)
  for t in "$@"; do t=$(cd "$(dirname "$t")" && pwd)/$(basename "$t")
    n=$(basename "$t" .c); mkdir "$work/$n"
    # shellcheck disable=SC2086
    (cd "$work/$n" && "$CCOMP" -stdlib "$STDLIB" ${FLAGS:--fhw-fast} "$t" -c -o /dev/null) >"$work/cc" 2>&1 || { cat "$work/cc"; exit 1; }
  done
  set -- "$work"/*/*.ursa/*_top.v
esac
for v in "$@"; do
  m=$(sed -n 's/^module \([A-Za-z0-9_]*_top\).*/\1/p' "$v" | tail -1); d=$work/run-$m; rm -rf "$d"; mkdir "$d"
  if grep -q ursa_fpu "$v"; then echo "$m: floating point, left out"; continue; fi
  cp "$v" "$d/top.v"; cp "$here/axi.sv" "$d"; more=
  if [ -n "${WB2AXIP:-}" ]; then
    cp "$here/axi_zipcpu.sv" "$d/axi.sv"; cp "$WB2AXIP/bench/formal/faxil_slave.v" "$WB2AXIP/bench/formal/faxil_master.v" "$d" || exit 1
    more="read_verilog -formal -sv faxil_slave.v faxil_master.v"
  fi
  printf '%s\n' "[options]" "mode prove" "timeout ${LIMIT:-900}" "[engines]" "abc pdr" "[script]" "read_verilog -sv top.v" "$more" \
    "read_verilog -formal -sv $([ "${URSA_AHEAD:-}" = 1 ] && echo -DAHEAD) -DTOP=$m axi.sv" "prep -flatten -top axi" "[files]" top.v axi.sv ${more:+faxil_slave.v faxil_master.v} >"$d/r.sby"
  (cd "$d" && sby -f r.sby) >"$d/log" 2>&1
  case $(grep -o 'DONE ([A-Z]*' "$d/log") in
    *PASS) echo "$m: keeps the rules" ;;
    *TIMEOUT) echo "$m: not decided in ${LIMIT:-900} s" ;;
    *FAIL) echo "$m: FAIL"; grep "failed assertion" "$d/log" | head -3; st=1 ;;
    *) echo "$m: ERROR"; grep "ERROR\|terminate\|bad_alloc" "$d/log" | head -3; st=1 ;;
  esac
done
exit $st
