#!/bin/sh
# Differential testing: each program is compiled twice with Ursa Major's
# ccomp -- all-software (-fno-hardware) and HW/SW (hardware functions run
# on the Cuttlesim model of their Koika unit) -- and the two executions
# must produce identical stdout and exit status.
#
# usage: difftest.sh [-k] file.c [extra ccomp args...]
#   env: CCOMP (default: the one that `dune build` makes), URSA_HWGEN, STDLIB
# Make tool paths given in the environment absolute (dune passes relative ones).
for v in CCOMP STDLIB URSA_HWGEN URSA_CORPORA; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
CCOMP=${CCOMP:-$root/_build/default/dist/bin/ccomp}
STDLIB=${STDLIB:-$root/_build/default/dist/lib/compcert}
export URSA_HWGEN=${URSA_HWGEN:-$root/_build/default/ursa/hwgen/hwgen.exe}
keep=0; if [ "${1:-}" = "-k" ]; then keep=1; shift; fi
src=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); shift
name=$(basename "$src" .c)
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-diff-$name.XXXXXX")
cleanup() { [ $keep = 1 ] && echo "  (kept $work)" || rm -rf "$work"; }
trap cleanup EXIT
fail() { echo "FAIL $name: $*"; exit 1; }
"$CCOMP" -stdlib "$STDLIB" -fno-hardware "$@" "$src" -o "$work/sw" > "$work/sw.cc" 2>&1 || { cat "$work/sw.cc"; fail "software build"; }
(cd "$work" && "$CCOMP" -stdlib "$STDLIB" "$@" "$src" -o "$work/hw" -lm) > "$work/hw.cc" 2>&1 || { cat "$work/hw.cc"; fail "hardware build"; }
(cd "$work" && timeout ${TIMEOUT:-120} ./sw > sw.out 2>/dev/null); sw=$?
(cd "$work" && timeout ${TIMEOUT:-600} ./hw > hw.out 2>hw.err); hw=$?
[ $sw = $hw ] || { tail -5 "$work/hw.err"; fail "exit status: software $sw, hardware $hw"; }
cmp -s "$work/sw.out" "$work/hw.out" || { diff "$work/sw.out" "$work/hw.out" | head -20; fail "stdout differs"; }
nhw=$(cat "$work"/*.kir 2>/dev/null | grep -c '^(design')
echo "PASS $name ($nhw hardware function(s), exit $sw, $(wc -c < "$work/sw.out") bytes of output)"
