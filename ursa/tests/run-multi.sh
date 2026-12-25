#!/bin/sh
# Multi-file program with same-named static hardware functions in both
# files, compiled separately and linked; compared with the software build.
# Make tool paths given in the environment absolute (dune passes relative ones).
for v in CCOMP STDLIB URSA_HWGEN URSA_CORPORA; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
dist=$root/_build/default/dist
if [ -z "${CCOMP:-}" ]; then CCOMP=$dist/bin/ccomp; STDLIB=${STDLIB:-$dist/lib/compcert}; fi
export URSA_HWGEN=${URSA_HWGEN:-$root/_build/default/ursa/hwgen/hwgen.exe}
CC="$CCOMP ${STDLIB:+-stdlib $STDLIB}"
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-multi.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
$CC -c "$here/multi/a.c" && $CC -c "$here/multi/b.c" && $CC a.o b.o -o hw \
  || { echo "FAIL multi: hardware build"; exit 1; }
$CC -fno-hardware "$here/multi/a.c" "$here/multi/b.c" -o sw || { echo "FAIL multi: software build"; exit 1; }
./sw > sw.out; s=$?
./hw > hw.out; h=$?
[ $s = $h ] && cmp -s sw.out hw.out || { echo "FAIL multi: sw exit $s, hw exit $h"; diff sw.out hw.out | head; exit 1; }
echo "PASS multi (separate compilation, 2 files, 4 hardware functions, exit $s)"
