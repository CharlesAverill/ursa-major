#!/bin/sh
# -fwhole-program: two files as one program (whole/a.c says what is in them),
# compared with the files compiled separately in software.
# Make tool paths given in the environment absolute (dune passes relative ones).
for v in CCOMP STDLIB URSA_HWGEN URSA_CORPORA; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
CCOMP=${CCOMP:-$root/compcert/ccomp}
export URSA_HWGEN=${URSA_HWGEN:-$root/_build/default/ursa/hwgen/hwgen.exe}
if [ -z "${STDLIB:-}" ] && [ "$CCOMP" = "$root/compcert/ccomp" ]; then STDLIB=$root/compcert/runtime; fi
CC="$CCOMP ${STDLIB:+-stdlib $STDLIB}"
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-whole.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
$CC -fno-hardware "$here/whole/a.c" "$here/whole/b.c" -o sw || { echo "FAIL whole: separate software build"; exit 1; }
./sw > sw.out; s=$?
st=0
for f in "-fno-hardware" "" "-fhw-fast" "-fhw-fast -fhw-inline -fhw-inline-loops -fhw-sched -fhw-simp -fhw-cut-loops"; do
  rm -f one one.out
  # shellcheck disable=SC2086
  $CC -fwhole-program $f "$here/whole/a.c" "$here/whole/b.c" -o one || { echo "FAIL whole [$f]: build"; st=1; continue; }
  ./one > one.out; o=$?
  if [ $s = $o ] && cmp -s sw.out one.out; then echo "PASS whole [$f] (2 files as one program, exit $o)"
  else echo "FAIL whole [$f]: separate exit $s, one program exit $o"; diff sw.out one.out | head; st=1; fi
done
# a name that two files define must still be an error
echo 'int f(void) { return 1; }' > x.c; echo 'int f(void) { return 2; } int main(void) { return f(); }' > y.c
if $CC -fwhole-program x.c y.c -o bad 2>/dev/null; then echo "FAIL whole: two definitions of f accepted"; st=1
else echo "PASS whole: two definitions of f refused"; fi
exit $st
