#!/bin/sh
# Run the differential test of every ursa/tests/unit/*.c (used by dune test).
# Make tool paths given in the environment absolute (dune passes relative ones).
for v in CCOMP STDLIB URSA_HWGEN URSA_CORPORA; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
cd "$(dirname "$0")"
status=0
for t in unit/*.c; do
  sh ./difftest.sh "$t" || status=1
done
exit $status
