#!/bin/sh
# The boot loader stage of ursa/tests/boot: it has to start the image of RFC 9858 and to refuse the changed ones,
# in software and with the hash chains in hardware.
#   env: CCOMP, STDLIB, URSA_HWGEN
set -eu
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
for v in CCOMP STDLIB URSA_HWGEN; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
cp "$here"/boot/lms_boot.c "$here"/boot/test.h "$work"; cd "$work"
"$CCOMP" -stdlib "$STDLIB" -fall -fno-hardware lms_boot.c -o sw
"$CCOMP" -stdlib "$STDLIB" -fall -fwhole-program -fhw-fast -fhw-load-ports=1 -fhw-sched -fhw-simp -fhw-cut-loops -fhw-chain=16 lms_boot.c -o hw
./sw >sw.out; URSA_STATS=st.json ./hw >hw.out
cmp sw.out hw.out
grep -q '"starts": 156, "resumes": 0, "upcalls": 0' st.json || { echo "FAIL boot: not 156 chains in hardware, without the CPU"; cat st.json; exit 1; }
echo "PASS boot: $(grep -c start hw.out) image started, $(grep -c refuse hw.out) refused; 156 hash chains in hardware"
