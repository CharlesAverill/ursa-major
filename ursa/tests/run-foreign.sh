#!/bin/sh
# A program linked with an object that the system's C compiler made, whose
# functions return a char, a short or a _Bool in a register with other upper
# bits (foreign/): as software, and with the calls made by hardware units.
#
# env: CCOMP, STDLIB, URSA_HWGEN (as difftest.sh)
for v in CCOMP STDLIB URSA_HWGEN; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
set -u
here=$(cd "$(dirname "$0")" && pwd)
CCOMP=${CCOMP:-ccomp}
# The C compiler that ccomp assembles with is the one for its target.
cc=$(sed -n 's/^asm=//p' "$(dirname "$(command -v "$CCOMP")")/../share/compcert.ini")
# On RISC-V the called function extends its result, so the dirty_ functions
# would break the calling convention: only the others are called.
case "$("$cc" -dumpmachine)" in riscv*) abi=-DCALLEE_EXTENDS ;; *) abi= ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-foreign.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
status=0
for o in -O0 -O2; do
  "$cc" $o -c "$here/foreign/callee.c" -o callee.o || { echo "FAIL foreign: $cc"; exit 1; }
  for flags in -fno-hardware "" "-fhw-fast" "-fhw-fast -fhw-inline"; do
    rm -rf hw && mkdir hw && cd hw
    if "$CCOMP" ${STDLIB:+-stdlib "$STDLIB"} $abi $flags "$here/foreign/caller.c" ../callee.o -o a.out >log 2>&1; then
      if ./a.out >out 2>err; then echo "PASS foreign ($cc $o) $flags: $(tail -1 out)"
      else echo "FAIL foreign ($cc $o) $flags:"; head -5 out; tail -3 err; status=1; fi
    else echo "FAIL foreign ($cc $o) $flags: build"; tail -5 log; status=1; fi
    cd ..
  done
done
exit $status
