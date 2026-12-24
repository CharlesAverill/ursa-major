#!/bin/sh
# Constant time: the verdicts of ccomp -fhw-constant-time (ursa-hwgen
# -constant-time, ursa/hwgen/ct.ml) on units that should pass, or not; and
# runs of the models with random secrets (ct/sample.py).
for v in CCOMP STDLIB URSA_HWGEN; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
set -u
here=$(cd "$(dirname "$0")" && pwd)
CCOMP=${CCOMP:-ccomp}
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-ct.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
status=0

# expect VERDICT FILE SPEC FLAGS...: VERDICT is a part of the message
expect() {
  want=$1; file=$2; spec=$3; shift 3
  out=$("$CCOMP" ${STDLIB:+-stdlib "$STDLIB"} -S -fno-hardware-verilog "$@" "-fhw-constant-time=$spec" "$here/$file" -o out.s 2>&1); rc=$?
  # a rejected unit is built without the check, for [sample]
  [ $rc = 0 ] || "$CCOMP" ${STDLIB:+-stdlib "$STDLIB"} -S -fno-hardware-verilog "$@" "$here/$file" -o out.s
  got=$(echo "$out" | grep "constant time" | sed 's/.*constant time: //')
  case "$want" in accepted*|"no leak"*) ok=0 ;; *) ok=1 ;; esac
  case "$got" in
    *"$want"*) if [ $((rc != 0)) = $ok ]; then echo "PASS $file $* [$spec]: $got"; return; fi ;;
  esac
  echo "FAIL $file $* [$spec]: expected $want, got $got (exit $rc)"; status=1
}
# sample WANT FILE FUNC VALUES...: after an [expect] with the same flags
sample() {
  want=$1; file=$2; shift 2
  got=$(python3 "$here/ct/sample.py" "$(basename "$file" .c)" "$@" 2>&1 | tail -1)
  case "$got" in *", $want trace(s)"*) ;; *)
    if [ "$want" = many ] && ! echo "$got" | grep -q ", 1 trace(s)" && echo "$got" | grep -q "trace(s)"; then :
    else echo "FAIL $file: expected $want trace(s): $got"; status=1; return; fi ;;
  esac
  echo "PASS   $got"
}

# SHA-3: the message is secret; the number of hashes and the pointer are not.
sha3="-fhw-fast -fhw-load-ports=1 -fhw-sched -fhw-chain=16"
expect accepted unit/sha3chain.c sha3_chain:public=n,h $sha3
sample 1 sha3chain.c sha3_chain s s s s 3 p
expect accepted unit/sha3chain.c sha3_chain:public=n,h $sha3 -DTABLE
expect "depends on a secret" unit/sha3chain.c sha3_chain:public=h $sha3
# It calls the CPU to record a hash, which is secret, or public by declaration.
expect "the call of record gets a secret" unit/sha3checkpoints.c sha3_chain:public=n,h,every:with-calls $sha3 -fno-inline
expect "the call of record gets a secret" unit/sha3checkpoints.c sha3_chain:public=n,h,every:keep:with-calls $sha3 -fno-inline
expect "stops for the CPU" unit/sha3checkpoints.c sha3_chain:public=n,h,every:release=record $sha3 -fno-inline
expect "no leak through the unit" unit/sha3checkpoints.c sha3_chain:public=n,h,every:release=record:with-calls $sha3 -fno-inline
# Without branches on secrets.
expect accepted ct/select.c power:public=3 -fhw-fast
expect accepted ct/select.c power:public=3
expect accepted ct/cswap.c cswap:public=1,2,3 -fhw-fast
sample 1 cswap.c cswap p p 9 s
expect "address of a load" ct/cswap.c cswap:public=1,3 -fhw-fast
# The last cycle of a call clears the registers.
expect "accepted (10 states); it clears its registers" ct/cswap.c cswap:public=1,2,3 -fhw-fast
sample 1 cswap.c cswap p p 9 s
expect "accepted (${URSA_CT_STATES:-16} states); it clears its registers" unit/sha3chain.c sha3_chain:public=n,h $sha3
expect "accepted (10 states); its registers keep" ct/cswap.c cswap:public=1,2,3 -fhw-fast -fno-hw-erase
# One instruction in each step, loads and stores by the CPU: the addresses are
# public, and what is loaded and stored is not.
expect "stops for the CPU" ct/cswap.c cswap:public=a,b,n
expect "no leak through the unit" ct/cswap.c cswap:public=a,b,n:with-calls
sample 1 cswap.c cswap p p 9 s
expect "the CPU's load gets a secret" ct/cswap.c cswap:public=a,n
expect "the CPU's load gets a secret" ct/sbox.c sub
# Calls of the CPU.
for fast in -fhardware -fhw-fast; do
  expect "keeps a secret on the CPU's stack" ct/calls.c absorb:public=n $fast
  expect "no leak through the unit" ct/calls.c absorb:public=n:keep:with-calls $fast
  sample 1 calls.c absorb s 20
  expect "depends on a secret" ct/calls.c retry:keep $fast
  sample many calls.c retry s
  expect "no leak through the unit" ct/calls.c retry:result=more:keep:with-calls $fast
  sample 1 calls.c retry s -result more
  expect "no leak through the unit" ct/calls.c depth:public=n:keep:with-calls $fast
  sample 1 calls.c depth s 5
done
# A branch that CompCert makes a conditional move.
expect accepted ct/power.c power:public=3 -fhw-fast
sample 1 power.c power s s 64
# One that it keeps: each side takes its own time.
expect "next state depends on a secret" ct/branch.c branch:public=3
expect "depends on a secret" ct/branch.c branch:public=3 -fhw-fast
sample many branch.c branch s s 64
# One of which the unit computes both sides in a cycle.
expect "depends on a secret" ct/gf.c gfmul:public=3
expect "depends on a secret" ct/gf.c gfmul:public=3 -fhw-fast
sample many gf.c gfmul s s 64
expect accepted ct/gf.c gfmul:public=3 -fhw-fast -fhw-branches=1
sample 1 gf.c gfmul s s 64
# An early exit, a table, and a register that is not initialized.
expect "depends on a secret" ct/compare.c compare:public=1,2,3 -fhw-fast
expect "address of a load" ct/sbox.c sub -fhw-fast
expect "depends on a secret" ct/leftover.c leftover:public=1 -fhw-fast
sample many leftover.c leftover 0 -n 50
# A length in memory: secret, if it is not declared.
for fast in -fhardware -fhw-fast; do expect "a secret" ct/length.c cadd:public=a,b:with-calls $fast; done
expect "accepted under an assumption (8 states), assuming that 1 load gets public data (a)" ct/length.c cadd:public=a,b:mem=a -fhw-fast
expect "no load is of the declared memory" ct/length.c cadd:public=a,b:mem=a+4 -fhw-fast
expect "no load is of the declared memory" ct/length.c cadd:public=b:mem=a -fhw-fast
# A check of nothing.
if "$CCOMP" ${STDLIB:+-stdlib "$STDLIB"} -S -fhw-constant-time=f:public=x "$here/ct/nounit.c" -o out.s 2>/dev/null
then echo "FAIL ct/nounit.c: a check without a unit has passed"; status=1; else echo "PASS ct/nounit.c: no unit"; fi
exit $status
