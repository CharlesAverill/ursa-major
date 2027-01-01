#!/bin/sh
# Run the generated Verilog, with its board wrapper (ursa/hwgen/board.ml:
# AXI4-Lite ports and the memory adapter), in Verilator instead of the C++
# model: the unit tests, then programs of the fuzzing corpus.  Each run is
# compared with the all-software build, as in difftest.sh.  This tests what
# the proofs trust: Kôika's Verilog printer, the bus and the adapter.
#
# usage: verilog.sh [fuzz.py arguments, e.g. --only crypto/aes]
#   needs verilator in PATH; skipped without it.
#   env: CCOMP, STDLIB, URSA_HWGEN (default: _build/default/dist);
#        URSA_POLL=1: the units run while the CPU polls (ursa-hwgen -poll)
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
command -v verilator >/dev/null || { echo "verilog.sh: no verilator, skipped"; exit 0; }
vr=$(verilator --getenv VERILATOR_ROOT)
dist=$root/_build/default/dist
export CCOMP=${CCOMP:-$dist/bin/ccomp} STDLIB=${STDLIB:-$dist/lib/compcert} URSA_HWGEN=${URSA_HWGEN:-$dist/bin/ursa-hwgen}
export URSA_CORPORA=${URSA_CORPORA:-$here/fuzz/corpora}
export CPATH=$vr/include:$vr/include/vltstd URSA_VERILATOR=$root/ursa/board/ursa_fpu_sim.v
export URSA_MEM_LATENCY=${URSA_MEM_LATENCY:-2}
# Random timing: the memory's delays, and clock cycles between the CPU's
# accesses, so that a unit also runs while the CPU does not look.  The proofs
# say that this changes nothing, for the CPU of the model (correctness.md 6).
export URSA_JITTER=${URSA_JITTER:-1}
fast="-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll -fhw-sched -fhw-narrow"
small="$fast -fhw-simp -fhw-cut-loops -fhw-bind -fhw-chain=12"
st=0
for flags in "" "-fhw-fast" "$fast" "$small"; do
  echo "== unit tests [$flags]"
  # shellcheck disable=SC2086
  for t in "$here"/unit/*.c; do sh "$here/difftest.sh" "$t" $flags || st=1; done
done
# A read of the status waits for 8 cycles instead of 4096, so that it often
# ends before the unit does and the CPU has to ask again.
for flags in "-fhw-fast" "$small"; do
  echo "== unit tests, a read waits 8 cycles [$flags]"
  # shellcheck disable=SC2086
  for t in "$here"/unit/*.c; do URSA_HOLD=8 sh "$here/difftest.sh" "$t" $flags || st=1; done
done
# The circuit that asks for the loads ahead, and a memory that takes 8 reads at a time, or 1.
ahead="8 1"; [ "${URSA_POLL:-}" != 1 ] || ahead=    # not with the poller
for n in $ahead; do
  echo "== unit tests, -ahead, a memory that takes $n reads [$fast]"
  # shellcheck disable=SC2086
  for t in "$here"/unit/*.c; do URSA_AHEAD=1 URSA_READS=$n sh "$here/difftest.sh" "$t" $fast || st=1; done
done
# Does the wrapper make the accesses to memory that the unit asks for, and no others?  The test bus can't tell from the
# data.  All addresses are aligned here, so there is one word for each load and store that the C++ model counts.
echo "== accesses to memory, as many as in the C++ model"
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
for flags in "-fhw-fast" "-fhw-fast -fhw-load-ports=1" "$fast"; do
  for t in memory loops local sha3log; do
    [ -f "$here/unit/$t.c" ] || continue
    for v in model verilog; do
      # shellcheck disable=SC2086
      ( [ $v = verilog ] || unset URSA_VERILATOR; cd "$w" && "$CCOMP" -stdlib "$STDLIB" $flags "$here/unit/$t.c" -o p >log 2>&1 && URSA_STATS=$v.json ./p >/dev/null )
      grep -o '"name": "[^"]*"\|"mem_loads": [0-9]*\|"mem_stores": [0-9]*' "$w/$v.json" >"$w/$v"
    done
    if cmp -s "$w/model" "$w/verilog"; then echo "PASS $t accesses [$flags]"; else echo "FAIL $t accesses [$flags]"; diff "$w/model" "$w/verilog" | head -5; st=1; fi
  done
done
[ $# -gt 0 ] || set -- --only crypto/sha256,crypto/aes,dsp/fir2dim,compcert/chomp
echo "== corpus [$fast]"
python3 "$here/fuzz/fuzz.py" --mode each -j "${JOBS:-4}" --run-timeout 1800 "--hw-flags=$fast" "$@" || st=1
echo "== corpus [$small]"
python3 "$here/fuzz/fuzz.py" --mode each -j "${JOBS:-4}" --run-timeout 1800 "--hw-flags=$small" "$@" || st=1
exit $st
