#!/bin/sh
# The unit tests, the multi-file test, results of foreign
# code, for AArch64 the constant-time tests,
# and the fuzzing smoke test with a
# cross compiler (dune build @test-aarch64, @test-riscv64).  The programs
# run under QEMU's user emulation, which has to be registered with the
# kernel (Debian/Ubuntu: qemu-user-static or qemu-user-binfmt).
#
# usage: run-cross.sh DIST CPU      (CPU: aarch64 or riscv64)
#
# QEMU_LD_PREFIX   the target's C library (default /usr/CPU-linux-gnu)
# URSA_CXXFLAGS    flags for the simulation model; it needs Boost's
#                  headers (default: the host's, -idirafter /usr/include)
set -u
dist=$(cd "$1" && pwd)
cpu=$2
cd "$(dirname "$0")"
export CCOMP="$dist/bin/ccomp" STDLIB="$dist/lib/compcert" URSA_HWGEN="$dist/bin/ursa-hwgen"
case $cpu in
  aarch64) prefix=${URSA_TOOLPREFIX_AARCH64:-} ;;
  riscv64) prefix=${URSA_TOOLPREFIX_RISCV64:-} ;;
esac
export URSA_NM="${prefix:-$cpu-linux-gnu-}nm"
if [ "$(uname -m)" != "$cpu" ]; then
  export QEMU_LD_PREFIX="${QEMU_LD_PREFIX:-/usr/$cpu-linux-gnu}"
  export URSA_CXXFLAGS="${URSA_CXXFLAGS:--idirafter /usr/include}"
fi
status=0
sh ./run-unit.sh || status=1
sh ./run-multi.sh || status=1
sh ./run-foreign.sh || status=1
# Constant time.  One test gives the size of a unit, which depends on the
# CPU's operations: 24 states here, 16 on x86-64.
[ "$cpu" != aarch64 ] || URSA_CT_STATES=24 sh ./run-ct.sh || status=1
sh ./run-fuzz.sh --smoke || status=1
exit $status
