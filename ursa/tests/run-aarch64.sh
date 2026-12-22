#!/bin/sh
# The unit tests, the multi-file test and the fuzzing smoke test with the
# AArch64 compiler (dune build @test-aarch64).  On another CPU the
# programs run under QEMU's user emulation, which has to be registered
# with the kernel (Debian/Ubuntu: qemu-user-static or qemu-user-binfmt).
#
# usage: run-aarch64.sh DIST-AARCH64
#
# QEMU_LD_PREFIX   the target's C library (default /usr/aarch64-linux-gnu)
# URSA_CXXFLAGS    flags for the simulation model; it needs Boost's
#                  headers (default: the host's, -idirafter /usr/include)
set -u
dist=$(cd "$1" && pwd)
cd "$(dirname "$0")"
export CCOMP="$dist/bin/ccomp" STDLIB="$dist/lib/compcert" URSA_HWGEN="$dist/bin/ursa-hwgen"
export NM="${URSA_TOOLPREFIX:-aarch64-linux-gnu-}nm"
if [ "$(uname -m)" != aarch64 ]; then
  export QEMU_LD_PREFIX="${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}"
  export URSA_CXXFLAGS="${URSA_CXXFLAGS:--idirafter /usr/include}"
fi
status=0
sh ./run-unit.sh || status=1
sh ./run-multi.sh || status=1
sh ./run-fuzz.sh --smoke || status=1
exit $status
