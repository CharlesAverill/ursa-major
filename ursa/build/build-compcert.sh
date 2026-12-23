#!/bin/sh
# Build Ursa Major's CompCert (ccomp + runtime) for `dune build`.
#
# CompCert is built by its own Makefile (configure, Rocq proofs,
# extraction, menhir, ocamlopt).  To keep this incremental, the build
# happens in a persistent work tree, _build/ursa-compcert, which is
# synchronized (rsync, preserving timestamps) with the source files of
# compcert/ and ursa/{theories,ocaml,include,arch}; the installed result is
# then copied to the dune directory target given as $2.
#
# usage: build-compcert.sh HWGEN_EXE DIST_DIR [TARGET]   (run by dune from _build/default)
# TARGET is a configure target, x86_64-linux by default; for another one
# (aarch64-linux, rv64-linux) the tree is _build/ursa-compcert-TARGET and
# the C compiler, assembler and linker are the cross tools whose names
# start with $URSA_TOOLPREFIX_AARCH64 or $URSA_TOOLPREFIX_RISCV64 (by
# default aarch64-linux-gnu- and riscv64-linux-gnu-).
# dune installs it as dist-3.18 (the default compiler, dist, is the
# verified CompCertOC instance: build-ccomp-oc.sh).
set -eu
hwgen=$(realpath "$1")
dist=$2
target=${3:-x86_64-linux}
src=$(cd ../.. && pwd)                  # the source tree (dune runs us in _build/default)
koika=$(realpath koika/coq)             # the vendored Koika, compiled by dune
work=$src/_build/ursa-compcert
prefix=
if [ "$target" != x86_64-linux ]; then
  work=$work-$target
  case $target in
    aarch64-linux) gnu=aarch64-linux-gnu; prefix=${URSA_TOOLPREFIX_AARCH64:-$gnu-} ;;
    rv64-linux) gnu=riscv64-linux-gnu; prefix=${URSA_TOOLPREFIX_RISCV64:-$gnu-} ;;
    *) echo "unsupported target $target"; exit 1 ;;
  esac
  command -v "${prefix}gcc" >/dev/null && command -v "${prefix}g++" >/dev/null || {
    echo "$target: ${prefix}gcc and ${prefix}g++ are needed (Debian/Ubuntu: g++-$gnu)"; exit 1; }
fi
mkdir -p "$work"

# 1. Sync the sources (tracked or new, not ignored: generated files excluded).
#    Files deleted from the source are deleted here too (sync-tree.sh).
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" compcert ursa/theories ursa/ocaml ursa/include ursa/arch

# 2. Configure (once) and build.
cd "$work/compcert"
config="$target $prefix"
if [ ! -f Makefile.config ] || [ configure -nt Makefile.config ] || [ "$config" != "$(cat .ursa-config 2>/dev/null)" ]; then
  # Objects of the runtime made by another toolchain must not stay.
  rm -f runtime/*.o runtime/*.a
  ./configure -ignore-rocq-version -prefix "$work/dist" ${prefix:+-toolprefix "$prefix"} "$target"
  echo "$config" > .ursa-config
fi
jobs=${URSA_JOBS:-4}                    # memory: at most 4 Rocq jobs
# CompCert's Makefile builds .depend only when it is missing: refresh it
# when a Rocq source is newer (e.g. a new file in ursa/theories).
if [ ! -f .depend ] || [ -n "$(find . ../ursa/theories ../ursa/arch -name '*.v' -newer .depend | head -1)" ]; then
  make KOIKADIR="$koika" depend >"$work/build.log" 2>&1 || { tail -40 "$work/build.log"; exit 1; }
fi
# Likewise .depend.extr, the OCaml dependencies, which upstream recomputes
# only after an extraction: recompute it on every build (it is cheap).
rm -f .depend.extr
make -j"$jobs" KOIKADIR="$koika" extraction >>"$work/build.log" 2>&1 || { tail -40 "$work/build.log"; exit 1; }
sh "$src/ursa/build/clean-extraction.sh" extraction
make -j"$jobs" KOIKADIR="$koika" all >>"$work/build.log" 2>&1 || { tail -40 "$work/build.log"; exit 1; }
make KOIKADIR="$koika" install >>"$work/build.log" 2>&1 || { tail -40 "$work/build.log"; exit 1; }

# 3. Install into the dune target: bin/ccomp (+ ursa-hwgen next to it,
#    where ccomp looks for it), share/compcert.ini, lib/compcert.
cd - >/dev/null
rm -rf "$dist"
mkdir -p "$dist"
cp -r "$work/dist/bin" "$work/dist/share" "$work/dist/lib" "$dist/"
cp "$hwgen" "$dist/bin/ursa-hwgen"
echo "Ursa Major CompCert built: $dist/bin/ccomp (log: $work/build.log)"
