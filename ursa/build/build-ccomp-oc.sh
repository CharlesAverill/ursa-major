#!/bin/sh
# Build Ursa Major's default compiler for `dune build`: `ccomp` extracted
# from the CompCertOC instance of Ursa Major, the compiler whose
# correctness `ursa_correct` (ursa/theories-oc/UrsaEnd.v) states.
#
# It is extracted from the same definitions that build-compcertoc.sh has
# just checked, in the same work tree (_build/ursa-compcertoc), and linked
# with Ursa Major's OCaml glue (ursa/ocaml) and CompCertOC's driver.
# Installed into the dune directory target DEST:
#    DEST/bin/ccomp  DEST/bin/ursa-hwgen  DEST/lib/compcert  DEST/share/compcert.ini
#
# usage: build-ccomp-oc.sh PROVED_STAMP HWGEN_EXE DEST   (run by dune from _build/default)
set -eu
[ -f "$1" ] || { echo "missing $1"; exit 1; }
hwgen=$(realpath "$2")
dest=$(pwd)/$3
src=$(cd ../.. && pwd)
koika=$(realpath koika/coq)
# With a fourth argument, aarch64 or riscv64: the same for that CPU, with a
# cross toolchain (URSA_TOOLPREFIX_AARCH64, URSA_TOOLPREFIX_RISCV64; by
# default aarch64-linux-gnu- and riscv64-linux-gnu-).
cflags=
case "${4:-x86_64}" in
  x86_64)  arch=x86; work=$src/_build/ursa-compcertoc; prefix= ;;
  aarch64) arch=aarch64; work=$src/_build/ursa-compcertoc-aarch64
           gnu=aarch64-linux-gnu; prefix=${URSA_TOOLPREFIX_AARCH64:-$gnu-} ;;
  riscv64) arch=riscV; work=$src/_build/ursa-compcertoc-riscv64; cflags=" -mabi=lp64d"
           gnu=riscv64-linux-gnu; prefix=${URSA_TOOLPREFIX_RISCV64:-$gnu-} ;;
  *) echo "unknown target $4"; exit 1 ;;
esac
if [ -n "$prefix" ]; then
  command -v "${prefix}gcc" >/dev/null && command -v "${prefix}g++" >/dev/null || {
    echo "$4: ${prefix}gcc and ${prefix}g++ are needed (Debian/Ubuntu: g++-$gnu)"; exit 1; }
fi
# The proofs rule has synced compcertoc and ursa/theories-oc only if a
# file it depends on changed: sync again, with Ursa Major's OCaml glue and
# header.  Files deleted from the source are deleted here too.
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" compcertoc ursa/theories-oc
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" ursa/ocaml ursa/include ursa/arch
if [ "$arch" != x86 ]; then
  # theories-oc has the files of x86-64 (as in build-compcertoc.sh).
  cp -p "$work/ursa/arch/$arch"/*.v "$work/ursa/theories-oc/"
fi
log=$work/ccomp.log
: >"$log"
jobs=${URSA_JOBS:-4}

cd "$work/compcertoc"
# The work tree was configured for the proofs only; the OCaml build also
# needs the location of the Menhir runtime library.
menhir=$(ocamlfind query menhirLib 2>/dev/null || true)
[ -n "$menhir" ] || menhir=$(dirname "$(command -v menhir)")/../lib/menhirLib
# Makefile.config names the default toolchain; another one is given here.
make() {
  if [ -z "$prefix" ]; then command make "$@"; else
    command make CC="${prefix}gcc$cflags" CASM="${prefix}gcc" CASMRUNTIME="${prefix}gcc$cflags -c" CLINKER="${prefix}gcc" \
      CPREPRO="${prefix}gcc" ARCHIVER="${prefix}ar rcs" "$@"; fi
}
# The configuration and the runtime of another toolchain must not stay.
if [ "$prefix" != "$(cat .ursa-prefix 2>/dev/null)" ]; then
  rm -f compcert.ini runtime/*.o runtime/*.a; echo "$prefix" >.ursa-prefix
fi
inc="-R $work/ursa/theories-oc compcert.ursa -Q $koika Koika"
# CompCertOC's extraction/STAMP depends only on CompCertOC's own .vo files:
# extract again whenever Ursa Major's theories are newer.
if [ -f extraction/STAMP ] &&
   [ -n "$(find ../ursa/theories-oc -name '*.vo' -newer extraction/STAMP | head -1)" ]; then
  rm -f extraction/STAMP
fi
make URSA_COQINCLUDES="$inc" extraction >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }
sh "$src/ursa/build/clean-extraction.sh" extraction
# OCaml dependencies may change with the sources: recompute them.
rm -f .depend.extr
make -j"$jobs" MENHIR_DIR="$menhir" URSA_OCAMLDIRS="../ursa/ocaml ../ursa/arch/$arch" ccomp >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }
make runtime >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

rm -rf "$dest"
mkdir -p "$dest/bin" "$dest/share" "$dest/lib/compcert/include"
cp ccomp "$dest/bin/ccomp"
cp "$hwgen" "$dest/bin/ursa-hwgen"
cp runtime/libcompcert.a "$dest/lib/compcert/"
cp runtime/include/*.h "$dest/lib/compcert/include/"
# CompCertOC's own configuration.
sed -e "s|^stdlib_path=.*|stdlib_path=../lib/compcert|" compcert.ini >"$dest/share/compcert.ini"
[ "$arch" = riscV ] && what="no end-to-end theorem" || what=verified
echo "Ursa Major ccomp (CompCertOC, $what) built: $3/bin/ccomp (log: $log)"
