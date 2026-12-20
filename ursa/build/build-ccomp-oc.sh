#!/bin/sh
# Build `ccomp` from the CompCertOC instance of Ursa Major: the compiler
# whose correctness `ursa_correct` (ursa/theories-oc/UrsaEnd.v) states.
# It is extracted from the same definitions that build-compcertoc.sh has
# just checked, in the same work tree (_build/ursa-compcertoc), and linked
# with Ursa Major's OCaml glue (ursa/ocaml) and CompCertOC's driver.
#
# The result is installed like dist/ (build-compcert.sh), reusing its
# ursa-hwgen and runtime library:
#    DEST/bin/ccomp  DEST/bin/ursa-hwgen  DEST/lib/compcert  DEST/share/compcert.ini
#
# usage: build-ccomp-oc.sh PROVED_STAMP DIST DEST   (run by dune from _build/default)
set -eu
[ -f "$1" ] || { echo "missing $1"; exit 1; }
dist=$(realpath "$2")
dest=$(pwd)/$3
src=$(cd ../.. && pwd)
koika=$(realpath koika/coq)
work=$src/_build/ursa-compcertoc
# The proofs rule has synced compcertoc and ursa/theories-oc only if a
# file it depends on changed: sync again, with Ursa Major's OCaml glue.
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" compcertoc ursa/theories-oc
sh "$src/ursa/build/sync-tree.sh" "$src" "$work" ursa/ocaml
log=$work/ccomp.log
: >"$log"
jobs=${URSA_JOBS:-4}

cd "$work/compcertoc"
# The work tree was configured for the proofs only; the OCaml build also
# needs the location of the Menhir runtime library.
menhir=$(ocamlfind query menhirLib 2>/dev/null || true)
[ -n "$menhir" ] || menhir=$(dirname "$(command -v menhir)")/../lib/menhirLib
inc="-R $work/ursa/theories-oc compcert.ursa -Q $koika Koika"
# CompCertOC's extraction/STAMP depends only on CompCertOC's own .vo files:
# extract again whenever Ursa Major's theories, or extraction.v, are newer.
if [ -f extraction/STAMP ] &&
   [ -n "$(find ../ursa/theories-oc -name '*.vo' -newer extraction/STAMP | head -1)" ]; then
  rm -f extraction/STAMP
fi
make URSA_COQINCLUDES="$inc" extraction >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }
# OCaml dependencies may change with the sources: recompute them.
rm -f .depend.extr
make -j"$jobs" MENHIR_DIR="$menhir" URSA_OCAMLDIRS=../ursa/ocaml ccomp >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

rm -rf "$dest"
mkdir -p "$dest/bin" "$dest/share"
cp ccomp "$dest/bin/ccomp"
cp "$dist/bin/ursa-hwgen" "$dest/bin/ursa-hwgen"
cp -r "$dist/lib" "$dest/lib"
# CompCertOC's own configuration (CompCert 3.13 links with -no-pie).
sed -e "s|^stdlib_path=.*|stdlib_path=../lib/compcert|" compcert.ini >"$dest/share/compcert.ini"
