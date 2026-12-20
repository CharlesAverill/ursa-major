#!/bin/sh
# Extract the Kôika package builder (ursa/theories-oc/KoikaPackage.v) for
# ursa-hwgen, from the theories build-compcertoc.sh has just checked
# (work tree _build/ursa-compcertoc).  Writes ursa_koika.ml{,i} next to
# EXTRACTION_V (in dune's build directory for ursa/hwgen/pkg).
#
# usage: extract-hwgen.sh PROVED_STAMP EXTRACTION_V
set -eu
[ -f "$1" ] || { echo "missing $1"; exit 1; }
v=$(realpath "$2")
out=$(dirname "$v")
src=$(cd "$(dirname "$(realpath "$1")")/../.." && pwd)
work=$src/_build/ursa-compcertoc
th=$work/ursa/theories-oc
tmp=$work/hwgen-extraction
rm -rf "$tmp"; mkdir -p "$tmp"
cp "$v" "$tmp/"
# The load path of the theories (their _CoqProject), made absolute.
flags=$(grep -v '^-arg\|\.v$' "$th/_CoqProject" |
        awk -v d="$th" '{ if (($1 == "-R" || $1 == "-Q") && substr($2,1,1) != "/") $2 = d "/" $2; print }' |
        tr '\n' ' ')
cd "$tmp"
# shellcheck disable=SC2086
rocq c -q $flags -w -extraction-default-directory "$(basename "$v")" >extract.log 2>&1 ||
  { cat extract.log; exit 1; }
cp ursa_koika.ml ursa_koika.mli "$out/"
