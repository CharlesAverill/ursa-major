#!/bin/sh
# The ursa-hwgen of mutants.py: the same sources, with the text extracted from
# the wrapper's definition changed by inject.py.  After `dune build`.
# usage: build.sh DIR      writes DIR/ursa-hwgen and DIR/faults.json
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=${URSA_ROOT:-$(cd "$here/../../.." && pwd)}; out=$1; b=$root/_build/default
mkdir -p "$out/src"; cd "$out/src"
python3 "$here/inject.py" "$b/ursa/hwgen/pkg/ursa_koika.ml" ursa_koika.ml >../faults.json
cp "$b"/ursa/hwgen/boardfp.ml "$b"/ursa/hwgen/board.ml "$b"/ursa/hwgen/ct.ml "$b"/ursa/hwgen/KirText.ml "$b"/ursa/hwgen/hwgen.ml .
chmod u+w ./*.ml
k=$b/koika/ocaml; inc=; libs=
for l in common cuttlebone frontends backends; do
  inc="$inc -I $k/$l -I $k/$l/.$l.objs/byte -I $k/$l/.$l.objs/native"; libs="$libs $k/$l/$l.cmxa"
done
# shellcheck disable=SC2086
ocamlfind ocamlopt -package str,unix,zarith,hashcons,parsexp,sexplib0,core,core_unix -linkpkg -w -a $inc $libs \
  ursa_koika.ml board.ml boardfp.ml ct.ml KirText.ml hwgen.ml -o ../ursa-hwgen
