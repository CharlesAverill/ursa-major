#!/bin/sh
# Check the CompCertO proofs (compcerto/, with coqrel) for `dune build`.
#
# compcerto/ is SJTU-PLV's Direct-CompCertO (CompCert 3.13 with open,
# injection-based simulation conventions), ported to Rocq 9.3; see
# compcerto/URSA.md.  Like build-compcert.sh, the build happens in a
# persistent work tree, _build/ursa-compcerto, kept in sync (rsync,
# preserving timestamps) with the tracked sources, so it is incremental.
# On success, writes the stamp file given as $1.
#
# usage: build-compcerto.sh STAMP            (run by dune from _build/default)
set -eu
stamp=$(pwd)/$1
src=$(cd ../.. && pwd)
koika=$(realpath koika/coq)             # the vendored Koika, compiled by dune
work=$src/_build/ursa-compcerto
mkdir -p "$work"
(cd "$src" && git ls-files -z --cached --others --exclude-standard compcerto ursa/theories-o) |
  rsync -a --from0 --files-from=- "$src" "$work"
# Drop Rocq files that no longer exist in the source tree (and their products).
for f in "$work"/ursa/theories-o/*.v; do
  [ -e "$f" ] || continue
  b=$(basename "$f" .v)
  [ -e "$src/ursa/theories-o/$b.v" ] || rm -f "$f" "${f%.v}.vo" "${f%.v}.vok" "${f%.v}.vos" "${f%.v}.glob"
done
log=$work/build.log
: >"$log"
jobs=${URSA_JOBS:-4}

# 1. coqrel
cd "$work/compcerto/coqrel"
[ -f Makefile ] || rocq makefile -f _CoqProject -o Makefile >>"$log" 2>&1
make -j"$jobs" >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

# 2. CompCertO
cd "$work/compcerto"
# CompCertO's configure predates Rocq 9 and OCaml 5; checking the proofs
# needs only the x86_64-linux configuration, which is fixed here.
cmp -s "$src/ursa/build/compcerto-Makefile.config" Makefile.config ||
  cp "$src/ursa/build/compcerto-Makefile.config" Makefile.config
if [ ! -f .depend ] || [ -n "$(find . -name '*.v' -newer .depend | head -1)" ]; then
  make depend >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }
fi
make -j"$jobs" proof >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }

# 3. Ursa Major's theories on top of CompCertO (and the vendored Koika)
cd "$work/ursa/theories-o"
{
  for d in lib common x86_64 x86 backend cfrontend driver cparser cklr; do
    echo "-R ../../compcerto/$d compcert.$d"
  done
  echo "-R ../../compcerto/coqrel coqrel"
  echo "-R ../../compcerto/flocq Flocq"
  echo "-R ../../compcerto/MenhirLib MenhirLib"
  echo "-Q $koika Koika"
  echo "-R . compcert.ursa"
  echo "-arg -w -arg -all"
  ls *.v
} >_CoqProject.new
cmp -s _CoqProject.new _CoqProject || { mv _CoqProject.new _CoqProject; rocq makefile -f _CoqProject -o Makefile.ursa >>"$log" 2>&1; }
rm -f _CoqProject.new
make -f Makefile.ursa -j"$jobs" >>"$log" 2>&1 || { tail -40 "$log"; exit 1; }


echo "CompCertO proofs checked (log: $log)" >"$stamp"
