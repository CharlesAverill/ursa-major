#!/bin/sh
# Differential fuzzing on real C programs (used by dune test / dune build @fuzz).
# The corpus is kept in the source tree (ursa/tests/fuzz/corpora, ignored by git).
# Make tool paths given in the environment absolute (dune passes relative ones).
for v in CCOMP STDLIB URSA_HWGEN URSA_CORPORA; do
  eval "p=\${$v:-}"
  case "$p" in ""|/*) ;; *) eval "$v=\$(cd \"\$(dirname \"\$p\")\" && pwd)/\$(basename \"\$p\")"; export $v ;; esac
done
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/../../../.." && pwd)        # dune runs us from _build/default/ursa/tests
export URSA_CORPORA=${URSA_CORPORA:-$src/ursa/tests/fuzz/corpora}
if ! python3 "$here/fuzz/fuzz.py" --fetch-only >/dev/null 2>&1; then
  if [ ! -d "$URSA_CORPORA/tacle-bench" ]; then
    echo "SKIP fuzzing: corpus not downloaded and offline"; exit 0
  fi
fi
exec python3 "$here/fuzz/fuzz.py" "$@"
