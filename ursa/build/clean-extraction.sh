#!/bin/sh
# Delete compiled objects in an extraction directory whose extracted
# source no longer exists.  CompCert's Makefile deletes the old
# extraction/*.ml before extracting again, but not what was compiled from
# them; a stale Foo.cmi would still be found by the OCaml compiler.
#
# usage: clean-extraction.sh DIR
set -eu
for o in "$1"/*.cmi "$1"/*.cmx "$1"/*.cmo "$1"/*.cmt "$1"/*.cmti "$1"/*.o; do
  [ -e "$o" ] || continue
  b=${o%.*}
  if [ ! -e "$b.ml" ] && [ ! -e "$b.mli" ]; then
    rm -f "$o"
    echo "clean-extraction: removed $(basename "$o") (no longer extracted)"
  fi
done
