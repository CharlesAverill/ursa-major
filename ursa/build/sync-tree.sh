#!/bin/sh
# Mirror source files into a persistent build work tree, for the
# incremental builds driven by dune (build-compcert.sh,
# build-compcertoc.sh, build-ccomp-oc.sh).
#
# Copies every file of the given paths that git does not ignore (tracked
# or new; generated files are ignored), preserving timestamps so that
# make stays incremental.  A file that was synced before but is gone
# from the source is deleted from the work tree, together with what was
# built from it, so that no stale module is compiled, linked or loaded.
#
# usage: sync-tree.sh SRC WORK PATH...
set -eu
src=$1
work=$2
shift 2
mkdir -p "$work"
manifest=$work/.synced-$(echo "$*" | tr ' /' '+_')
cur=$manifest.cur
# Files listed by git but deleted in the working tree are left out.
(cd "$src" && git ls-files --cached --others --exclude-standard -- "$@" |
   while IFS= read -r f; do [ -f "$f" ] && echo "$f"; done | sort -u) >"$cur"
rsync -a --files-from="$cur" "$src" "$work"
if [ -f "$manifest" ]; then
  comm -23 "$manifest" "$cur" | while IFS= read -r f; do
    w=$work/$f
    b=${w%.*}
    d=$(dirname "$w")
    n=$(basename "$b")
    rm -f "$w"
    case "$f" in
      *.v)   rm -f "$b.vo" "$b.vok" "$b.vos" "$b.glob" "$d/.$n.aux" ;;
      *.vp)  rm -f "$b.v" "$b.vo" "$b.vok" "$b.vos" "$b.glob" "$d/.$n.aux" ;;
      *.vy)  rm -f "$b.v" "$b.vo" "$b.vok" "$b.vos" "$b.glob" "$d/.$n.aux" ;;
      *.ml|*.mll|*.mly)
             [ "${f%.ml}" = "$f" ] && rm -f "$b.ml" "$b.mli"
             rm -f "$b.cmi" "$b.cmo" "$b.cmx" "$b.o" "$b.cmt" "$b.cmti" ;;
      *.mli) rm -f "$b.cmi" "$b.cmti" ;;
    esac
    echo "sync-tree: removed $f (deleted from the source)"
  done
fi
mv "$cur" "$manifest"
