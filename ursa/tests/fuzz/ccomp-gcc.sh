#!/bin/sh
# ccomp-gcc: run Ursa Major's ccomp with a gcc-style command line, for
# building third-party projects (e.g. OpenSSL) whose build systems assume
# gcc.  Options CompCert does not know are dropped; dependency-file
# options (-MMD -MF ...) are dropped too (build without makedepend).
#
#   CCOMP       ccomp to use (default: the one `dune build` installs)
#   CCOMP_ARGS  extra arguments (e.g. -fno-hardware, -fhardware-functions=...)
#   CCOMP_LOG   if set, append each translated command line to this file
here=$(cd "$(dirname "$0")" && pwd)
CCOMP=${CCOMP:-$here/../../../_build/default/dist/bin/ccomp}

out=""
skip_next=0
for a in "$@"; do
  if [ $skip_next = 1 ]; then skip_next=0; continue; fi
  case "$a" in
    # dependency generation: not supported by ccomp
    -MMD|-MD|-MP) ;;
    -MF|-MT|-MQ) skip_next=1 ;;
    # gcc options without a CompCert equivalent
    -pthread|-m64|-pipe|-fPIC|-fpic|-fPIE|-fpie|-fno-common|-fvisibility=*|\
    -fno-strict-aliasing|-fstack-protector*|-fomit-frame-pointer|-fno-omit-frame-pointer|\
    -ffunction-sections|-fdata-sections|-funwind-tables|-fasynchronous-unwind-tables|\
    -fno-builtin*|-fsanitize=*|-fno-delete-null-pointer-checks|-fwrapv|\
    -std=*|-ansi|-pedantic|-Wa,*|-Wl,-znodelete|-Wl,-Bsymbolic|-Wl,--version-script=*|\
    -Wl,-z,defs|-Wl,-rpath*|-shared|-rdynamic|-march=*|-mtune=*|-mavx*|-msse*|-maes|-mpclmul)
      ;;
    -W|-Wall|-Wextra|-Werror|-Wno-*|-Wformat*|-Wshadow|-Wundef|-Wsign-compare|\
    -Wmissing-*|-Wstrict-*|-Wswitch*|-Wconditional*|-Wtype-limits|-Wextra-*|\
    -Wpointer-arith|-Wdeclaration-after-statement|-Wendif-labels|-Wunused*|-Wcast-*)
      ;;
    -O3|-Os|-Ofast|-O2) out="$out -O" ;;
    -g[0-9]|-ggdb*) out="$out -g" ;;
    *) out="$out '$(printf %s "$a" | sed "s/'/'\\\\''/g")'" ;;
  esac
done
# An implicitly declared function returns int: on x86-64 that silently
# truncates returned pointers (found in OpenSSL's RAND_write_file).
safety="-Werror=implicit-function-declaration"
[ -n "${CCOMP_LOG:-}" ] && echo "$CCOMP -fall $safety ${CCOMP_ARGS:-}$out" >> "$CCOMP_LOG"
eval exec "\"$CCOMP\"" -fall $safety ${CCOMP_ARGS:-} $out
