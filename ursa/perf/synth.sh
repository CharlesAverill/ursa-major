#!/bin/sh
# Clock speed and area of a unit in its board wrapper (the register bus and
# the memory adapter included), placed and routed for a Lattice ECP5 with
# Yosys and nextpnr.
#
# usage: synth.sh FILE.ursa      (the directory that ccomp writes)
#   env: OSS_CAD, the OSS CAD Suite
set -eu
top=$(ls "$1"/*_top.v)
mod=$(grep '^module' "$top" | tail -1 | sed 's/module *//; s/[ (#].*//')
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-synth.XXXXXX")
trap 'rm -rf "$work"' EXIT
"$OSS_CAD/bin/yosys" -q -p "read_verilog -defer -sv $top; hierarchy -top $mod; synth_ecp5 -top $mod -json $work/syn.json"
"$OSS_CAD/bin/nextpnr-ecp5" --85k --package CABGA381 --out-of-context --json "$work/syn.json" \
  --router router2 --freq 100 --timing-allow-fail >"$work/pnr.log" 2>&1 || { tail -5 "$work/pnr.log"; exit 1; }
grep 'Max frequency for clock' "$work/pnr.log" | tail -1
grep -E 'Total (LUT4s|DFFs)' "$work/pnr.log"
