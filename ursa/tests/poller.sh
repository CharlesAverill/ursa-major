#!/bin/sh
# Is the poller's Verilog the machine of the proofs?  It is the netlist of
# UrsaPoller.poller_design, which is proved to be that machine (poller_ok), but
# Kôika's printer and the ports that board.ml makes are trusted, so this
# is tested: the module NAME_poll of a unit runs alone in Icarus Verilog with
# random inputs, and Rocq compares its registers and outputs in every cycle with
# UrsaPoller.g_next and g_out.
#
# usage: poller.sh [cycles, default 20000]
#   needs iverilog; skipped without it.  env: as board.sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
command -v iverilog >/dev/null || { echo "poller.sh: no iverilog, skipped"; exit 0; }
dist=$root/_build/default/dist
CCOMP=${CCOMP:-$dist/bin/ccomp} STDLIB=${STDLIB:-$dist/lib/compcert}
export URSA_HWGEN=${URSA_HWGEN:-$dist/bin/ursa-hwgen}
THEORIES=${THEORIES:-$root/_build/ursa-compcertoc/ursa/theories-oc}
flags=$(grep '^-[RQ]' "$THEORIES/_CoqProject" | awk -v d="$THEORIES" '{ if (substr($2,1,1) != "/") $2 = d "/" $2; print }' | tr '\n' ' ')
work=$(mktemp -d "${TMPDIR:-/tmp}/ursa-poller.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
echo '__attribute((hardware)) int f(int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; } int main(void) { return 0; }' > f.c
URSA_POLL=1 "$CCOMP" -stdlib "$STDLIB" -fhw-fast f.c -o f
v=$(ls f.ursa/*_top.v)
sed -n '/^module .*_poll(/,/^endmodule/p' "$v" | sed 's/^module .*_poll(/module poll(/' > poll.v
grep -q o_100037 poll.v
{
  cat <<'V'
module tb;
	reg CLK = 0, RST_N = 0;
	reg[63:0] i0 = 0, i1 = 0, i2 = 0, i3 = 0, i4 = 0, i5 = 0;
	wire[63:0] o0, o1, o2, o3, o4, o5;
	poll p(.CLK(CLK), .RST_N(RST_N), .i_100000(i0), .i_100001(i1), .i_100002(i2), .i_100003(i3), .i_100004(i4), .i_100005(i5),
		.o_100032(o0), .o_100033(o1), .o_100034(o2), .o_100035(o3), .o_100036(o4), .o_100037(o5));
	integer k, x, held;
	initial begin
		#1 CLK = 1; #1 CLK = 0; RST_N = 1; held = 0;
		for (k = 0; k < CYCLES; k = k + 1) begin
			x = $urandom;
			// now and then a read of the status that waits for long
			if (held > 0) held = held - 1; else if (x[27:20] == 0) held = 60;
			i0 = held > 0 | x[0] | x[1]; i2 = x[2] | x[3]; i1 = held > 0 | x[4] | x[5] ? 1 : x[7:6];
			i3 = held > 0 ? 0 : x[8]; i4 = x[10:9]; i5 = !i3[0] & x[11];
			#1 $write("((%0d, %0d, %0d, %0d, %0d, %0d), (%0d, %0d, %0d, %0d), [%0d; %0d; %0d; %0d; %0d; %0d], ",
				i0, i1, i2, i3, i4, i5, p.x1, p.x2, p.x3, p.x4, o0, o1, o2, o3, o4, o5);
			#1 CLK = 1; #1 CLK = 0;
			$write("(%0d, %0d, %0d, %0d))\n", p.x1, p.x2, p.x3, p.x4);
		end
		$finish;
	end
endmodule
V
} | sed "s/CYCLES/${1:-20000}/" > tb.v
iverilog -g2012 -o tb.vvp tb.v poll.v
vvp tb.vvp | grep '^(' > trace
{
  cat <<'V'
Require Import Coqlib. Require Import UrsaAdapterFsm UrsaPoller.
Import ListNotations. Local Open Scope Z_scope.
Definition b (z: Z) : bool := negb (Z.eqb z 0).
Definition regs (r: Z * Z * Z * Z) : pregs := let '(on, av, abusy, count) := r in mkpregs (b on) (b av) (b abusy) count.
Definition nums (g: pregs) : Z * Z * Z * Z := (b2z (g_on g), b2z (g_av g), b2z (g_abusy g), g_count g).
Definition same (x y: Z * Z * Z * Z) : bool := if (ltac:(repeat decide equality): {x = y} + {x <> y}) then true else false.
Definition ok (l: (Z * Z * Z * Z * Z * Z) * (Z * Z * Z * Z) * list Z * (Z * Z * Z * Z)) : bool :=
  let '((arvalid, aridx, rready, rvalid, rdata, arready), r, out, r2) := l in
  let q := mkpins_in (b arvalid) aridx (b rready) (b rvalid) rdata (b arready) in
  forallb (fun p => Z.eqb (fst p) (snd p)) (combine out (g_out q (regs r))) && Nat.eqb (length out) 6 && same (nums (g_next q (regs r))) r2.
Definition trace := [
V
  sed '$!s/$/;/' trace
  echo '].'
  echo 'Definition first := match trace with (_, r, _, _) :: _ => same r (nums pregs0) | _ => false end.'
  echo 'Eval vm_compute in (length trace, (length (filter (fun l => negb (ok l)) trace) + if first then 0 else 1)%nat, length (filter (fun l => let '"'(_, (_, _, _, n), _, _)"' := l in Z.eqb n grace) trace)).'
} > Poller.v
# shellcheck disable=SC2086
rocq c -q $flags ${POLLER_FLAGS:-} -w -all Poller.v > out 2>&1 || { cat out; echo FAIL; exit 1; }
echo "(cycles, cycles that differ, cycles in which a read has waited for [grace])"
cat out
grep -q ", 0%nat, \|, 0, " out || { echo FAIL; exit 1; }
