#!/bin/sh
# Is the poller's Verilog (ursa/hwgen/board.ml, ursa-hwgen -poll) the poller
# of the proofs?  The text of the poller, taken from a unit, runs alone in
# Icarus Verilog with random inputs, and Rocq compares in every cycle: whether
# the CPU's read counts (UrsaPollNet.cpu_reads), what the wrapper gets
# (to_wrapper), what the CPU gets (UrsaBoardPoll.p_answer), and the next [on]
# (p_next).  [go] and the register of the CPU's response are the Verilog's.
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
{
  cat <<'V'
module tb;
	reg CLK = 0, RST_N = 0;
	reg s_arvalid = 0, s_rready = 0;
	reg[18:0] s_araddr = 0;
	reg[63:0] w_rvalid = 0, w_arready = 0, w_rdata = 0;
	wire s_arready, s_rvalid;
	wire[63:0] s_rdata;
V
  sed -n '/^	reg on, av, abusy;/,/^	assign s_rvalid = av/p' f.ursa/*_top.v
  cat <<'V'
	integer k, x;
	initial begin
		#1 CLK = 1; #1 CLK = 0; RST_N = 1;
		for (k = 0; k < CYCLES; k = k + 1) begin
			x = $urandom;
			s_arvalid = x[0] | x[1]; s_rready = x[2] | x[3]; s_araddr = x[4] | x[5] ? 19'd8 : {14'd0, x[7:6], 3'd0};
			w_rvalid = x[8]; w_rdata = x[10:9]; w_arready = !x[8] & x[11];
			// go: any, for a read that does not count
			#1 $write("(%0d, %0d, %0d, %0d, %0d, (%0d, %0d, %0d, %0d), (%0d, %0d, %0d, %0d, %0d), ",
				s_arvalid, s_rready, s_araddr[18:3], av, go, w_rvalid[0], w_rdata, w_arready[0], on, reads, c_arvalid, c_rready, c_aridx, taken);
			#1 CLK = 1; #1 CLK = 0;
			$write("%0d, %0d, %0d)\n", on, av, s_rdata);
		end
		$finish;
	end
endmodule
V
} | sed "s/CYCLES/${1:-20000}/" > tb.v
iverilog -g2012 -o tb.vvp tb.v
vvp tb.vvp | grep '^(' > trace
{
  cat <<'V'
Require Import Coqlib. Require Import UrsaAdapterFsm UrsaWrapperProof UrsaBoardPoll UrsaPollNet.
Import ListNotations. Local Open Scope Z_scope.
Definition b (z: Z) : bool := negb (Z.eqb z 0).
Definition same (x y: bool) : bool := Bool.eqb x y.
Definition ok (l: Z * Z * Z * Z * Z * (Z * Z * Z * Z) * (Z * Z * Z * Z * Z) * Z * Z * Z) : bool :=
  let '(arvalid, rready, idx, av, go, (rvalid, rdata, arready, on), (reads, c_arvalid, c_rready, c_aridx, taken), on2, av2, answer) := l in
  let q := mkpins false false false (b arvalid) (b rready) 0 in
  let p := mkp (b on) (b rvalid) rdata in
  let r := cpu_reads (b go) q idx (b av) (mkcregs (negb (b arready) && negb (b rvalid)) false 0 0) (mkfront false (b rvalid) rdata) p in
  let i := mkinputs false false false false false false 0 0 r idx in
  let w := to_wrapper q idx (b av) i p in
  same r (b reads) && same (UrsaWrapperProof.p_arvalid w) (b c_arvalid) && same (p_rready w) (b c_rready) && Z.eqb (i_aridx (inner p i)) c_aridx
  && same (p_on (p_next false 0 i p)) (b on2)
  && same (polled i && p_on p) (b taken)
  && (if b taken then b av2 && Z.eqb answer (p_answer p) else same (b av2) (b av && negb (b rready))).
Definition trace := [
V
  sed '$!s/$/;/' trace
  echo '].'
  echo 'Eval vm_compute in (length trace, length (filter (fun l => negb (ok l)) trace), length (filter (fun l => Z.eqb (snd l) 1) trace)).'
} > Poller.v
# shellcheck disable=SC2086
rocq c -q $flags ${POLLER_FLAGS:-} -w -all Poller.v > out 2>&1 || { cat out; echo FAIL; exit 1; }
echo "(cycles, cycles that differ, cycles in which s_rdata shows BUSY)"
cat out
grep -q ", 0%nat, \|, 0, " out || { echo FAIL; exit 1; }
