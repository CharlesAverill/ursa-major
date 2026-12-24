(** * Ursa Major: the requests of a circuit

    The requests ([KIR.KEext]) that the gates of a unit compute, and what
    the adapter's state machine needs of them ([reqs_ok]).  ursa-hwgen
    checks it of every design; this file is small for that reason. *)

Require Import Coqlib List.
Require Import KIR KIRwf KIRopt UrsaBusPort UrsaBusNet.
Import ListNotations.
Local Open Scope Z_scope.

(** The requests that a rule makes: code and operands.  In the netlist, all
    of them are computed in every cycle; those of the actions that are not
    taken have operand 0. *)
Fixpoint exts_e (e: kexpr) : list (Z * kexpr * kexpr) :=
  match e with
  | KEconst _ _ | KEread _ => nil
  | KEunop _ e1 => exts_e e1
  | KEbinop _ e1 e2 => exts_e e1 ++ exts_e e2
  | KEmux c e1 e2 => exts_e c ++ exts_e e1 ++ exts_e e2
  | KEext f e1 e2 => (f, e1, e2) :: exts_e e1 ++ exts_e e2
  end.

Fixpoint exts_a (a: kaction) : list (Z * kexpr * kexpr) :=
  match a with
  | KAskip => nil
  | KAwrite _ e => exts_e e
  | KAseq a1 a2 => exts_a a1 ++ exts_a a2
  | KAif c a1 a2 => exts_e c ++ exts_a a1 ++ exts_a a2
  end.

Section DESIGN.

Variable d: kdesign.
Notation W := (kreg_width d).

(** The gates of the unit with its port compute these. *)
Definition gates : list (Z * kexpr * kexpr) := exts_a (orule W (kd_rule (bus_design d))).

(** A load is of 1, 2, 4 or 8 bytes, and its address is computed from
    registers of the unit, not from the answer to another request:
    [HWFast.fitx] makes requests like this.  (The adapter does not look
    again at the address of a load that it has answered.  It does so for
    the operands of floating-point operations, codes under 256.) *)
Definition req_ok (q: Z * kexpr * kexpr) : bool :=
  let '(f, e1, _) := q in
  negb (free_code f) || Z.ltb f 256 ||
  existsb (Z.eqb f) [257; 258; 260; 264] && wf_kexpr W (kd_mapped d) e1 && negb (hasext e1) && Nat.eqb (kwidth W e1) 64.
Definition reqs_ok : bool := forallb req_ok gates.

(** No floating-point operations. *)
Definition no_fpu : bool := forallb (fun q => Z.leb 256 (fst (fst q))) gates.

(** The registers that the CPU uses have an index that the board's wrapper
    can decode: 16 bits (board.ml). *)
Definition port_ok : bool := forallb (fun p => Z.ltb (16 + Zpos p) (2 ^ 16)) (kd_port d).

End DESIGN.
