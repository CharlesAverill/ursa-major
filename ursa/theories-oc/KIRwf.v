(** * Well-sized KIR designs

    KIR is explicitly sized, but its syntax does not force the operands of
    an operator to have matching widths, nor every register to exist in
    the hardware unit. Kôika's typed syntax does. [kd_wf] checks both
    statically: the widths of expressions ([kwidth]) agree wherever
    Kôika requires it, and every register the rule reads or writes is one
    of the unit's. The compiler refuses a hardware function whose design
    fails the check (HWStub.transl_stub). KIRtoKoika.v proves that a
    design that passes it converts to a well-typed Kôika rule.

    This file does not depend on Kôika: the compiler runs the check. *)

Require Import Coqlib.
Require Import KIR.

(** The width of an expression's value: [fst (eval_kexpr W st e)] for a
    well-sized [e], whatever the state [st]. *)
Fixpoint kwidth (W: kreg -> nat) (e: kexpr) : nat :=
  match e with
  | KEconst w _ => w
  | KEread r => W r
  | KEunop op e1 =>
      match op with
      | KNot => kwidth W e1
      | KSExt w' | KZExt w' => w'
      | KSlice _ wd => wd
      end
  | KEbinop op e1 e2 =>
      match op with
      | KAnd | KOr | KXor | KLsl | KLsr | KAsr | KPlus | KMinus | KMul => kwidth W e1
      | KMulFull | KConcat => (kwidth W e1 + kwidth W e2)%nat
      | KEq | KNe | KLt _ | KLe _ | KGt _ | KGe _ => 1%nat
      end
  | KEmux _ e1 _ => kwidth W e1
  | KEext _ _ _ => data_width
  end.

(** Operators whose operands must have the same width. *)
Definition same_width_op (op: kbinop) : bool :=
  match op with
  | KAnd | KOr | KXor | KPlus | KMinus | KMul
  | KEq | KNe | KLt _ | KLe _ | KGt _ | KGe _ => true
  | KLsl | KLsr | KAsr | KMulFull | KConcat => false
  end.

Section WF.

Variable W: kreg -> nat.
Variable mapped: kreg -> bool.

Fixpoint wf_kexpr (e: kexpr) : bool :=
  match e with
  | KEconst _ _ => true
  | KEread r => mapped r
  | KEunop _ e1 => wf_kexpr e1
  | KEbinop op e1 e2 =>
      wf_kexpr e1 && wf_kexpr e2 &&
      (if same_width_op op then Nat.eqb (kwidth W e2) (kwidth W e1) else true)
  | KEmux c e1 e2 =>
      wf_kexpr c && wf_kexpr e1 && wf_kexpr e2 && Nat.eqb (kwidth W e2) (kwidth W e1)
  | KEext _ e1 e2 =>
      wf_kexpr e1 && wf_kexpr e2 && Nat.eqb (kwidth W e1) data_width && Nat.eqb (kwidth W e2) data_width
  end.

Fixpoint wf_kaction (a: kaction) : bool :=
  match a with
  | KAskip => true
  | KAwrite r e => mapped r && wf_kexpr e
  | KAseq a1 a2 => wf_kaction a1 && wf_kaction a2
  | KAif c a1 a2 => wf_kexpr c && wf_kaction a1 && wf_kaction a2
  end.

End WF.

(** The registers of a design's unit: the four control registers and the
    pseudo-registers in [kd_regs]. *)
Definition kd_mapped (d: kdesign) (r: kreg) : bool :=
  match r with
  | KRpseudo p => existsb (Pos.eqb p) (kd_regs d)
  | KRext _ _ _ => false
  | _ => true
  end.

Definition kd_wf (d: kdesign) : bool :=
  wf_kaction (kreg_width d) (kd_mapped d) (kd_rule d).
