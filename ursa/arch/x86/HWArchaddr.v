(** Ursa Major: addresses and constants in the operations of x86
    (HWArch.v), and the operations of its FPU codes, for the proofs of
    HWAddrproof.v, HWSchedproof1.v, HWUnrollproof.v and UrsaAdapterRef.v. *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs.
Require Import Op Registers RTL.
Require Import HWArch HWSchedCheck HWSchedproof0.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

(** ** Constants ([HWKnown]) *)

Lemma cop_ok op vl v ge sp m: cop op vl = Some v -> eval_operation ge sp op vl m = Some v.
Proof.
  assert (A32: forall a, caddr32 a vl = Some v -> eval_addressing32 ge sp a vl = Some v).
  { intros a. destruct a; cbn; try discriminate; auto. }
  assert (A64: forall a, caddr64 a vl = Some v -> eval_addressing64 ge sp a vl = Some v).
  { intros a. destruct a; cbn; try discriminate; auto. }
  destruct op; cbn; try discriminate; auto.
Qed.

(** ** Floating point ([HWArch.fpu_op]) *)

Definition cmp_of (n: Z) : comparison :=
  match n with 0 => Ceq | 1 => Cne | 2 => Clt | 3 => Cle | 4 => Cgt | _ => Cge end.

(** The operation of a code ([HWArch.fpu_op]). *)
Definition fpu_decode (code: Z) : operation :=
  match code with
  | 1 => Oaddf | 2 => Osubf | 3 => Omulf | 4 => Odivf
  | 5 => Oaddfs | 6 => Osubfs | 7 => Omulfs | 8 => Odivfs
  | 9 => Osingleoffloat | 10 => Ofloatofsingle
  | 11 => Ointoffloat | 12 => Ofloatofint | 13 => Ointofsingle | 14 => Osingleofint
  | 15 => Olongoffloat | 16 => Ofloatoflong | 17 => Olongofsingle | 18 => Osingleoflong
  | 19 => Onegf | 20 => Oabsf | 21 => Onegfs | 22 => Oabsfs | 23 => Omaxf | 24 => Ominf
  | _ => if zlt code 40 then Ocmp (Ccompf (cmp_of (code - 32)))
         else if zlt code 48 then Ocmp (Cnotcompf (cmp_of (code - 40)))
         else if zlt code 56 then Ocmp (Ccompfs (cmp_of (code - 48)))
         else Ocmp (Cnotcompfs (cmp_of (code - 56)))
  end.

(** ** A base address and an offset ([HWAddr]) *)

Lemma eval_oaddr_plus ge sp b ofs m:
  eval_operation ge sp (Oaddr_plus (to_off (Ptrofs.unsigned ofs))) (Vptr b Ptrofs.zero :: nil) m = Some (Vptr b ofs).
Proof.
  cbn. assert (P64: Archi.ptr64 = true) by reflexivity. rewrite ?P64. rewrite ?Ptrofs.add_zero_l.
  do 2 f_equal. apply Ptrofs.of_int64_to_int64. auto.
Qed.

Lemma eval_aplus ge sp b ofs:
  eval_addressing ge sp (Aplus (to_aoff (Ptrofs.unsigned ofs))) (Vptr b Ptrofs.zero :: nil) = Some (Vptr b ofs).
Proof.
  unfold eval_addressing. cbn. assert (P64: Archi.ptr64 = true) by reflexivity. rewrite ?P64. rewrite ?Ptrofs.add_zero_l.
  do 2 f_equal. apply Ptrofs.of_int64_to_int64. auto.
Qed.

Lemma eval_oaddr_plus_undef ge sp c m: eval_operation ge sp (Oaddr_plus c) (Vundef :: nil) m = Some Vundef.
Proof. reflexivity. Qed.

Lemma eval_aplus_undef ge sp c: eval_addressing ge sp (Aplus c) (Vundef :: nil) = Some Vundef.
Proof. reflexivity. Qed.

(** ** Address facts ([HWSchedCheck]) *)

Section RUN.

Variable ge: Genv.symtbl.
Variable sp: val.

Notation pok := (pok ge sp).
Notation holds := (holds ge sp).

Lemma eval64 a vl: eval_addressing ge sp a vl = eval_addressing64 ge sp a vl.
Proof. unfold eval_addressing. change Archi.ptr64 with true. auto. Qed.

Lemma resolve_ok k rs a args p v:
  holds k rs -> resolve k a args = Some p -> eval_addressing ge sp a rs##args = Some v -> pok p v.
Proof.
  rewrite eval64. intros K R E. destruct a; cbn in R; try discriminate.
  - (* Aindexed *)
    destruct args as [|r [|]]; try discriminate. cbn in E. inv E.
    destruct (k!r) as [[b [o|]]|] eqn:F; inv R; specialize (K _ _ F).
    + cbn in K |- *. rewrite K. apply pval_add.
    + apply pok_addl; auto.
  - (* Aindexed2 *)
    destruct args as [|r1 [|r2 [|]]]; try discriminate. cbn in E. inv E.
    destruct (k!r1) as [[b o]|] eqn:F1.
    + inv R. apply pok_addl, pok_addl. eapply pok_none; eauto.
    + destruct (k!r2) as [[b o]|] eqn:F2; inv R. apply pok_addl.
      rewrite Val.addl_commut. apply pok_addl. eapply pok_none; eauto.
  - (* Aindexed2scaled *)
    destruct args as [|r1 [|r2 [|]]]; try discriminate. cbn in E. inv E.
    destruct (k!r1) as [[b o]|] eqn:F1; inv R. apply pok_addl. eapply pok_none; eauto.
  - (* Aglobal *)
    destruct args; inv R. cbn in E. inv E. cbn. rewrite Ptrofs.repr_unsigned. auto.
  - (* Ainstack *)
    destruct args; inv R. cbn in E. inv E. cbn. rewrite Ptrofs.repr_unsigned. auto.
Qed.

(** The part of an address apart from its offset. *)
Definition acore (a: addressing) (vl: list val) : option val :=
  match a, vl with
  | Aindexed _, v1 :: nil => Some v1
  | Aindexed2 _, v1 :: v2 :: nil => Some (Val.addl v1 v2)
  | Ascaled sc _, v1 :: nil => Some (Val.mull v1 (Vlong (Int64.repr sc)))
  | Aindexed2scaled sc _, v1 :: v2 :: nil => Some (Val.addl v1 (Val.mull v2 (Vlong (Int64.repr sc))))
  | _, _ => None
  end.

Lemma acore_ok a o a0 vl blk y:
  aoffset a = Some (o, a0) -> eval_addressing ge sp a vl = Some (Vptr blk y) ->
  exists x, acore a0 vl = Some x /\ Vptr blk y = Val.addl x (Vlong (Int64.repr o)).
Proof.
  rewrite eval64. generalize (Vptr blk y) as v. intros v. destruct a; cbn; intros A E; inv A; cbn;
  destruct vl as [|v1 [|v2 [|]]]; inv E; eauto.
  eexists; split; eauto. rewrite Val.addl_assoc. auto.
Qed.

(** The operations that compute an address. *)
Lemma op_addr_ok op a vl m:
  op_addr op = Some a -> eval_operation ge sp op vl m = eval_addressing ge sp a vl.
Proof.
  destruct op; try discriminate. intros E. injection E; intros <-. rewrite eval64. reflexivity.
Qed.

(** What the analysis says of the result of an operation that computes an
    address. *)
Lemma resolve_op_ok k rs op a args m p v:
  holds k rs -> op_addr op = Some a -> resolve k a args = Some p ->
  eval_operation ge sp op rs##args m = Some v -> pok p v.
Proof.
  intros K OA R E. rewrite (op_addr_ok op a rs##args m OA) in E. eapply resolve_ok; eauto.
Qed.

End RUN.
