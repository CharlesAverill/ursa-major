(** Ursa Major: addresses and constants in the operations of RISC-V
    (HWArch.v), and the operations of its FPU codes, for the proofs of
    HWAddrproof.v, HWSchedproof1.v, HWUnrollproof.v and UrsaAdapterRef.v. *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs.
Require Import Op Registers RTL.
Require Import HWArch HWSchedCheck HWSchedproof0.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

(** ** Constants ([HWKnown]) *)

Lemma cop_ok op vl v ge sp m: cop op vl = Some v -> eval_operation ge sp op vl m = Some v.
Proof. destruct op; cbn; try discriminate; auto. Qed.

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
  | 19 => Onegf | 20 => Oabsf | 21 => Onegfs | 22 => Oabsfs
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
  do 2 f_equal. apply Ptrofs.repr_unsigned.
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

Lemma pval_addl b o n: Val.addl (HWSchedproof0.pval ge sp b o) (Vlong n) = HWSchedproof0.pval ge sp b (o + Int64.unsigned n).
Proof. rewrite <- pval_add. rewrite Int64.repr_unsigned. auto. Qed.

(** An addressing mode adds an offset to a pointer only. *)
Lemma offset_addl v o: v = Vundef \/ (exists b i, v = Vptr b i) ->
  Val.offset_ptr v o = Val.addl v (Vlong (Int64.repr (Ptrofs.unsigned o))).
Proof.
  intros [->|(b & i & ->)]; [reflexivity|]. cbn. assert (P64: Archi.ptr64 = true) by reflexivity. rewrite ?P64.
  do 2 f_equal. symmetry. apply (Ptrofs.of_int64_to_int64 P64).
Qed.

Lemma pval_offset b o n: Val.offset_ptr (HWSchedproof0.pval ge sp b o) n = HWSchedproof0.pval ge sp b (o + Ptrofs.unsigned n).
Proof.
  rewrite offset_addl; [apply pval_add|].
  destruct (pval_cases ge sp b o) as [->|(blk & o' & -> & _)]; eauto.
Qed.

Lemma pok_offset b v n: pok (b, None) v -> pok (b, None) (Val.offset_ptr v n).
Proof.
  intros P. rewrite offset_addl; [apply pok_addl; exact P|]. destruct P as [->|(blk & o & -> & _)]; eauto.
Qed.

Lemma resolve_ok k rs a args p v:
  holds k rs -> resolve k a args = Some p -> eval_addressing ge sp a rs##args = Some v -> pok p v.
Proof.
  intros K R E. destruct a; cbn in R; try discriminate.
  - (* Aindexed *)
    destruct args as [|r [|]]; try discriminate. cbn in E. inv E.
    destruct (k!r) as [[b [o|]]|] eqn:F; inv R; specialize (K _ _ F).
    + cbn in K |- *. rewrite K. apply pval_offset.
    + apply pok_offset; auto.
  - (* Aglobal *)
    destruct args; inv R. cbn in E. inv E. cbn. rewrite Ptrofs.repr_unsigned. auto.
  - (* Ainstack *)
    destruct args; inv R. cbn in E. inv E. cbn. rewrite Ptrofs.repr_unsigned. auto.
Qed.

(** The part of an address apart from its offset. *)
Definition acore (a: addressing) (vl: list val) : option val :=
  match a, vl with
  | Aindexed _, v1 :: nil => Some v1
  | _, _ => None
  end.

(** Said of pointers only: an offset to an integer is undefined. *)
Lemma acore_ok a o a0 vl blk y:
  aoffset a = Some (o, a0) -> eval_addressing ge sp a vl = Some (Vptr blk y) ->
  exists x, acore a0 vl = Some x /\ Vptr blk y = Val.addl x (Vlong (Int64.repr o)).
Proof.
  destruct a; cbn; intros A E; inv A; cbn;
  destruct vl as [|v1 [|]]; try discriminate; injection E; clear E; intros E.
  exists v1. split; [reflexivity|]. destruct v1; try discriminate E.
  rewrite <- E. apply offset_addl. eauto.
Qed.

(** What the analysis says of the result of an operation that computes an
    address.  The operation and the addressing mode agree on pointers only:
    the operation adds integers too. *)
Lemma resolve_op_ok k rs op a args m p v:
  holds k rs -> op_addr op = Some a -> resolve k a args = Some p ->
  eval_operation ge sp op rs##args m = Some v -> pok p v.
Proof.
  intros K OA R E. destruct op; try discriminate; cbn [op_addr] in OA; injection OA; intros <-;
    try (eapply resolve_ok; [exact K | exact R | exact E]).
  destruct args as [|r [|]]; try discriminate. cbn in R, E. inv E.
  destruct (k!r) as [[b [o|]]|] eqn:F; inv R; specialize (K _ _ F).
  - cbn in K |- *. rewrite K, pval_addl. do 2 f_equal.
    symmetry. unfold Ptrofs.of_int64. rewrite Ptrofs.unsigned_repr_eq. apply Z.mod_small. apply Int64.unsigned_range.
  - apply pok_addl; auto.
Qed.

End RUN.
