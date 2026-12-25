(** Ursa Major: the hardware meaning of the RISC-V operations (HWArch.v)
    agrees with CompCert's (Op.v). *)

Require Import Coqlib Zbits Maps AST Integers Floats Values Memory Globalenvs Op Registers RTL.
Require Import KIR RTLtoKIR RTLtoKIRproof UrsaCircuit HWDatapath.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Section DATAPATH.

Context `{P64: PTR64}.
Variable base: block -> Z.
Variable W: kreg -> nat.
Hypothesis W64: pseudo_64 W.
Variable st: kstate.

Notation enc := (encodes (penc base)).

(** The slice is taken from the 64-bit register directly. *)
Lemma i32_cast s r v: (0 < s <= 32)%nat -> enc v (st (KRpseudo r)) ->
  i32 W st (KEunop (KSExt 32) (KEunop (KSlice 0 s) (rd r))) (Val.sign_ext (Z.of_nat s) v).
Proof.
  intros S E. apply i32_intro. intros n RES. destruct v; try discriminate. inv RES. cbn in E.
  cbn [eval_kexpr]. rewrite (ev_rd W W64), E. cbn [eval_unop Z.of_nat]. rewrite Z.shiftr_0_r.
  f_equal. apply sext32. lia.
Qed.

Ltac hw_arch ::=
  first [ apply (i32_cast 8%nat); [lia | assumption] | apply (i32_cast 16%nat); [lia | assumption] ].

Theorem tr_condition_correct m (REAL: realizes base m) cond args k (rs: regset) b:
  tr_condition cond args = Some k ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_condition cond rs##args m = Some b ->
  snd (eval_kexpr W st k) = bit b.
Proof.
  intros TR ENC EV. eapply icond_elim; [|exact EV]. clear EV b.
  destruct cond; cbn [tr_condition] in TR;
  (destruct args as [|a1 [|a2 [|a3 args]]]; try discriminate);
  injection TR; clear TR; intro; subst k; cbn [eval_condition map];
  operands ENC; hw.
Qed.

Theorem tr_operation_correct m op args e (rs: regset) v:
  realizes base m ->
  tr_operation op args = Some e ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_operation empty_ge Vundef op rs##args m = Some v ->
  enc v (mask 64 (snd (eval_kexpr W st e))).
Proof.
  intros REAL TR ENC EV. apply fin_elim.
  destruct op; cbn [tr_operation] in TR; try discriminate;
  repeat (match type of TR with
          | match ?a with nil => _ | _ => _ end = _ => destruct a as [|? ?]
          | context [match tr_condition ?c ?l with _ => _ end] =>
              destruct (tr_condition c l) eqn:?
          | _ => arch_cases TR
          end; try discriminate).
  all: injection TR; clear TR; intro; subst e.
  all: cbn [eval_operation map] in EV.
  (* Ocmp, Osel *)
  all: try (match goal with H: tr_condition _ _ = Some _ |- _ =>
              injection EV; clear EV; intro; subst v;
              first [ apply fin_cmp | apply fin_sel;
                        [ | apply i64_rd; auto; apply ENC; cbn; auto
                          | apply i64_rd; auto; apply ENC; cbn; auto ] ];
              apply icond_intro; intros b E; eapply tr_condition_correct; eauto;
              intros; apply ENC; cbn; auto end; fail).
  all: operands ENC.
  all: try (eapply fin_shrx32; eauto; fail); try (eapply fin_shrx64; eauto; fail).
  all: injection EV; clear EV; intro; subst v.
  all: unfold op32, op32i, op64i; hw.
Qed.

(** An address, for the units that load and store themselves. *)
Lemma tr_addressing64_range a args ea:
  tr_addressing64 a args = Some ea -> mask 64 (snd (eval_kexpr W st ea)) = snd (eval_kexpr W st ea).
Proof.
  destruct a; cbn [tr_addressing64]; try discriminate;
  destruct args as [|a1 [|a2 [|]]]; try discriminate; intros E; inv E;
  unfold bin, rd, z64c;
  cbn [eval_kexpr eval_binop snd]; rewrite !W64; apply mask_mask.
Qed.

Lemma tr_addressing64_correct m a args ea (rs: regset) va:
  realizes base m ->
  tr_addressing64 a args = Some ea ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_addressing empty_ge Vundef a rs##args = Some va ->
  enc va (mask 64 (snd (eval_kexpr W st ea))).
Proof.
  intros REAL TA ENC EV.
  destruct a as [n|id o|o]; try discriminate.
  - destruct args as [|r [|]]; try discriminate. cbn in EV. inv EV.
    destruct (rs#r) as [| | | | |b o] eqn:V; try exact I.
    eapply tr_operation_correct with (op := Oaddlimm (Ptrofs.to_int64 n)) (rs := rs) (args := r :: nil) (m := m); eauto.
    cbn. rewrite V. cbn. assert (P: Archi.ptr64 = true) by reflexivity. rewrite ?P.
    rewrite (Ptrofs.of_int64_to_int64 P). reflexivity.
Qed.

End DATAPATH.
