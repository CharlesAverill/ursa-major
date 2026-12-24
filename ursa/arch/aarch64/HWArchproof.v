(** Ursa Major: the hardware meaning of the AArch64 operations (HWArch.v)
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

(** ** Shifted and extended operands *)

Lemma i32_sh s (a: amount32) e v: i32 W st e v -> i32 W st (sh32 s a e) (eval_shift s v a).
Proof.
  destruct s; cbn [sh32 eval_shift]; intros; try hw.
  apply i32_ror; auto. apply a32_range.
Qed.

Lemma i64_sh s (a: amount64) e v: i64 base W st e v -> i64 base W st (sh64 s a e) (eval_shiftl s v a).
Proof.
  destruct s; cbn [sh64 eval_shiftl]; intros; try hw.
  apply i64_ror; auto. apply a64_range.
Qed.

Lemma i64_ext x (a: amount64) r v: enc v (st (KRpseudo r)) ->
  i64 base W st (ext64 x a (rd r)) (eval_extend x v a).
Proof. unfold ext64, eval_extend. destruct x; cbn match; intros; hw. Qed.

Lemma width_ok_spec w s: width_ok w s = true -> 0 < s <= w.
Proof. unfold width_ok. intros H. apply andb_prop in H. destruct H. lia. Qed.

Lemma i32_zx s e v: width_ok 32 s = true -> i32 W st e v -> i32 W st (zext 32 s e) (Val.zero_ext s v).
Proof. intros H; apply i32_zext. apply width_ok_spec; auto. Qed.
Lemma i32_sx s e v: width_ok 32 s = true -> i32 W st e v -> i32 W st (sext 32 s e) (Val.sign_ext s v).
Proof. intros H; apply i32_sext. apply width_ok_spec; auto. Qed.
Lemma i64_zx s e v: width_ok 64 s = true -> i64 base W st e v -> i64 base W st (zext 64 s e) (Val.zero_ext_l s v).
Proof. intros H; apply i64_zext. apply width_ok_spec; auto. Qed.
Lemma i64_sx s e v: width_ok 64 s = true -> i64 base W st e v -> i64 base W st (sext 64 s e) (Val.sign_ext_l s v).
Proof. intros H; apply i64_sext. apply width_ok_spec; auto. Qed.

(** Shifted operands are integers, or undefined. *)
Lemma eval_shift_int s v a: res32 (eval_shift s v a).
Proof. destruct s; cbn; destruct v; cbn; try exact I; rewrite a32_range; exact I. Qed.

Ltac shift_res :=
  match goal with |- context [eval_shift ?s ?v ?a] =>
    let R := fresh in
    pose proof (eval_shift_int s v a) as R; destruct (eval_shift s v a); try contradiction; clear R
  end; solve_res32.

Ltac hw_arch ::=
  first [ apply fin_z64; [hw | shift_res]
        | match goal with
          | |- icond _ _ (bin KEq ?a ?b) _ => change (bin KEq a b) with (tr_cmp true Ceq a b)
          | |- icond _ _ (bin KNe ?a ?b) _ => change (bin KNe a b) with (tr_cmp true Cne a b)
          end; hw
        | apply i32_sh; hw | apply i64_sh; hw | apply i64_ext; assumption
        | apply i32_zx; [assumption | hw] | apply i32_sx; [assumption | hw]
        | apply i64_zx; [assumption | hw] | apply i64_sx; [assumption | hw] ].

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
  all: hw.
Qed.

(** An address, for the units that load and store themselves. *)
Lemma tr_addressing64_range a args ea:
  tr_addressing64 a args = Some ea -> mask 64 (snd (eval_kexpr W st ea)) = snd (eval_kexpr W st ea).
Proof.
  destruct a; cbn [tr_addressing64]; try discriminate;
  destruct args as [|a1 [|a2 [|]]]; try discriminate; intros E; inv E;
  unfold ext64, bin, rd, c32, c64;
  try match goal with x: extension |- _ => destruct x end;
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
  destruct a as [n| |s|x s|id o|o]; try discriminate.
  - eapply tr_operation_correct with (op := Oaddlimm n); eauto.
  - eapply tr_operation_correct with (op := Oaddl); eauto.
  - eapply tr_operation_correct with (op := Oaddlshift Slsl s); eauto.
  - eapply tr_operation_correct with (op := Oaddlext x s); eauto.
Qed.

End DATAPATH.
