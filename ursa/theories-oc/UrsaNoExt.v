(** * Ursa Major: units that ask the adapter for nothing

    The default units make no requests.  Their clock cycle does not depend
    on the adapter, so not on the memory either ([ncyc_noext]): it is a
    function of the unit's registers. *)

From Stdlib Require Import ZArith Lia List Bool FunctionalExtensionality.
From Koika Require Import Vect TypedSyntax TypedSemantics Logs Environments IndexUtils.
From compcert Require Import Coqlib.
From compcert.ursa Require Import KIR KIRwf KIRopt KIRtoKoika KoikaUnit UrsaNetlist.

Fixpoint noext (a: kaction) : bool :=
  match a with
  | KAskip => true
  | KAwrite _ e => negb (hasext e)
  | KAseq a1 a2 => noext a1 && noext a2
  | KAif c a1 a2 => negb (hasext c) && noext a1 && noext a2
  end.

(** ** The rule of the circuit makes no requests either *)

Lemma omul_noext W e: hasext e = false -> hasext (omul W e) = false.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [hasext omul]; intros H; auto; try discriminate.
  - apply orb_false_iff in H as [H1 H2]. specialize (IH1 H1). specialize (IH2 H2).
    destruct op; cbn [hasext]; rewrite ?IH1, ?IH2; auto.
    destruct (Nat.eqb _ 64); unfold mul64, lo32, hi32; cbn [hasext]; rewrite ?IH1, ?IH2; reflexivity.
  - apply orb_false_iff in H as [H H2]. apply orb_false_iff in H as [H1 H3].
    rewrite IHc, IH1, IH2; auto.
Qed.

Section RULE.

Variable W: kreg -> nat.

Lemma gand_noext g c b: hasext g = false -> hasext (gand W g c b) = false.
Proof.
  intros G. unfold gand. destruct (hasext c) eqn:C; [exact G|].
  cbn [hasext]. rewrite G. destruct b; cbn [hasext]; rewrite C; reflexivity.
Qed.

Lemma gexp_noext e: forall g, hasext e = false -> hasext (gexp W g e) = false.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [hasext gexp]; intros g H; auto; try discriminate.
  - apply orb_false_iff in H as [H1 H2]. rewrite IH1, IH2; auto.
  - apply orb_false_iff in H as [H H2]. apply orb_false_iff in H as [H1 H3]. rewrite IHc, IH1, IH2; auto.
Qed.

Lemma oact_noext a: noext a = true -> noext (oact W a) = true.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [noext oact]; intros H; auto;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X as [? ?] end;
    repeat match goal with X: negb _ = true |- _ => apply negb_true_iff in X end.
  - rewrite omul_noext; auto.
  - rewrite IH1, IH2; auto.
  - rewrite omul_noext, IH1, IH2; auto.
Qed.

Lemma gact_noext a: forall g, noext a = true -> noext (gact W g a) = true.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [noext gact]; intros g H; auto;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X as [? ?] end;
    repeat match goal with X: negb _ = true |- _ => apply negb_true_iff in X end.
  - rewrite gexp_noext; auto.
  - rewrite IH1, IH2; auto.
  - rewrite gexp_noext, IH1, IH2; auto.
Qed.

Lemma orule_noext a: noext a = true -> noext (orule W a) = true.
Proof. intros H. apply gact_noext. apply oact_noext. exact H. Qed.

End RULE.

(** ** Its interpretation does not look at the external functions *)

Section INTERP.

Variable n: nat.
Variable rmap: kreg -> option (Vect.index n).
Variable rw: Vect.index n -> nat.
Variables xt1 xt2: Z -> Z -> Z -> Z.
Notation tact := (action unit string unit (R n rw) Sigma nil).
Variable env: env_t (REnv n) (R n rw).
Notation ia1 G L l a := (interp_action env (sigma xt1) G L l a).
Notation ia2 G L l a := (interp_action env (sigma xt2) G L l a).

Definition same_i {t} (a: tact t) : Prop := forall G L l, ia1 G L l a = ia2 G L l a.

Lemma bind_ext {A B} (x y: option A) (f g: A -> option B): x = y -> (forall a, f a = g a) -> opt_bind x f = opt_bind y g.
Proof. intros -> E. destruct y; cbn; auto. Qed.

Lemma si_binop fn (x: tact (arg1Sig (PrimSignatures.Sigma2 fn))) (y: tact (arg2Sig (PrimSignatures.Sigma2 fn))):
  same_i x -> same_i y -> same_i (Binop fn x y).
Proof.
  intros X Y G L l. rewrite !ia_binop. apply bind_ext; [apply X|]. intros [[l1 v1] G1].
  apply bind_ext; [apply Y|]. intros [[l2 v2] G2]. reflexivity.
Qed.

Lemma si_unop fn (x: tact (arg1Sig (PrimSignatures.Sigma1 fn))): same_i x -> same_i (Unop fn x).
Proof. intros X G L l. rewrite !ia_unop. apply bind_ext; [apply X|]. intros [[l1 v1] G1]. reflexivity. Qed.

Lemma si_if {t} c (x y: tact t): same_i c -> same_i x -> same_i y -> same_i (If c x y).
Proof.
  intros C X Y G L l. rewrite !ia_if. apply bind_ext; [apply C|]. intros [[l1 v1] G1]. destruct (Bits.single v1); [apply X | apply Y].
Qed.

Lemma si_const {t} (c: type_denote t): same_i (Const c).
Proof. intros G L l. reflexivity. Qed.

Lemma si_read i: same_i (Read P0 i).
Proof. intros G L l. reflexivity. Qed.

Lemma si_seq {t} (x: tact unit_t) (y: tact t): same_i x -> same_i y -> same_i (Seq x y).
Proof. intros X Y G L l. rewrite !ia_seq. apply bind_ext; [apply X|]. intros [[l1 v1] G1]. apply Y. Qed.

Lemma si_write i (x: tact (R n rw i)): same_i x -> same_i (Write P0 i x).
Proof. intros X G L l. rewrite !ia_write. apply bind_ext; [apply X|]. intros [[l1 v1] G1]. reflexivity. Qed.

Lemma si_cast w w' (E: w = w') (a: tact (bits_t w)): same_i a -> same_i (eq_rect w (fun w => tact (bits_t w)) a w' E).
Proof. destruct E. auto. Qed.

Definition same_k (x: kexp n rw) : Prop := same_i (projT2 x).

Lemma si_truthy {w} (a: tact (bits_t w)): same_i a -> same_i (truthy n rw a).
Proof. intros A. unfold truthy. apply (si_binop (PrimTyped.Bits2 (PrimTyped.EqBits w true))); [exact A | apply si_const]. Qed.

Lemma si_same {w} (op: tact (bits_t w) -> tact (bits_t w) -> kexp n rw) a y x:
  (forall b, same_i b -> same_k (op a b)) -> same_k y -> same n rw op a y = Some x -> same_k x.
Proof.
  intros OP Y. unfold same. destruct y as [w2 b]. unfold cast. destruct (Nat.eq_dec w2 w) as [E|]; [|discriminate].
  intros X. inv X. apply OP. apply si_cast. exact Y.
Qed.

Ltac si := repeat first
  [ assumption | apply si_const
  | match goal with
    | |- same_i (Unop ?f ?x) => refine (si_unop f x _)
    | |- same_i (Binop ?f ?x ?y) => refine (si_binop f x y _ _)
    end ].

Lemma conv_same e: forall x, hasext e = false -> conv n rmap rw e = Some x -> same_k x.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [conv hasext]; intros x H C; try discriminate.
  - inv C. apply si_const.
  - destruct (rmap r); inv C. apply si_read.
  - destruct (conv n rmap rw e1) as [[w a]|] eqn:C1; inv C. specialize (IH1 _ H eq_refl). unfold same_k in *. cbn [projT2] in *.
    destruct op; cbn [conv_unop projT2]; si.
  - apply orb_false_iff in H as [H1 H2].
    destruct (conv n rmap rw e1) as [[w a]|] eqn:C1; [|discriminate]. destruct (conv n rmap rw e2) as [y|] eqn:C2; [|discriminate].
    specialize (IH1 _ H1 eq_refl). specialize (IH2 _ H2 eq_refl). unfold same_k in IH1. cbn [projT2] in IH1.
    destruct op; cbn [conv_binop] in C;
      try (eapply si_same; [| exact IH2 | exact C]; intros b B; unfold same_k, cmp; cbn [projT2]; si; fail);
      destruct y as [w2 b]; inv C; unfold same_k in *; cbn [projT2] in *; si.
  - apply orb_false_iff in H as [H H2]. apply orb_false_iff in H as [Hc H1].
    destruct (conv n rmap rw c) as [[wc ac]|] eqn:C0; [|discriminate]. destruct (conv n rmap rw e1) as [[w a1]|] eqn:C1; [|discriminate].
    destruct (conv n rmap rw e2) as [[w2 a2]|] eqn:C2; [|discriminate]. unfold cast in C.
    destruct (Nat.eq_dec w2 w) as [E|]; [|discriminate]. inv C.
    specialize (IHc _ Hc eq_refl). specialize (IH1 _ H1 eq_refl). specialize (IH2 _ H2 eq_refl). unfold same_k in *. cbn [projT2] in *.
    apply si_if; auto. apply si_truthy. exact IHc.
Qed.

Lemma conva_same a: forall b, noext a = true -> conva n rmap rw a = Some b -> same_i b.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [conva noext]; intros b H C;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X as [? ?] end;
    repeat match goal with X: negb _ = true |- _ => apply negb_true_iff in X end.
  - inv C. apply si_const.
  - destruct (rmap r) as [i|]; [|discriminate]. destruct (conv n rmap rw e) as [[w x]|] eqn:E; inv C.
    apply si_write. pose proof (conv_same _ _ H E) as X. unfold same_k in X. cbn [projT2] in X. si.
  - destruct (conva n rmap rw a1) as [b1|] eqn:C1; [|discriminate]. destruct (conva n rmap rw a2) as [b2|] eqn:C2; inv C. apply si_seq; auto.
  - destruct (conv n rmap rw c) as [[wc ac]|] eqn:C0; [|discriminate]. destruct (conva n rmap rw a1) as [b1|] eqn:C1; [|discriminate].
    destruct (conva n rmap rw a2) as [b2|] eqn:C2; inv C. apply si_if; auto. apply si_truthy. exact (conv_same c _ H C0).
Qed.

End INTERP.

(** ** The clock cycle *)

Theorem kcyc_noext d xt1 xt2 e: noext (kd_rule d) = true -> kcyc d xt1 e = kcyc d xt2 e.
Proof.
  intros H. unfold kcyc. destruct (krule d) as [b|] eqn:K; [|reflexivity].
  pose proof (conva_same _ _ _ xt1 xt2 e _ _ (orule_noext (kreg_width d) _ H) K) as SI.
  unfold interp_cycle, interp_scheduler, ksched, krules. cbn [interp_scheduler']. unfold interp_rule.
  rewrite (SI CtxEmpty log_empty log_empty). reflexivity.
Qed.

Theorem ncyc_noext d xt1 xt2 e: noext (kd_rule d) = true -> ncyc d xt1 e = ncyc d xt2 e.
Proof. intros H. rewrite <- !kcyc_ncyc. apply kcyc_noext. exact H. Qed.

(** ** The default units *)

From compcert Require Import Maps AST Integers Op Registers RTL.
From compcert.ursa Require Import HWArch HWBase RTLtoKIR.

(** The translation of an operation is not unfolded by name here: its parts
    depend on the CPU (HWArch.v). *)
Ltac no_ext :=
  cbn;
  repeat (match goal with
          | |- context [match ?x with _ => _ end] => destruct x
          | |- context [hasext (?f ?s _ _)] => is_var s; destruct s   (* a shift, an extension *)
          end; cbn);
  repeat match goal with E: hasext _ = false |- _ => rewrite E; clear E end; reflexivity.

Lemma tr_condition_noext c args e: tr_condition c args = Some e -> hasext e = false.
Proof.
  unfold tr_condition. intros H.
  repeat match type of H with match ?x with _ => _ end = _ => destruct x; try discriminate end;
    inv H; unfold tr_cmp; first [reflexivity | no_ext].
Qed.

Lemma tr_operation_noext op args e: tr_operation op args = Some e -> hasext e = false.
Proof.
  unfold tr_operation. intros H.
  destruct op; try match type of H with ?f ?a args = Some _ => unfold f in H end;
    repeat match type of H with
    | match tr_condition ?c ?l with _ => _ end = _ => destruct (tr_condition c l) eqn:TC; [apply tr_condition_noext in TC|discriminate]
    | match ?x with _ => _ end = _ => destruct x; try discriminate
    end; inv H; first [reflexivity | no_ext].
Qed.

Lemma jumptable_noext pcw idx tbl: hasext idx = false -> forall i, hasext (jumptable pcw idx tbl i) = false.
Proof. intros I. induction tbl as [|x tbl IH]; intros i; cbn; [reflexivity|]. rewrite I, IH. reflexivity. Qed.

Lemma tr_instr_noext pcw i: noext (tr_instr pcw i) = true.
Proof.
  destruct i; cbn [tr_instr]; try reflexivity.
  - destruct (tr_operation o l) eqn:E; [|reflexivity]. cbn [noext]. rewrite (tr_operation_noext _ _ _ E). reflexivity.
  - destruct (tr_condition c l) eqn:E; [|reflexivity]. cbn [noext hasext]. rewrite (tr_condition_noext _ _ _ E). reflexivity.
  - cbn [noext]. rewrite jumptable_noext; reflexivity.
  - destruct o; reflexivity.
Qed.

Lemma tr_leaf_noext pcw n i r: noext r = true -> noext (tr_leaf pcw n i r) = true.
Proof. intros R. unfold tr_leaf. cbn [noext]. rewrite tr_instr_noext, R. reflexivity. Qed.

Lemma tr_range_noext pcw fuel: forall lo hi l, noext (tr_range pcw fuel lo hi l) = true.
Proof.
  induction fuel as [|fuel IH]; intros lo hi l; cbn [tr_range].
  - destruct l as [|[n i] l]; [reflexivity|]. destruct l; [apply tr_leaf_noext; reflexivity|].
    generalize (p :: l). intros l0. apply tr_leaf_noext. induction l0; [reflexivity | apply tr_leaf_noext; auto].
  - destruct l as [|[n i] l]; [reflexivity|]. destruct l; [apply tr_leaf_noext; reflexivity|].
    cbn [noext]. rewrite !IH. reflexivity.
Qed.

Theorem default_noext id f: noext (kd_rule (transl_function id f)) = true.
Proof.
  cbn [kd_rule transl_function]. unfold unit_rule. cbn [noext]. unfold tr_code. rewrite tr_range_noext. reflexivity.
Qed.
