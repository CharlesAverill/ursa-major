(** * Ursa Major: the wrapper's design does [step]

    One clock cycle of the KIR design [UrsaWrapper.wrap] is one step of
    the machine of the theorems: [wrap_step] for [UrsaAdapterFsm.step],
    [wrap_step1] for [UrsaOneAnswer.step1].  The relation [rel] says which
    register of the design holds which field of the machine; [wired] says
    what is on the design's inputs.  UrsaWrapperNet takes this down to the
    netlist. *)

Require Import Coqlib Axioms AST Memdata.
Require Import KIR KIRwf RTLtoKIRproof UrsaFlat UrsaBusNet UrsaAdapterData UrsaAdapterFsm UrsaOneAnswer UrsaWrapper.
Require UrsaCircuit.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Actions that write no register twice *)

Section AFTER.

Variable W: kreg -> nat.
Variable st: kstate.

(** The registers after an action, whatever was written before. *)
Fixpoint after (s: kstate) (a: kaction) : kstate :=
  match a with
  | KAskip => s
  | KAwrite r e => fun r' => if kreg_eq r' r then mask (W r) (snd (eval_kexpr W st e)) else s r'
  | KAseq a b => after (after s a) b
  | KAif c a b => if Z.eqb (snd (eval_kexpr W st c)) 0 then after s b else after s a
  end.

Lemma once_after a: forall l w s, once a = Some l -> (forall r, In r l -> ~ In r w) ->
  exists w', exec_kaction W st w s a = Some (w', after s a) /\ (forall r, In r w' -> In r w \/ In r l).
Proof.
  induction a as [|r e|a IHa b IHb|c a IHa b IHb]; intros l w s O D; cbn [once] in O; cbn [exec_kaction after].
  - exists w. auto.
  - inv O. destruct (in_dec kreg_eq r w) as [I|_]; [destruct (D r (or_introl eq_refl) I)|]. eexists. split; [reflexivity|]. cbn. tauto.
  - destruct (once a) as [l1|]; [|discriminate]. destruct (once b) as [l2|]; [|discriminate]. destruct (forallb _ l1) eqn:F; inv O.
    rewrite forallb_forall in F. destruct (IHa l1 w s eq_refl) as (w1 & E1 & I1). { intros r I. apply D, in_or_app. auto. }
    destruct (IHb l2 w1 (after s a) eq_refl) as (w2 & E2 & I2).
    { intros r I X. destruct (I1 r X) as [Y|Y]; [apply (D r); [apply in_or_app|]; auto|]. specialize (F r Y). destruct (in_dec kreg_eq r l2); [discriminate | auto]. }
    exists w2. rewrite E1, E2. split; [reflexivity|]. intros r I. rewrite in_app_iff. destruct (I2 r I) as [X|X]; [destruct (I1 r X)|]; auto.
  - destruct (once a) as [l1|]; [|discriminate]. destruct (once b) as [l2|]; [|discriminate]. inv O.
    destruct (Z.eqb _ 0).
    + destruct (IHb l2 w s eq_refl) as (w' & E & I). { intros r X. apply D, in_or_app. auto. }
      exists w'. split; [exact E|]. intros r X. rewrite in_app_iff. destruct (I r X); auto.
    + destruct (IHa l1 w s eq_refl) as (w' & E & I). { intros r X. apply D, in_or_app. auto. }
      exists w'. split; [exact E|]. intros r X. rewrite in_app_iff. destruct (I r X); auto.
Qed.

(** The action does not write [r]. *)
Fixpoint nw (r: kreg) (a: kaction) : Prop :=
  match a with KAskip => True | KAwrite r' _ => r <> r' | KAseq a b | KAif _ a b => nw r a /\ nw r b end.

Lemma nw_after r a: forall s, nw r a -> after s a r = s r.
Proof.
  induction a as [|r' e|a IHa b IHb|c a IHa b IHb]; intros s N; cbn [nw after] in *; auto.
  - destruct (kreg_eq r r'); [contradiction | reflexivity].
  - destruct N. rewrite IHb, IHa; auto.
  - destruct N. destruct (Z.eqb _ 0); auto.
Qed.

Lemma nw_acts r l: (forall a, In a l -> nw r a) -> nw r (acts l).
Proof. induction l as [|a l IH]; intros H; cbn; [exact I|]. split; [apply H; left; auto | apply IH; intros; apply H; right; auto]. Qed.

Lemma nw_loads r f n: (forall k, (k < n)%nat -> nw r (f k)) -> nw r (loads f n).
Proof. intros H. apply nw_acts. intros a I. apply in_map_iff in I. destruct I as (k & <- & I). apply in_seq in I. apply H. lia. Qed.

(** Of a list of actions, the one that writes [r]. *)
Lemma after_one r k l: forall m s, In k (seq m (length l)) -> (forall j, In j (seq m (length l)) -> j <> k -> nw r (nth (j - m) l KAskip)) ->
  exists s', s' r = s r /\ after s (acts l) r = after s' (nth (k - m) l KAskip) r.
Proof.
  induction l as [|a l IH]; intros m s I N; [destruct I|]. cbn [length seq] in I, N. cbn [acts fold_right after]. fold (acts l).
  destruct (Nat.eq_dec k m) as [->|NE].
  - rewrite Nat.sub_diag. exists s. split; [reflexivity|]. apply nw_after. apply nw_acts. intros b J. apply (In_nth _ _ KAskip) in J. destruct J as (j & L & <-).
    specialize (N (S (m + j)) ltac:(right; apply in_seq; lia) ltac:(lia)). replace (S (m + j) - m)%nat with (S j) in N by lia. exact N.
  - destruct I as [E|I]; [congruence|]. pose proof I as I'. apply in_seq in I'.
    destruct (IH (S m) (after s a) I) as (s' & E & A).
    { intros j J NJ. pose proof J as J'. apply in_seq in J'. specialize (N j (or_intror J) NJ). replace (j - m)%nat with (S (j - S m)) in N by lia. exact N. }
    exists s'. split.
    + rewrite E. apply nw_after. specialize (N m (or_introl eq_refl) ltac:(auto)). rewrite Nat.sub_diag in N. exact N.
    + rewrite A. replace (k - m)%nat with (S (k - S m)) by lia. reflexivity.
Qed.

Lemma nth_map_seq {A} (f: nat -> A) d n k: (k < n)%nat -> nth k (map f (seq 0 n)) d = f k.
Proof. intros L. rewrite nth_indep with (d' := f O) by (rewrite length_map, length_seq; exact L). rewrite map_nth, seq_nth by exact L. reflexivity. Qed.

Lemma after_loads r f n k s: (k < n)%nat -> (forall j, (j < n)%nat -> j <> k -> nw r (f j)) ->
  exists s', s' r = s r /\ after s (loads f n) r = after s' (f k) r.
Proof.
  intros L N. unfold loads. destruct (after_one r k (map f (seq 0 n)) 0 s) as (s' & E & A).
  - rewrite length_map, length_seq. apply in_seq. lia.
  - rewrite length_map, length_seq. intros j J NJ. apply in_seq in J. rewrite Nat.sub_0_r, nth_map_seq by lia. apply N; [lia | exact NJ].
  - exists s'. rewrite Nat.sub_0_r, nth_map_seq in A by exact L. auto.
Qed.

End AFTER.

(** ** The names of registers *)

Lemma rg_inj a b: rg a = rg b -> a = b.
Proof. unfold rg. intros E. inv E. apply SuccNat2Pos.inj. assumption. Qed.

Lemma rg_if {A} a b (x y: A): (if kreg_eq (rg a) (rg b) then x else y) = if Nat.eqb a b then x else y.
Proof.
  destruct (kreg_eq (rg a) (rg b)) as [E|N].
  - apply rg_inj in E. subst. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a b); [congruence | reflexivity].
Qed.
Lemma pc_if {A} b (x y: A): (if kreg_eq KRpc (rg b) then x else y) = y.
Proof. destruct (kreg_eq KRpc (rg b)); [discriminate | reflexivity]. Qed.
Lemma if_pc {A} b (x y: A): (if kreg_eq (rg b) KRpc then x else y) = y.
Proof. destruct (kreg_eq (rg b) KRpc); [discriminate | reflexivity]. Qed.

Ltac nwt := cbn [nw acts fold_right]; unfold taken, set, wr1, st_, outA; cbn [nw]; repeat split; try exact I; try discriminate;
  try (let E := fresh in intros E; apply rg_inj in E; unfold R_done, R_lat, R_olat, R_out in E; lia).

(** ** Expressions *)

Section EVAL.

Variable W: kreg -> nat.
Hypothesis W64: forall n, W (rg n) = 64%nat.
Hypothesis W3: W KRpc = 3%nat.
Variable st: kstate.
Notation ev := (eval_kexpr W st).

(** A wire of one bit. *)
Definition evb (e: kexpr) (b: bool) : Prop := ev e = (1%nat, b2z b).

Definition u64 (z: Z) : Prop := 0 <= z < 2 ^ 64.

Lemma mask_pow w z: mask w z = z mod 2 ^ Z.of_nat w.
Proof. unfold mask. rewrite two_power_nat_equiv. reflexivity. Qed.
Lemma mask_in w z: 0 <= z < 2 ^ Z.of_nat w -> mask w z = z.
Proof. intros H. rewrite mask_pow. apply Z.mod_small. exact H. Qed.
Lemma mask64 z: u64 z -> mask 64 z = z.
Proof. apply (mask_in 64). Qed.
Lemma mask_u64 z: u64 (mask 64 z).
Proof. rewrite mask_pow. apply Z.mod_pos_bound. reflexivity. Qed.
Lemma b2z_u64 b: u64 (b2z b).
Proof. destruct b; unfold u64; cbn; lia. Qed.
Lemma mask_b2z w b: (0 < w)%nat -> mask w (b2z b) = b2z b.
Proof. intros L. apply mask_in. assert (2 ^ 1 <= 2 ^ Z.of_nat w) by (apply Z.pow_le_mono_r; lia). destruct b; cbn [b2z]; lia. Qed.

Lemma evb_eq e b b': evb e b -> b = b' -> evb e b'.
Proof. intros H <-. exact H. Qed.
Lemma evb_and a b x y: evb a x -> evb b y -> evb (andE a b) (x && y).
Proof. unfold evb, andE. cbn [eval_kexpr]. intros -> ->. destruct x, y; reflexivity. Qed.
Lemma evb_or a b x y: evb a x -> evb b y -> evb (orE a b) (x || y).
Proof. unfold evb, orE. cbn [eval_kexpr]. intros -> ->. destruct x, y; reflexivity. Qed.
Lemma evb_not a x: evb a x -> evb (notE a) (negb x).
Proof. unfold evb, notE. cbn [eval_kexpr]. intros ->. destruct x; reflexivity. Qed.
Lemma evb_on: evb (cst 1 1) true. Proof. reflexivity. Qed.
Lemma evb_off: evb (cst 1 0) false. Proof. reflexivity. Qed.
Lemma evb_is w e v c: ev e = (w, v) -> 0 <= c < 2 ^ Z.of_nat w -> evb (isE w e c) (Z.eqb v c).
Proof. unfold evb, isE, cst. cbn [eval_kexpr]. intros -> C. cbn [eval_binop]. rewrite mask_in by exact C. unfold bool_val, b2z. reflexivity. Qed.
Lemma ev_mux c b e1 e2: evb c b -> ev (KEmux c e1 e2) = if b then ev e1 else ev e2.
Proof. unfold evb. cbn [eval_kexpr]. intros ->. destruct b; reflexivity. Qed.
Lemma after_if s c b a1 a2: evb c b -> after W st s (KAif c a1 a2) = if b then after W st s a1 else after W st s a2.
Proof. unfold evb. cbn [after]. intros ->. destruct b; reflexivity. Qed.

Lemma ev_rd n: ev (rd n) = (64%nat, st (rg n)).
Proof. unfold rd. cbn [eval_kexpr]. rewrite W64. reflexivity. Qed.
Lemma ev_inp c z: st (KRext c 0 0) = z -> u64 z -> ev (inp c) = (64%nat, z).
Proof. intros E R. change (ev (inp c)) with (64%nat, mask 64 (st (KRext c 0 0))). rewrite E, mask64 by exact R. reflexivity. Qed.
Lemma ev_cut o w e v z: ev e = (v, z) -> ev (cut o w e) = (w, mask w (Z.shiftr z (Z.of_nat o))).
Proof. unfold cut. cbn [eval_kexpr]. intros ->. reflexivity. Qed.
Lemma ev_cut0 w e v z: ev e = (v, z) -> 0 <= z < 2 ^ Z.of_nat w -> ev (cut 0 w e) = (w, z).
Proof. intros E R. rewrite (ev_cut _ _ _ _ _ E). change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r, mask_in by exact R. reflexivity. Qed.
Lemma evb_rdb n b: st (rg n) = b2z b -> evb (rdb n) b.
Proof. intros E. unfold evb, rdb. eapply ev_cut0; [rewrite ev_rd, E; reflexivity|]. destruct b; cbn; lia. Qed.
Lemma evb_inb c b: st (KRext c 0 0) = b2z b -> evb (inb c) b.
Proof. intros E. unfold evb, inb. eapply ev_cut0; [apply ev_inp; [exact E | apply b2z_u64]|]. destruct b; cbn; lia. Qed.
Lemma ev_zx e w z: ev e = (w, z) -> u64 z -> ev (zx e) = (64%nat, z).
Proof. unfold zx. cbn [eval_kexpr]. intros -> R. cbn [eval_unop]. rewrite mask64 by exact R. reflexivity. Qed.
Lemma ev_zxb e b: evb e b -> ev (zx e) = (64%nat, b2z b).
Proof. intros E. apply (ev_zx _ _ _ E), b2z_u64. Qed.
Lemma ev_cst w v: 0 <= v < 2 ^ Z.of_nat w -> ev (cst w v) = (w, v).
Proof. intros R. unfold cst. cbn [eval_kexpr]. rewrite mask_in by exact R. reflexivity. Qed.

Lemma lor_add x y n: 0 <= n -> 0 <= x -> 0 <= y < 2 ^ n -> Z.lor (Z.shiftl x n) y = x * 2 ^ n + y.
Proof.
  intros N X Y. rewrite Z.shiftl_mul_pow2 by lia. rewrite <- Z.add_lor_land.
  enough (L: Z.land (x * 2 ^ n) y = 0) by (rewrite L; lia). apply Z.bits_inj'. intros j J. rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_le_dec j n) as [L|L].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite <- (Z.mod_small y (2 ^ n)) by lia. rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r.
Qed.
Lemma ev_cat a b w1 w2 x y: ev a = (w1, x) -> ev b = (w2, y) -> 0 <= x -> 0 <= y < 2 ^ Z.of_nat w2 -> ev (cat a b) = ((w1 + w2)%nat, x * 2 ^ Z.of_nat w2 + y).
Proof. unfold cat. cbn [eval_kexpr]. intros -> -> X Y. cbn [eval_binop]. rewrite lor_add by lia. reflexivity. Qed.

(** A write. *)
Lemma after_wr1 s n e v r: ev e = (64%nat, v) -> u64 v -> after W st s (wr1 n e) r = if kreg_eq r (rg n) then v else s r.
Proof. intros E R. unfold wr1. cbn [after]. rewrite E, W64. cbn [snd]. rewrite mask64 by exact R. reflexivity. Qed.
Lemma after_set s n e b r: evb e b -> after W st s (set n e) r = if kreg_eq r (rg n) then b2z b else s r.
Proof. intros E. unfold set. apply after_wr1; [exact (ev_zxb _ _ E) | apply b2z_u64]. Qed.
Lemma after_st s f r: 0 <= f < 8 -> after W st s (st_ f) r = if kreg_eq r KRpc then f else s r.
Proof. intros F. unfold st_. cbn [after]. rewrite W3, ev_cst by exact F. cbn [snd]. rewrite mask_in by exact F. reflexivity. Qed.

Lemma evb_some (f: nat -> kexpr) (g: nat -> bool) l: (forall k, In k l -> evb (f k) (g k)) -> evb (fold_right (fun k e => orE (f k) e) (cst 1 0) l) (existsb g l).
Proof. induction l as [|k l IH]; intros H; [reflexivity|]. cbn [fold_right existsb]. apply evb_or; [apply H; left; auto | apply IH; intros; apply H; right; auto]. Qed.

End EVAL.
