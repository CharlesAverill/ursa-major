(** * Ursa Major: units that make one request in a cycle

    If no clock cycle of a unit makes two loads, the board's wrapper can
    keep one answer for all of them (UrsaOneAnswer).  [single_ok] decides
    this for a design; ursa-hwgen runs it.  It counts the loads on each path
    through the rule: the two sides of a condition are not both made
    ([KIRopt.gand] gives the side that is not taken the address 0), but for
    a condition that itself makes a request, which guards nothing.
    Two requests with the same text count as two. *)

Require Import Coqlib List.
Require Import KIR KIRopt UrsaNoExt UrsaBusPort UrsaBusNet UrsaReqs.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint loads_e (e: kexpr) : nat :=
  match e with
  | KEconst _ _ | KEread _ => 0
  | KEunop _ e1 => loads_e e1
  | KEbinop _ e1 e2 => loads_e e1 + loads_e e2
  | KEmux c e1 e2 => if hasext c then loads_e c + (loads_e e1 + loads_e e2) else Nat.max (loads_e e1) (loads_e e2)
  | KEext f e1 e2 => (if free_code f then 1 else 0) + (loads_e e1 + loads_e e2)
  end%nat.

Fixpoint loads_a (a: kaction) : nat :=
  match a with
  | KAskip => 0
  | KAwrite _ e => loads_e e
  | KAseq a1 a2 => loads_a a1 + loads_a a2
  | KAif c a1 a2 => if hasext c then loads_e c + (loads_a a1 + loads_a a2) else Nat.max (loads_a a1) (loads_a a2)
  end%nat.

Definition single_ok (d: kdesign) : bool :=
  Nat.leb (loads_a (oact (kreg_width d) (kd_rule (bus_design d)))) 1.

(** ** What it means *)

(** The requests with an address, of a list of codes and addresses. *)
Definition made (l: list (Z * Z)) : nat := length (filter (fun q => negb (Z.eqb (snd q) 0)) l).

Section STATE.

Variable W: kreg -> nat.
Variable st: kstate.
Notation E e := (snd (eval_kexpr W st e)).

Definition is_load (q: Z * kexpr * kexpr) : bool := free_code (fst (fst q)).
Definition req_of (q: Z * kexpr * kexpr) : Z * Z := (fst (fst q), E (snd (fst q))).
Definition madeq (l: list (Z * kexpr * kexpr)) : nat := made (map req_of (filter is_load l)).

Lemma madeq_app l1 l2: madeq (l1 ++ l2) = (madeq l1 + madeq l2)%nat.
Proof. unfold madeq, made. rewrite filter_app, map_app, filter_app, length_app. reflexivity. Qed.

Lemma noext_exts e: hasext e = false -> exts_e e = nil.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [hasext exts_e]; intros H; auto; try discriminate;
    repeat (apply orb_false_elim in H; destruct H as [H ?]); rewrite ?IHc, ?IH1, ?IH2 by assumption; reflexivity.
Qed.

Lemma mask0 w: mask w 0 = 0.
Proof. apply Zmod_0_l. Qed.

(** A guard that is off: nothing under it is requested. *)
Definition off (g: kexpr) : Prop := E g = 0.

Lemma gand_off g c b: off g -> off (gand W g c b).
Proof. unfold off, gand. intros G. destruct (hasext c); [exact G|]. cbn [eval_kexpr]. rewrite G. apply mask0. Qed.

(** The side that is not taken. *)
Lemma gand_other g c b: hasext c = false -> Z.eqb (E c) 0 = b -> off (gand W g c b).
Proof.
  intros H C. unfold off, gand. rewrite H. cbn [eval_kexpr]. destruct (Z.eqb (E g) 0); [apply mask0|].
  destruct (eval_kexpr W st c) as [w x]. cbn [snd] in C. destruct b; cbn [eval_binop]; rewrite mask0, C; reflexivity.
Qed.

Lemma gop_exts g e: hasext g = false -> exts_e (gop W g e) = exts_e e.
Proof. intros G. unfold gop. cbn [exts_e]. rewrite (noext_exts g G), app_nil_r. reflexivity. Qed.

Lemma gop_off g e: off g -> E (gop W g e) = 0.
Proof. intros G. unfold gop. cbn [eval_kexpr]. rewrite G. apply mask0. Qed.

Lemma madeq_cons f e1 e2 l: madeq ((f, e1, e2) :: l) = ((if free_code f && negb (Z.eqb (E e1) 0) then 1 else 0) + madeq l)%nat.
Proof. unfold madeq, made, is_load. cbn [filter fst]. destruct (free_code f); [|reflexivity]. cbn. destruct (Z.eqb (E e1) 0); reflexivity. Qed.

Lemma gexp_off e: forall g, hasext g = false -> off g -> madeq (exts_e (gexp W g e)) = 0%nat.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; intros g G O; cbn [gexp exts_e]; auto.
  - rewrite madeq_app, IH1, IH2; auto.
  - rewrite !madeq_app, IHc, IH1, IH2; auto using gand_noext, gand_off.
  - rewrite madeq_cons, madeq_app, !gop_exts, IH1, IH2, gop_off by auto. rewrite andb_false_r. reflexivity.
Qed.

Lemma gexp_made e: forall g, hasext g = false -> (madeq (exts_e (gexp W g e)) <= loads_e e)%nat.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; intros g G; cbn [gexp exts_e loads_e]; auto.
  - rewrite madeq_app. specialize (IH1 g G). specialize (IH2 g G). lia.
  - rewrite !madeq_app. pose proof (IHc g G) as Hc. pose proof (IH1 _ (gand_noext W g c true G)) as H1. pose proof (IH2 _ (gand_noext W g c false G)) as H2.
    destruct (hasext c) eqn:C; [lia|]. rewrite (noext_exts (gexp W g c)) by (apply gexp_noext; exact C). change (madeq nil) with O.
    destruct (Z.eqb (E c) 0) eqn:V.
    + rewrite (gexp_off e1 _ (gand_noext W g c true G) (gand_other g c true C V)). lia.
    + rewrite (gexp_off e2 _ (gand_noext W g c false G) (gand_other g c false C V)). lia.
  - rewrite madeq_cons, madeq_app, !gop_exts by exact G. specialize (IH1 g G). specialize (IH2 g G).
    destruct (free_code f), (negb (Z.eqb (E (gop W g (gexp W g e1))) 0)); cbn [andb]; lia.
Qed.

Lemma gact_off a: forall g, hasext g = false -> off g -> madeq (exts_a (gact W g a)) = 0%nat.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros g G O; cbn [gact exts_a]; auto using gexp_off.
  - rewrite madeq_app, IH1, IH2; auto.
  - rewrite !madeq_app, gexp_off, IH1, IH2; auto using gand_noext, gand_off.
Qed.

Lemma gact_made a: forall g, hasext g = false -> (madeq (exts_a (gact W g a)) <= loads_a a)%nat.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros g G; cbn [gact exts_a loads_a]; auto using gexp_made.
  - rewrite madeq_app. specialize (IH1 g G). specialize (IH2 g G). lia.
  - rewrite !madeq_app. pose proof (gexp_made c g G) as Hc. pose proof (IH1 _ (gand_noext W g c true G)) as H1. pose proof (IH2 _ (gand_noext W g c false G)) as H2.
    destruct (hasext c) eqn:C; [lia|]. rewrite (noext_exts (gexp W g c)) by (apply gexp_noext; exact C). change (madeq nil) with O.
    destruct (Z.eqb (E c) 0) eqn:V.
    + rewrite (gact_off a1 _ (gand_noext W g c true G) (gand_other g c true C V)). lia.
    + rewrite (gact_off a2 _ (gand_noext W g c false G) (gand_other g c false C V)). lia.
Qed.

End STATE.

(** In every state, the gates of the unit with its port ([UrsaReqs.gates])
    make at most one load. *)
Theorem single_sound d: single_ok d = true -> forall st, (madeq (kreg_width d) st (gates d) <= 1)%nat.
Proof.
  unfold single_ok, gates, orule. intros H st. apply Nat.leb_le in H.
  etransitivity; [apply gact_made; reflexivity | exact H].
Qed.

(** Of such a list, only one place has an address. *)
Lemma made_one l: (made l <= 1)%nat -> forall i j c a c' a',
  nth_error l i = Some (c, a) -> nth_error l j = Some (c', a') -> a <> 0 -> a' <> 0 -> i = j.
Proof.
  unfold made. assert (Z0: forall l j c a, length (filter (fun q : Z * Z => negb (Z.eqb (snd q) 0)) l) = O -> nth_error l j = Some (c, a) -> a <> 0 -> False).
  { induction l0 as [|[c x] l0 IH]; intros j c' a H N NZ; [destruct j; discriminate|]. cbn [filter snd] in H.
    destruct (Z.eqb_spec x 0) as [->|X]; cbn [negb] in H; [|discriminate]. destruct j; [inv N; congruence | eauto]. }
  induction l as [|[c0 x] l IH]; intros H i j c a c' a' N N' NZ NZ'; [destruct i; discriminate|]. cbn [filter snd] in H.
  destruct (Z.eqb_spec x 0) as [->|X]; cbn [negb length] in H.
  - destruct i; [inv N; congruence|]. destruct j; [inv N'; congruence|]. f_equal. eapply IH; eauto.
  - assert (L0: length (filter (fun q : Z * Z => negb (Z.eqb (snd q) 0)) l) = O) by lia.
    destruct i as [|i], j as [|j]; auto; exfalso; eauto.
Qed.
