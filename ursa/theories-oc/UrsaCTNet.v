(** * Ursa Major: constant time, the netlist

    The theorem to read is [ct_sound].  It is about two runs of the same
    netlist ([UrsaNetlist.ncyc]), one step for each clock cycle.  They
    start when the CPU has written START, agree on the public registers,
    and are arbitrary otherwise: in the secret parameters, in what earlier
    calls have left in the registers, and in all answers of the memory.
    If [ct_check] accepts the design, then what can be seen of cycle [n]
    ([leak]) is the same in both, for every [n].

    So both stop in the same cycle, or neither stops ([ct_same_end]).
    [ct_calls]: for a sequence of calls from reset, the public inputs of the
    calls are all that has to be the same.
    Nothing is said of what the CPU does, before START, after DONE, or
    while it serves the unit: after an UPCALL these runs stand still, so
    the theorem covers the cycles up to the first one.  [no_cpu]: there is
    none. *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Import Coqlib Maps.
From compcert.ursa Require Import KIR KIRwf KIRopt UrsaUnit UrsaBits KIRtoKoika KoikaUnit UrsaNetlist UrsaReqs UrsaCT.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What can be seen of a clock cycle *)

(** The values in the registers. *)
Definition regs_of (d: kdesign) (e: kenv d) : kstate :=
  fun r => match kmap d r with Some i => bz (getenv (REnv (kn d)) e i) | None => 0 end.

Record leakage : Type := mkleakage {
  l_cmd: Z; l_status: Z; l_pc: Z;
  l_reqs: list (Z * Z * Z);      (**r on the wires of each request: code (256 + size
                                     for a load), and both operands (a load's address, 0
                                     if it is not made) *)
  l_store: option (Z * Z)        (**r a posted store: address, size *)
}.

Definition leak (d: kdesign) (xt: Z -> Z -> Z -> Z) (e: kenv d) : leakage :=
  let s := with_ext xt (regs_of d e) in
  let value x := snd (eval_kexpr (kreg_width d) s x) in
  {| l_cmd := s KRcmd; l_status := s KRstatus; l_pc := s KRpc;
     l_reqs := map (fun q => (fst (fst q), value (snd (fst q)), value (snd q))) (wires d);
     l_store := match posted d (s KRcmd) (s KRstatus) (s KRpc) with Some (sz, _) => Some (s KRret, sz) | None => None end |}.

(** ** Runs *)

(** A clock cycle; or, if the unit has posted a store, what the adapter
    does after it: the next node to [pc], RESUME to [cmd]. *)
Definition nstep (d: kdesign) (xt: Z -> Z -> Z -> Z) (e: kenv d) : kenv d :=
  match posted d (regs_of d e KRcmd) (regs_of d e KRstatus) (regs_of d e KRpc) with
  | Some (_, nx) => kput d (kput d e (kreg_index KRpc) (Zpos nx)) (kreg_index KRcmd) cmd_resume
  | None => ncyc d xt e
  end.

(** The answers to the requests are [xs n] in cycle [n]. *)
Fixpoint nrun (d: kdesign) (xs: nat -> Z -> Z -> Z -> Z) (e: kenv d) (n: nat) : kenv d :=
  match n with O => e | S n => nstep d (xs n) (nrun d xs e n) end.

(** Two units that have just got START: they agree on the registers [pub],
    and on what the last call has left in [status] and [pc]. *)
Record started (d: kdesign) (pub: list positive) (e1 e2: kenv d) : Prop := {
  sa_cmd1: regs_of d e1 KRcmd = cmd_start;
  sa_cmd2: regs_of d e2 KRcmd = cmd_start;
  sa_idle: regs_of d e1 KRstatus <> st_busy;
  sa_status: regs_of d e1 KRstatus = regs_of d e2 KRstatus;
  sa_pc: regs_of d e1 KRpc = regs_of d e2 KRpc;
  sa_pub: forall r, In r pub -> regs_of d e1 (KRpseudo r) = regs_of d e2 (KRpseudo r)
}.

(** ** Soundness *)

Section DESIGN.

Variable d: kdesign.
Notation W := (kreg_width d).
Notation V := (regs_of d).

Lemma krel_regs e: krel d (V e) e.
Proof. intros r i M. unfold regs_of. rewrite M. reflexivity. Qed.

Lemma regs_krel st e r: krel d st e -> V e r = match kmap d r with Some _ => st r | None => 0 end.
Proof. intros R. unfold regs_of. destruct (kmap d r) eqn:M; auto. Qed.

Lemma ctl_mapped r: match r with KRcmd | KRstatus | KRpc | KRret => True | _ => False end -> exists i, kmap d r = Some i.
Proof. intros H. destruct (kmap d r) eqn:M; [eauto|]. destruct (kmap_mapped d r); [destruct r; auto; contradiction | auto]. Qed.

Lemma prel_krel p st1 st2 e1 e2: krel d st1 e1 -> krel d st2 e2 -> prel p st1 st2 -> prel p (V e1) (V e2).
Proof.
  intros R1 R2 P r. specialize (P r). unfold rrel in *. rewrite (regs_krel _ _ r R1), (regs_krel _ _ r R2).
  destruct (kmap d r) eqn:M; [exact P|]. destruct (at_point p r) eqn:A; auto. exfalso.
  destruct r; cbn in A; try (destruct (ctl_mapped KRcmd I); congruence); try (destruct (ctl_mapped KRstatus I); congruence);
    try (destruct (ctl_mapped KRpc I); congruence); try discriminate.
  - destruct (PTree.get r (p_regs p)); discriminate.
Qed.

Lemma regs_put e r z r': (r = KRcmd \/ r = KRpc) ->
  V (kput d e (kreg_index r) z) r' = if kreg_eq r' r then mask (W r) z else V e r'.
Proof.
  intros H. pose proof (krel_put d _ _ (kreg_index r) z (krel_regs e)) as R. rewrite (regs_krel _ _ r' R), kwrite_idx.
  assert (K: kreg_of_widx (kreg_index r) = Some r) by (destruct H; subst; reflexivity). rewrite K. unfold kset.
  destruct (kreg_eq r' r) as [->|].
  - destruct (ctl_mapped r) as [i ->]; [destruct H; subst; exact I | reflexivity].
  - unfold regs_of. destruct (kmap d r'); reflexivity.
Qed.

Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d c pub = true.

(** The two units are at the same point. *)
Definition together (e1 e2: kenv d) : Prop := exists p, In p c /\ prel p (V e1) (V e2).

Lemma tick_together p e1 e2 xt1 xt2: bad_point d c (wires d) p = nil -> prel p (V e1) (V e2) ->
  exists q, In q c /\ prel q (V (ncyc d xt1 e1)) (V (ncyc d xt2 e2)) /\ p_cmd q = cmd_none.
Proof.
  intros B P. destruct (ct_points _ _ _ OK) as [WF _].
  destruct (point_cycle d c p B _ _ (prel_ext p _ _ xt1 xt2 P)) as (s1 & s2 & q & K1 & K2 & IN & R & K0). exists q. split; [exact IN|]. split; [|exact K0].
  assert (X: forall xt e s, kcycle W (kd_rule d) (with_ext xt (V e)) = Some s -> krel d s (ncyc d xt e)).
  { intros xt e s K. rewrite <- kcyc_ncyc. eapply krel_cycle; [exact WF | exact K | reflexivity|].
    intros r i M. unfold with_ext. destruct r; try exact (krel_regs e _ _ M). rewrite kmap_ext in M. discriminate. }
  exact (prel_krel q _ _ _ _ (X _ _ _ K1) (X _ _ _ K2) R).
Qed.

Lemma store_together p e1 e2 x: bad_point d c (wires d) p = nil -> prel p (V e1) (V e2) ->
  posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc) = Some x ->
  V e1 KRret = V e2 KRret /\
  together (kput d (kput d e1 (kreg_index KRpc) (Zpos (snd x))) (kreg_index KRcmd) cmd_resume)
           (kput d (kput d e2 (kreg_index KRpc) (Zpos (snd x))) (kreg_index KRcmd) cmd_resume).
Proof.
  intros B P E.
  pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in Pk, Ps, Pn. cbn [at_point] in Pk, Ps, Pn.
  assert (Z0: p_cmd p = cmd_none /\ p_status p = st_idle).
  { unfold posted in E. destruct Pk as [Pk _], Ps as [Ps _]. rewrite Pk, Ps in E.
    destruct (Z.eqb_spec (p_cmd p) cmd_none); [|discriminate]. destruct (Z.eqb_spec (p_status p) st_idle); [auto | discriminate]. }
  destruct Z0 as [Zk Zs]. destruct (point_store d c p B _ _ P Zk Zs) as (n & sz & nx & Q & PO & RT & q & IN & Q1 & Q2 & Q3 & Q4).
  rewrite Q in Pn. destruct Pn as [Pn _]. rewrite (proj1 Pk), (proj1 Ps), Pn, Zk, Zs, PO in E. injection E as <-. cbn [snd].
  split; [exact RT|]. exists q. split; [exact IN|]. intros r. unfold rrel. specialize (Q4 r). pose proof (P r) as Pr. unfold rrel in Pr.
  rewrite !(regs_put _ KRcmd) by auto. rewrite !(regs_put _ KRpc) by auto.
  destruct r; try exact I;
    repeat match goal with |- context [kreg_eq ?a ?b] => destruct (kreg_eq a b); [try congruence | try congruence] end.
  - cbn [at_point]. rewrite Q1. split; reflexivity.
  - cbn [at_point]. rewrite Q2. rewrite Zs in Ps. exact Ps.
  - cbn [at_point]. rewrite Q3. split; reflexivity.
  - cbn [at_point] in *. destruct (p_ret q); [|exact I]. destruct (p_ret p); [exact Pr | destruct Q4; congruence].
  - cbn [at_point] in *. destruct (PTree.get r (p_regs q)); [|exact I]. destruct (PTree.get r (p_regs p)); [exact Pr | destruct Q4; congruence].
Qed.

Lemma step_together p e1 e2 xt1 xt2: bad_point d c (wires d) p = nil -> prel p (V e1) (V e2) ->
  together (nstep d xt1 e1) (nstep d xt2 e2).
Proof.
  intros B P. unfold nstep.
  assert (S: posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc) = posted d (V e2 KRcmd) (V e2 KRstatus) (V e2 KRpc)).
  { pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
    destruct Pk as [-> ->], Ps as [-> ->]. destruct (p_pc p); [destruct Pn as [-> ->] | rewrite Pn]; reflexivity. }
  rewrite <- S. destruct (posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc)) as [[sz nx]|] eqn:E.
  - apply (store_together p e1 e2 _ B P E).
  - destruct (tick_together p e1 e2 xt1 xt2 B P) as (q & IN & R & _). exists q. auto.
Qed.

Lemma leak_same p e1 e2 xt1 xt2: bad_point d c (wires d) p = nil -> prel p (V e1) (V e2) -> leak d xt1 e1 = leak d xt2 e2.
Proof.
  intros B P. pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
  assert (Q1: V e1 KRcmd = V e2 KRcmd) by (destruct Pk; congruence). assert (Q2: V e1 KRstatus = V e2 KRstatus) by (destruct Ps; congruence).
  assert (Q3: V e1 KRpc = V e2 KRpc) by (destruct (p_pc p); [destruct Pn; congruence | exact Pn]).
  unfold leak. cbn [with_ext]. f_equal; auto.
  - apply map_ext_in. intros [[f a] b] IN. cbn [fst snd].
    destruct (point_requests d c p B _ _ (prel_ext p _ _ xt1 xt2 P) f a b IN) as [-> ->]. reflexivity.
  - rewrite <- Q1, <- Q2, <- Q3. destruct (posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc)) as [[sz nx]|] eqn:E; [|reflexivity].
    destruct (store_together p e1 e2 _ B P E) as [-> _]. reflexivity.
Qed.

Lemma started_at e1 e2: started d pub e1 e2 -> exists p, In p (start_points pub) /\ prel p (V e1) (V e2).
Proof.
  intros [K1 K2 N S P R].
  assert (RG: 0 <= V e1 KRstatus < 4).
  { unfold regs_of. destruct (ctl_mapped KRstatus I) as [i M]. rewrite M. pose proof (bz_range (getenv (REnv (kn d)) e1 i)) as B.
    pose proof (kmap_rw _ _ _ M) as Wi. cbn in Wi. change (2 ^ Z.of_nat (krw d i)) with ((fun n => 2 ^ Z.of_nat n) (krw d i)) in B.
    assert (X: (fun n => 2 ^ Z.of_nat n) (krw d i) = 4) by (rewrite Wi; reflexivity). lia. }
  exists (mkpoint cmd_start (V e1 KRstatus) None false (fold_right (fun x t => PTree.set x tt t) (PTree.empty unit) pub)). split.
  - unfold start_points. apply (in_map (fun s => mkpoint cmd_start s None false _)). unfold st_idle, st_upcall, st_done, st_busy in *.
    assert (V e1 KRstatus = 0 \/ V e1 KRstatus = 2 \/ V e1 KRstatus = 3) as [->|[->| ->]] by lia; cbn; auto.
  - intros r. unfold rrel, at_point. cbn [p_cmd p_status p_pc p_ret p_regs]. destruct r; auto.
    assert (X: forall l, (forall x, In x l -> V e1 (KRpseudo x) = V e2 (KRpseudo x)) ->
      match PTree.get r (fold_right (fun x t => PTree.set x tt t) (PTree.empty unit) l) with Some _ => V e1 (KRpseudo r) = V e2 (KRpseudo r) | None => True end).
    { induction l as [|x l IH]; intros H; cbn [fold_right]; [rewrite PTree.gempty; exact I|]. rewrite PTree.gsspec.
      destruct (peq r x) as [->|]; [apply H; left; auto | apply IH; intros; apply H; right; auto]. }
    specialize (X pub R). destruct (PTree.get r _); auto.
Qed.

Lemma run_together e1 e2 xs1 xs2: started d pub e1 e2 -> forall n,
  exists p, (In p (start_points pub) \/ In p c) /\ (n <> O -> In p c) /\ prel p (V (nrun d xs1 e1 n)) (V (nrun d xs2 e2 n)).
Proof.
  intros ST. destruct (ct_points _ _ _ OK) as [_ B]. induction n as [|n (p & IN & _ & P)]; cbn [nrun].
  - destruct (started_at e1 e2 ST) as (p & IN & P). exists p. split; [auto|]. split; [congruence | exact P].
  - destruct (step_together p _ _ (xs1 n) (xs2 n) (B p IN) P) as (q & IN' & P'). exists q. auto.
Qed.

End DESIGN.

(** What can be seen of a unit does not depend on what is secret. *)
Theorem ct_sound d c pub: ct_check d c pub = true ->
  forall e1 e2, started d pub e1 e2 ->
  forall xs1 xs2 n, leak d (xs1 n) (nrun d xs1 e1 n) = leak d (xs2 n) (nrun d xs2 e2 n).
Proof.
  intros OK e1 e2 ST xs1 xs2 n. destruct (run_together d c pub OK e1 e2 xs1 xs2 ST n) as (p & IN & _ & P).
  destruct (ct_points _ _ _ OK) as [_ B]. exact (leak_same d c p _ _ _ _ (B p IN) P).
Qed.

(** Both units have a given status in the same cycles. *)
Corollary ct_same_end d c pub: ct_check d c pub = true -> forall e1 e2, started d pub e1 e2 ->
  forall xs1 xs2 n s, regs_of d (nrun d xs1 e1 n) KRstatus = s <-> regs_of d (nrun d xs2 e2 n) KRstatus = s.
Proof.
  intros OK e1 e2 ST xs1 xs2 n s. pose proof (f_equal l_status (ct_sound d c pub OK e1 e2 ST xs1 xs2 n)) as E.
  change (regs_of d (nrun d xs1 e1 n) KRstatus = regs_of d (nrun d xs2 e2 n) KRstatus) in E. rewrite E. tauto.
Qed.

(** The unit never asks the CPU for anything. *)
Definition no_cpu (c: list point) : bool := forallb (fun p => negb (Z.eqb (p_status p) st_upcall)) c.

Theorem ct_no_cpu d c pub: ct_check d c pub = true -> no_cpu c = true -> forall e, regs_of d e KRcmd = cmd_start -> regs_of d e KRstatus <> st_busy ->
  forall xs n, n <> O -> regs_of d (nrun d xs e n) KRstatus <> st_upcall.
Proof.
  intros OK N e K S xs n NZ. destruct (run_together d c pub OK e e xs xs) with (n := n) as (p & _ & IN & P); [constructor; auto|].
  unfold no_cpu in N. rewrite forallb_forall in N. specialize (N p (IN NZ)). destruct (P KRstatus) as [X _]. intros E. rewrite E in X. cbn [at_point] in N. rewrite <- X in N. discriminate.
Qed.

(** ** A sequence of calls

    [started] asks that the last call has left the same [status] and [pc]
    in both units.  From reset, this is so by itself: whether and where a
    call ends depends on the public inputs of the calls only. *)

Section CALLS.

Variable d: kdesign.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d c pub = true.
Notation V := (regs_of d).

(** The CPU writes any pseudo-registers with any values, and then START. *)
Definition start (e: kenv d) (ws: list (positive * Z)) : kenv d :=
  kput d (fold_left (fun e w => kput d e (kreg_index (KRpseudo (fst w))) (snd w)) ws e) (kreg_index KRcmd) cmd_start.

(** The call ends in cycle [n]: the first one at whose beginning the unit is
    DONE, after START. *)
Definition ends (xs: nat -> Z -> Z -> Z -> Z) (e: kenv d) (n: nat) : Prop :=
  n <> O /\ V (nrun d xs e n) KRstatus = st_done /\ forall m, m <> O -> (m < n)%nat -> V (nrun d xs e m) KRstatus <> st_done.

(** [e] is a unit after calls with these public inputs (a value for each
    register of [pub], the last call first), and any others. *)
Inductive after : list (positive -> Z) -> kenv d -> Prop :=
  | after_reset: after nil (kreset d)
  | after_call h e ws v xs n:
      after h e -> (forall r, In r pub -> V (start e ws) (KRpseudo r) = v r) ->
      ends xs (start e ws) n -> after (v :: h) (nrun d xs (start e ws) n).

Lemma put_pseudo e p z r: match r with KRpseudo _ => False | _ => True end -> V (kput d e (kreg_index (KRpseudo p)) z) r = V e r.
Proof.
  intros H. pose proof (krel_put d _ _ (kreg_index (KRpseudo p)) z (krel_regs d e)) as R. rewrite (regs_krel d _ _ r R), kwrite_idx.
  assert (K: kreg_of_widx (kreg_index (KRpseudo p)) = Some (KRpseudo p)).
  { unfold kreg_of_widx, kreg_of_idx. unfold kreg_index.
    repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
    destruct (Z_lt_dec 16 (16 + Zpos p)); [|lia]. do 2 f_equal. lia. }
  rewrite K. unfold kset. destruct (kreg_eq r (KRpseudo p)) as [->|]; [contradiction|]. unfold regs_of. destruct (kmap d r); reflexivity.
Qed.

Lemma start_ctl e ws: V (start e ws) KRcmd = cmd_start /\ V (start e ws) KRstatus = V e KRstatus /\ V (start e ws) KRpc = V e KRpc.
Proof.
  unfold start. rewrite !(regs_put d _ KRcmd) by auto.
  repeat match goal with |- context [kreg_eq ?a ?b] => destruct (kreg_eq a b); [try discriminate | try congruence] end.
  split; [reflexivity|]. revert e. induction ws as [|w ws IH]; intros e; cbn [fold_left]; [auto|].
  destruct (IH (kput d e (kreg_index (KRpseudo (fst w))) (snd w))) as [-> ->]. rewrite !put_pseudo by exact I. auto.
Qed.

Lemma start_started e1 e2 ws1 ws2: V e1 KRstatus <> st_busy -> V e1 KRstatus = V e2 KRstatus -> V e1 KRpc = V e2 KRpc ->
  (forall r, In r pub -> V (start e1 ws1) (KRpseudo r) = V (start e2 ws2) (KRpseudo r)) -> started d pub (start e1 ws1) (start e2 ws2).
Proof.
  intros N S P R. destruct (start_ctl e1 ws1) as (A1 & A2 & A3), (start_ctl e2 ws2) as (B1 & B2 & B3). constructor; auto; congruence.
Qed.

(** What the calls leave in [status] and [pc]. *)
Lemma after_same h e1: after h e1 -> forall e2, after h e2 ->
  V e1 KRstatus <> st_busy /\ V e1 KRstatus = V e2 KRstatus /\ V e1 KRpc = V e2 KRpc.
Proof.
  induction 1 as [|h e1 ws1 v xs1 n1 A1 IH R1 (Z1 & D1 & M1)]; intros e2' A2.
  - inversion A2; subst. split; [|auto]. unfold regs_of. destruct (ctl_mapped d KRstatus I) as [i M]. rewrite M.
    unfold kreset, kenc. rewrite getenv_create, bz_kbits, (kreg_at_map d _ _ M). cbn [kinit]. rewrite Z.mod_0_l by (apply Z.pow_nonzero; lia). discriminate.
  - inversion A2 as [|h' e2 ws2 v' xs2 n2 A2' R2 (Z2 & D2 & M2)]; subst. destruct (IH e2 A2') as (N & S & P).
    assert (ST: started d pub (start e1 ws1) (start e2 ws2)) by (apply start_started; auto; intros r IN; rewrite R1, R2; auto).
    pose proof (ct_same_end d c pub OK _ _ ST xs1 xs2) as E.
    assert (n1 = n2) as <-.
    { destruct (Nat.lt_trichotomy n1 n2) as [L|[L|L]]; [|exact L|].
      - exfalso. apply (M2 n1 Z1 L). apply (E n1). exact D1.
      - exfalso. apply (M1 n2 Z2 L). apply (E n2). exact D2. }
    rewrite D1, D2. split; [discriminate|]. split; [reflexivity|].
    exact (f_equal l_pc (ct_sound d c pub OK _ _ ST xs1 xs2 n1)).
Qed.

(** Two units after calls with the same public inputs are called again,
    with the same public inputs: what can be seen of the call is the same.
    Nothing is assumed of the secrets of any call, nor of the registers. *)
Theorem ct_calls h e1 e2 ws1 ws2: after h e1 -> after h e2 ->
  (forall r, In r pub -> V (start e1 ws1) (KRpseudo r) = V (start e2 ws2) (KRpseudo r)) ->
  forall xs1 xs2 n, leak d (xs1 n) (nrun d xs1 (start e1 ws1) n) = leak d (xs2 n) (nrun d xs2 (start e2 ws2) n).
Proof.
  intros A1 A2 R. destruct (after_same h e1 A1 e2 A2) as (N & S & P). apply (ct_sound d c pub OK). apply start_started; auto.
Qed.

End CALLS.
