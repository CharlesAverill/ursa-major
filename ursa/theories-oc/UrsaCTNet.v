(** * Ursa Major: constant time, the netlist

    The theorem to read is [ct_run].  It is about two runs of the same
    netlist ([UrsaNetlist.ncyc]), one step for each clock cycle of the
    unit, and one for each instruction that the CPU executes for it
    ([serves]).  They start when the CPU has written START, agree on the
    public registers, and are arbitrary otherwise: in the secret
    parameters, in what earlier calls have left in the registers, in all
    answers of the memory, and in what the CPU writes back, unless it is
    public.  If [ct_check] accepts the design, then what can be seen of
    step [n] ([leak]) is the same in both, for every [n].

    So both stop in the same cycle, or neither stops.  [ct_calls]: for a
    sequence of calls from reset, and for calls within calls, the public
    inputs are all that has to be the same.

    Nothing is said of the software itself: what it does before START and
    after DONE, and how long it takes to serve the unit.  What it gets from
    the unit at an upcall is a part of [leak]. *)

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
  l_store: option (Z * Z);       (**r a posted store: address, size *)
  l_upcall: option (list Z)      (**r at an upcall: what the software sees ([UrsaCT.handed]) *)
}.

Definition leak (d: kdesign) (y: policy) (xt: Z -> Z -> Z -> Z) (e: kenv d) : leakage :=
  let s := with_ext xt (regs_of d e) in
  let value x := snd (eval_kexpr (kreg_width d) s x) in
  {| l_cmd := s KRcmd; l_status := s KRstatus; l_pc := s KRpc;
     l_reqs := map (fun q => (fst (fst q), value (snd (fst q)), value (snd q))) (wires d);
     l_store := match posted d (s KRcmd) (s KRstatus) (s KRpc) with Some (sz, _) => Some (s KRret, sz) | None => None end;
     l_upcall := option_map (fun u => map (fun r => s (KRpseudo r)) (handed y u)) (called y (s KRcmd) (s KRstatus) (s KRpc)) |}.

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

(** The upcall at which the unit has stopped, if any. *)
Definition upcall (d: kdesign) (y: policy) (e: kenv d) : option service :=
  called y (regs_of d e KRcmd) (regs_of d e KRstatus) (regs_of d e KRpc).

(** The software has executed the instruction [u] for the unit [e], and
    resumed it as [e']: at a successor, and with the registers that it does
    not write as they were.  During a call, others can have used the unit:
    all registers that the stub does not keep are arbitrary, and the status
    can be DONE. *)
Record serves (d: kdesign) (u: service) (e e': kenv d) : Prop := {
  sv_cmd: regs_of d e' KRcmd = cmd_resume;
  sv_status: In (regs_of d e' KRstatus) (statuses u);
  sv_pc: exists m, In m (u_succs u) /\ regs_of d e' KRpc = mask (kd_pc_width d) (Zpos m);
  sv_kept: forall r, preserved u r = true -> regs_of d e' (KRpseudo r) = regs_of d e (KRpseudo r)
}.

(** The answers [xt1] and [xt2] to the requests of two units, in the state
    [e] of the first, are the same for each request whose answer the user
    declares public.  Of memory, this says: the declared loads find the
    same data in both runs. *)
Definition same_loads (d: kdesign) (y: policy) (xt1 xt2: Z -> Z -> Z -> Z) (e: kenv d) : Prop :=
  forall f a b, In (regs_of d e KRpc, KEext f a b) (y_loads y) ->
  let value x := snd (eval_kexpr (kreg_width d) (with_ext xt1 (regs_of d e)) x) in
  xt1 f (value a) (value b) = xt2 f (value a) (value b).

(** One step of a unit next to software. *)
Definition advance (d: kdesign) (y: policy) (xt: Z -> Z -> Z -> Z) (e e': kenv d) : Prop :=
  match upcall d y e with Some u => serves d u e e' | None => e' = nstep d xt e end.

(** [f 0], ..., [f N] are the states of a run.  (It can end at an upcall:
    the software need not resume the unit.) *)
Definition is_run (d: kdesign) (y: policy) (xs: nat -> Z -> Z -> Z -> Z) (f: nat -> kenv d) (N: nat) : Prop :=
  forall n, (n < N)%nat -> advance d y (xs n) (f n) (f (S n)).

(** What has to be the same of the software in two runs: at each upcall,
    the operands that the user releases; where it resumes the unit (for a
    condition, a function of the operands), and the status then; and the
    results that are public.  How long it takes can differ.  And of the
    memory: the answers that are declared public. *)
Record same_service (d: kdesign) (y: policy) (xs1 xs2: nat -> Z -> Z -> Z -> Z) (f1 f2: nat -> kenv d) (N: nat) : Prop := {
  ss_loads: forall n, (n <= N)%nat -> same_loads d y (xs1 n) (xs2 n) (f1 n);
  ss_release: forall n u, (n <= N)%nat -> upcall d y (f1 n) = Some u -> u_release u = true ->
    forall r, In r (u_ops u) -> regs_of d (f1 n) (KRpseudo r) = regs_of d (f2 n) (KRpseudo r);
  ss_next: forall n u, (n < N)%nat -> upcall d y (f1 n) = Some u ->
    regs_of d (f1 (S n)) KRpc = regs_of d (f2 (S n)) KRpc /\ regs_of d (f1 (S n)) KRstatus = regs_of d (f2 (S n)) KRstatus;
  ss_result: forall n u, (n < N)%nat -> upcall d y (f1 n) = Some u -> result_public u = true ->
    forall r, In r (u_defs u) -> regs_of d (f1 (S n)) (KRpseudo r) = regs_of d (f2 (S n)) (KRpseudo r)
}.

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

Variable y: policy.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d y c pub = true.

(** The two units are at the same point. *)
Definition together (e1 e2: kenv d) : Prop := exists p, In p c /\ prel p (V e1) (V e2).

Lemma same_agree p e1 e2 xt1 xt2: prel p (V e1) (V e2) -> same_loads d y xt1 xt2 e1 ->
  agree W y p (with_ext xt1 (V e1)) (with_ext xt2 (V e2)).
Proof.
  intros P S f a b H Ea Eb. destruct (said_in _ _ _ H) as (n & Q & IN). pose proof (P KRpc) as Pn. unfold rrel in Pn. cbn [at_point] in Pn.
  rewrite Q in Pn. destruct Pn as [Pn _]. rewrite <- Pn in IN. pose proof (S f a b IN) as X. cbv zeta in X.
  cbn [eval_kexpr with_ext]. rewrite <- Ea, <- Eb, X. reflexivity.
Qed.

Lemma tick_together p e1 e2 xt1 xt2: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) -> same_loads d y xt1 xt2 e1 ->
  exists q, In q c /\ prel q (V (ncyc d xt1 e1)) (V (ncyc d xt2 e2)) /\ p_cmd q = cmd_none.
Proof.
  intros B P SL. destruct (ct_points _ _ _ _ OK) as [WF _].
  destruct (point_cycle d y c p B _ _ (prel_ext p _ _ xt1 xt2 P) (same_agree _ _ _ _ _ P SL)) as (s1 & s2 & q & K1 & K2 & IN & R & K0). exists q. split; [exact IN|]. split; [|exact K0].
  assert (X: forall xt e s, kcycle W (kd_rule d) (with_ext xt (V e)) = Some s -> krel d s (ncyc d xt e)).
  { intros xt e s K. rewrite <- kcyc_ncyc. eapply krel_cycle; [exact WF | exact K | reflexivity|].
    intros r i M. unfold with_ext. destruct r; try exact (krel_regs e _ _ M). rewrite kmap_ext in M. discriminate. }
  exact (prel_krel q _ _ _ _ (X _ _ _ K1) (X _ _ _ K2) R).
Qed.

Lemma store_together p e1 e2 x: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) ->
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
  destruct Z0 as [Zk Zs]. destruct (point_store d y c p B _ _ P Zk Zs) as (n & sz & nx & Q & PO & RT & q & IN & Q1 & Q2 & Q3 & Q4).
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

Lemma step_together p e1 e2 xt1 xt2: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) -> same_loads d y xt1 xt2 e1 ->
  together (nstep d xt1 e1) (nstep d xt2 e2).
Proof.
  intros B P SL. unfold nstep.
  assert (S: posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc) = posted d (V e2 KRcmd) (V e2 KRstatus) (V e2 KRpc)).
  { pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
    destruct Pk as [-> ->], Ps as [-> ->]. destruct (p_pc p); [destruct Pn as [-> ->] | rewrite Pn]; reflexivity. }
  rewrite <- S. destruct (posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc)) as [[sz nx]|] eqn:E.
  - apply (store_together p e1 e2 _ B P E).
  - destruct (tick_together p e1 e2 xt1 xt2 B P SL) as (q & IN & R & _). exists q. auto.
Qed.

(** At an upcall. *)
Lemma called_point p e1 e2 u: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) -> upcall d y e1 = Some u ->
  p_cmd p = cmd_none /\ p_status p = st_upcall /\
  ((u_release u = true -> forall r, In r (u_ops u) -> V e1 (KRpseudo r) = V e2 (KRpseudo r)) ->
   (forall r, In r (handed y u) -> V e1 (KRpseudo r) = V e2 (KRpseudo r)) /\
   forall e1' e2', serves d u e1 e1' -> serves d u e2 e2' ->
     V e1' KRpc = V e2' KRpc -> V e1' KRstatus = V e2' KRstatus ->
     (result_public u = true -> forall r, In r (u_defs u) -> V e1' (KRpseudo r) = V e2' (KRpseudo r)) -> together e1' e2').
Proof.
  intros B P E. unfold upcall in E.
  pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in Pk, Ps, Pn. cbn [at_point] in Pk, Ps, Pn.
  assert (Z0: p_cmd p = cmd_none /\ p_status p = st_upcall).
  { unfold called in E. rewrite (proj1 Pk), (proj1 Ps) in E.
    destruct (Z.eqb_spec (p_cmd p) cmd_none); [|discriminate]. destruct (Z.eqb_spec (p_status p) st_upcall); [auto | discriminate]. }
  destruct Z0 as [Zk Zs]. split; [exact Zk|]. split; [exact Zs|]. intros RL.
  destruct (point_upcall d y c p B _ _ P Zk Zs) as (n & u' & Q & CU & H). rewrite Q in Pn.
  rewrite (proj1 Pk), (proj1 Ps), (proj1 Pn), Zk, Zs, CU in E. injection E as ->. destruct (H RL) as [H1 H2]. split; [exact H1|].
  intros e1' e2' [K1 S1 (m & IM & N1) KP1] [K2 _ _ KP2] EN ES ER.
  destruct (H2 m (V e1' KRstatus) (V e1') (V e2') IM S1) as (q & IN & R); auto.
  - split; [exact N1 | rewrite <- EN; exact N1].
  - exists q. auto.
Qed.

Lemma leak_same p e1 e2 xt1 xt2: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) -> same_loads d y xt1 xt2 e1 ->
  (forall u, upcall d y e1 = Some u -> u_release u = true -> forall r, In r (u_ops u) -> V e1 (KRpseudo r) = V e2 (KRpseudo r)) ->
  leak d y xt1 e1 = leak d y xt2 e2.
Proof.
  intros B P SL RL. pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
  assert (Q1: V e1 KRcmd = V e2 KRcmd) by (destruct Pk; congruence). assert (Q2: V e1 KRstatus = V e2 KRstatus) by (destruct Ps; congruence).
  assert (Q3: V e1 KRpc = V e2 KRpc) by (destruct (p_pc p); [destruct Pn; congruence | exact Pn]).
  unfold leak. cbn [with_ext]. f_equal; auto.
  - apply map_ext_in. intros [[f a] b] IN. cbn [fst snd].
    destruct (point_requests d y c p B _ _ (prel_ext p _ _ xt1 xt2 P) (same_agree _ _ _ _ _ P SL) f a b IN) as [-> ->]. reflexivity.
  - rewrite <- Q1, <- Q2, <- Q3. destruct (posted d (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc)) as [[sz nx]|] eqn:E; [|reflexivity].
    destruct (store_together p e1 e2 _ B P E) as [-> _]. reflexivity.
  - rewrite <- Q1, <- Q2, <- Q3. destruct (called y (V e1 KRcmd) (V e1 KRstatus) (V e1 KRpc)) as [u|] eqn:E; [|reflexivity].
    cbn [option_map]. f_equal. destruct (called_point p e1 e2 u B P E) as (_ & _ & H). apply map_ext_in. exact (proj1 (H (RL u E))).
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

Lemma run_together xs1 xs2 f1 f2 N: started d pub (f1 O) (f2 O) -> is_run d y xs1 f1 N -> is_run d y xs2 f2 N -> same_service d y xs1 xs2 f1 f2 N ->
  forall n, (n <= N)%nat -> exists p, (In p (start_points pub) \/ In p c) /\ (n <> O -> In p c) /\ prel p (V (f1 n)) (V (f2 n)).
Proof.
  intros ST R1 R2 [SL RL NX RS]. destruct (ct_points _ _ _ _ OK) as [_ B]. induction n as [|n IH]; intros L.
  - destruct (started_at _ _ ST) as (p & IN & P). exists p. split; [auto|]. split; [congruence | exact P].
  - destruct (IH ltac:(lia)) as (p & IN & _ & P). specialize (B p IN).
    assert (T: together (f1 (S n)) (f2 (S n))).
    { pose proof (R1 n ltac:(lia)) as X1. pose proof (R2 n ltac:(lia)) as X2. unfold advance in X1, X2.
      assert (E: upcall d y (f2 n) = upcall d y (f1 n)).
      { pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
        unfold upcall. destruct Pk as [-> ->], Ps as [-> ->]. destruct (p_pc p); [destruct Pn as [-> ->] | rewrite Pn]; reflexivity. }
      rewrite E in X2. destruct (upcall d y (f1 n)) as [u|] eqn:U.
      - destruct (called_point p _ _ u B P U) as (_ & _ & H). destruct (H (RL n u ltac:(lia) U)) as [_ H2].
        destruct (NX n u ltac:(lia) U) as [N1 N2]. apply H2; auto. exact (RS n u ltac:(lia) U).
      - rewrite X1, X2. eapply step_together; eauto. apply SL. lia. }
    destruct T as (q & IN' & P'). exists q. auto.
Qed.

End DESIGN.

(** What can be seen of a unit does not depend on what is secret. *)
Theorem ct_run d y c pub: ct_check d y c pub = true ->
  forall xs1 xs2 f1 f2 N, started d pub (f1 O) (f2 O) -> is_run d y xs1 f1 N -> is_run d y xs2 f2 N -> same_service d y xs1 xs2 f1 f2 N ->
  forall n, (n <= N)%nat -> leak d y (xs1 n) (f1 n) = leak d y (xs2 n) (f2 n).
Proof.
  intros OK xs1 xs2 f1 f2 N ST R1 R2 SS n L. destruct (run_together d y c pub OK xs1 xs2 f1 f2 N ST R1 R2 SS n L) as (p & IN & _ & P).
  destruct (ct_points _ _ _ _ OK) as [_ B]. apply (leak_same d y c p _ _ _ _ (B p IN) P (ss_loads _ _ _ _ _ _ _ SS n L)). exact (fun u => ss_release _ _ _ _ _ _ _ SS n u L).
Qed.

(** Both units have a given status at the same steps. *)
Corollary ct_same_end d y c pub: ct_check d y c pub = true ->
  forall xs1 xs2 f1 f2 N, started d pub (f1 O) (f2 O) -> is_run d y xs1 f1 N -> is_run d y xs2 f2 N -> same_service d y xs1 xs2 f1 f2 N ->
  forall n, (n <= N)%nat -> regs_of d (f1 n) KRstatus = regs_of d (f2 n) KRstatus /\ regs_of d (f1 n) KRpc = regs_of d (f2 n) KRpc.
Proof.
  intros OK xs1 xs2 f1 f2 N ST R1 R2 SS n L. pose proof (ct_run d y c pub OK xs1 xs2 f1 f2 N ST R1 R2 SS n L) as E.
  split; [exact (f_equal l_status E) | exact (f_equal l_pc E)].
Qed.

(** *** Units that never ask the CPU *)

Definition no_cpu (c: list point) : bool := forallb (fun p => negb (Z.eqb (p_status p) st_upcall)) c.

(** Then a run is a function of the first state and the answers ([nrun]),
    and nothing is assumed of the software; of the memory, only what the
    user has declared ([y_loads], nothing by default). *)
Theorem ct_sound d y c pub: ct_check d y c pub = true -> no_cpu c = true ->
  forall e1 e2, started d pub e1 e2 ->
  forall xs1 xs2 n, (forall m, (m <= n)%nat -> same_loads d y (xs1 m) (xs2 m) (nrun d xs1 e1 m)) -> leak d y (xs1 n) (nrun d xs1 e1 n) = leak d y (xs2 n) (nrun d xs2 e2 n).
Proof.
  intros OK NC e1 e2 ST xs1 xs2 n SL. destruct (ct_points _ _ _ _ OK) as [_ B].
  assert (T: exists p, (In p (start_points pub) \/ In p c) /\ prel p (regs_of d (nrun d xs1 e1 n)) (regs_of d (nrun d xs2 e2 n))).
  { induction n as [|n IH]; [|destruct IH as (p & IN & P); [intros m L; apply SL; lia|]]; cbn [nrun]; [destruct (started_at _ _ _ _ ST) as (p & IN & P); eauto|].
    destruct (step_together d y c pub OK p _ _ (xs1 n) (xs2 n) (B p IN) P (SL n (Nat.le_succ_diag_r n))) as (q & IN' & P'). eauto. }
  destruct T as (p & IN & P). apply (leak_same d y c p _ _ _ _ (B p IN) P (SL n (le_n n))). intros u U _. exfalso.
  destruct (called_point d y c p _ _ u (B p IN) P U) as (K & S & _). destruct IN as [IN|IN].
  - unfold start_points in IN. apply in_map_iff in IN. destruct IN as (s & <- & _). discriminate.
  - unfold no_cpu in NC. rewrite forallb_forall in NC. specialize (NC p IN). rewrite S in NC. discriminate.
Qed.

(** ** Calls after calls, and within calls

    [started] asks that the last call has left the same [status] and [pc]
    in both units.  From reset, this is so by itself: whether and where a
    call ends depends on the public inputs only. *)

Section CALLS.

Variable d: kdesign.
Variable y: policy.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d y c pub = true.
Notation V := (regs_of d).

(** The CPU writes any pseudo-registers with any values, and then START. *)
Definition start (e: kenv d) (ws: list (positive * Z)) : kenv d :=
  kput d (fold_left (fun e w => kput d e (kreg_index (KRpseudo (fst w))) (snd w)) ws e) (kreg_index KRcmd) cmd_start.

Definition same_public (e1 e2: kenv d) : Prop := forall r, In r pub -> V e1 (KRpseudo r) = V e2 (KRpseudo r).

(** The call ends in step [N]: the first one at whose beginning the unit is
    DONE, after START. *)
Definition ends (f: nat -> kenv d) (N: nat) : Prop :=
  N <> O /\ V (f N) KRstatus = st_done /\ forall m, m <> O -> (m < N)%nat -> V (f m) KRstatus <> st_done.

(** Two units after the same calls from reset, but for what is secret.  The
    last call can have ended; or it has stopped at an upcall, and is still
    there: then the next call is one that the CPU makes while it serves the
    unit, or the unit was left there by a tail call. *)
Inductive after : kenv d -> kenv d -> Prop :=
  | after_reset: after (kreset d) (kreset d)
  | after_done e1 e2 ws1 ws2 xs1 xs2 f1 f2 N1 N2:
      after e1 e2 -> f1 O = start e1 ws1 -> f2 O = start e2 ws2 -> same_public (f1 O) (f2 O) ->
      is_run d y xs1 f1 N1 -> is_run d y xs2 f2 N2 -> same_service d y xs1 xs2 f1 f2 (Nat.min N1 N2) ->
      ends f1 N1 -> ends f2 N2 -> after (f1 N1) (f2 N2)
  | after_stop e1 e2 ws1 ws2 xs1 xs2 f1 f2 N:
      after e1 e2 -> f1 O = start e1 ws1 -> f2 O = start e2 ws2 -> same_public (f1 O) (f2 O) ->
      is_run d y xs1 f1 N -> is_run d y xs2 f2 N -> same_service d y xs1 xs2 f1 f2 N ->
      V (f1 N) KRstatus = st_upcall -> after (f1 N) (f2 N).

Lemma pseudo_widx p: kreg_of_widx (kreg_index (KRpseudo p)) = Some (KRpseudo p).
Proof.
  unfold kreg_of_widx, kreg_of_idx. unfold kreg_index.
  repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
  destruct (Z_lt_dec 16 (16 + Zpos p)); [|lia]. do 2 f_equal. lia.
Qed.

Lemma put_pseudo e p z r: match r with KRpseudo _ => False | _ => True end -> V (kput d e (kreg_index (KRpseudo p)) z) r = V e r.
Proof.
  intros H. pose proof (krel_put d _ _ (kreg_index (KRpseudo p)) z (krel_regs d e)) as R. rewrite (regs_krel d _ _ r R), kwrite_idx.
  rewrite pseudo_widx. unfold kset. destruct (kreg_eq r (KRpseudo p)) as [->|]; [contradiction|]. unfold regs_of. destruct (kmap d r); reflexivity.
Qed.

(** The register that is written, if the unit has it. *)
Lemma put_pseudo_at e p z r: V (kput d e (kreg_index (KRpseudo p)) z) (KRpseudo r) =
  if peq r p then match kmap d (KRpseudo p) with Some _ => mask 64 z | None => 0 end else V e (KRpseudo r).
Proof.
  pose proof (krel_put d _ _ (kreg_index (KRpseudo p)) z (krel_regs d e)) as R. rewrite (regs_krel d _ _ _ R), kwrite_idx, pseudo_widx.
  unfold kset. destruct (peq r p) as [->|N].
  - destruct (kreg_eq (KRpseudo p) (KRpseudo p)); [reflexivity | congruence].
  - destruct (kreg_eq (KRpseudo r) (KRpseudo p)) as [E|]; [congruence|]. unfold regs_of. destruct (kmap d (KRpseudo r)); reflexivity.
Qed.

Lemma own_value e p: match kmap d (KRpseudo p) with Some _ => mask 64 (V e (KRpseudo p)) | None => 0 end = V e (KRpseudo p).
Proof.
  unfold regs_of. destruct (kmap d (KRpseudo p)) as [i|] eqn:M; [|reflexivity].
  pose proof (bz_range (getenv (REnv (kn d)) e i)) as B. unfold mask. rewrite two_power_nat_equiv.
  assert (L: 2 ^ Z.of_nat (krw d i) = 2 ^ Z.of_nat 64) by (rewrite (kmap_rw _ _ _ M); reflexivity). apply Z.mod_small. lia.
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

Lemma run_less xs f N n: is_run d y xs f N -> (n <= N)%nat -> is_run d y xs f n.
Proof. intros R L m H. apply R. lia. Qed.

(** What the calls leave in [status] and [pc]. *)
Lemma after_same e1 e2: after e1 e2 -> V e1 KRstatus <> st_busy /\ V e1 KRstatus = V e2 KRstatus /\ V e1 KRpc = V e2 KRpc.
Proof.
  induction 1 as [|e1 e2 ws1 ws2 xs1 xs2 f1 f2 N1 N2 A (N & S & P) F1 F2 PB R1 R2 SS (Z1 & D1 & M1) (Z2 & D2 & M2)
                  |e1 e2 ws1 ws2 xs1 xs2 f1 f2 N A (NB & S & P) F1 F2 PB R1 R2 SS U].
  - split; [|auto]. unfold regs_of. destruct (ctl_mapped d KRstatus I) as [i M]. rewrite M.
    unfold kreset, kenc. rewrite getenv_create, bz_kbits, (kreg_at_map d _ _ M). cbn [kinit]. rewrite Z.mod_0_l by (apply Z.pow_nonzero; lia). discriminate.
  - assert (ST: started d pub (f1 O) (f2 O)) by (rewrite F1, F2 in *; apply start_started; auto).
    pose proof (ct_same_end d y c pub OK xs1 xs2 f1 f2 (Nat.min N1 N2) ST (run_less _ _ _ _ R1 (Nat.le_min_l _ _)) (run_less _ _ _ _ R2 (Nat.le_min_r _ _)) SS) as E.
    assert (N1 = N2) as <-.
    { destruct (Nat.lt_trichotomy N1 N2) as [L|[L|L]]; [|exact L|].
      - exfalso. apply (M2 N1 Z1 L). rewrite <- (proj1 (E N1 ltac:(lia))). exact D1.
      - exfalso. apply (M1 N2 Z2 L). rewrite (proj1 (E N2 ltac:(lia))). exact D2. }
    rewrite D1, D2. split; [discriminate|]. split; [reflexivity | exact (proj2 (E N1 ltac:(lia)))].
  - assert (ST: started d pub (f1 O) (f2 O)) by (rewrite F1, F2 in *; apply start_started; auto).
    pose proof (ct_same_end d y c pub OK xs1 xs2 f1 f2 N ST R1 R2 SS N (le_n _)) as [E1 E2]. rewrite U. split; [discriminate|]. rewrite <- U. auto.
Qed.

(** Two units after such calls are called again, with the same public
    inputs: what can be seen of the call is the same.  Nothing is assumed
    of the secrets of any call, nor of the registers. *)
Theorem ct_calls e1 e2 ws1 ws2 xs1 xs2 f1 f2 N: after e1 e2 -> f1 O = start e1 ws1 -> f2 O = start e2 ws2 -> same_public (f1 O) (f2 O) ->
  is_run d y xs1 f1 N -> is_run d y xs2 f2 N -> same_service d y xs1 xs2 f1 f2 N ->
  forall n, (n <= N)%nat -> leak d y (xs1 n) (f1 n) = leak d y (xs2 n) (f2 n).
Proof.
  intros A F1 F2 PB. destruct (after_same e1 e2 A) as (N0 & S & P). apply (ct_run d y c pub OK).
  rewrite F1, F2 in *. apply start_started; auto.
Qed.

(** *** The stub

    The stub writes the results and the registers that it has kept, then
    the next node to [pc], then RESUME ([HWStub.writeback]).  If no other
    call used the unit meanwhile, that is a service. *)
Theorem writeback_serves u e ws m: upcall d y e = Some u -> In m (u_succs u) ->
  (forall r z, In (r, z) ws -> In r (u_defs u) \/ z = V e (KRpseudo r)) ->
  serves d u e (kput d (kput d (fold_left (fun e w => kput d e (kreg_index (KRpseudo (fst w))) (snd w)) ws e) (kreg_index KRpc) (Zpos m)) (kreg_index KRcmd) cmd_resume).
Proof.
  intros U IM WS. set (e0 := fold_left _ ws e).
  assert (X: V e0 KRstatus = V e KRstatus /\ (forall r, preserved u r = true -> V e0 (KRpseudo r) = V e (KRpseudo r))).
  { subst e0. assert (G: forall ws e', (forall r z, In (r, z) ws -> In r (u_defs u) \/ z = V e (KRpseudo r)) ->
      V e' KRstatus = V e KRstatus -> (forall r, preserved u r = true -> V e' (KRpseudo r) = V e (KRpseudo r)) ->
      let e0 := fold_left (fun e w => kput d e (kreg_index (KRpseudo (fst w))) (snd w)) ws e' in
      V e0 KRstatus = V e KRstatus /\ (forall r, preserved u r = true -> V e0 (KRpseudo r) = V e (KRpseudo r))).
    { clear ws WS. induction ws as [|[r z] ws IH]; intros e' WS S0 K0; cbn [fold_left fst snd]; [auto|]. apply IH.
      - intros r0 z0 IN. apply WS. right. exact IN.
      - rewrite put_pseudo by exact I. exact S0.
      - intros r0 PR. rewrite put_pseudo_at. destruct (peq r0 r) as [->|]; [|auto].
        destruct (WS r z (or_introl eq_refl)) as [D| ->].
        + exfalso. unfold preserved in PR. rewrite (proj2 (mem_in r (u_defs u)) D) in PR. discriminate.
        + apply own_value. }
    apply G; auto. }
  destruct X as [X1 X2]. constructor; intros; rewrite ?(regs_put d _ KRcmd), ?(regs_put d _ KRpc) by auto;
    repeat match goal with |- context [kreg_eq ?a ?b] => destruct (kreg_eq a b); [try discriminate; try congruence | try congruence] end.
  - reflexivity.
  - rewrite X1. left. unfold upcall, called in U. destruct (Z.eqb (V e KRcmd) cmd_none); [|discriminate].
    destruct (Z.eqb_spec (V e KRstatus) st_upcall); [auto | discriminate].
  - exists m. auto.
  - auto.
Qed.

End CALLS.
