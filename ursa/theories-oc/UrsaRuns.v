(** * Ursa Major: finite runs next to the circuits, whatever the timing

    What UrsaClock.v (units on their own clock) and UrsaMain.v (units that
    run while the CPU waits) share: which unit an MMIO call is about, runs
    of the waiting system for some timing ([prun]), and what the
    whole-program theorem says of a state that such a run reaches
    ([safe_run]). *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require Import Maps CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import Compopts CallConv Compiler RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra.
Require Clight RTL Asm RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require Import HWFast UrsaFastLift UrsaSplitFastproof.
Require Import Maps Op Registers RTL Locations Conventions Events CKLR Inject InjectFootprint Extends Injp Ext CAnew CA.
Require Import ValueAnalysis.
Require Import KIRwf RTLtoKIR UrsaCircuit UrsaUnit UrsaVRel UrsaKAsmStore HWFast HWFast0 HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaValues UrsaValuesDev UrsaFastEnd.
Require HWAddrproof.
Require Import Linking.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit.
Require Import UrsaClosed UrsaFromC.
Require Import UrsaLayout UrsaAdapterRef UrsaFlat UrsaPoll UrsaBus UrsaBusAsm UrsaBusWhole.
Require KoikaUnit UrsaNetlist.
From Stdlib Require Import Classical.

Require Import UrsaCircuitsWhole.
Require UrsaNoExt.
From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require ClassicalEpsilon.

Local Open Scope Z_scope.

(** Which unit an MMIO call is about: the first argument. *)
Definition arg1 (rs: Asm.regset) (m: mem) : val := List.hd Vundef (asm_args (mmio_read_sig MK_i64) rs m).
Definition names_unit (q: query Asm.li_asm) (u: int) : Prop := arg1 (fst q) (snd q) = Vint u.

Lemma read_args kk rs m: exists l, asm_args (mmio_read_sig kk) rs m = arg1 rs m :: l.
Proof.
  unfold arg1, asm_args, loc_arguments. change Archi.ptr64 with true. cbv iota.
  destruct kk, Archi.win64; eexists; reflexivity.
Qed.

Lemma write_args kk rs m: exists l, asm_args (mmio_write_sig kk) rs m = arg1 rs m :: l.
Proof.
  unfold arg1, asm_args, loc_arguments. change Archi.ptr64 with true. cbv iota.
  destruct kk, Archi.win64; eexists; reflexivity.
Qed.


(** Whose step it is: the CPU's, a clock cycle of a unit, or a read of its
    status that got BUSY. *)
Inductive label : Type := Cpu | Clock (u: int) | Busy (u: int).

(** ** Runs without end *)

(** A sequence of runs, of which infinitely many have a step, is a behavior
    without end. *)
Section ENDLESS.

Variable L: Closed.semantics.
Variables (st: nat -> Closed.state L) (tr: nat -> trace).
Hypothesis RUN: forall i, star (Closed.step L) (Closed.globalenv L) (st i) (tr i) (st (Datatypes.S i)).
Hypothesis MORE: forall i, exists j, (i <= j)%nat /\ plus (Closed.step L) (Closed.globalenv L) (st j) (tr j) (st (Datatypes.S j)).

Lemma run_silent i0: (forall j, (i0 <= j)%nat -> tr j = E0) -> forall n i, (i0 <= i)%nat -> star (Closed.step L) (Closed.globalenv L) (st i) E0 (st (i + n)%nat).
Proof.
  intros Z n. induction n as [|n IH]; intros i LE; [rewrite Nat.add_0_r; apply star_refl|].
  replace (i + Datatypes.S n)%nat with (Datatypes.S (i + n)) by lia. change E0 with (E0 ** E0).
  eapply star_trans; [exact (IH i LE) | | reflexivity]. rewrite <- (Z (i + n)%nat) by lia. apply RUN.
Qed.

Lemma run_silent_forever i0: (forall j, (i0 <= j)%nat -> tr j = E0) ->
  forall s, (exists i, (i0 <= i)%nat /\ star (Closed.step L) (Closed.globalenv L) s E0 (st i)) -> forever_silent (Closed.step L) (Closed.globalenv L) s.
Proof.
  intros Z. cofix CIH. intros s (i & LE & ST).
  destruct (MORE i) as (j & LJ & PL). rewrite (Z j) in PL by lia.
  assert (P: plus (Closed.step L) (Closed.globalenv L) s E0 (st (Datatypes.S j))).
  { change E0 with (E0 ** E0). eapply star_plus_trans; [exact ST | | reflexivity].
    change E0 with (E0 ** E0). eapply star_plus_trans; [| exact PL | reflexivity].
    replace j with (i + (j - i))%nat by lia. eapply run_silent; eauto. }
  inversion P as [x t1 s1 t2 y t A B E]; subst. symmetry in E. apply Eapp_E0_inv in E. destruct E as [-> ->].
  econstructor; [exact A|]. apply CIH. exists (Datatypes.S j). split; [lia | exact B].
Qed.

Fixpoint seg (i n: nat) : trace := match n with O => E0 | Datatypes.S n => tr i ** seg (Datatypes.S i) n end.

Lemma run_seg n: forall i, star (Closed.step L) (Closed.globalenv L) (st i) (seg i n) (st (i + n)%nat).
Proof.
  induction n as [|n IH]; intros i; [rewrite Nat.add_0_r; apply star_refl|]. cbn [seg].
  replace (i + Datatypes.S n)%nat with (Datatypes.S i + n)%nat by lia. eapply star_trans; [apply RUN | apply IH | reflexivity].
Qed.

Lemma seg_nonempty n: forall i, tr (i + n)%nat <> E0 -> seg i (Datatypes.S n) <> E0.
Proof.
  induction n as [|n IH]; intros i N E.
  - rewrite Nat.add_0_r in N. cbn in E. apply Eapp_E0_inv in E. tauto.
  - cbn [seg] in E. apply Eapp_E0_inv in E. destruct E as [_ E]. refine (IH (Datatypes.S i) _ E).
    replace (Datatypes.S i + n)%nat with (i + Datatypes.S n)%nat by lia. exact N.
Qed.

Lemma seg_app n: forall i m, seg i (n + m) = seg i n ** seg (i + n)%nat m.
Proof.
  induction n as [|n IH]; intros i m; [rewrite Nat.add_0_r; reflexivity|]. cbn [seg Nat.add]. rewrite IH, Eapp_assoc.
  replace (Datatypes.S i + n)%nat with (i + Datatypes.S n)%nat by lia. reflexivity.
Qed.

Lemma seg_silent n: forall i, (forall j, (i <= j)%nat -> tr j = E0) -> seg i n = E0.
Proof. induction n as [|n IH]; intros i Z; [reflexivity|]. cbn [seg]. rewrite (Z i) by lia. apply IH. intros j J. apply Z. lia. Qed.

(** [b] is what this infinite run does: all of its events, and no end. *)
Definition is_run (b: program_behavior) : Prop :=
  match b with
  | Diverges t => exists i, t = seg O i /\ forall j, (i <= j)%nat -> tr j = E0
  | Reacts T => (forall i, exists j, (i <= j)%nat /\ tr j <> E0) /\ forall i, exists T', T = seg O i *** T'
  | _ => False
  end.

Theorem run_endless: exists b, state_behaves L (st O) b /\ is_run b.
Proof.
  destruct (classic (exists i0, forall j, (i0 <= j)%nat -> tr j = E0)) as [(i0 & Z)|N].
  - exists (Diverges (seg O i0)). split; [|exists i0; auto]. eapply state_diverges; [exact (run_seg i0 O)|].
    apply (run_silent_forever i0 Z). exists i0. split; [lia | apply star_refl].
  - assert (X: forall i, exists n, tr (i + n)%nat <> E0).
    { intros i. apply NNPP. intros H. apply N. exists i. intros j J. apply NNPP. intros K. apply H. exists (j - i)%nat.
      replace (i + (j - i))%nat with j by lia. exact K. }
    set (nx := fun i => proj1_sig (ClassicalEpsilon.constructive_indefinite_description _ (X i))).
    assert (NX: forall i, tr (i + nx i)%nat <> E0) by (intros i; exact (proj2_sig (ClassicalEpsilon.constructive_indefinite_description _ (X i)))).
    set (T := cofix T (i: nat) : traceinf' := Econsinf' (seg i (Datatypes.S (nx i))) (T (i + Datatypes.S (nx i))%nat) (seg_nonempty (nx i) i (NX i))).
    assert (U: forall i, traceinf_of_traceinf' (T i) = seg i (Datatypes.S (nx i)) *** traceinf_of_traceinf' (T (i + Datatypes.S (nx i))%nat)).
    { intros i. rewrite (unroll_traceinf' (T i)) at 1. cbn [T]. apply traceinf_traceinf'_app. }
    exists (Reacts (traceinf_of_traceinf' (T O))). split; [apply state_reacts; clear U|split].
    + generalize O. cofix CIH. intros i.
      rewrite (unroll_traceinf' (T i)). cbn [T]. rewrite traceinf_traceinf'_app.
      eapply forever_reactive_intro; [exact (run_seg _ i) | exact (seg_nonempty _ _ (NX i)) | exact (CIH _)].
    + intros i. destruct (X i) as (n & NE). exists (i + n)%nat. split; [lia | exact NE].
    + assert (G: forall n i, exists T', traceinf_of_traceinf' (T i) = seg i n *** T').
      { induction n as [n IH] using lt_wf_ind. intros i. rewrite U. destruct (Nat.le_gt_cases n (Datatypes.S (nx i))) as [LE|GT].
        - exists (seg (i + n)%nat (Datatypes.S (nx i) - n) *** traceinf_of_traceinf' (T (i + Datatypes.S (nx i))%nat)).
          rewrite <- Eappinf_assoc, <- seg_app. do 2 f_equal. lia.
        - destruct (IH (n - Datatypes.S (nx i))%nat ltac:(lia) (i + Datatypes.S (nx i))%nat) as (T' & E). exists T'.
          rewrite E, <- Eappinf_assoc, <- seg_app. do 2 f_equal. lia. }
      intros i. apply G.
Qed.

End ENDLESS.

(** ** The timing of an infinite run

    A step of the hardware is some clock cycles that the CPU learns of and
    an action of the CPU, or a BUSY.  If each BUSY has a clock cycle after
    it, or there are finitely many, then there is a [timing], which says
    how many BUSY come before each clock cycle. *)
Inductive kind : Type := Ticks (n: nat) | Waits.

Definition fair_kinds (k: nat -> kind) : Prop :=
  forall i, (exists j n, (i <= j)%nat /\ k j = Ticks (Datatypes.S n)) \/ (exists n, forall j, (n <= j)%nat -> k j <> Waits).

(** The timing before a step, from the timing after it. *)
Definition before (k: kind) (o: timing) : timing :=
  match k with
  | Ticks n => fun j => if Nat.ltb j n then O else o (j - n)%nat
  | Waits => fun j => match j with O => Datatypes.S (o O) | _ => o j end
  end.

Section TIMING.

Variable k: nat -> kind.
Hypothesis FAIR: fair_kinds k.

(** Counting the BUSY of the first [m] steps from [i]. *)
Fixpoint counts (m: nat) (i: nat) : timing :=
  match m with O => fun _ => O | Datatypes.S m => before (k i) (counts m (Datatypes.S i)) end.

Definition settles (i j v: nat) : Prop := exists M, forall m, (M <= m)%nat -> counts m i j = v.

Lemma settles_prev i j v: settles (Datatypes.S i) j v ->
  match k i with
  | Ticks n => settles i (j + n)%nat v
  | Waits => settles i j (match j with O => Datatypes.S v | _ => v end)
  end.
Proof.
  intros (M & X). destruct (k i) as [n|] eqn:K; exists (Datatypes.S M); intros [|m] LE; try lia; cbn [counts]; rewrite K; cbn [before].
  - destruct (Nat.ltb_spec (j + n) n); [lia|]. replace (j + n - n)%nat with j by lia. apply X. lia.
  - destruct j; rewrite X by lia; reflexivity.
Qed.

Lemma settles_ex: forall j i, exists v, settles i j v.
Proof.
  induction j as [j IHj] using lt_wf_ind. intros i.
  assert (BACK: forall d i0, (exists v, settles (i0 + d)%nat j v) -> (forall x, (i0 <= x < i0 + d)%nat -> forall n, k x <> Ticks (Datatypes.S n)) -> exists v, settles i0 j v).
  { induction d as [|d IHd]; intros i0 (v & V) NT; [rewrite Nat.add_0_r in V; eauto|].
    destruct (IHd (Datatypes.S i0)) as (w & W).
    - exists v. replace (Datatypes.S i0 + d)%nat with (i0 + Datatypes.S d)%nat by lia. exact V.
    - intros x X. apply NT. lia.
    - pose proof (settles_prev _ _ _ W) as P. destruct (k i0) as [[|n]|] eqn:K.
      + rewrite Nat.add_0_r in P. eauto.
      + exfalso. exact (NT i0 ltac:(lia) n K).
      + eauto. }
  destruct (FAIR i) as [(j1 & n1 & LE & K1) | (n & NW)].
  - (* the first cycle from [i] on *)
    assert (FIRST: exists d n, k (i + d)%nat = Ticks (Datatypes.S n) /\ forall x, (i <= x < i + d)%nat -> forall m, k x <> Ticks (Datatypes.S m)).
    { assert (G: forall d, (exists n, k (i + d)%nat = Ticks (Datatypes.S n)) -> exists d n, k (i + d)%nat = Ticks (Datatypes.S n) /\ forall x, (i <= x < i + d)%nat -> forall m, k x <> Ticks (Datatypes.S m)).
      { induction d as [d IHd] using lt_wf_ind. intros (n & K).
        destruct (classic (exists d', (d' < d)%nat /\ exists m, k (i + d')%nat = Ticks (Datatypes.S m))) as [(d' & LT & E)|N]; [eauto|].
        exists d, n. split; [exact K|]. intros x X m KX. apply N. exists (x - i)%nat. split; [lia|]. exists m. replace (i + (x - i))%nat with x by lia. exact KX. }
      apply (G (j1 - i)%nat). exists n1. replace (i + (j1 - i))%nat with j1 by lia. exact K1. }
    destruct FIRST as (d & n & K & NT). apply (BACK d i); [|exact NT].
    destruct (Nat.ltb_spec j (Datatypes.S n)).
    + exists O. exists 1%nat. intros [|m] M; [lia|]. cbn [counts]. rewrite K. cbn [before]. destruct (Nat.ltb_spec j (Datatypes.S n)); [reflexivity | lia].
    + destruct (IHj (j - Datatypes.S n)%nat ltac:(lia) (Datatypes.S (i + d))) as (v & V). pose proof (settles_prev _ _ _ V) as P. rewrite K in P.
      replace (j - Datatypes.S n + Datatypes.S n)%nat with j in P by lia. eauto.
  - (* no BUSY from [n] on *)
    assert (Z: forall m i0 j0, (n <= i0)%nat -> counts m i0 j0 = O).
    { induction m as [|m IHm]; intros i0 j0 L0; [reflexivity|]. cbn [counts]. pose proof (NW i0 L0) as NK. destruct (k i0); [|congruence].
      cbn [before]. destruct (Nat.ltb _ _); [reflexivity | apply IHm; lia]. }
    assert (G: forall d i0 j0, (n <= i0 + d)%nat -> exists v, settles i0 j0 v).
    { induction d as [|d IHd]; intros i0 j0 L0; [exists O, O; intros m _; apply Z; lia|].
      destruct (k i0) as [p|] eqn:K.
      - destruct (Nat.ltb_spec j0 p).
        + exists O, 1%nat. intros [|m] M; [lia|]. cbn [counts]. rewrite K. cbn [before]. destruct (Nat.ltb_spec j0 p); [reflexivity | lia].
        + destruct (IHd (Datatypes.S i0) (j0 - p)%nat ltac:(lia)) as (v & V). pose proof (settles_prev _ _ _ V) as P. rewrite K in P.
          replace (j0 - p + p)%nat with j0 in P by lia. eauto.
      - destruct (IHd (Datatypes.S i0) j0 ltac:(lia)) as (v & V). pose proof (settles_prev _ _ _ V) as P. rewrite K in P. eauto. }
    apply (G n i j). lia.
Qed.

Lemma settles_fun i j v w: settles i j v -> settles i j w -> v = w.
Proof. intros (M & X) (N & Y). rewrite <- (X (max M N)), <- (Y (max M N)) by lia. reflexivity. Qed.

Theorem timing_exists: exists o: nat -> timing, forall i, o i = before (k i) (o (Datatypes.S i)).
Proof.
  set (o := fun i j => proj1_sig (ClassicalEpsilon.constructive_indefinite_description _ (settles_ex j i))).
  assert (O1: forall i j, settles i j (o i j)) by (intros i j; exact (proj2_sig (ClassicalEpsilon.constructive_indefinite_description _ (settles_ex j i)))).
  exists o. intros i. apply functional_extensionality. intros j. destruct (k i) as [n|] eqn:K; cbn [before].
  - destruct (Nat.ltb_spec j n).
    + eapply settles_fun; [apply O1|]. exists 1%nat. intros [|m] M; [lia|]. cbn [counts]. rewrite K. cbn [before]. destruct (Nat.ltb_spec j n); [reflexivity | lia].
    + pose proof (settles_prev _ _ _ (O1 (Datatypes.S i) (j - n)%nat)) as P. rewrite K in P. replace (j - n + n)%nat with j in P by lia.
      exact (settles_fun _ _ _ _ (O1 i j) P).
  - pose proof (settles_prev _ _ _ (O1 (Datatypes.S i) j)) as P. rewrite K in P. destruct j; exact (settles_fun _ _ _ _ (O1 i _) P).
Qed.

End TIMING.

(** ** A deterministic program that goes silent for ever has no events
    after that *)
Section SILENT.

Variable L: Closed.semantics.
Hypothesis D: Closed.determinate L.

Lemma silent_only s t s': star (Closed.step L) (Closed.globalenv L) s t s' -> forever_silent (Closed.step L) (Closed.globalenv L) s -> t = E0.
Proof.
  induction 1 as [|s1 t1 s2 t2 s3 t A B IH E]; intros F; [reflexivity|]. inversion F as [x y A2 F2]; subst.
  destruct (Closed.sd_determ_3 D _ _ _ _ A A2) as [-> ->]. rewrite (IH F2). reflexivity.
Qed.

Lemma silent_back s s': star (Closed.step L) (Closed.globalenv L) s E0 s' -> forever_silent (Closed.step L) (Closed.globalenv L) s' -> forever_silent (Closed.step L) (Closed.globalenv L) s.
Proof.
  intros A F. remember E0 as t eqn:T. induction A as [|s1 t1 s2 t2 s3 t A B IH E]; [exact F|].
  subst. symmetry in E. apply Eapp_E0_inv in E. destruct E as [-> ->]. econstructor; [exact A | exact (IH eq_refl F)].
Qed.

(** From one state: [t1] and then silence, and more than [t1]. *)
Lemma silent_runs s ta s1: star (Closed.step L) (Closed.globalenv L) s ta s1 -> forever_silent (Closed.step L) (Closed.globalenv L) s1 -> forall t' s2, star (Closed.step L) (Closed.globalenv L) s (ta ** t') s2 -> t' = E0.
Proof.
  induction 1 as [s|s t1 x t2 s1 ta A B IH E]; intros F t' s2 R; [exact (silent_only _ _ _ R F)|]. subst ta.
  inversion R as [y E1 E2|y u1 x' u2 z u A2 B2 EQ]; subst.
  - symmetry in E2 || idtac. match goal with X: E0 = _ |- _ => rename X into X0 | X: _ = E0 |- _ => symmetry in X; rename X into X0 end.
    symmetry in X0. apply Eapp_E0_inv in X0. tauto.
  - pose proof (Closed.sd_determ_1 D _ _ _ _ _ A A2) as MT.
    pose proof (Closed.sd_traces D _ _ _ A) as L1. pose proof (Closed.sd_traces D _ _ _ A2) as L2.
    assert (EE: t1 = u1 /\ (t2 ** t') = u2).
    { rewrite Eapp_assoc in EQ. destruct t1 as [|e1 t1].
      - inv MT. auto.
      - destruct t1; cbn in L1; try lia. destruct u1 as [|e2 u1]; [inv MT|]. destruct u1; cbn in L2; try lia.
        cbn in EQ. injection EQ as E1 E2. subst. auto. }
    destruct EE as [<- <-]. assert (x = x') by (eapply (Closed.sd_determ_2 D); eauto). subst x'. exact (IH F _ _ B2).
Qed.

Lemma two_silent t1 t': program_behaves L (Diverges t1) -> program_behaves L (Diverges (t1 ** t')) -> t' = E0.
Proof.
  intros A B. inversion A as [s1 b1 I1 B1|]; subst. inversion B as [s2 b2 I2 B2|]; subst.
  rewrite (Closed.sd_initial_determ D _ _ I2 I1) in B2. inversion B1; subst. inversion B2; subst.
  match goal with X: star _ _ _ t1 _, F: forever_silent _ _ _, Y: star _ _ _ (t1 ** t') _ |- _ => exact (silent_runs _ _ _ X F _ _ Y) end.
Qed.

End SILENT.

Section RUNS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation G o := (circuits_whole base designs tick2 ans2 asm lib p1 o).

(** Cycles that the CPU learns of when it reads the status. *)
Inductive catch_up (q: query Asm.li_asm) : gdev -> gdev -> Prop :=
  | catch_nil g: catch_up q g g
  | catch_cons g1 g2 g3: gtick_asm base designs tick2 se g1 q g2 -> catch_up q g2 g3 -> catch_up q g1 g3.

Lemma placed_refl m: placed base m m.
Proof.
  constructor.
  - intros b o NV LV. destruct NV. unfold live in LV. eapply Mem.perm_valid_block; eauto.
  - intros b1 o1 b2 o2 NV _ LV _. destruct NV. unfold live in LV. eapply Mem.perm_valid_block; eauto.
Qed.

Notation gst := (Smallstep.state (Asm.semantics asm) * gdev)%type.

Definition zeros : timing := fun _ => O.

(** From [s1] to [s2], whatever the timing after that is. *)
Definition prun (s1: gst) (t: trace) (s2: gst) : Prop :=
  forall o2, exists o1, star (Closed.step (P zeros)) tt (s1, o1) t (s2, o2).

Lemma prun_refl s: prun s E0 s.
Proof. intros o. exists o. apply star_refl. Qed.

Lemma prun_trans s1 t1 s2 t2 s3: prun s1 t1 s2 -> prun s2 t2 s3 -> prun s1 (t1 ** t2) s3.
Proof.
  intros A B o3. destruct (B o3) as (o2 & SB). destruct (A o2) as (o1 & SA). exists o1. eapply star_trans; eauto.
Qed.

Definition g_mem (s: gst) : mem := asm_mem (snd (fst s)).

Lemma prun_one (s1: gst) t (s2: gst) :
  (forall o2, exists o1, gstep base designs tick2 ans2 (Asm.semantics asm) se (s1, o1) t (s2, o2)) ->
  placed base (g_mem s1) (g_mem s2) -> prun s1 t s2.
Proof.
  intros ST PL o2. destruct (ST o2) as (o1 & X). exists o1. apply star_one. split; [|exact PL].
  apply cstep_prog. exact X.
Qed.

Definition ocons (n: nat) (o: timing) : timing := fun k => match k with O => n | Datatypes.S k => o k end.

Lemma tnext_cons n o: tnext (ocons n o) = o.
Proof. reflexivity. Qed.

Definition omore (o: timing) : timing := ocons (Datatypes.S (o O)) (tnext o).

Lemma tless_more o: tless (omore o) = o.
Proof. apply functional_extensionality. intros [|k]; reflexivity. Qed.

Lemma ext_mem s q r s': Smallstep.at_external L s q -> Smallstep.after_external L s r s' ->
  asm_mem (snd s) = snd q /\ asm_mem (snd s') = snd r.
Proof. intros A B. split; [eapply at_mem; eauto | eapply after_mem; eauto]. Qed.

Lemma catch_prun s q g g': Smallstep.at_external L s q -> catch_up q g g' -> prun (s, g) E0 (s, g').
Proof.
  intros AT C. induction C as [g|g1 g2 g3 T C IH]; [apply prun_refl|].
  change E0 with (E0 ** E0). eapply prun_trans; [|exact IH]. apply prun_one; [|apply placed_refl].
  intros o2. exists (ocons O o2).
  exact (gstep_tick base designs tick2 ans2 (Asm.semantics asm) se s q g1 g2 (ocons O o2) AT eq_refl T).
Qed.

Lemma kupd_same k u x: kupd k u x u = x.
Proof. unfold kupd. destruct (Int.eq_dec u u); congruence. Qed.

(** *** Runs with a kind *)

(** Whatever the timing after it is [o2], before it is [before k o2]. *)
Definition kstar (k: kind) (s1: gst) (t: trace) (s2: gst) : Prop :=
  forall o2, star (Closed.step (P zeros)) tt (s1, before k o2) t (s2, o2).
Definition kplus (k: kind) (s1: gst) (t: trace) (s2: gst) : Prop :=
  forall o2, plus (Closed.step (P zeros)) tt (s1, before k o2) t (s2, o2).

Lemma kplus_prun k s1 t s2: kplus k s1 t s2 -> prun s1 t s2.
Proof. intros K o2. exists (before k o2). apply plus_star. apply K. Qed.

Lemma before_0 o: before (Ticks O) o = o.
Proof. apply functional_extensionality. intros j. cbn [before]. destruct (Nat.ltb_spec j O); [lia|]. f_equal. lia. Qed.

Lemma before_S n o: before (Ticks (Datatypes.S n)) o = ocons O (before (Ticks n) o).
Proof.
  apply functional_extensionality. intros [|j]; cbn [before ocons]; [reflexivity|].
  destruct (Nat.ltb_spec (Datatypes.S j) (Datatypes.S n)), (Nat.ltb_spec j n); try lia; reflexivity.
Qed.

Lemma before_waits o: before Waits o = omore o.
Proof. apply functional_extensionality. intros [|j]; reflexivity. Qed.

(** [n] cycles. *)
Inductive catch_n (q: query Asm.li_asm) : nat -> gdev -> gdev -> Prop :=
  | catch_O g: catch_n q O g g
  | catch_S n g1 g2 g3: gtick_asm base designs tick2 se g1 q g2 -> catch_n q n g2 g3 -> catch_n q (Datatypes.S n) g1 g3.

Lemma catch_count q g g': catch_up q g g' -> exists n, catch_n q n g g'.
Proof. induction 1 as [|g1 g2 g3 T _ (n & IH)]; [exists O; constructor | exists (Datatypes.S n); econstructor; eauto]. Qed.

(** The CPU learns of [n] cycles, and then does something. *)
Lemma kplus_catch s q n g g' t s2:
  Smallstep.at_external L s q -> catch_n q n g g' -> kplus (Ticks O) (s, g') t s2 -> kplus (Ticks n) (s, g) t s2.
Proof.
  intros AT C K. induction C as [g|n g1 g2 g3 T C IH]; [exact K|]. intros o2. rewrite before_S.
  change t with (E0 ** t). eapply plus_left; [| apply plus_star; exact (IH K o2) | reflexivity].
  split; [|apply placed_refl]. apply cstep_prog.
  exact (gstep_tick base designs tick2 ans2 (Asm.semantics asm) se s q g1 g2 (ocons O (before (Ticks n) o2)) AT eq_refl T).
Qed.

Lemma kplus_one (s1: gst) t (s2: gst) :
  (forall o, gstep base designs tick2 ans2 (Asm.semantics asm) se (s1, o) t (s2, o)) ->
  placed base (g_mem s1) (g_mem s2) -> kplus (Ticks O) s1 t s2.
Proof. intros ST PL o2. rewrite before_0. apply plus_one. split; [apply cstep_prog; apply ST | exact PL]. Qed.

Lemma kplus_tick s q g g': Smallstep.at_external L s q -> gtick_asm base designs tick2 se g q g' -> kplus (Ticks 1) (s, g) E0 (s, g').
Proof.
  intros AT T o2. rewrite before_S, before_0. apply plus_one. split; [|apply placed_refl]. apply cstep_prog.
  exact (gstep_tick base designs tick2 ans2 (Asm.semantics asm) se s q g g' (ocons O o2) AT eq_refl T).
Qed.

Lemma kplus_busy s q r g s': Smallstep.at_external L s q -> gbusy_asm designs se g q r -> Smallstep.after_external L s r s' ->
  placed base (asm_mem (snd s)) (asm_mem (snd s')) -> kplus Waits (s, g) E0 (s', g).
Proof.
  intros AT B AF PL o2. rewrite before_waits. apply plus_one. split; [|exact PL]. apply cstep_prog.
  pose proof (gstep_busy base designs tick2 ans2 (Asm.semantics asm) se _ _ _ _ g (omore o2) (o2 O) AT eq_refl B AF) as X.
  rewrite tless_more in X. exact X.
Qed.

(** An infinite run whose kinds are fair is one of the waiting system. *)
Theorem kinds_endless (x: nat -> gst) (tr: nat -> trace) (k: nat -> kind):
  fair_kinds k -> (forall i, kstar (k i) (x i) (tr i) (x (Datatypes.S i))) ->
  (forall i, exists j, (i <= j)%nat /\ kplus (k j) (x j) (tr j) (x (Datatypes.S j))) ->
  exists o b, state_behaves (P zeros) (x O, o) b /\ is_run tr b.
Proof.
  intros FK RUN MORE. destruct (timing_exists k FK) as (o & OE). exists (o O).
  apply (run_endless (P zeros) (fun i => (x i, o i)) tr).
  - intros i. pose proof (RUN i (o (Datatypes.S i))) as R0. rewrite <- OE in R0. exact R0.
  - intros i. destruct (MORE i) as (j & LE & R0). exists j. split; [exact LE|]. pose proof (R0 (o (Datatypes.S j))) as R1. rewrite <- OE in R1. exact R1.
Qed.

(** ** Fair clocks

    The CPU is not stopped for ever, and a unit whose status the CPU reads
    for ever gets clock cycles for ever. *)
Definition fair_run (lb: nat -> label) : Prop :=
  (forall i, exists j, (i <= j)%nat /\ forall u, lb j <> Clock u) /\
  (forall u i, (exists j, (i <= j)%nat /\ lb j = Clock u) \/ (exists n, forall j, (n <= j)%nat -> lb j <> Busy u)).

Lemma pigeon {A: Type} (Q: nat -> A -> Prop) (l: list A):
  (forall n, exists j a, (n <= j)%nat /\ In a l /\ Q j a) -> exists a, forall n, exists j, (n <= j)%nat /\ Q j a.
Proof.
  induction l as [|a l IH]; intros X; [destruct (X O) as (j & a & _ & IN & _); destruct IN|].
  destruct (classic (forall n, exists j, (n <= j)%nat /\ Q j a)) as [Y|N]; [eauto|].
  apply not_all_ex_not in N. destruct N as (n0 & N). apply IH. intros n.
  destruct (X (n + n0)%nat) as (j & b & LE & IN & HQ); destruct IN as [E|IN]; [subst b; exfalso; apply N; exists j; split; [lia | exact HQ]|].
  exists j, b. split; [lia | auto].
Qed.

(** If the CPU gets BUSY for ever, it is from one unit. *)
Lemma busy_forever (lb: nat -> label):
  (forall j u, lb j = Busy u -> exists x, dunit_of designs u = Some x) ->
  (forall n, exists j u, (n <= j)%nat /\ lb j = Busy u) -> exists u, forall n, exists j, (n <= j)%nat /\ lb j = Busy u.
Proof.
  intros DU X. apply (pigeon (fun j u => lb j = Busy u) (List.map (fun d => uid_of (kd_name (fst d))) designs)).
  intros n. destruct (X n) as (j & u & LE & B). exists j, u. split; [exact LE|]. split; [|exact B].
  destruct (DU _ _ B) as (d & D). unfold dunit_of in D. apply find_some in D. destruct D as [IN E].
  apply Int.same_if_eq in E. apply in_map_iff. exists d. split; [exact E | exact IN].
Qed.

(** Where the waiting system can go from [s] without an event, whatever the
    timing: on, or it has finished.  This will come from the source
    program. *)
Definition goes_on (s: gst) : Prop :=
  forall o s' o', star (Closed.step (P zeros)) tt (s, o) E0 (s', o') ->
    (exists i, Closed.final_state (P zeros) (s', o') i) \/
    (exists t s2, Closed.step (P zeros) tt (s', o') t s2).

Lemma goes_on_tick s q g g': Smallstep.at_external L s q -> gtick_asm base designs tick2 se g q g' ->
  goes_on (s, g) -> goes_on (s, g').
Proof.
  intros AT T GO o s' o' R. apply (GO (ocons O o)). change E0 with (E0 ** E0). eapply star_step; [|exact R | reflexivity].
  split; [|apply placed_refl]. apply cstep_prog.
  exact (gstep_tick base designs tick2 ans2 (Asm.semantics asm) se s q g g' (ocons O o) AT eq_refl T).
Qed.

(** The same, but where the program needs a block of memory there may be no
    room for it. *)
Definition never_stuck (s: gst) : Prop :=
  forall o s' o', star (Closed.step (P zeros)) tt (s, o) E0 (s', o') ->
    (exists i, Closed.final_state (P zeros) (s', o') i) \/
    (exists t s2, Closed.step (G zeros) tt (s', o') t s2).

Lemma goes_never_stuck s: goes_on s -> never_stuck s.
Proof. intros GO o s' o' ST. destruct (GO o s' o' ST) as [F|(t & s2 & X & _)]; [left; exact F | right; eauto]. Qed.

Lemma never_stuck_tick s q g g': Smallstep.at_external L s q -> gtick_asm base designs tick2 se g q g' ->
  never_stuck (s, g) -> never_stuck (s, g').
Proof.
  intros AT T GO o s' o' R. apply (GO (ocons O o)). change E0 with (E0 ** E0). eapply star_step; [|exact R | reflexivity].
  split; [|apply placed_refl]. apply cstep_prog.
  exact (gstep_tick base designs tick2 ans2 (Asm.semantics asm) se s q g g' (ocons O o) AT eq_refl T).
Qed.

(** The timing is part of the state: the steps are the same whichever the
    run starts with. *)
Lemma step_any o1 o2 s t s': Closed.step (P o1) tt s t s' -> Closed.step (P o2) tt s t s'.
Proof.
  intros [ST PL]. split; [|exact PL]. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - apply cstep_prog. exact ST1.
  - eapply cstep_env; [exact AT | exact EN | exact AF].
Qed.

Lemma star_any o1 o2 s t s': star (Closed.step (P o1)) tt s t s' -> star (Closed.step (P o2)) tt s t s'.
Proof. induction 1; [apply star_refl|]. eapply star_step; [eapply step_any; eassumption | eassumption | assumption]. Qed.

Lemma silent_any o1 o2: forall s, forever_silent (Closed.step (P o1)) tt s -> forever_silent (Closed.step (P o2)) tt s.
Proof. cofix CIH. intros s F. inversion F as [x y A B]; subst. econstructor; [exact (step_any o1 o2 _ _ _ A) | exact (CIH _ B)]. Qed.

Lemma reactive_any o1 o2: forall s T, forever_reactive (Closed.step (P o1)) tt s T -> forever_reactive (Closed.step (P o2)) tt s T.
Proof. cofix CIH. intros s T F. inversion F as [x y t T1 A N B]; subst. econstructor; [exact (star_any o1 o2 _ _ _ A) | exact N | exact (CIH _ _ B)]. Qed.

(** *** The same next to the units' specification *)

Notation V o := (compiled_whole lib p1 (nbproduct_asm (units_of designs) tick2 ans2 (Asm.semantics asm) o)).
Notation erase := (erase base designs tick2 ans2 asm lib p1 zeros).

Lemma vstep_any o1 o2 s t s': Closed.step (V o1) tt s t s' -> Closed.step (V o2) tt s t s'.
Proof.
  intros ST. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - apply cstep_prog. exact ST1.
  - eapply cstep_env; [exact AT | exact EN | exact AF].
Qed.

Lemma vstar_any o1 o2 s t s': star (Closed.step (V o1)) tt s t s' -> star (Closed.step (V o2)) tt s t s'.
Proof. induction 1; [apply star_refl|]. eapply star_step; [eapply vstep_any; eassumption | eassumption | assumption]. Qed.

Lemma vsilent_any o1 o2: forall s, forever_silent (Closed.step (V o1)) tt s -> forever_silent (Closed.step (V o2)) tt s.
Proof. cofix CIH. intros s F. inversion F as [x y A B]; subst. econstructor; [exact (vstep_any o1 o2 _ _ _ A) | exact (CIH _ B)]. Qed.

Lemma vreactive_any o1 o2: forall s T, forever_reactive (Closed.step (V o1)) tt s T -> forever_reactive (Closed.step (V o2)) tt s T.
Proof. cofix CIH. intros s T F. inversion F as [x y t T1 A N B]; subst. econstructor; [exact (vstar_any o1 o2 _ _ _ A) | exact N | exact (CIH _ _ B)]. Qed.

(** From [g], with no more events, the run comes to where the program needs
    a block of memory and there is no room for it. *)
Definition out_of_room (g: gst) : Prop :=
  exists o s' o', star (Closed.step (P zeros)) tt (g, o) E0 (s', o') /\
    (exists t s2, Closed.step (G zeros) tt (s', o') t s2) /\
    (forall t s2, Closed.step (G zeros) tt (s', o') t s2 -> ~ placed base (g_mem s') (g_mem (fst s2))).

Section SAFE.

Variable src: Closed.semantics.
Hypothesis SRC: forall o, only_source_behaviors src (V o).
Hypothesis SAFE: forall beh, program_behaves src beh -> not_wrong beh.
Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).
Hypothesis KEEPS: forall s t s', star (Closed.step (P zeros)) tt s t s' -> INV s -> INV s'.
Hypothesis FOLLOWS: forall s t v', INV s -> Closed.step (V zeros) tt (erase s) t v' -> exists s', Closed.step (G zeros) tt s t s'.

Lemma init_timing s o1 o2: Closed.initial_state (P o1) (s, o1) -> Closed.initial_state (P o2) (s, o2).
Proof.
  intros [(q & Q & (I & E & _)) LAY]. split; [|exact LAY]. exists q. split; [exact Q|]. split; [exact I|]. split; [exact E | reflexivity].
Qed.

Lemma in_source o1 g0 t g o b:
  Closed.initial_state (P zeros) (g0, zeros) -> star (Closed.step (P zeros)) tt (g0, o1) t (g, o) ->
  state_behaves (V zeros) (erase (g, o)) b -> program_behaves (V o1) (behavior_app t b).
Proof.
  intros I0 RUN SB. pose proof (init_timing _ _ o1 I0) as I1.
  eapply program_runs; [exact (init_erase base designs tick2 ans2 asm lib p1 o1 _ (proj1 I1))|].
  eapply state_behaves_app; [exact (vstar_any zeros o1 _ _ _ (star_erase base designs tick2 ans2 asm lib p1 zeros _ _ _ RUN))|].
  inversion SB as [t0 s0 r0 A B|t0 s0 A B|T A|t0 s0 A B C]; subst.
  - eapply (state_terminates (V o1)); [exact (vstar_any zeros o1 _ _ _ A) | exact B].
  - eapply (state_diverges (V o1)); [exact (vstar_any zeros o1 _ _ _ A) | exact (vsilent_any zeros o1 _ B)].
  - apply (state_reacts (V o1)). exact (vreactive_any zeros o1 _ _ A).
  - eapply (state_goes_wrong (V o1)); [exact (vstar_any zeros o1 _ _ _ A) | intros t1 s1 X; exact (B t1 s1 (vstep_any o1 zeros _ _ _ X)) | exact C].
Qed.

(** What the whole-program theorem says of a state that some run reaches. *)
Theorem safe_run g0 t g:
  Closed.initial_state (P zeros) (g0, zeros) -> prun g0 t g -> INV (g, zeros) ->
  (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
  (forall r, Closed.final_state (P zeros) (g, zeros) r -> program_behaves src (Terminates t r)) /\
  (goes_on g \/ out_of_room g).
Proof.
  intros I0 PR IG.
  assert (BEH: forall o b0, state_behaves (V zeros) (erase (g, o)) b0 -> program_behaves src (behavior_app t b0)).
  { intros o b0 SB. destruct (PR o) as (o1 & RUN). apply (proj2 (SRC o1) SAFE). eapply in_source; eauto. }
  split; [|split].
  - destruct (state_behaves_exists (V zeros) (erase (g, zeros))) as (b0 & SB). eexists. split; [exact (BEH _ _ SB) | exists b0; reflexivity].
  - intros r F. rewrite <- (E0_right t). apply (BEH zeros (Terminates E0 r)).
    eapply state_terminates; [apply star_refl | exact (proj1 (final_erase base designs tick2 ans2 asm lib p1 zeros _ _) F)].
  - destruct (classic (goes_on g)) as [GO|NG]; [left; exact GO | right].
    unfold goes_on in NG. apply not_all_ex_not in NG. destruct NG as (o & NG). apply not_all_ex_not in NG. destruct NG as (s' & NG).
    apply not_all_ex_not in NG. destruct NG as (o' & N).
    apply imply_to_and in N. destruct N as [RUN2 N]. apply not_or_and in N. destruct N as [NF NS].
    exists o, s', o'. split; [exact RUN2|].
    destruct (classic (exists t1 s2, Closed.step (G zeros) tt (s', o') t1 s2)) as [CAN|CANT].
    + split; [exact CAN|]. intros t1 s2 X PL. apply NS. exists t1, s2. split; [exact X | exact PL].
    + exfalso. apply (SAFE (behavior_app t (Goes_wrong E0))). apply (BEH o).
      eapply state_goes_wrong; [exact (star_erase base designs tick2 ans2 asm lib p1 zeros _ _ _ RUN2) | |].
      * intros t1 v X. apply CANT. destruct (FOLLOWS _ _ _ (KEEPS _ _ _ RUN2 IG) X) as (s2 & Y). eauto.
      * intros r X. apply NF. exists r. exact (proj2 (final_erase base designs tick2 ans2 asm lib p1 zeros _ _) X).
Qed.

(** The program is never stuck, but for lack of room. *)
Theorem safe_never_stuck g0 t g:
  Closed.initial_state (P zeros) (g0, zeros) -> prun g0 t g -> INV (g, zeros) -> never_stuck g.
Proof.
  intros I0 PR IG o s' o' ST. destruct (PR o) as (o1 & RUN).
  destruct (classic (exists i, Closed.final_state (P zeros) (s', o') i)) as [F|NF]; [left; exact F | right].
  apply NNPP. intros CANT. apply (SAFE (behavior_app (t ** E0) (Goes_wrong E0))). apply (proj2 (SRC o1) SAFE).
  eapply in_source; [exact I0 | eapply star_trans; [exact RUN | exact ST | reflexivity] |].
  eapply state_goes_wrong; [apply star_refl | |].
  - intros t1 v X. apply CANT. destruct (FOLLOWS _ _ _ (KEEPS _ _ _ ST IG) X) as (s2 & Y). eauto.
  - intros r X. apply NF. exists r. exact (proj2 (final_erase base designs tick2 ans2 asm lib p1 zeros _ _) X).
Qed.

(** *** Infinite runs *)

Hypothesis DET: Closed.determinate (V zeros).
Hypothesis EVERY: forall o beh, program_behaves (V o) beh -> program_behaves (V zeros) beh.

(** The events of an infinite run of the hardware, [tr], are all those of a
    behavior of the source, which has no end either.  The run is one of
    the waiting system, or for later and later parts of it the waiting
    system can go silent there for ever. *)
Theorem safe_endless g0 (tr: nat -> trace):
  Closed.initial_state (P zeros) (g0, zeros) ->
  (exists o b, state_behaves (P zeros) (g0, o) b /\ is_run tr b) \/
  (forall n, exists j o, (n <= j)%nat /\ state_behaves (P zeros) (g0, o) (Diverges (seg tr O j))) ->
  exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros I0 [(o & b & SB & IR)|DIV].
  - exists b. split; [|exact IR]. apply (proj2 (SRC o) SAFE). replace b with (behavior_app E0 b) by apply behavior_app_E0.
    eapply in_source; [exact I0 | apply star_refl|].
    inversion SB as [t0 s0 r0 A B|t0 s0 A B|T A|t0 s0 A B C]; subst; try contradiction.
    + eapply (state_diverges (V zeros)); [exact (star_erase base designs tick2 ans2 asm lib p1 zeros _ _ _ A) | exact (silent_erase base designs tick2 ans2 asm lib p1 zeros _ B)].
    + apply (state_reacts (V zeros)). exact (reactive_erase base designs tick2 ans2 asm lib p1 zeros _ _ A).
  - assert (DV: forall n, exists j, (n <= j)%nat /\ program_behaves (V zeros) (Diverges (seg tr O j))).
    { intros n. destruct (DIV n) as (j & o & LE & SB). exists j. split; [exact LE|]. apply (EVERY o).
      change (Diverges (seg tr O j)) with (behavior_app E0 (Diverges (seg tr O j))).
      eapply in_source; [exact I0 | apply star_refl|]. inversion SB as [t0 s0 r0 A B|t0 s0 A B|T A|t0 s0 A B C]; subst.
      eapply (state_diverges (V zeros)); [exact (star_erase base designs tick2 ans2 asm lib p1 zeros _ _ _ A) | exact (silent_erase base designs tick2 ans2 asm lib p1 zeros _ B)]. }
    destruct (DV O) as (j0 & _ & B0). exists (Diverges (seg tr O j0)). split; [exact (proj2 (SRC zeros) SAFE _ B0)|].
    exists j0. split; [reflexivity|]. intros i LE. destruct (DV (Datatypes.S i)) as (j & LJ & BJ).
    replace j with (j0 + (j - j0))%nat in BJ by lia. rewrite seg_app in BJ. cbn [Nat.add] in BJ.
    pose proof (two_silent _ DET _ _ B0 BJ) as Z. replace (j - j0)%nat with ((i - j0) + Datatypes.S (j - Datatypes.S i))%nat in Z by lia.
    rewrite seg_app in Z. apply Eapp_E0_inv in Z. destruct Z as [_ Z]. cbn [seg] in Z. apply Eapp_E0_inv in Z. destruct Z as [Z _].
    replace (j0 + (i - j0))%nat with i in Z by lia. exact Z.
Qed.

End SAFE.

End RUNS.
