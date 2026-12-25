(** * Ursa Major: infinite runs next to a device on bits

    [UrsaAnyDevice.any_strategy] is about finite runs.  Here are the infinite
    ones ([any_strategy_endless]): if with one strategy each fair infinite run
    does what the source does, then so with every strategy.

    What is fair is a condition on what one can see from outside the CPU's
    model ([outside]): the bits in its registers, the device's state, the
    bytes of the memory, which register the CPU waits to read, and whose step
    it is.  The theorem takes any such condition [F], and one of its own: the
    CPU does not stop for ever ([goes_on]).

    The reason is the one for finite runs.  Next to a run of a strategy there is
    one of the good strategy with the same labels, bits and device states
    ([run_beside]), so whoever looks from outside sees the same run.  This
    holds even if the given strategy makes the CPU's model stuck: then only
    the device goes on, in both.  But such a run is not fair. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Conventions Conventions2.
Require Import HWStub RTLtoKIRproof UrsaCircuit UrsaFlat UrsaLayout UrsaDecode UrsaKAsm UrsaKAsmProof UrsaCloseInit.
Require Import ClosedSmallstep ClosedBehaviors UrsaRuns UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice.
Require Import UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts.
Require Asm.
From Stdlib Require Import Classical ClassicalEpsilon.

(** ** Infinite traces, up to the names of addresses *)

Section TRACES.

Variable base: Values.block -> Z.
Variable se: Genv.symtbl.
Notation same_trace := (same_trace base se).

(** Each finite part of the one is there in the other. *)
Definition same_traceinf (T1 T2: traceinf) : Prop :=
  forall t1 T1', T1 = t1 *** T1' -> exists t2 T2', T2 = t2 *** T2' /\ same_trace t1 t2.

Definition same_behavior (b1 b2: program_behavior) : Prop :=
  match b1, b2 with
  | Terminates t1 r1, Terminates t2 r2 => same_trace t1 t2 /\ r1 = r2
  | Diverges t1, Diverges t2 => same_trace t1 t2
  | Reacts T1, Reacts T2 => same_traceinf T1 T2
  | Goes_wrong t1, Goes_wrong t2 => same_trace t1 t2
  | _, _ => False
  end.

(** Every infinite run has a behavior. *)
Lemma is_run_exists (tr: nat -> trace) : exists b, is_run tr b.
Proof.
  set (C := {| Closed.state := nat; Closed.genvtype := unit; Closed.step _ i t j := t = tr i /\ j = S i;
               Closed.initial_state _ := True; Closed.final_state _ _ := False; Closed.globalenv := tt; Closed.symbolenv := se |}).
  destruct (run_endless C (fun i => i) tr) as (b & _ & R); [| |exists b; exact R].
  - intros i. apply star_one. split; reflexivity.
  - intros i. exists i. split; [lia|]. apply plus_one. split; reflexivity.
Qed.

Section TWO.

Variables tr1 tr2: nat -> trace.
Hypothesis SAME: forall i, same_trace (tr1 i) (tr2 i).

Lemma seg_same n: forall i, same_trace (seg tr1 i n) (seg tr2 i n).
Proof. induction n as [|n IH]; intros i; [constructor|]. cbn [seg]. apply same_trace_app; auto. Qed.

Lemma same_silent i: tr1 i = E0 <-> tr2 i = E0.
Proof. pose proof (SAME i) as X. split; intros E; rewrite E in X; inv X; reflexivity. Qed.

(** Its first events are those of a finite part of the run. *)
Lemma seg_long tr: (forall i, exists j, (i <= j)%nat /\ tr j <> E0) -> forall k, exists n, (k <= length (seg tr O n))%nat.
Proof.
  intros M. induction k as [|k (n & IH)]; [exists O; cbn; lia|]. destruct (M n) as (j & LE & NE). exists (S j).
  replace (S j) with (n + (j - n + 1))%nat by lia. rewrite seg_app. unfold Eapp. rewrite length_app, seg_app. cbn [Nat.add]. replace (n + (j - n))%nat with j by lia.
  unfold Eapp. rewrite length_app. cbn [seg]. destruct (tr j) eqn:E; [destruct (NE eq_refl)|]. cbn. lia.
Qed.

Lemma prefix_split t1: forall T1 t T, t1 *** T1 = t *** T -> (length t1 <= length t)%nat -> exists t', t = t1 ** t'.
Proof.
  induction t1 as [|e t1 IH]; intros T1 t T E LE; [exists t; reflexivity|]. destruct t as [|e' t]; [cbn in LE; lia|]. cbn in E, LE. injection E as -> E.
  destruct (IH _ _ _ E ltac:(lia)) as (t' & ->). exists t'. reflexivity.
Qed.

Lemma same_split t1: forall t' t, same_trace (t1 ** t') t -> exists t2 t3, t = t2 ** t3 /\ same_trace t1 t2.
Proof.
  induction t1 as [|e t1 IH]; intros t' t S; [exists E0, t; split; [reflexivity | constructor]|]. inversion S as [|e1 l1 e2 l2 E S']; subst.
  destruct (IH _ _ S') as (t2 & t3 & -> & S2). exists (e2 :: t2), t3. split; [reflexivity | constructor; assumption].
Qed.

Theorem same_runs b1 b2: is_run tr1 b1 -> is_run tr2 b2 -> same_behavior b1 b2.
Proof.
  destruct b1 as [| |T1|], b2 as [| |T2|]; try contradiction.
  - rename t into t1, t0 into t2. intros (i & -> & Z1) (j & -> & Z2). cbn.
    assert (X: forall (tr: nat -> trace) i k, (forall j, (i <= j)%nat -> tr j = E0) -> (i <= k)%nat -> seg tr O k = seg tr O i).
    { intros tr i0 k Z LE. replace k with (i0 + (k - i0))%nat by lia. rewrite seg_app, (seg_silent tr (k - i0) (0 + i0)%nat); [apply E0_right|]. intros j0 J. apply Z. lia. }
    rewrite <- (X tr1 i (Nat.max i j)), <- (X tr2 j (Nat.max i j)) by (auto; lia). apply seg_same.
  - intros (i & _ & Z) (M & _). destruct (M i) as (j & LE & NE). apply NE. apply same_silent. auto.
  - intros (M & _) (i & _ & Z). destruct (M i) as (j & LE & NE). apply NE. apply same_silent. auto.
  - intros (M & P1) (_ & P2) t1 T1' E. destruct (seg_long tr1 M (length t1)) as (n & LE). destruct (P1 n) as (R1 & E1). destruct (P2 n) as (R2 & E2).
    rewrite E in E1. destruct (prefix_split _ _ _ _ E1 LE) as (t' & E3). pose proof (seg_same n O) as S. rewrite E3 in S.
    destruct (same_split _ _ _ S) as (t2 & t3 & E4 & S1). exists t2, (t3 *** R2). split; [|exact S1].
    rewrite E2, E4. apply Eappinf_assoc.
Qed.

End TWO.

End TRACES.

(** ** Infinite runs *)

Section BOARD.

Variable dv: device.
Variable base: Values.block -> Z.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable sk: AST.program unit unit.
Let se := Genv.symboltbl sk.
Notation L := (Asm.semantics asm se).
Notation ge := (Genv.globalenv se asm).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation cregs := (c_regs asm).
Notation cmem := (c_mem asm).
Notation same_trace := (same_trace base se).
Notation ghist := (ghist dv asm).
Notation gstate := (gstate dv asm).
Notation gnow := (gnow dv asm).
Notation g_cpu := (g_cpu dv asm).
Notation glabel := (glabel dv).
Notation gstep := (gstep dv base asm lib sk).
Notation gplaced := (gplaced dv base asm).
Notation gets := (gets asm sk).
Notation puts := (puts asm sk).
Notation over := (over asm sk).
Notation sync0 := (sync0 dv base asm).
Notation B pi := (device_board dv base asm lib sk pi).
Notation GThen := (GThen dv asm).
Let DT := Asm.semantics_determinate asm se.

(** A step of the board, with its label. *)
Inductive grun (pi: strategy dv asm) (l: glabel) : ghist -> trace -> ghist -> Prop :=
  | grun_intro h t g: gstep (pi h) l (gnow h) t g -> gplaced (gnow h) g -> grun pi l h t (GThen h l t g).

Lemma grun_step pi l h t h': grun pi l h t h' -> Closed.step (B pi) tt h t h'.
Proof. intros X. inv X. constructor; assumption. Qed.

(** The register that the CPU waits to read, if any. *)
Definition waits (s: cpu) (o: option reg_index) : Prop :=
  match o with Some r => exists kk, gets s kk r | None => forall kk r, ~ gets s kk r end.

(** The step is the CPU's: by itself, or an access. *)
Definition by_cpu (l: glabel) : Prop := match l with GRun _ _ => False | _ => True end.

(** What one can see of a state from outside, and of the step from it. *)
Record outside : Type := see {
  se_regs: bits; se_dev: dv_state dv; se_pm: Z -> Z; se_waits: option reg_index; se_label: glabel
}.
Definition seen (y: nat -> ghist) (lb: nat -> glabel) (x: nat -> outside) : Prop :=
  forall i, exists o, waits (g_cpu (gnow (y i))) o /\ x i = see (g_regs _ _ (gnow (y i))) (g_dev _ _ (gnow (y i))) (g_pm _ _ (gnow (y i))) o (lb i).

Lemma seen_exists y lb: exists x, seen y lb x.
Proof.
  assert (X: forall i, exists o, waits (g_cpu (gnow (y i))) o).
  { intros i. destruct (classic (exists kk r, gets (g_cpu (gnow (y i))) kk r)) as [(kk & r & G)|N]; [exists (Some r); cbn; eauto | exists None; intros kk r G; eauto]. }
  exists (fun i => see (g_regs _ _ (gnow (y i))) (g_dev _ _ (gnow (y i))) (g_pm _ _ (gnow (y i))) (proj1_sig (constructive_indefinite_description _ (X i))) (lb i)).
  intros i. exists (proj1_sig (constructive_indefinite_description _ (X i))). split; [|reflexivity]. exact (proj2_sig (constructive_indefinite_description _ (X i))).
Qed.

(** The CPU does not stop for ever: again and again it has a step, or waits
    for the device. *)
Definition goes_on (x: nat -> outside) : Prop := often (fun i => by_cpu (se_label (x i)) \/ se_waits (x i) <> None).

Hypothesis APART: code_apart base ge.
Hypothesis RESP: forall ef, used ge ef -> respects base se ef.
Hypothesis RLIB: forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg).

Section GOOD.

Variable src: Closed.semantics.
Variable pi0: strategy dv asm.
Hypothesis GOOD: forall h0 t h, Closed.initial_state (B pi0) h0 -> star (Closed.step (B pi0)) tt h0 t h -> good dv base asm lib sk src pi0 t h.

(** Two states that look the same from outside.  The CPU's model may be
    stuck in the second. *)
Definition alongside (g1 g2: gstate) : Prop := sync0 g1 g2 /\ (c_live asm (g_cpu g1) = c_live asm (g_cpu g2) \/ over (g_cpu g2)).

Lemma stuck_no_gets s kk r: over s -> ~ gets s kk r.
Proof. intros [O _] G. apply O. eapply ext_code. exact (proj1 (proj1 G)). Qed.

(** For a step of the one there is one of the other. *)
Theorem step_beside pi h0 t0 h l t h1 h': Closed.initial_state (B pi0) h0 -> star (Closed.step (B pi0)) tt h0 t0 h1 -> alongside (gnow h1) (gnow h) ->
  grun pi l h t h' -> exists t1 h1', grun pi0 l h1 t1 h1' /\ same_trace t1 t /\ alongside (gnow h1') (gnow h').
Proof.
  intros I0 R [S0 LV] X. pose proof (GOOD _ _ _ I0 R) as G. inversion X as [h2 t2 g ST PL]; subst. destruct LV as [LV|O].
  - destruct (sync_step dv base asm lib sk APART RESP RLIB src pi0 _ _ _ _ _ _ _ G (conj S0 LV) ST PL) as (t1 & g1 & ST1 & PL1 & T1 & S1).
    assert (R': star (Closed.step (B pi0)) tt h0 (t0 ** t1) (GThen h1 l t1 g1)) by (eapply star_right; [exact R | constructor; [exact ST1 | exact PL1] | reflexivity]).
    exists t1, (GThen h1 l t1 g1). split; [constructor; assumption|]. split; [exact T1|].
    destruct (sync_or_over dv base asm lib sk APART src pi0 _ _ _ (GOOD _ _ _ I0 R') S1) as [[S2 LV2]|O]; split; auto.
  - destruct (over_step dv base asm lib sk _ _ _ _ _ O ST) as (-> & EC & x & ->). cbn [UrsaAnyDevice.gnow]. destruct (gnow h1) as [s1 r1 d1 pm1] eqn:E1.
    destruct S0 as [SD SP SB SN S1 S2 SS LA]. inversion ST as [|s r d pm y req d' pm' RQ RUN EQ1 EQ2| |]; subst. match goal with E: _ = gnow h |- _ => rewrite <- E in * end.
    cbn [UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm] in *. subst.
    exists E0, (GThen h1 (GRun dv x) E0 (mkg dv asm s1 r d' pm')). split; [|split; [apply same_trace_refl|]].
    + constructor; rewrite E1.
      * eapply g_run; [|exact RUN]. intros i E. destruct (RQ _ E) as (kk & C). destruct (stuck_no_gets _ _ _ O C).
      * unfold UrsaAnyDevice.gplaced in *. cbn [UrsaAnyDevice.g_cpu] in *. apply (shaped_placed base (cmem s) (cmem s1) (cmem s) (cmem s1)); auto using shaped_sym.
    + cbn [UrsaAnyDevice.gnow]. split; [constructor; auto | right; exact O].
Qed.

(** Next to an infinite run there is one of the good strategy, with the same
    labels, bits and device states. *)
Theorem run_beside pi (y: nat -> ghist) (tr: nat -> trace) (lb: nat -> glabel): Closed.initial_state (B pi) (y O) -> (forall i, grun pi (lb i) (y i) (tr i) (y (S i))) ->
  exists (y1: nat -> ghist) (tr1: nat -> trace),
    Closed.initial_state (B pi0) (y1 O) /\ (forall i, grun pi0 (lb i) (y1 i) (tr1 i) (y1 (S i))) /\
    (forall i, same_trace (tr1 i) (tr i)) /\ (forall i, alongside (gnow (y1 i)) (gnow (y i))).
Proof.
  intros I0 ST. set (P := fun i h1 => (exists t, star (Closed.step (B pi0)) tt (y O) t h1) /\ alongside (gnow h1) (gnow (y i))).
  assert (P0: P O (y O)).
  { split; [exists E0; apply star_refl|]. destruct I0 as (g & -> & _ & _ & LA & _ & _ & SH). split; [|left; reflexivity]. constructor; auto. exact (shaped_refl base _). }
  assert (NEXT: forall i h1, P i h1 -> exists x: trace * ghist, grun pi0 (lb i) h1 (fst x) (snd x) /\ same_trace (fst x) (tr i) /\ P (S i) (snd x)).
  { intros i h1 ((t & R) & A). destruct (step_beside pi _ _ _ _ _ _ _ I0 R A (ST i)) as (t1 & h2 & X & T & A2). exists (t1, h2). split; [exact X|]. split; [exact T|].
    split; [|exact A2]. exists (t ** t1). eapply star_right; [exact R | exact (grun_step _ _ _ _ _ X) | reflexivity]. }
  set (nx := fun i (s: {h | P i h}) => constructive_indefinite_description _ (NEXT i (proj1_sig s) (proj2_sig s))).
  set (ys := fix f i : {h | P i h} := match i with O => exist _ (y O) P0 | S i => exist _ (snd (proj1_sig (nx i (f i)))) (proj2 (proj2 (proj2_sig (nx i (f i))))) end).
  exists (fun i => proj1_sig (ys i)), (fun i => fst (proj1_sig (nx i (ys i)))). split; [exact I0|]. split; [|split].
  - intros i. exact (proj1 (proj2_sig (nx i (ys i)))).
  - intros i. exact (proj1 (proj2 (proj2_sig (nx i (ys i))))).
  - intros i. exact (proj2 (proj2_sig (ys i))).
Qed.

(** *** Seen from outside they are the same, if the CPU goes on *)

Lemma read_write_args k1 k2 rs m: asm_args (mmio_read_sig k1) rs m = firstn 2 (asm_args (mmio_write_sig k2) rs m).
Proof. unfold asm_args, loc_arguments; loc_arguments_abi; destruct k1, k2; reflexivity. Qed.

(** If the CPU waits in the good run and not in the other one, then its
    model is stuck there. *)
Lemma waits_step pi t h1 h l t' h' kk r: good dv base asm lib sk src pi0 t h1 -> alongside (gnow h1) (gnow h) ->
  gets (g_cpu (gnow h1)) kk r -> grun pi l h t' h' -> by_cpu l -> exists kk' r', gets (g_cpu (gnow h)) kk' r'.
Proof.
  intros G [S0 LV] G1 X BC. inversion X as [h2 t2 g ST PL]; subst. destruct LV as [LV|O].
  2: { destruct (over_step dv base asm lib sk _ _ _ _ _ O ST) as (_ & _ & x & ->). destruct BC. }
  pose proof (conj S0 LV) as S. destruct G1 as ((AT & b & FS & PC) & ARG). inversion ST; subst; match goal with E: _ = gnow h |- _ => rewrite <- E in * end; cbn [UrsaAnyDevice.g_cpu] in *.
  - exfalso. match goal with M: UrsaReadCpu.move _ _ _ _ _ _ |- _ => destruct (sync_move dv base asm lib sk APART src pi0 _ _ _ _ _ _ G S M) as (m1 & t1 & s1 & _ & _ & M1) end.
    destruct (at_ext_same asm se (with_memory asm (g_cpu (gnow h1)) m1) _ _ AT ltac:(rewrite wm_live; exact (proj1 (ext_code asm se _ _ AT))) (f_equal (fun rs => rs Asm.PC) (wm_regs _ _ _))) as [AT2 _].
    destruct M1 as [ST1|q2 r2 A2 N2 _ _]; [eapply (sd_at_external_nostep DT); eauto|]. rewrite (sd_at_external_determ DT _ _ _ A2 AT2) in N2. apply N2. eapply mmio_asm_read; [exact FS | rewrite wm_regs; exact PC].
  - destruct BC.
  - eauto.
  - match goal with P: UrsaAnyDevice.puts _ _ _ _ _ _ |- _ => pose proof P as ((AT2 & b2 & FS2 & PC2) & ARG2); destruct (sync_puts dv base asm lib sk APART src pi0 _ _ _ _ _ _ G S P) as (v1 & ((_ & b1 & FS1 & PC1) & _)) end.
    assert (b1 = b) by congruence. subst b1. assert (b2 = b) by congruence. subst b2. eexists kk, _. split; [split; [exact AT2 | eauto]|]. rewrite (read_write_args kk kk0), ARG2. reflexivity.
Qed.

Lemma waits_beside pi y tr lb y1 x: (forall i, grun pi (lb i) (y i) (tr i) (y (S i))) ->
  (forall i, exists t, good dv base asm lib sk src pi0 t (y1 i)) -> (forall i, exists t, grun pi0 (lb i) (y1 i) t (y1 (S i))) ->
  (forall i, alongside (gnow (y1 i)) (gnow (y i))) -> seen y lb x ->
  forall n i kk r, (by_cpu (lb (i + n)%nat) \/ se_waits (x (i + n)%nat) <> None) -> gets (g_cpu (gnow (y1 i))) kk r -> exists kk' r', gets (g_cpu (gnow (y i))) kk' r'.
Proof.
  intros ST G ST1 A SE. induction n as [|n IH]; intros i kk r X G1.
  - rewrite Nat.add_0_r in X. destruct (G i) as (t & G0). destruct X as [X|X]; [eapply waits_step; eauto|].
    destruct (SE i) as (o & W & E). rewrite E in X. cbn [se_waits] in X. destruct o as [r'|]; [destruct W as (kk' & W); eauto | destruct (X eq_refl)].
  - destruct (classic (by_cpu (lb i))) as [BC|NC]; [destruct (G i) as (t & G0); eapply waits_step; eauto|].
    assert (STAY: forall pi' h t' h', grun pi' (lb i) h t' h' -> g_cpu (gnow h') = g_cpu (gnow h)).
    { intros pi' h t' h' R. destruct R as [h t' g R _]. cbn [UrsaAnyDevice.gnow]. destruct (lb i); try (destruct NC; exact I). inversion R; reflexivity. }
    rewrite <- (STAY _ _ _ _ (ST i)). replace (i + S n)%nat with (S i + n)%nat in X by lia. apply (IH _ kk r X).
    destruct (ST1 i) as (t & R). rewrite (STAY _ _ _ _ R); exact G1.
Qed.

Theorem run_waits pi (y: nat -> ghist) (tr: nat -> trace) (lb: nat -> glabel) (y1: nat -> ghist) (tr1: nat -> trace) x: (forall i, grun pi (lb i) (y i) (tr i) (y (S i))) ->
  Closed.initial_state (B pi0) (y1 O) -> (forall i, grun pi0 (lb i) (y1 i) (tr1 i) (y1 (S i))) -> (forall i, alongside (gnow (y1 i)) (gnow (y i))) ->
  seen y lb x -> goes_on x -> seen y1 lb x.
Proof.
  intros ST I1 ST1 A SE GO.
  assert (R1: forall i, exists t, star (Closed.step (B pi0)) tt (y1 O) t (y1 i)).
  { induction i as [|i (t & IH)]; [exists E0; apply star_refl|]. exists (t ** tr1 i). eapply star_right; [exact IH | exact (grun_step _ _ _ _ _ (ST1 i)) | reflexivity]. }
  assert (G: forall i, exists t, good dv base asm lib sk src pi0 t (y1 i)) by (intros i; destruct (R1 i) as (t & R); exists t; exact (GOOD _ _ _ I1 R)).
  intros i. destruct (SE i) as (o & W & E). destruct (A i) as [S0 LV]. exists o. rewrite (sy_dev _ _ _ _ _ S0), (sy_pm _ _ _ _ _ S0), (sy_bits _ _ _ _ _ S0). split; [|exact E].
  assert (SG: forall kk r, gets (g_cpu (gnow (y i))) kk r -> gets (g_cpu (gnow (y1 i))) kk r).
  { intros kk r C. destruct LV as [LV|O]; [|destruct (stuck_no_gets _ _ _ O C)]. destruct (G i) as (t & G0). exact (sync_gets dv base asm lib sk APART src pi0 _ _ _ _ _ G0 (conj S0 LV) C). }
  destruct o as [r|]; [destruct W as (kk & W); exists kk; auto|]. intros kk r C. destruct (GO i) as (j & LE & X).
  assert (Y: exists kk' r', gets (g_cpu (gnow (y i))) kk' r'); [|destruct Y as (kk' & r' & Y); exact (W _ _ Y)].
  eapply (waits_beside pi y tr lb y1 x ST G (fun i => ex_intro _ _ (ST1 i)) A SE (j - i) i); [|exact C]. replace (i + (j - i))%nat with j by lia.
  destruct (SE j) as (o & _ & EJ). rewrite EJ in X |- *. exact X.
Qed.

(** ** The theorem *)

(** [F]: what is fair, as a condition on what one can see from outside. *)
Theorem any_strategy_endless (F: (nat -> outside) -> Prop):
  (forall (y: nat -> ghist) (tr: nat -> trace) (lb: nat -> glabel) x, Closed.initial_state (B pi0) (y O) -> (forall i, grun pi0 (lb i) (y i) (tr i) (y (S i))) ->
     seen y lb x -> goes_on x -> F x -> exists beh, program_behaves src beh /\ is_run tr beh) ->
  forall pi (y: nat -> ghist) (tr: nat -> trace) (lb: nat -> glabel) x, Closed.initial_state (B pi) (y O) -> (forall i, grun pi (lb i) (y i) (tr i) (y (S i))) ->
    seen y lb x -> goes_on x -> F x ->
    exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh'.
Proof.
  intros END pi y tr lb x I0 ST SE GO FX. destruct (run_beside pi y tr lb I0 ST) as (y1 & tr1 & I1 & ST1 & T & A).
  pose proof (run_waits pi y tr lb y1 tr1 x ST I1 ST1 A SE GO) as SE1.
  destruct (END y1 tr1 lb x I1 ST1 SE1 GO FX) as (beh & BE & RU). destruct (is_run_exists se tr) as (beh' & RU'). exists beh, beh'.
  split; [exact BE|]. split; [exact RU'|]. exact (same_runs base se tr1 tr T _ _ RU RU').
Qed.

End GOOD.
End BOARD.
