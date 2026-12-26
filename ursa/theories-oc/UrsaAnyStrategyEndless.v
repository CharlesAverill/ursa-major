(** * Ursa Major: every strategy, infinite runs

    [ursa_any_strategy_endless]: what a fair infinite run of the board with
    bits in the CPU's registers ([UrsaAnyStrategy.bits_board]) does, the
    source does, for _every_ strategy.  Fair is what it is for the one
    strategy of [UrsaBoardEndless.ursa_board_endless] ([fair_board]).  It is
    [UrsaAnyDeviceEndless.any_strategy_endless] for our units.

    A strategy can make the assembly semantics stuck.  Then the wrappers can go
    on without the CPU, but not in a fair run: in a fair run the CPU makes
    steps for ever.  So the theorem says nothing of such a run; it is
    [ursa_any_strategy] that does, for each of its finite parts.

    [ursa_any_strategy_fair]: with every strategy, there is a fair infinite
    run, or one to a state where the CPU can't go on ([halts]).  With the one
    strategy that is the end of the program, or there is no room for a
    block. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Asm Clight.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical ClassicalEpsilon.
Require Import UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard.
Require Import UrsaAdapterLive UrsaBoardEndless.
Require Import Conventions Conventions2 PregClass UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless.
Import ListNotations.

Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

Section ANY.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation ge := (Genv.globalenv se asm).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation xstep := (xstep base designs asm lib p1 hold).
Notation asks := (asks asm p1).
Notation wcycle := (wcycle hold).
Notation cregs := (c_regs asm).
Notation cmem := (c_mem asm).
Notation b_cpu := (b_cpu asm).
Notation b_dev := (b_dev asm).
Notation b_pm := (b_pm asm).
Notation bplaced := (bplaced base asm).
Notation brel := (brel base designs asm p1).
Notation facts := (facts base designs asm lib p1).
Notation cpu_asks := (cpu_asks designs asm p1).
Notation pending := (pending asm).
Notation bits_board := (bits_board base designs asm lib p1 hold).
Notation run_step := (run_step base designs asm lib p1 hold).
Notation dv := (units designs hold).
Notation ghist := (ghist dv asm).
Notation gnow := (gnow dv asm).
Notation g_cpu := (g_cpu dv asm).
Notation g_dev := (g_dev dv asm).
Notation D pi := (device_board dv base asm lib (erased p1) (lift base designs asm hold pi)).
Notation lift := (lift base designs asm hold).
Notation grun := (grun dv base asm lib (erased p1)).
Notation gets := (gets asm (erased p1)).
Notation outside := (outside dv).
Notation ob := (ob designs asm hold).
Notation oh := (oh designs asm hold).
Notation olab := (olab designs hold).
Notation same_run := (same_run base designs asm p1 hold).
Let DT := Asm.semantics_determinate asm se.

(** A step of the board with bits, with its label. *)
Definition bits_run (pi: bstrategy asm) (l: label) (x: bhist asm * bits) (t: trace) (x': bhist asm * bits) : Prop :=
  exists b, xstep (pi (fst x)) l (bnow asm (fst x)) (snd x) t b (snd x') /\ bplaced (bnow asm (fst x)) b /\ fst x' = BThen asm (fst x) l t b.

Lemma bits_run_step pi l x t x': bits_run pi l x t x' -> Closed.step (bits_board pi) tt x t x'.
Proof. intros (b & X). exists l, b. exact X. Qed.

Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Hypothesis APART: code_apart base ge.
Hypothesis RESP: forall ef, used ge ef -> respects base se ef.
Hypothesis RLIB: forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg).

(** ** What is fair, from outside *)

(** Which unit the CPU waits for and the state of the wrappers say whether
    a run is fair. *)
Lemma fair_same (y y': nat -> bhist asm) lb: (forall i u, cpu_asks (bnow asm (y' i)) u <-> cpu_asks (bnow asm (y i)) u) ->
  (forall i, b_dev (bnow asm (y' i)) = b_dev (bnow asm (y i))) -> fair_board designs asm p1 y lb -> fair_board designs asm p1 y' lb.
Proof.
  intros AS DV [F1 F2 F3 F4]. unfold UrsaBoardEndless.pending, side_of, fsm_of in *. constructor.
  - intros i. destruct (F1 i) as (j & LE & [M|(u & A)]); exists j; (split; [exact LE|]); [auto | right; exists u; apply AS; exact A].
  - intros u i. destruct (F2 u i) as (j & LE & X). exists j. split; [exact LE|]. unfold UrsaBoardEndless.pending, side_of. rewrite DV. intros A. apply X, AS, A.
  - intros u IU i. destruct (F3 u IU i) as (j & LE & X). exists j. split; [exact LE|]. unfold UrsaBoardEndless.pending, side_of. rewrite DV. exact X.
  - intros u c IU i. destruct (F4 u c IU i) as (j & LE & X). exists j. split; [exact LE|]. unfold fsm_of. rewrite DV. exact X.
Qed.

Definition unit_waits (o: outside) (u: int) : Prop := is_unit designs u /\ exists j, se_waits _ o = Some (u, j).
Definition fair_seen (x: nat -> outside) : Prop :=
  exists y, (forall i u, cpu_asks (bnow asm (y i)) u <-> unit_waits (x i) u) /\ (forall i, b_dev (bnow asm (y i)) = fst (se_dev _ (x i))) /\
    fair_board designs asm p1 y (fun i => olab (se_label _ (x i))).

Lemma asks_seen g o u r pm lb: waits asm (erased p1) (g_cpu g) o -> (cpu_asks (ob g) u <-> unit_waits (see dv r (g_dev g) pm o lb) u).
Proof.
  intros W. unfold UrsaBoardEndless.cpu_asks, unit_waits. cbn [ob UrsaBoard.b_cpu se_waits]. split.
  - intros (IU & rs & m & kk & bb & j & A). split; [exact IU|]. apply asks_gets in A. destruct o as [r'|]; [|destruct (W _ _ A)]. destruct W as (kk' & W). exists j. f_equal.
    pose proof (proj2 W) as E1. pose proof (proj2 A) as E2. rewrite (read_same kk' kk) in E1. rewrite E1 in E2. destruct r'. cbn in E2. congruence.
  - intros (IU & j & ->). split; [exact IU|]. destruct W as (kk & W). apply gets_asks in W. destruct W as (bb & W). eauto 8.
Qed.

Lemma seen_fair (y: nat -> ghist) lb x: seen dv asm (erased p1) y lb x -> (fair_seen x <-> fair_board designs asm p1 (fun i => oh (y i)) (fun i => olab (lb i))).
Proof.
  intros SE.
  assert (LB: forall i, olab (se_label _ (x i)) = olab (lb i)) by (intros i; destruct (SE i) as (o & _ & ->); reflexivity).
  assert (AS: forall i u, cpu_asks (bnow asm (oh (y i))) u <-> unit_waits (x i) u) by (intros i u; destruct (SE i) as (o & W & ->); rewrite oh_now; apply asks_seen; exact W).
  assert (DV: forall i, b_dev (bnow asm (oh (y i))) = fst (se_dev _ (x i))) by (intros i; destruct (SE i) as (o & _ & ->); rewrite oh_now; reflexivity).
  assert (LF: forall y', fair_board designs asm p1 y' (fun i => olab (se_label _ (x i))) <-> fair_board designs asm p1 y' (fun i => olab (lb i))).
  { intros y'. replace (fun i => olab (se_label _ (x i))) with (fun i => olab (lb i)); [reflexivity|]. apply FunctionalExtensionality.functional_extensionality. intros i. symmetry. apply LB. }
  split.
  - intros (y' & A & B & F). apply LF. eapply fair_same; [| |exact F]; intros i; [intros u; rewrite A; apply AS | rewrite B; apply DV].
  - intros F. exists (fun i => oh (y i)). split; [exact AS|]. split; [exact DV|]. apply LF. exact F.
Qed.

(** ** Every strategy *)

Section RUNS.

Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B0 := (board base designs asm lib p1 hold pi0).
(** [UrsaBoardEndless.ursa_board_runs_backed]. *)
Hypothesis GOOD: forall h0 t h, Closed.initial_state B0 h0 -> star (Closed.step B0) (Closed.globalenv B0) h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.
Hypothesis INF: forall (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B0 (y O) ->
  (forall i, run_step pi0 (lb i) (y i) (tr i) (y (S i))) -> fair_board designs asm p1 y lb -> exists beh, program_behaves src beh /\ is_run tr beh.
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis HOLD: 0 < hold.

Let UG := units_good base designs asm lib p1 hold RW src pi0 GOOD.

(** *** The good strategy: a run of the units as a device is one of the board *)

Lemma old_shows (y: nat -> ghist) tr lb pi: Closed.initial_state (D pi) (y O) -> (forall i, grun (lift pi) (lb i) (y i) (tr i) (y (S i))) ->
  forall i, shows base (cregs (g_cpu (gnow (y i)))) (g_regs _ _ (gnow (y i))).
Proof.
  intros I ST. induction i as [|i IH]; [destruct I as (g & -> & _ & _ & _ & _ & _ & SH); exact SH|]. destruct (ST i) as [h t g X _]. exact (step_shows _ _ _ _ _ _ _ _ _ _ X IH).
Qed.

Lemma old_run (y: nat -> ghist) tr lb pi: Closed.initial_state (D pi) (y O) -> (forall i, grun (lift pi) (lb i) (y i) (tr i) (y (S i))) ->
  Closed.initial_state (board base designs asm lib p1 hold pi) (oh (y O)) /\ forall i, run_step pi (olab (lb i)) (oh (y i)) (tr i) (oh (y (S i))).
Proof.
  intros I ST. pose proof (old_shows y tr lb pi I ST) as SH. split.
  - destruct I as (g & E & Q & [DV OW] & LA & IM & BY & _). rewrite E. exists (ob g). split; [reflexivity|]. repeat (split; auto).
  - intros i. specialize (SH i). destruct (ST i) as [h t g X PL]. cbn [UrsaAnyStrategy.oh]. constructor; rewrite oh_now; [|exact PL].
    eapply xstep_board; [exact (step_old _ _ _ _ _ _ _ _ _ _ _ X) | exact SH].
Qed.

Lemma board_run_step pi l h t h': run_step pi l h t h' -> Closed.step (board base designs asm lib p1 hold pi) tt h t h'.
Proof. intros X. inv X. econstructor; eassumption. Qed.

(** In a fair run of it the CPU makes steps for ever. *)
Lemma good_moves (y: nat -> bhist asm) tr lb: Closed.initial_state B0 (y O) -> (forall i, run_step pi0 (lb i) (y i) (tr i) (y (S i))) ->
  fair_board designs asm p1 y lb -> often (fun i => cpu_moves (lb i)).
Proof.
  intros I ST [F1 F2 F3 F4] i0.
  assert (R: forall i, exists t, star (Closed.step B0) tt (y O) t (y i)).
  { induction i as [|i (t & IH)]; [exists E0; apply star_refl|]. exists (t ** tr i). eapply star_right; [exact IH | exact (board_run_step _ _ _ _ _ (ST i)) | reflexivity]. }
  assert (NX: forall i, exists n, facts (pi0 (y i)) n /\ brel n (bnow asm (y i))) by (intros i; destruct (R i) as (t & S1); exact (proj2 (proj2 (GOOD _ _ _ I S1)))).
  apply (cpu_often base designs asm lib p1 hold BOK ROK NOF HOLD (fun i => bnow asm (y i)) tr lb (fun i => pi0 (y i))
    (fun i => proj1_sig (constructive_indefinite_description _ (NX i)))); auto.
  - intros i. destruct (ST i). assumption.
  - intros i. exact (proj2 (proj2_sig (constructive_indefinite_description _ (NX i)))).
  - destruct I as (b & -> & _ & _ & DV & _). intros u kd f DU. destruct (DV _ _ _ DU) as (w & WU & RO). exists w. split; [exact WU | apply RO].
Qed.

(** *** A run of the board with bits is one of the units as a device *)

Lemma new_start pi x0: Closed.initial_state (bits_board pi) x0 -> exists h0, Closed.initial_state (D pi) h0 /\ same_run h0 x0.
Proof.
  intros (b & E & (Q & LA & DV & IM & BY & OW) & SH). destruct x0 as [h0 r0], b as [s0 W0 pm0 o0]. cbn in E, OW, SH. subst h0 o0.
  exists (GStart dv asm (mkg dv asm s0 r0 (W0, None) pm0)). split; [eexists; split; [reflexivity|]; repeat (split; auto)|].
  split; [reflexivity|]. split; [reflexivity|]. right. exists pm0. split; [reflexivity | exact IM].
Qed.

Lemma new_step pi h0 t0 h l x t x': Closed.initial_state (D pi) h0 -> star (Closed.step (D pi)) tt h0 t0 h -> same_run h x -> bits_run pi l x t x' ->
  exists l' h', grun (lift pi) l' h t h' /\ olab l' = l /\ same_run h' x'.
Proof.
  intros I R SR ST. destruct (follow base designs asm lib p1 hold RW APART RESP RLIB src pi0 GOOD pi _ _ _ _ _ _ I R SR (bits_run_step _ _ _ _ _ ST)) as (h' & X & SR').
  destruct X as [h l' t g X PL]. exists l', (GThen dv asm h l' t g). split; [constructor; assumption|]. split; [|exact SR'].
  destruct ST as (b & _ & _ & E). destruct SR' as (E' & _). cbn [UrsaAnyStrategy.oh] in E'. rewrite E in E'. congruence.
Qed.

Lemma new_run pi (x: nat -> bhist asm * bits) tr lb: Closed.initial_state (bits_board pi) (x O) -> (forall i, bits_run pi (lb i) (x i) (tr i) (x (S i))) ->
  exists (y: nat -> ghist) lb', Closed.initial_state (D pi) (y O) /\ (forall i, grun (lift pi) (lb' i) (y i) (tr i) (y (S i))) /\
    (forall i, olab (lb' i) = lb i) /\ forall i, same_run (y i) (x i).
Proof.
  intros I0 ST. destruct (new_start _ _ I0) as (h0 & I & S0). set (P := fun i h => (exists t, star (Closed.step (D pi)) tt h0 t h) /\ same_run h (x i)).
  assert (P0: P O h0) by (split; [exists E0; apply star_refl | exact S0]).
  assert (NEXT: forall i h, P i h -> exists q: glabel dv * ghist, grun (lift pi) (fst q) h (tr i) (snd q) /\ olab (fst q) = lb i /\ P (S i) (snd q)).
  { intros i h ((t & R) & SR). destruct (new_step pi _ _ _ _ _ _ _ I R SR (ST i)) as (l' & h' & X & E & SR'). exists (l', h'). split; [exact X|]. split; [exact E|]. split; [|exact SR'].
    exists (t ** tr i). eapply star_right; [exact R | exact (grun_step _ _ _ _ _ _ _ _ _ _ X) | reflexivity]. }
  set (nx := fun i (s: {h | P i h}) => constructive_indefinite_description _ (NEXT i (proj1_sig s) (proj2_sig s))).
  set (ys := fix f i : {h | P i h} := match i with O => exist _ h0 P0 | S i => exist _ (snd (proj1_sig (nx i (f i)))) (proj2 (proj2 (proj2_sig (nx i (f i))))) end).
  exists (fun i => proj1_sig (ys i)), (fun i => fst (proj1_sig (nx i (ys i)))). split; [exact I|]. split; [|split].
  - intros i. exact (proj1 (proj2_sig (nx i (ys i)))).
  - intros i. exact (proj1 (proj2 (proj2_sig (nx i (ys i))))).
  - intros i. exact (proj2 (proj2_sig (ys i))).
Qed.

(** *** The theorem for infinite runs *)

Theorem every_strategy_endless pi (x: nat -> bhist asm * bits) tr lb: Closed.initial_state (bits_board pi) (x O) -> (forall i, bits_run pi (lb i) (x i) (tr i) (x (S i))) ->
  fair_board designs asm p1 (fun i => fst (x i)) lb ->
  (exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh') /\ often (fun i => cpu_moves (lb i)).
Proof.
  intros I0 ST FA. destruct (new_run pi x tr lb I0 ST) as (y & lb' & I & ST' & LB & SR). destruct (seen_exists dv asm (erased p1) y lb') as (z & SE).
  assert (FA': fair_board designs asm p1 (fun i => oh (y i)) (fun i => olab (lb' i))).
  { replace (fun i => oh (y i)) with (fun i => fst (x i)) by (apply FunctionalExtensionality.functional_extensionality; intros i; symmetry; exact (proj1 (SR i))).
    replace (fun i => olab (lb' i)) with lb by (apply FunctionalExtensionality.functional_extensionality; intros i; symmetry; exact (LB i)). exact FA. }
  pose proof (proj2 (seen_fair _ _ _ SE) FA') as FS.
  assert (GO: goes_on dv z).
  { intros i. destruct (fair_cpu _ _ _ _ _ FA' i) as (j & LE & X). exists j. split; [exact LE|]. destruct (SE j) as (o & W & ->). cbn [se_label se_waits]. destruct X as [X|(u & X)].
    - left. destruct (lb' j); cbn; auto. exact (X _ eq_refl).
    - right. rewrite oh_now in X. apply (asks_seen _ o _ (g_regs _ _ (gnow (y j))) (g_pm _ _ (gnow (y j))) (lb' j) W) in X. destruct X as (_ & k & E). cbn in E. congruence. }
  split.
  - apply (any_strategy_endless dv base asm lib (erased p1) APART RESP RLIB src (lift pi0) UG fair_seen) with (pi := lift pi) (y := y) (lb := lb') (x := z); auto.
    intros y1 tr1 lb1 x1 I1 ST1 SE1 _ F1. destruct (old_run _ _ _ _ I1 ST1) as (IB & SB). apply (INF (fun i => oh (y1 i)) tr1 (fun i => olab (lb1 i)) IB SB). exact (proj1 (seen_fair _ _ _ SE1) F1).
  - destruct (run_beside dv base asm lib (erased p1) APART RESP RLIB src (lift pi0) UG (lift pi) y tr lb' I ST') as (y1 & tr1 & I1 & ST1 & _ & A).
    pose proof (run_waits dv base asm lib (erased p1) APART src (lift pi0) UG (lift pi) y tr lb' y1 tr1 z ST' I1 ST1 A SE GO) as SE1.
    destruct (old_run _ _ _ _ I1 ST1) as (IB & SB). pose proof (good_moves (fun i => oh (y1 i)) tr1 _ IB SB (proj1 (seen_fair _ _ _ SE1) FS)) as M.
    intros i. destruct (M i) as (j & LE & X). exists j. rewrite <- LB. auto.
Qed.

(** ** There are fair runs *)

(** The CPU can't go on: it has no step, and it does not wait for an answer
    that its wrapper has yet to get. *)
Definition halts (pi: bstrategy asm) (x: bhist asm * bits) : Prop :=
  (forall l t x', bits_run pi l x t x' -> ~ cpu_moves l) /\
  forall u, cpu_asks (bnow asm (fst x)) u -> c_reading (side_of asm (bnow asm (fst x)) u) = true.

Lemma new_star pi x0 t x: Closed.initial_state (bits_board pi) x0 -> star (Closed.step (bits_board pi)) tt x0 t x ->
  exists h0 h, Closed.initial_state (D pi) h0 /\ star (Closed.step (D pi)) tt h0 t h /\ same_run h x.
Proof.
  intros I0 ST. destruct (new_start _ _ I0) as (h0 & I & S0).
  destruct (follow_run base designs asm lib p1 hold RW APART RESP RLIB src pi0 GOOD pi _ _ _ _ I ST E0 h0 (star_refl _ _ _) S0) as (h & R & SR). eauto.
Qed.

(** If the CPU does not halt, then the wrappers that are at work are at work
    for it, as with the good strategy. *)
Lemma at_work pi x0 t x: Closed.initial_state (bits_board pi) x0 -> star (Closed.step (bits_board pi)) tt x0 t x -> ~ halts pi x ->
  shows base (cregs (b_cpu (bnow asm (fst x)))) (snd x) /\
  forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b_dev (bnow asm (fst x)) u = existT _ kd w /\
    wired _ (with_mem kd w (b_pm (bnow asm (fst x)))) /\
    (pending (bnow asm (fst x)) u \/ (exists c, wants (fsm_of asm (bnow asm (fst x)) u) = Some c) -> cpu_asks (bnow asm (fst x)) u).
Proof.
  intros I0 ST NH. destruct (new_star _ _ _ _ I0 ST) as (h0 & h & I & R & SR). pose proof SR as (E1 & E2 & _).
  assert (GO: (exists l t' x', bits_run pi l x t' x' /\ cpu_moves l) \/ exists u, cpu_asks (bnow asm (fst x)) u).
  { apply NNPP. intros N. apply NH. split; [intros l t' x' X M; apply N; left; eauto | intros u A; destruct N; right; eauto]. }
  assert (GW: exists l t' h', grun (lift pi) l h t' h' /\ by_cpu dv l \/ exists kk r, gets (g_cpu (gnow h)) kk r).
  { destruct GO as [(l & t' & x' & X & M)|(u & _ & rs & m & kk & bb & j & A)].
    - destruct (new_step pi _ _ _ _ _ _ _ I R SR X) as (l' & h' & X' & E & _). exists l', t', h'. left. split; [exact X'|]. destruct l'; cbn; auto. subst l. exact (M _ eq_refl).
    - rewrite <- E1, oh_now in A. exists (GCpu dv), E0, h. right. exists kk, (u, j). exact (asks_gets _ _ _ _ _ _ _ _ _ A). }
  destruct (beside base designs asm lib p1 hold RW APART RESP RLIB src pi0 GOOD _ _ _ _ I R) as [O|(t1 & h1 & n & G & S & FA & BR)].
  { exfalso. destruct GW as (l & t' & h' & [[X BC]|(kk & r & C)]); [|exact (stuck_no_gets _ _ _ _ _ O C)]. inversion X as [h2 t2 g X2 PL]; subst.
    destruct (over_step dv base asm lib (erased p1) _ _ _ _ _ O X2) as (_ & _ & z & ->). exact BC. }
  assert (GX: forall kk r, gets (g_cpu (gnow h1)) kk r -> exists kk', gets (g_cpu (gnow h)) kk' r).
  { intros kk r C. assert (Y: exists kk' r', gets (g_cpu (gnow h)) kk' r').
    { destruct GW as (l & t' & h' & [[X BC]|Y]); [|exact Y]. exact (waits_step dv base asm lib (erased p1) APART src (lift pi0) (lift pi) _ _ _ _ _ _ _ _ G (conj (proj1 S) (or_introl (proj2 S))) C X BC). }
    destruct Y as (kk' & r' & Y). exists kk'. pose proof (sync_gets dv base asm lib (erased p1) APART src (lift pi0) _ _ _ _ _ G S Y) as C'.
    pose proof (proj2 C) as A1. pose proof (proj2 C') as A2. rewrite (read_same kk' kk), A1 in A2. destruct r, r'. cbn in A2. injection A2 as -> ->. exact Y. }
  rewrite <- E1, <- E2, oh_now. destruct S as [S0 LV]. split; [exact (sy_2 _ _ _ _ _ S0)|].
  assert (DV: b_dev (ob (gnow h1)) = b_dev (ob (gnow h))) by (cbn; rewrite (sy_dev _ _ _ _ _ S0); reflexivity).
  assert (PM: b_pm (ob (gnow h1)) = b_pm (ob (gnow h))) by (cbn; rewrite (sy_pm _ _ _ _ _ S0); reflexivity).
  intros u kd f DU. destruct (dev_there _ _ _ _ _ _ _ _ _ BR DU) as (w & WU). exists w. rewrite <- DV, <- PM.
  destruct (unit_state base designs asm p1 BOK ROK NOF _ _ _ _ _ _ BR DU WU) as (WI & _ & _ & _ & Y). split; [exact WU|]. split; [exact WI|]. intros P.
  assert (A1: cpu_asks (ob (gnow h1)) u).
  { destruct Y as [(_ & A)|(W0 & R0 & F0)]; [exact A | exfalso]. unfold UrsaBoardEndless.pending, side_of, fsm_of in P. rewrite <- DV, WU in P. destruct P as [[P|P]|(c & P)].
    - exact (diff_true_false (eq_trans (eq_sym P) W0)).
    - exact (diff_true_false (eq_trans (eq_sym P) R0)).
    - exact (wants_busy _ _ P F0). }
  destruct A1 as (IU & rs & m & kk & bb & j & A). apply asks_gets in A. destruct (GX _ _ A) as (kk' & C). apply gets_asks in C. destruct C as (bb' & C). split; [exact IU | eauto 8].
Qed.

(** One more step of a fair run ([UrsaBoardEndless.eager]). *)
Lemma eager_any pi x0 t x: Closed.initial_state (bits_board pi) x0 -> star (Closed.step (bits_board pi)) tt x0 t x -> in_window asm p1 (fst x) -> ~ halts pi x ->
  exists l t' x', bits_run pi l x t' x' /\ eager designs asm p1 (bnow asm (fst x)) l (bnow asm (fst x')).
Proof.
  intros I0 ST WIN NH. destruct (at_work pi x0 t x I0 ST NH) as (SH & AW).
  assert (GO: (exists l t' x', bits_run pi l x t' x' /\ cpu_moves l) \/ exists u, cpu_asks (bnow asm (fst x)) u /\ c_reading (side_of asm (bnow asm (fst x)) u) = false).
  { apply NNPP. intros N. apply NH. split; [intros l t' x' X M; apply N; left; eauto|]. intros u A. destruct (c_reading _) eqn:R; [reflexivity|]. destruct N. right. eauto. }
  assert (ON: forall v, is_unit designs v -> pending (bnow asm (fst x)) v \/ (exists c, wants (fsm_of asm (bnow asm (fst x)) v) = Some c) -> cpu_asks (bnow asm (fst x)) v).
  { intros v [[kd f] DV]. destruct (AW _ _ _ DV) as (w & _ & _ & X). exact X. }
  destruct (classic (exists u, cpu_asks (bnow asm (fst x)) u)) as [(u & ASK)|NA].
  2: { destruct GO as [(l & t' & x' & X & M)|(u & A & _)]; [|destruct NA; eauto]. exists l, t', x'. split; [exact X|]. split; [auto|]. intros v IV. split; [|split].
       - intros A. destruct NA. eauto.
       - auto.
       - intros c WC. destruct NA. exists v. apply (ON v IV). eauto. }
  pose proof ASK as (IU & rs & m & kk & bb & j & AS). pose proof IU as [[kd f] DU]. destruct (AW _ _ _ DU) as (w & WU & WI & _).
  assert (WJ: window (Int.unsigned j)) by (eapply WIN; [exact (proj1 AS) | exact (asks_access _ _ _ _ _ _ _ _ _ AS)]).
  assert (ONE: forall v, cpu_asks (bnow asm (fst x)) v -> v = u) by (intros v (_ & rs' & m' & kk' & bb' & j' & AS'); exact (asks_one asm p1 _ _ _ _ _ _ _ _ _ _ _ _ _ AS' AS)).
  set (i := all_given (Int.unsigned j)) in *. assert (CA: calm i) by (split; [unfold window; cbn; lia|]; split; [exact WJ | reflexivity]).
  (* the cycle of the wrapper, whichever of the two it is *)
  assert (Y: exists l b' r', xstep (pi (fst x)) l (bnow asm (fst x)) (snd x) E0 b' r' /\ (l = Clock u \/ cpu_moves l) /\
               b_dev b' u = existT _ kd (parts_of kd (wcycle kd i (with_mem kd w (b_pm (bnow asm (fst x))))))).
  { unfold side_of, bits_run in GO. destruct (bnow asm (fst x)) as [s W pm o]. cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm] in *. destruct (c_reading (snd (fst w))) eqn:RD.
    - destruct GO as [(l & t' & x' & (b & X & _ & _) & M)|(v & A & R)]; [|exfalso; rewrite (ONE v A), WU in R; exact (diff_true_false (eq_trans (eq_sym RD) R))].
      inversion X; subst.
      + exfalso. match goal with M: UrsaReadCpu.move _ _ _ _ _ _ |- _ => destruct M as [ST1|q r2 A2 N2 _ _] end; [eapply (sd_at_external_nostep DT); [exact (proj1 AS) | exact ST1]|].
        rewrite (sd_at_external_determ DT _ _ _ A2 (proj1 AS)) in N2. exact (N2 (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ AS))).
      + destruct (M _ eq_refl).
      + match goal with A: UrsaBoard.asks _ _ _ _ _ _ _ ?u1 ?j1 |- _ => pose proof (asks_one asm p1 _ _ _ _ _ _ _ _ _ _ _ _ _ A AS); subst u1 end.
        match goal with E: W u = existT _ _ _ |- _ => rewrite WU in E; pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst; apply Eqdep.EqdepTheory.inj_pair2 in E; subst end.
        eexists _, _, _. split; [eapply x_answer with (i := i); eassumption|]. split; [right; apply label_moves|]. cbn [UrsaBoard.b_dev]. rewrite bupd_same. reflexivity.
      + exfalso. match goal with A: Smallstep.at_external _ _ (?rs1, ?m1), F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: ?rs1 Asm.PC = _, E: asm_args (mmio_write_sig ?k) ?rs1 ?m1 = _ |- _ =>
          pose proof (access_write p1 _ _ _ _ _ _ _ F P E) as AC2; pose proof (sd_at_external_determ DT _ _ _ A (proj1 AS)) as EQ end. injection EQ as -> ->.
        exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design designs _ _ DU) AC2 (asks_access _ _ _ _ _ _ _ _ _ AS)).
    - exists (Clock u). eexists _, _. split; [apply x_cycle; eapply b_cycle with (i := i); eauto 10|]. split; [auto|]. cbn [UrsaBoard.b_dev]. rewrite bupd_same. reflexivity. }
  destruct Y as (l & b' & r' & X & LB & D'). pose proof (asked_placed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (some_design designs _ _ DU) RW (xstep_board _ _ _ _ _ _ _ _ _ _ _ _ _ X SH) AS) as PL.
  exists l, E0, (BThen asm (fst x) l E0 b', r'). split; [exists b'; auto|]. cbn [fst UrsaBoard.bnow]. split; [right; exists u; exact ASK|].
  set (S0 := with_mem kd w (b_pm (bnow asm (fst x)))) in *. intros v IV. split; [|split].
  - intros AV NP. rewrite (ONE v AV) in *. left. unfold side_of. rewrite D'. unfold UrsaBoardEndless.pending, side_of in NP. rewrite WU in NP. cbn [projT2] in NP.
    destruct (c_waiting (snd (fst w))) eqn:W0; [destruct (NP (or_introl W0))|]. destruct (c_reading (snd (fst w))) eqn:R0; [destruct (NP (or_intror R0))|].
    exact (taken _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold i S0 eq_refl W0 R0).
  - intros PV. rewrite (ONE v (ON v IV (or_introl PV))). exact LB.
  - intros c WC. pose proof (ONE v (ON v IV (or_intror (ex_intro _ c WC)))) as ->. unfold fsm_of in *. rewrite D'. rewrite WU in WC.
    exact (served _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold i S0 c WI WC ltac:(destruct c; reflexivity)).
Qed.

(** With every strategy: a run to where the CPU halts, or a fair infinite
    one. *)
Theorem every_strategy_fair pi x0: Closed.initial_state (bits_board pi) x0 -> (forall t x, star (Closed.step (bits_board pi)) tt x0 t x -> in_window asm p1 (fst x)) ->
  (exists t x, star (Closed.step (bits_board pi)) tt x0 t x /\ halts pi x) \/
  exists (x: nat -> bhist asm * bits) (tr: nat -> trace) (lb: nat -> label),
    x O = x0 /\ (forall i, bits_run pi (lb i) (x i) (tr i) (x (S i))) /\ fair_board designs asm p1 (fun i => fst (x i)) lb.
Proof.
  intros I0 WIN. destruct (classic (exists t x, star (Closed.step (bits_board pi)) tt x0 t x /\ halts pi x)) as [X|N]; [left; exact X | right].
  set (Q := fun x => exists t, star (Closed.step (bits_board pi)) tt x0 t x).
  assert (NEXT: forall x, Q x -> exists q: label * trace * (bhist asm * bits), bits_run pi (fst (fst q)) x (snd (fst q)) (snd q) /\ eager designs asm p1 (bnow asm (fst x)) (fst (fst q)) (bnow asm (fst (snd q))) /\ Q (snd q)).
  { intros x (t & R). destruct (eager_any pi x0 t x I0 R (WIN _ _ R)) as (l & t' & x' & X & E); [intros H; apply N; eauto|]. exists (l, t', x'). split; [exact X|]. split; [exact E|].
    exists (t ** t'). eapply star_right; [exact R | exact (bits_run_step _ _ _ _ _ X) | reflexivity]. }
  set (nx := fun s: {x | Q x} => constructive_indefinite_description _ (NEXT (proj1_sig s) (proj2_sig s))).
  set (ys := fix f i : {x | Q x} := match i with O => exist Q x0 (ex_intro _ E0 (star_refl _ _ _)) | S i => exist Q (snd (proj1_sig (nx (f i)))) (proj2 (proj2 (proj2_sig (nx (f i))))) end).
  exists (fun i => proj1_sig (ys i)), (fun i => snd (fst (proj1_sig (nx (ys i))))), (fun i => fst (fst (proj1_sig (nx (ys i))))).
  split; [reflexivity|]. split; [intros i; exact (proj1 (proj2_sig (nx (ys i))))|]. apply eager_fair. intros i. exact (proj1 (proj2 (proj2_sig (nx (ys i))))).
Qed.

(** With the good strategy the CPU halts only where the program has ended, or
    needs a block for which there is no room. *)
Theorem good_halts x0 t x: Closed.initial_state (bits_board pi0) x0 -> star (Closed.step (bits_board pi0)) tt x0 t x -> in_window asm p1 (fst x) -> halts pi0 x ->
  stops base designs asm lib p1 (fst x).
Proof.
  intros I0 ST WIN [H1 H2]. destruct (new_star _ _ _ _ I0 ST) as (h0 & h & I & R & (E1 & E2 & _)).
  destruct (run_backed base designs asm lib p1 hold src pi0 GOOD _ _ _ I R) as (FB & n & FA & BR). rewrite <- (oh_now designs asm hold h), E1 in BR.
  destruct (any_strategy dv base asm lib (erased p1) APART RESP RLIB src (lift pi0) UG _ _ _ _ I R) as [_ _ MV].
  assert (CPU: forall s t' s', b_cpu (bnow asm (fst x)) = s -> UrsaReadCpu.move asm lib se s t' s' -> placed base (cmem s) (cmem s') -> False).
  { intros s t' s' <- M PL. rewrite <- E1, oh_now in M, PL. cbn [UrsaAnyStrategy.ob UrsaBoard.b_cpu] in M, PL. destruct (MV (cmem (g_cpu (gnow h))) t' s' eq_refl) as (r' & pm' & X); [|rewrite wm_same; exact M | exact PL|].
    - rewrite <- E1, oh_now in BR.
      split; [exact (shaped_refl base _)|]. destruct BR as [_ [(_ & IM & _)|(u & kd & f & w & e2 & e & rs & m & j & _ & _ & _ & _ & AT & AC & _)]]; [exact IM|]. exfalso.
      destruct M as [ST1|q r A N _ _]; [eapply (sd_at_external_nostep DT); eauto|]. rewrite (sd_at_external_determ DT _ _ _ A AT) in N. exact (N (access_mmio p1 _ _ _ _ AC)).
    - apply step_old in X. eapply (H1 Cpu t' (BThen asm (fst x) Cpu t' _, r')); [|intros v; discriminate]. eexists. rewrite <- E1, <- E2, oh_now. split; [exact X|]. split; [exact PL | reflexivity]. }
  rewrite E1 in FB. destruct (fb_cpu _ _ _ _ _ _ _ _ _ _ FB) as [F|[(t' & b' & S1 & PL)|[(rs & m & kk & bb & u & j & AS & IU)|(a & n' & E & N)]]].
  - intros q u j v AT AC. eapply WIN; eauto.
  - left. exact F.
  - exfalso. inversion S1; subst; match goal with E: _ = bnow asm (fst x) |- _ => rewrite <- E in * end.
    + eapply CPU; [reflexivity | apply move_prog; eassumption | exact PL].
    + eapply CPU; [reflexivity | eapply move_lib; eassumption | exact PL].
    + match goal with E: read_label _ _ _ = Cpu |- _ => eapply (H1 Cpu E0 (BThen asm (fst x) Cpu E0 _, _)); [|intros v; discriminate] end. eexists. cbn [fst snd].
      match goal with E: mkb _ _ _ _ _ = bnow _ _ |- _ => rewrite <- E end. split; [|split; [exact PL | reflexivity]]. match goal with E: read_label _ _ _ = Cpu |- _ => rewrite <- E end. eapply x_answer; eassumption.
    + set (i' := mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) (snd x (data_reg kk)) (i_ar i) (i_aridx i)).
      eapply (H1 Cpu E0 (BThen asm (fst x) Cpu E0 _, _)); [|intros v0; discriminate]. eexists. cbn [fst snd]. match goal with E: mkb _ _ _ _ _ = bnow _ _ |- _ => rewrite <- E end.
      split; [eapply x_write with (i := i') (z := 0); try eassumption; reflexivity|]. split; [exact PL | reflexivity].
  - exfalso. pose proof IU as [[kd f] DU]. destruct (dev_there _ _ _ _ _ _ _ _ _ BR DU) as (w & WU). assert (CA: calm (all_given 0)) by (repeat split; unfold window; cbn; lia).
    assert (RD: c_reading (snd (fst w)) = true) by (specialize (H2 u); unfold side_of in H2; rewrite WU in H2; apply H2; split; [exact IU | eauto 8]).
    rewrite E1 in FA. destruct (board_clocks base designs asm lib p1 hold RW _ _ _ _ _ _ _ FA BR IU WU CA) as (l & b' & S1 & LB & _); [intros _ C; congruence|].
    pose proof (asked_placed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (some_design designs _ _ DU) RW S1 AS) as PL.
    destruct LB as [->|(j' & bits & ->)].
    + inversion S1; subst; match goal with E: _ = bnow asm (fst x) |- _ => rewrite <- E in * end; cbn [UrsaBoard.b_dev] in *.
      * match goal with E: _ = existT _ _ ?w1, R0: c_reading (snd (fst ?w1)) = false |- _ => rewrite WU in E; pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst; apply Eqdep.EqdepTheory.inj_pair2 in E; subst; congruence end.
      * match goal with E: read_label _ _ _ = Clock _ |- _ => exact (label_moves _ _ _ _ E) end.
    + inversion S1; subst; match goal with E: _ = bnow asm (fst x) |- _ => rewrite <- E in * end; cbn [UrsaBoard.b_cpu] in *.
      * eapply (sd_at_external_nostep DT); [exact (proj1 AS) | eassumption].
      * match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A (proj1 AS)) in N; exact (N (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ AS))) end.
      * match goal with E: Clock _ = read_label _ _ _ |- _ => exact (label_moves _ _ _ _ (eq_sym E)) end.
      * match goal with E: read_label _ _ _ = read_label u j' bits |- _ => eapply (H1 (read_label u j' bits) E0 (BThen asm (fst x) (read_label u j' bits) E0 _, _)); [|apply label_moves]; rewrite <- E end.
        eexists. cbn [fst snd]. match goal with E: mkb _ _ _ _ _ = bnow _ _ |- _ => rewrite <- E end. split; [eapply x_answer; eassumption|]. split; [exact PL | reflexivity].
      * match goal with A: Smallstep.at_external _ _ (?rs1, ?m1), F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: ?rs1 Asm.PC = _, E: asm_args (mmio_write_sig ?k) ?rs1 ?m1 = _ |- _ =>
          pose proof (access_write p1 _ _ _ _ _ _ _ F P E) as AC2; pose proof (sd_at_external_determ DT _ _ _ A (proj1 AS)) as EQ end. injection EQ as -> ->.
        exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design designs _ _ DU) AC2 (asks_access _ _ _ _ _ _ _ _ _ AS)).
  - right. eauto.
Qed.

End RUNS.

End ANY.

(** ** The theorem *)

Theorem ursa_any_strategy_endless opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in let ge := Genv.globalenv se asm in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      (* as in [ursa_any_strategy] *)
      code_apart base ge ->
      (forall ef, used ge ef -> respects base se ef) ->
      (forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg)) ->
      forall (pi: bstrategy asm) (x: nat -> bhist asm * bits) (tr: nat -> trace) (lb: nat -> label),
        Closed.initial_state (bits_board base designs asm lib p1 hold pi) (x O) ->
        (forall i, bits_run base designs asm lib p1 hold pi (lb i) (x i) (tr i) (x (S i))) ->
        fair_board designs asm p1 (fun i => fst (x i)) lb ->
        (* the events of the run are those of a behavior of the source *)
        (exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh') /\
        (* and the CPU does not get stuck in it *)
        often (fun i => cpu_moves (lb i)).
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src se ge SAFE HOLD APART RESP RLIB pi x tr lb I ST FA.
  destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & INF & _). cbv zeta in FIN, INF.
  assert (RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2).
  { destruct I as (b & _ & I & _). exact (proj1 (proj2 (FIN (BStart asm b) E0 (BStart asm b) ltac:(exists b; auto) (star_refl _ _ _)))). }
  exact (every_strategy_endless base designs asm lib p1 hold RW APART RESP RLIB src pi0 FIN INF
    (fun kd f IN => proj1 (OKS kd f IN)) (fun kd f IN => proj1 (proj2 (OKS kd f IN))) (fun kd f IN => proj2 (proj2 (OKS kd f IN))) HOLD pi x tr lb I ST FA).
Qed.

(** The theorem is about something: with every strategy there is a fair
    infinite run, or a run to where the CPU halts.  And there is a strategy
    with which it halts only at the end of the program, or where a block has
    no room. *)
Theorem ursa_any_strategy_fair opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in let ge := Genv.globalenv se asm in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      code_apart base ge ->
      (forall ef, used ge ef -> respects base se ef) ->
      (forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg)) ->
      let B := bits_board base designs asm lib p1 hold in
      (forall (pi: bstrategy asm) x0, Closed.initial_state (B pi) x0 -> (forall t x, star (Closed.step (B pi)) tt x0 t x -> in_window asm p1 (fst x)) ->
         (exists t x, star (Closed.step (B pi)) tt x0 t x /\ halts base designs asm lib p1 hold pi x) \/
         exists (x: nat -> bhist asm * bits) (tr: nat -> trace) (lb: nat -> label),
           x O = x0 /\ (forall i, bits_run base designs asm lib p1 hold pi (lb i) (x i) (tr i) (x (S i))) /\ fair_board designs asm p1 (fun i => fst (x i)) lb) /\
      exists pi0: bstrategy asm, forall x0 t x, Closed.initial_state (B pi0) x0 -> star (Closed.step (B pi0)) tt x0 t x -> in_window asm p1 (fst x) ->
        halts base designs asm lib p1 hold pi0 x -> stops base designs asm lib p1 (fst x).
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src se ge SAFE HOLD APART RESP RLIB B. destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & _). cbv zeta in FIN.
  assert (RW: forall pi x0, Closed.initial_state (B pi) x0 -> designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2).
  { intros pi x0 (b & _ & I & _). exact (proj1 (proj2 (FIN (BStart asm b) E0 (BStart asm b) ltac:(exists b; auto) (star_refl _ _ _)))). }
  split; [intros pi x0 I; pose proof (RW _ _ I) as RW1 | exists pi0; intros x0 t x I; pose proof (RW _ _ I) as RW1; revert I].
  - exact (every_strategy_fair base designs asm lib p1 hold RW1 APART RESP RLIB src pi0 FIN
      (fun kd f IN => proj1 (OKS kd f IN)) (fun kd f IN => proj1 (proj2 (OKS kd f IN))) (fun kd f IN => proj2 (proj2 (OKS kd f IN))) pi x0 I).
  - exact (good_halts base designs asm lib p1 hold RW1 APART RESP RLIB src pi0 FIN x0 t x).
Qed.

End ORDER.
