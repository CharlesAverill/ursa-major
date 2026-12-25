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
