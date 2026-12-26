(** * Ursa Major: with a poller too, the board does not wait for ever

    [UrsaBoardPoll.ursa_board_polling] is about finite runs, and leaves open
    that the CPU reads BUSY for ever.  Here are the infinite runs of the same
    system ([ursa_polling_endless]): if they are fair ([fair_polling]), what
    they do is a behavior of the source.

    Fair is, as in [UrsaBoardEndless]: what waits for the clock or for the
    memory's bus does not wait for ever.  Of the CPU: while it wants the
    status, it reads it again and again, in no particular cycle ([polls]).
    That is what a loop does, also if interrupts come between its reads.
    [polling_run_exists]: there are such runs.

    A unit whose source never ends runs for ever, and then the CPU reads BUSY
    for ever, in one call, and makes no step any more.  So "the CPU makes
    steps for ever" is not true here, and not a premise: [cpu_or_silent]. *)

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
Require Import UrsaNetlist UrsaWords.
Import ListNotations.
Require Import UrsaBits UrsaReqs UrsaFlat UrsaCoherence UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts UrsaBoard UrsaBoardCT UrsaAdapterLive UrsaBoardEndless UrsaBoardPoll.

Local Open Scope Z_scope.

(** ** Fair runs *)

(** A step of a run ([UrsaBoardPoll.chstep]), with its label. *)
Inductive poll_run_step base designs asm lib p1 hold (pi: cstrategy asm) (l: label) : chist asm -> trace -> chist asm -> Prop :=
  | poll_run_step_intro h t c: cstep base designs asm lib p1 hold (pi h) l (cnow asm h) t c -> cplaced base asm (cnow asm h) c ->
      poll_run_step base designs asm lib p1 hold pi l h t (CThen asm h l t c).

Section FAIR.

Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable p1: Clight.program.
Variable hold: Z.
Notation cstate := (cstate asm).

(** From [c] to [c'], unit [u] had a clock cycle in which the CPU's side and
    the memory's bus gave [i]. *)
Definition cycled (u: int) (i: inputs) (c c': cstate) : Prop :=
  exists kd w, c_dev asm c u = existT _ kd w /\
    c_dev asm c' u = existT _ kd (parts_of kd (wcycle hold kd (inner (c_poll asm c u) i) (with_mem kd w (c_pm asm c)))) /\
    c_poll asm c' u = p_next (c_reading (snd (fst w))) (shown kd w) i (c_poll asm c u).

(** The CPU has read the status of unit [u] in this step. *)
Definition polls (u: int) (c c': cstate) : Prop := exists i, polled i = true /\ cycled u i c c'.

(** The CPU is at a read of register [j] of unit [u]. *)
Definition at_reg (c: cstate) (u j: int) : Prop := is_unit designs u /\ exists rs m kk b, asks asm p1 (c_cpu asm c) rs m kk b u j.

(** The wrapper or the poller of [u] has something to do for the CPU. *)
Definition at_work (c: cstate) (u: int) : Prop := p_on (c_poll asm c u) = true \/ UrsaBoardEndless.pending asm (under asm c) u.

(** A run: the states [y], and the label of the step from each one.  Again
    and again:
    - the CPU has a step, if it is not at a read of a unit;
    - if it wants the status of a unit, it reads it;
    - a read of another register is accepted;
    - a wrapper and its poller that have something to do have a clock cycle;
    - the memory's bus has done what the wrapper wants, if it wants
      something. *)
Record fair_polling (y: nat -> chist asm) (lb: nat -> label) : Prop := {
  fp_moves: often (fun i => cpu_moves (lb i) \/ exists u j, at_reg (cnow asm (y i)) u j);
  fp_polls: forall u j, Int.unsigned j = kreg_index KRstatus ->
    often (fun i => at_reg (cnow asm (y i)) u j -> polls u (cnow asm (y i)) (cnow asm (y (S i))));
  fp_reads: forall u j, Int.unsigned j <> kreg_index KRstatus ->
    often (fun i => at_reg (cnow asm (y i)) u j -> UrsaBoardEndless.pending asm (under asm (cnow asm (y i))) u);
  fp_clocks: forall u, is_unit designs u -> often (fun i => at_work (cnow asm (y i)) u -> lb i = Clock u \/ cpu_moves (lb i));
  fp_bus: forall u c, is_unit designs u -> often (fun i => wants (fsm_of asm (under asm (cnow asm (y i))) u) <> Some c)
}.

End FAIR.

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cstate := (cstate asm).
Notation cstep := (cstep base designs asm lib p1 hold).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation nstep := (nstep base designs false asm lib p1).
Notation wcycle := (wcycle hold).
Notation facts := (facts base designs asm lib p1).
Notation brel := (brel base designs asm p1).
Notation crel := (crel base designs asm p1).
Notation asks := (asks asm p1).
Notation under := (under asm).
Notation pending c u := (UrsaBoardEndless.pending asm (under c) u).
Notation c_dev := (c_dev asm).
Notation c_pm := (c_pm asm).
Notation c_cpu := (c_cpu asm).
Notation c_own := (c_own asm).
Notation c_poll := (c_poll asm).
Notation at_reg := (at_reg designs asm p1).
Notation at_work := (at_work asm).
Notation polls := (polls asm hold).
Notation ce_of kd S := (ce (kenv (bus_design kd)) (uview_of kd) true S).

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Let DT := Asm.semantics_determinate asm se.

(** ** A step, for one unit *)

Ltac same_unit WU :=
  match goal with E: ?W ?u = existT _ ?k ?w0 |- _ =>
    lazymatch type of WU with W u = existT _ ?kd ?w => rewrite WU in E; pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst k; apply Eqdep.EqdepTheory.inj_pair2 in E; subst w0 end end.

Lemma cunit_step a l c t c' u kd w: cstep a l c t c' -> c_dev c u = existT _ kd w ->
  (c_dev c' u = existT _ kd w /\ c_poll c' u = c_poll c u /\ l <> Clock u) \/
  exists i, c_dev c' u = existT _ kd (parts_of kd (wcycle kd (inner (c_poll c u) i) (with_mem kd w (c_pm c)))) /\
    c_poll c' u = p_next (c_reading (snd (fst w))) (shown kd w) i (c_poll c u) /\
    (l = Clock u /\ calm i /\ (c_reading (snd (fst w)) = true -> p_on (c_poll c u) = true) /\ (polled i = true -> p_ready (c_poll c u) = false) /\ by_cpu asm p1 (c_cpu c) u i /\
       c_own c' = (match posting kd (with_mem kd w (c_pm c)) with Some x => Some x | None => c_own c end) /\
       c' = mkc asm (c_cpu c) (bupd (c_dev c) u (c_dev c' u)) (qupd (c_poll c) u (c_poll c' u)) (c_pm c') (c_own c') /\ c_pm c' = s_m _ (wcycle kd (inner (c_poll c u) i) (with_mem kd w (c_pm c))) \/
     cpu_moves l).
Proof.
  intros ST WU. inv ST; cbn [UrsaBoardPoll.c_dev UrsaBoardPoll.c_poll UrsaBoardPoll.c_pm UrsaBoardPoll.c_cpu UrsaBoardPoll.c_own] in *;
    try (left; split; [exact WU | split; [reflexivity | discriminate]]).
  all: destruct (Int.eq_dec u u0) as [<-|N]; [right | left; rewrite bupd_other, qupd_other by exact N; split; [exact WU | split; [reflexivity | congruence]]].
  all: same_unit WU; exists i; rewrite bupd_same, qupd_same; split; [reflexivity|]; split; [try reflexivity|].
  - left. repeat split; auto; apply H1.
  - right. intros ?; discriminate.
  - match goal with R: c_reading _ = true |- _ => rewrite R end. reflexivity.
  - right. intros ?; discriminate.
  - right. intros ?; discriminate.
Qed.

Lemma clock_step a u c t c': cstep a (Clock u) c t c' -> is_unit designs u.
Proof. intros ST. inv ST. assumption. Qed.

(** A poller is at work only if the CPU wants the status of its unit. *)
Lemma on_asks n c u: crel n c -> is_unit designs u -> p_on (c_poll c u) = true -> exists j, Int.unsigned j = 1 /\ at_reg c u j.
Proof.
  intros CR IU ON. destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON0 NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY OFF].
  - rewrite (OFF u IU) in ON. discriminate.
  - destruct (Int.eq_dec u u0) as [->|N]; [|rewrite (OFF u IU N) in ON; discriminate]. exists j. split; [exact J|]. split; [exact IU | eauto].
  - destruct (Int.eq_dec u u0) as [->|N]; [|rewrite (OFF u IU N) in ON; discriminate]. exists j. split; [exact J|]. split; [exact IU | eauto].
Qed.

Lemma dev_unit n c u kd f: crel n c -> dunit_of designs u = Some (kd, f) -> exists w, c_dev c u = existT _ kd w.
Proof.
  intros CR DU. destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON0 NF OFF BR | u0 rs m kk b j kd0 f0 w0 e2 e DU0 ASK J RY OFF EC WU PU PR OT K].
  - exact (dev_there base designs asm p1 _ _ _ _ _ BR DU).
  - exact (dev_there base designs asm p1 _ _ _ _ _ BR DU).
  - destruct (Int.eq_dec u u0) as [->|N]; [rewrite DU in DU0; injection DU0 as <- <-; eauto | destruct (OT u kd f N DU) as (w & _ & _ & A & _); eauto].
Qed.

(** If the poller has the answer, the wrapper has nothing to do. *)
Lemma ready_quiet n c u kd w: crel n c -> is_unit designs u -> p_ready (c_poll c u) = true -> c_dev c u = existT _ kd w ->
  c_waiting (snd (fst w)) = false /\ c_reading (snd (fst w)) = false.
Proof.
  intros CR IU RY WU. pose proof (proj1 (ready_on _ RY)) as ON. destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON0 NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY0 OFF EC WU0 PU PR OT K].
  - rewrite (OFF u IU) in ON. discriminate.
  - destruct (Int.eq_dec u u0) as [->|N]; [congruence | rewrite (OFF u IU N) in ON; discriminate].
  - destruct (Int.eq_dec u u0) as [->|N]; [|rewrite (OFF u IU N) in ON; discriminate]. same_unit WU.
    split; [destruct K as [IM BY Q SH|ch src nx za zd pm0 IM BY MS ST Q V]; exact (qu_wait _ _ _ Q) | exact (kept_reads _ _ _ _ _ _ _ K)].
Qed.

(** *** Without its poller, a wrapper is not at a read of the status *)

Definition direct (c: cstate) : Prop := forall u kd w, is_unit designs u -> c_dev c u = existT _ kd w -> p_on (c_poll c u) = false ->
  c_waiting (snd (fst w)) = true \/ c_reading (snd (fst w)) = true -> c_idx (snd (fst w)) <> 1.

Lemma direct_step a l c t c' n: crel n c -> cstep a l c t c' -> direct c -> direct c'.
Proof.
  intros CR ST D u kd' w' IU WU' OFF' PE. pose proof IU as [[kd f] DU]. destruct (dev_unit n c u kd f CR DU) as (w & WU).
  destruct (cunit_step _ _ _ _ _ u kd w ST WU) as [(E & E2 & _)|(i & E & E2 & _)].
  - rewrite E in WU'. pose proof (f_equal (@projT1 _ _) WU') as EK. cbn [projT1] in EK. subst kd'. apply Eqdep.EqdepTheory.inj_pair2 in WU'. subst w'. rewrite E2 in OFF'. exact (D u kd w IU WU OFF' PE).
  - rewrite E in WU'. pose proof (f_equal (@projT1 _ _) WU') as EK. cbn [projT1] in EK. subst kd'. apply Eqdep.EqdepTheory.inj_pair2 in WU'. subst w'.
    rewrite E2 in OFF'. set (S0 := with_mem kd w (c_pm c)) in *. change (snd (fst (parts_of kd (wcycle kd (inner (c_poll c u) i) S0)))) with (cregs_next _ (uview_of kd) hold true (inner (c_poll c u) i) S0) in *.
    destruct (p_on (c_poll c u)) eqn:ON.
    + (* the CPU has taken the answer *)
      unfold p_next in OFF'. rewrite ON in OFF'. cbn [p_on] in OFF'. apply negb_false_iff, andb_prop in OFF' as [RY _].
      destruct (ready_quiet n c u kd w CR IU RY WU) as [W0 R0]. destruct (ready_on _ RY) as (_ & FU & _). exfalso.
      cbn [cregs_next c_waiting c_reading] in PE. unfold accept, latch, inner in PE. rewrite ON, FU in PE. cbn [i_ar negb andb] in PE.
      change (c_waiting (s_c _ S0)) with (c_waiting (snd (fst w))) in PE. rewrite W0 in PE. cbn in PE. destruct PE; discriminate.
    + assert (PI: polled i = false) by (unfold p_next in OFF'; rewrite ON in OFF'; destruct (polled i); [discriminate | reflexivity]).
      pose proof (D u kd w IU WU ON) as D0. cbn [cregs_next c_waiting c_reading c_idx] in *. unfold accept, latch, inner in *. rewrite ON, PI in *. cbn [i_ar i_aridx negb] in *. rewrite andb_true_r in *.
      change (s_c _ S0) with (snd (fst w)) in *. unfold polled in PI.
      destruct (i_ar i), (c_reading (snd (fst w))), (c_waiting (snd (fst w))); cbn [negb andb orb] in *; try (apply D0; auto; fail); try (apply Z.eqb_neq; exact PI); exfalso; destruct PE; discriminate.
Qed.

(** ** Which step of [words] is behind a step *)

(** A clock cycle in which the unit has none: the poller gets an answer, or
    has it, or the wrapper is busy. *)
Definition no_tick (c: cstate) (l: label) : Prop :=
  exists u kd w, l = Clock u /\ is_unit designs u /\ c_dev c u = existT _ kd w /\
    (c_reading (snd (fst w)) = true \/ p_ready (c_poll c u) = true \/ ce_of kd (with_mem kd w (c_pm c)) = false).

Theorem poll_follows_step a n l c t c':
  facts a n -> crel n c -> direct c -> cstep a l c t c' -> cplaced base asm c c' ->
  (t = E0 /\ no_tick c l /\ crel n c') \/ exists l' n', (forall u, l' <> Busy u) /\ nstep a l' n t n' /\ nplaced base asm n n' /\ crel n' c'.
Proof.
  intros FA CR DIR ST PL.
  assert (EC: fst n = c_cpu c) by (destruct CR as [? BR|? ? ? ? ? ? ? ? ? ? ? ? BR|]; [exact (proj1 BR) | exact (proj1 BR) | assumption]).
  assert (PLN: forall n', fst n' = c_cpu c' -> nplaced base asm n n').
  { intros n' E. unfold nplaced, n_mem. rewrite EC, E. exact PL. }
  assert (GEN: forall l0, (forall u, l0 <> Busy u) -> bstep a l0 (under c) t (under c') -> brel n (under c) -> (forall u, is_unit designs u -> p_on (c_poll c' u) = false) -> cpu_moves l0 ->
            exists l' n', (forall u, l' <> Busy u) /\ nstep a l' n t n' /\ nplaced base asm n n' /\ crel n' c').
  { intros l0 NB S1 BR OFF M. destruct (board_follows_step base designs asm lib p1 hold BOK ROK NOF NREP RW a n l0 _ t _ FA BR S1 PL) as [(_ & (u & E & _) & _)|(n' & X & Y & Z)]; [destruct (M u E)|].
    exists l0, n'. split; [exact NB|]. split; [exact X|]. split; [exact Y | apply cr_off; assumption]. }
  assert (AWAY: (forall u, is_unit designs u -> p_on (c_poll c u) = false) /\ brel n (under c) \/ exists rs m kk b u j, is_unit designs u /\ asks (c_cpu c) rs m kk b u j /\ p_on (c_poll c u) = true).
  { destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY OFF]; [left; auto | right | right];
      exists rs, m, kk, b, u0, j; [auto|]. split; [exists (kd0, f); exact DU|]. split; [exact ASK | exact (proj1 (ready_on _ RY))]. }
  inversion ST; subst; cbn [UrsaBoardPoll.c_cpu UrsaBoardPoll.c_dev UrsaBoardPoll.c_poll UrsaBoardPoll.c_pm UrsaBoardPoll.c_own] in *.
  - right. destruct AWAY as [[OFF BR]|(rs & m & kk & b & u & j & _ & (AT & _) & _)]; [|exfalso; eapply (sd_at_external_nostep DT); eauto].
    apply (GEN Cpu); [discriminate | eapply b_prog; eassumption | exact BR | exact OFF | intros ?; discriminate].
  - right. destruct AWAY as [[OFF BR]|(rs & m & kk & b & u & j & _ & ASK & _)].
    2: { exfalso. pose proof (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ ASK)) as MM. destruct ASK as (AT & _).
         match goal with A: Smallstep.at_external _ _ q, N: ~ mmio_asm _ q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N MM) end. }
    apply (GEN Cpu); [discriminate | eapply b_lib; eassumption | exact BR | exact OFF | intros ?; discriminate].
  - match goal with U: is_unit _ u, W0: W u = _ |- _ => pose proof U as IU; pose proof W0 as WU end. match goal with C: calm i |- _ => pose proof C as CA end.
    destruct (classic (no_tick (mkc asm s W P pm o) (Clock u))) as [NT|TK].
    + edestruct (cycle_poll base designs asm lib p1 hold BOK ROK NOF NREP RW) as [X|(n' & X1 & X2 & X3)]; try eassumption; [left; auto | right].
      exists (Clock u), n'. split; [discriminate|]. split; [exact X1|]. split; [apply PLN; cbn [UrsaBoardPoll.c_cpu]; congruence | exact X3].
    + (* the unit has its cycle *)
      right. assert (NN: c_reading (snd (fst w)) = false /\ p_ready (P u) = false /\ ce_of kd (with_mem kd w pm) = true).
      { split; [|split]; [destruct (c_reading _) eqn:X | destruct (p_ready _) eqn:X | destruct (ce_of kd _) eqn:X]; try reflexivity; exfalso; apply TK; exists u, kd, w; cbn [UrsaBoardPoll.c_dev UrsaBoardPoll.c_pm UrsaBoardPoll.c_poll]; auto 6. }
      destruct NN as (RD & RY & CE).
      assert (BR: brel n (mkb asm s W pm o)).
      { destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY0 OFF EC0 WU0 PU PR OT K]; [exact BR | exact BR |]. exfalso.
        cbn [UrsaBoardPoll.c_cpu UrsaBoardPoll.c_dev UrsaBoardPoll.c_poll UrsaBoardPoll.c_pm UrsaBoardPoll.c_own] in *. assert (NE: u <> u0) by congruence.
        destruct IU as [[kd1 f1] D1]. destruct (OT u kd1 f1 NE D1) as (w1 & e3 & e4 & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd1.
        apply Eqdep.EqdepTheory.inj_pair2 in A. subst w1. pose proof (qu_wait _ _ _ (QQ pm)) as W0. unfold ce, run in CE. rewrite W0, andb_false_r in CE. discriminate. }
      destruct (tick_follows base designs asm lib p1 hold BOK ROK NOF NREP a n s W pm o u kd w (inner (P u) i) FA BR IU WU (inner_calm _ _ CA) CE) as (n' & X1 & X2 & X3).
      exists (Clock u), n'. split; [discriminate|]. split; [exact X1|]. split; [apply PLN; cbn [UrsaBoardPoll.c_cpu]; congruence|].
      assert (X: exists n2, crel n2 (mkc asm s (bupd W u (existT _ kd (parts_of kd (wcycle kd (inner (P u) i) (with_mem kd w pm))))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u)))
                                     (s_m _ (wcycle kd (inner (P u) i) (with_mem kd w pm))) (match posting kd (with_mem kd w pm) with Some x => Some x | None => o end))).
      { edestruct (cycle_poll base designs asm lib p1 hold BOK ROK NOF NREP RW) as [X|(n2 & _ & _ & X)]; try eassumption; eauto. }
      destruct X as (n2 & X).
      destruct X as [OFF BR2 | u0 rs m kk b j IU0 ASK J ON NF OFF BR2 | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY0 OFF EC0]; [apply cr_off; [exact OFF | exact X3] | eapply cr_on; eauto |].
      exfalso. cbn [UrsaBoardPoll.c_poll] in RY0, OFF. rewrite RD in RY0. destruct (Int.eq_dec u0 u) as [->|N].
      -- rewrite qupd_same in RY0. destruct (p_on (P u)) eqn:ON; [destruct (next_on (shown kd w) i _ ON RY) as [_ Z]; congruence|]. unfold p_next in RY0. rewrite ON in RY0. destruct (polled i); [discriminate | congruence].
      -- rewrite qupd_other in RY0 by exact N. destruct CR as [OFF1 _ | u1 rs1 m1 kk1 b1 j1 IU1 ASK1 J1 ON1 NF1 OFF1 _ | u1 rs1 m1 kk1 b1 j1 kd1 f1 w1 e3 e4 DU1 ASK1 J1 RY1 OFF1 EC1 WU1 PU1 PR1 OT1 K1];
           cbn [UrsaBoardPoll.c_cpu UrsaBoardPoll.c_dev UrsaBoardPoll.c_poll UrsaBoardPoll.c_pm UrsaBoardPoll.c_own] in *.
         ++ destruct (ready_on _ RY0) as [ON _]. rewrite (OFF1 u0) in ON by (exists (kd0, f); exact DU). discriminate.
         ++ destruct (ready_on _ RY0) as [ON _]. destruct (Int.eq_dec u0 u1) as [->|N1]; [congruence|]. rewrite (OFF1 u0) in ON by (try (exists (kd0, f); exact DU); exact N1). discriminate.
         ++ destruct (Int.eq_dec u u1) as [->|N1]; [congruence|]. destruct IU as [[kd2 f2] D2]. destruct (OT1 u kd2 f2 N1 D2) as (w2 & e5 & e6 & A & _ & _ & QQ). rewrite WU in A.
            pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd2. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w2. pose proof (qu_wait _ _ _ (QQ pm)) as W0. unfold ce, run in CE. rewrite W0, andb_false_r in CE. discriminate.
  - right. edestruct (take_poll_label base designs asm lib p1 hold BOK RW) as (l' & n' & NB & X1 & X2 & X3); try eassumption. exists l', n'. split; [exact NB|]. split; [exact X1|]. split; [apply PLN; exact X2 | exact X3].
  - right. match goal with U: is_unit _ u, W0: W u = _, OF: p_on (P u) = false, R0: c_reading _ = true |- _ => pose proof U as IU; pose proof W0 as WU; pose proof OF as PO; pose proof R0 as RD end.
    destruct AWAY as [[OFF BR]|(rs0 & m0 & kk0 & b0 & u0 & j0 & _ & ASK & ON)].
    2: { exfalso. match goal with A: UrsaBoard.asks _ _ s rs m kk b u j |- _ => destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A ASK) as (_ & _ & -> & _) end. congruence. }
    apply (GEN (read_label u j bits)); [|eapply b_answer with (i := inner (P u) i); try eassumption; apply inner_calm; assumption | exact BR | apply off_same; assumption | apply label_moves].
    intros v E. unfold read_label in E. destruct (Z.eqb_spec (Int.unsigned j) (kreg_index KRstatus)) as [J|]; [|discriminate]. destruct (Z.eqb_spec bits st_busy) as [BB|]; [|discriminate].
    pose proof IU as [[kd1 f] DU]. destruct (dev_unit n _ u kd1 f CR DU) as (w1 & E1). cbn [UrsaBoardPoll.c_dev] in E1. rewrite WU in E1. pose proof (f_equal (@projT1 _ _) E1) as EK. cbn [projT1] in EK. subst kd1. clear E1 w1.
    destruct (brel_unit base designs asm p1 n (mkb asm s W pm o) u kd f w BR DU WU) as (e2 & e & _ & _ & [Q|(rs1 & m1 & j1 & AT & AC & WIN & PH)]).
    { pose proof (qu_read _ _ _ Q) as X. change (c_reading (snd (fst w)) = false) in X. congruence. }
    match goal with A: UrsaBoard.asks _ _ s rs m kk b u j |- _ => pose proof (asks_access _ _ _ _ _ _ _ _ _ A) as AC1; destruct A as (AT1 & _) end. cbn [UrsaBoard.b_cpu UrsaBoard.b_pm UrsaBoard.b_own] in *.
    pose proof (sd_at_external_determ DT _ _ _ AT AT1) as Q. injection Q as -> ->. pose proof (access_idx p1 _ _ _ _ _ _ AC1 AC). subst j1.
    match goal with L0: plat _ = Some bits |- _ => rename L0 into LA end. unfold plat in LA. cbn [projT1 projT2] in LA.
    inversion PH as [| | |O IM BY R P1 WA RE X PR JW SH IX|ch src nx za zd pm0 O IM BY MS ST0 R P1 WA RE X J0 BF PR LT];
      try (match goal with Y: c_reading (s_c _ (with_mem _ _ _)) = false |- _ => change (c_reading (snd (fst w)) = false) in Y end; congruence).
    + apply (DIR u kd w IU WU PO (or_intror RD)). change (c_idx (snd (fst w)) = Int.unsigned j) in IX. rewrite IX. exact J.
    + change (latched kd (fst (fst (fst w))) = Some st_idle) in LT. rewrite LT in LA. injection LA as LA. rewrite BB in LA. discriminate.
  - right. match goal with U: is_unit _ u |- _ => pose proof U as IU end. destruct AWAY as [[OFF BR]|(rs0 & m0 & kk0 & b0 & u0 & j0 & _ & ASK & ON)].
    2: { exfalso. pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC. destruct ASK as (AT & _).
      match goal with A: Smallstep.at_external _ _ (rs, m), F: Genv.find_symbol _ (mmio_write_ident ?k) = _, Q: rs Asm.PC = _, G: asm_args (mmio_write_sig ?k) rs m = _ |- _ =>
        pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as <- <-; pose proof (access_write p1 _ _ _ _ _ _ _ F Q G) as AC2; destruct IU as [x D];
        exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design _ _ _ D) AC2 AC) end. }
    pose proof (OFF u IU) as PO. rewrite (inner_off (P u) i PO) in * by assumption.
    apply (GEN Cpu); [discriminate | eapply b_write; eassumption | exact BR | apply off_same; assumption | intros ?; discriminate].
Qed.

End BOARD.
