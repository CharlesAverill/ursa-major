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

Section ORDER.
Context {ORD: load_order}.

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

(** The poller of [u] reads the status for the CPU, and has no answer yet.  What
    the CPU reads then is BUSY, and changes nothing here. *)
Definition waits (c: cstate) (u: int) : Prop := p_on (c_poll asm c u) = true /\ p_ready (c_poll asm c u) = false.

(** A run: the states [y], and the label of the step from each one.  Again
    and again:
    - the CPU has a step, if it is not at a read of a unit;
    - if it wants the status of a unit, and the poller is off or has the
      answer, it reads it;
    - a read of another register is accepted;
    - a wrapper and its poller that have something to do have a clock cycle;
    - the memory's bus has done what the wrapper wants, if it wants
      something. *)
Record fair_polling (y: nat -> chist asm) (lb: nat -> label) : Prop := {
  fp_moves: often (fun i => cpu_moves (lb i) \/ exists u j, at_reg (cnow asm (y i)) u j);
  fp_polls: forall u j, Int.unsigned j = kreg_index KRstatus ->
    often (fun i => at_reg (cnow asm (y i)) u j -> polls u (cnow asm (y i)) (cnow asm (y (S i))) \/ waits (cnow asm (y i)) u);
  fp_reads: forall u j, Int.unsigned j <> kreg_index KRstatus ->
    often (fun i => at_reg (cnow asm (y i)) u j -> UrsaBoardEndless.pending asm (under asm (cnow asm (y i))) u);
  fp_clocks: forall u, is_unit designs u -> often (fun i => at_work (cnow asm (y i)) u -> lb i = Clock u \/ cpu_moves (lb i));
  fp_bus: forall u c, is_unit designs u -> often (fun i => wants (fsm_of asm (under asm (cnow asm (y i))) u) <> Some c)
}.

End FAIR.

End ORDER.

Section ORDERED.
Context {ORD: load_order}.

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

Lemma clock_trace a u c t c': cstep a (Clock u) c t c' -> t = E0.
Proof. intros ST. inversion ST. reflexivity. Qed.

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

(** ** The infinite runs *)

Section ENDLESS.

Hypothesis HOLD: 0 < hold.
Variable c: nat -> cstate.
Variable tr: nat -> trace.
Variable lb: nat -> label.
Variable pr: nat -> prov.
Variable n: nat -> nstate asm.
Hypothesis STEP: forall i, cstep (pr i) (lb i) (c i) (tr i) (c (S i)).
Hypothesis REL: forall i, crel (n i) (c i).
Hypothesis START: forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, c_dev (c O) u = existT _ kd w /\ c_waiting (snd (fst w)) = false.
Hypothesis MOVES: often (fun i => cpu_moves (lb i) \/ exists u j, at_reg (c i) u j).
Hypothesis POLLS: forall u j, Int.unsigned j = kreg_index KRstatus -> often (fun i => at_reg (c i) u j -> polls u (c i) (c (S i)) \/ waits asm (c i) u).
Hypothesis READS: forall u j, Int.unsigned j <> kreg_index KRstatus -> often (fun i => at_reg (c i) u j -> pending (c i) u).
Hypothesis CLOCKS: forall u, is_unit designs u -> often (fun i => at_work (c i) u -> lb i = Clock u \/ cpu_moves (lb i)).
Hypothesis BUS: forall u w, is_unit designs u -> often (fun i => wants (fsm_of asm (under (c i)) u) <> Some w).

Lemma held_poll u kd f: dunit_of designs u = Some (kd, f) -> forall i, exists w, c_dev (c i) u = existT _ kd w /\ (c_waiting (snd (fst w)) = true -> 0 <= c_held (snd (fst w))).
Proof.
  intros DU. induction i as [|i (w & WU & H)].
  - destruct (START _ _ _ DU) as (w & WU & W0). exists w. split; [exact WU | congruence].
  - destruct (cunit_step _ _ _ _ _ u kd w (STEP i) WU) as [(E & _)|(x & E & _)]; [exists w; auto|]. eexists. split; [exact E|].
    exact (held_next _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold _ (with_mem kd w (c_pm (c i))) HOLD H).
Qed.

(** From [i0] on, [words] would have no step. *)
Section TAIL.

Variable i0: nat.
Hypothesis SIL: forall j, (i0 <= j)%nat -> no_tick (c j) (lb j).

Lemma t_clock j: (i0 <= j)%nat -> exists v, lb j = Clock v.
Proof. intros LE. destruct (SIL j LE) as (v & _ & _ & E & _). eauto. Qed.
Lemma t_still j: (i0 <= j)%nat -> ~ cpu_moves (lb j).
Proof. intros LE M. destruct (t_clock j LE) as (v & E). exact (M v E). Qed.

Lemma t_unit j u kd w: (i0 <= j)%nat -> c_dev (c j) u = existT _ kd w ->
  (c_dev (c (S j)) u = existT _ kd w /\ c_poll (c (S j)) u = c_poll (c j) u /\ lb j <> Clock u) \/
  exists i, c_dev (c (S j)) u = existT _ kd (parts_of kd (wcycle kd (inner (c_poll (c j) u) i) (with_mem kd w (c_pm (c j))))) /\
    c_poll (c (S j)) u = p_next (c_reading (snd (fst w))) (shown kd w) i (c_poll (c j) u) /\ lb j = Clock u /\ calm i /\
    (c_reading (snd (fst w)) = true -> p_on (c_poll (c j) u) = true) /\ (polled i = true -> p_ready (c_poll (c j) u) = false) /\
    (c_own (c j) <> None -> c_own (c (S j)) <> None).
Proof.
  intros LE WU. destruct (cunit_step _ _ _ _ _ u kd w (STEP j) WU) as [X|(i & A & B & [(C1 & C2 & C3 & C4 & _ & C5 & _)|M])]; [left; exact X | right | destruct (t_still j LE M)].
  exists i. repeat (split; [assumption|]). rewrite C5. destruct (posting _ _); [discriminate | auto].
Qed.

Lemma t_cpu j: (i0 <= j)%nat -> c_cpu (c j) = c_cpu (c i0).
Proof.
  induction 1 as [|j LE IH]; [reflexivity|]. rewrite <- IH. destruct (t_clock j LE) as (v & E). pose proof (STEP j) as ST. rewrite E in ST. inversion ST; reflexivity.
Qed.

Lemma t_reg j k u r: (i0 <= j)%nat -> (i0 <= k)%nat -> at_reg (c j) u r -> at_reg (c k) u r.
Proof. intros LJ LK [IU A]. split; [exact IU|]. rewrite (t_cpu k LK), <- (t_cpu j LJ). exact A. Qed.

Lemma reg_same s u r u' r': at_reg s u r -> at_reg s u' r' -> u' = u /\ r' = r.
Proof. intros [_ (rs & m & kk & b & A)] [_ (rs' & m' & kk' & b' & B)]. destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B) as (_ & _ & X). exact X. Qed.

(** What has something to do has a clock cycle, and is until then as it was. *)
Lemma t_next u k: is_unit designs u -> (i0 <= k)%nat -> at_work (c k) u ->
  exists m, (k <= m)%nat /\ lb m = Clock u /\ c_dev (c m) u = c_dev (c k) u /\ c_poll (c m) u = c_poll (c k) u.
Proof.
  intros IU LK WK. destruct (CLOCKS u IU k) as (k0 & L0 & P). remember (k0 - k)%nat as d eqn:D. revert k LK WK L0 D.
  induction d as [|d IH]; intros k LK WK L0 D.
  - assert (k0 = k) by lia. subst k0. destruct (P WK) as [E|M]; [exists k; auto | destruct (t_still k LK M)].
  - pose proof IU as [[kd f] DU]. destruct (dev_unit _ _ u kd f (REL k) DU) as (w & WU).
    destruct (t_unit k u kd w LK WU) as [(A & B & _)|(_ & _ & _ & E & _)]; [|exists k; auto].
    assert (WK': at_work (c (S k)) u).
    { unfold UrsaBoardPollEndless.at_work, UrsaBoardEndless.pending, side_of in *. unfold UrsaBoardPoll.under in *. cbn [b_dev] in *. rewrite A, B, <- WU. exact WK. }
    destruct (IH (S k) ltac:(lia) WK' ltac:(lia) ltac:(lia)) as (m & LM & E & X & Y). exists m. split; [lia|]. split; [exact E|]. split; congruence.
Qed.

(** The poller has no answer: the CPU would have taken it. *)
Lemma t_not_ready u k: is_unit designs u -> (i0 <= k)%nat -> p_ready (c_poll (c k) u) = false.
Proof.
  intros IU LK. destruct (p_ready (c_poll (c k) u)) eqn:RY; [exfalso | reflexivity]. pose proof IU as [[kd f] DU].
  assert (STAY: forall j, (k <= j)%nat -> p_ready (c_poll (c j) u) = true).
  { induction 1 as [|j LE IH]; [exact RY|]. destruct (dev_unit _ _ u kd f (REL j) DU) as (w & WU).
    destruct (t_unit j u kd w ltac:(lia) WU) as [(_ & B & _)|(i & _ & B & _ & _ & _ & PI & _)]; [rewrite B; exact IH|].
    rewrite B, (proj2 (ready_quiet _ _ _ _ _ (REL j) IU IH WU)), next_keeps; auto. destruct (polled i); [rewrite (PI eq_refl) in IH; discriminate | reflexivity]. }
  destruct (on_asks _ _ _ (REL k) IU (proj1 (ready_on _ RY))) as (r & R1 & AR).
  destruct (POLLS u r R1 k) as (j & LJ & P). destruct (P (t_reg k j u r LK ltac:(lia) AR)) as [(i & PI & kd1 & w & _ & _ & E)|[_ NR]]; [|rewrite (STAY j LJ) in NR; discriminate].
  pose proof (STAY (S j) ltac:(lia)) as X. apply ready_on in X as [X _]. rewrite E in X. unfold p_next in X. pose proof (STAY j LJ) as Y. rewrite (proj1 (ready_on _ Y)), Y, PI in X. discriminate.
Qed.

Lemma t_brel k: (i0 <= k)%nat -> brel (n k) (under (c k)).
Proof.
  intros LK. destruct (REL k) as [OFF BR | u0 rs m kk b j IU0 ASK J ON NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY OFF]; [exact BR | exact BR |].
  rewrite (t_not_ready u0 k) in RY by (first [exact LK | exists (kd0, f); exact DU]). discriminate.
Qed.

(** Such a step is one of the board without the pollers, if no wrapper has
    an answer in it. *)
Lemma t_old k: (i0 <= k)%nat -> (forall v kd w, lb k = Clock v -> c_dev (c k) v = existT _ kd w -> c_reading (snd (fst w)) = false) ->
  bstep (pr k) (lb k) (under (c k)) (tr k) (under (c (S k))).
Proof.
  intros LK NR. destruct (SIL k LK) as (v & kd & w & E & IU & WU & _). specialize (NR v kd w E WU). pose proof (REL k) as CR. pose proof (STEP k) as ST. rewrite E in *.
  pose proof (on_asks _ _ v CR IU) as OA. rewrite (clock_trace _ _ _ _ _ ST).
  destruct (cunit_step _ _ _ _ _ v kd w ST WU) as [(_ & _ & X)|(i & A & _ & [(_ & CA & _ & _ & BC & OW & CEQ & PM)|M])]; [destruct (X eq_refl) | | destruct (M v eq_refl)].
  assert (U: under (c (S k)) = mkb asm (c_cpu (c k)) (bupd (c_dev (c k)) v (existT _ kd (parts_of kd (wcycle kd (inner (c_poll (c k) v) i) (with_mem kd w (c_pm (c k)))))))
               (s_m _ (wcycle kd (inner (c_poll (c k) v) i) (with_mem kd w (c_pm (c k))))) (match posting kd (with_mem kd w (c_pm (c k))) with Some x => Some x | None => c_own (c k) end)).
  { rewrite CEQ. unfold UrsaBoardPoll.under. cbn [UrsaBoardPoll.c_cpu UrsaBoardPoll.c_dev UrsaBoardPoll.c_poll UrsaBoardPoll.c_pm UrsaBoardPoll.c_own]. rewrite A, PM, OW. reflexivity. }
  rewrite U. apply b_cycle; [exact IU | exact WU | apply inner_calm; exact CA | exact NR |].
  unfold inner. destruct (p_on (c_poll (c k) v)) eqn:ON; cbn [i_ar i_aridx].
  - intros _. destruct (OA eq_refl) as (r & R1 & _ & rs & m & kk & b & A2). exists rs, m, kk, b, r. split; [exact A2|]. change (kreg_index KRstatus) with 1. rewrite R1. split; [unfold window; lia | reflexivity].
  - intros X. apply andb_prop in X as [X _]. exact (BC X).
Qed.

(** An answer that comes is BUSY, and the poller drops it. *)
Lemma t_hears u kd f k w: dunit_of designs u = Some (kd, f) -> (i0 <= k)%nat -> c_dev (c k) u = existT _ kd w -> c_reading (snd (fst w)) = true ->
  latched kd (fst (fst (fst w))) = Some st_busy /\
  exists m w', (k <= m)%nat /\ p_on (c_poll (c m) u) = true /\ c_dev (c (S m)) u = existT _ kd w' /\ c_waiting (snd (fst w')) = false /\ c_reading (snd (fst w')) = false.
Proof.
  intros DU LK WU RD. assert (IU: is_unit designs u) by (exists (kd, f); exact DU).
  destruct (t_next u k IU LK) as (m & LM & E & DE & PE).
  { right. right. unfold side_of, UrsaBoardPoll.under. cbn [b_dev]. rewrite WU. exact RD. }
  rewrite WU in DE. destruct (t_unit m u kd w ltac:(lia) DE) as [(_ & _ & X)|(i & A & B & _ & CA & ON & _)]; [destruct (X E)|]. specialize (ON RD).
  assert (SH: shown kd w = st_busy).
  { pose proof (t_not_ready u (S m) IU ltac:(lia)) as NR. rewrite B, RD, next_hears in NR by (first [exact ON | apply t_not_ready; [exact IU | lia]]). unfold p_ready in NR. cbn [p_on p_full p_val andb] in NR.
    apply negb_false_iff, Z.eqb_eq in NR. exact NR. }
  split; [unfold shown, plat in SH; cbn [projT1 projT2] in SH; destruct (latched kd _); [congruence | discriminate]|].
  exists m. eexists. split; [exact LM|]. split; [exact ON|]. split; [exact A|].
  destruct (unit_state base designs asm p1 BOK ROK NOF _ (under (c m)) u kd f w (t_brel m ltac:(lia)) DU DE) as (_ & _ & _ & RW0 & _). destruct (RW0 RD) as [W0 _].
  change (snd (fst (parts_of kd (wcycle kd (inner (c_poll (c m) u) i) (with_mem kd w (c_pm (c m))))))) with (cregs_next _ (uview_of kd) hold true (inner (c_poll (c m) u) i) (with_mem kd w (c_pm (c m)))).
  cbn [cregs_next c_waiting c_reading]. unfold accept, latch. change (c_waiting (s_c _ (with_mem kd w (c_pm (c m))))) with (c_waiting (snd (fst w))) in *. change (c_reading (s_c _ (with_mem kd w (c_pm (c m))))) with (c_reading (snd (fst w))).
  change (c_waiting (snd (fst w)) = false) in W0. rewrite W0, RD, andb_false_r. split; reflexivity.
Qed.

(** The CPU is at register [r] of [u], for ever. *)
Section AT.
Variables (u r: int) (kd: kdesign) (f: RTL.function).
Hypothesis AR: forall k, (i0 <= k)%nat -> at_reg (c k) u r.
Hypothesis DU: dunit_of designs u = Some (kd, f).

Definition answers (k: nat) : Prop := exists w, c_dev (c k) u = existT _ kd w /\ c_reading (snd (fst w)) = true.

(** The poller's read is accepted. *)
Lemma t_accept k: (i0 <= k)%nat -> p_on (c_poll (c k) u) = true -> p_full (c_poll (c k) u) = false -> exists m, (k <= m)%nat /\ pending (c m) u.
Proof.
  intros LK ON FU. destruct (classic (pending (c k) u)) as [X|NP]; [eauto|]. assert (IU: is_unit designs u) by (exists (kd, f); exact DU).
  destruct (t_next u k IU LK (or_introl ON)) as (m & LM & E & DE & PE). destruct (dev_unit _ _ u kd f (REL m) DU) as (w & WU).
  destruct (t_unit m u kd w ltac:(lia) WU) as [(_ & _ & X)|(i & A & _)]; [destruct (X E)|]. exists (S m). split; [lia|].
  unfold UrsaBoardEndless.pending, side_of, UrsaBoardPoll.under in NP. cbn [b_dev] in NP. rewrite <- DE, WU in NP. cbn [projT2] in NP. apply not_or_and in NP as [W0 R0]. apply not_true_iff_false in W0, R0.
  left. unfold side_of, UrsaBoardPoll.under. cbn [b_dev]. rewrite A, PE. cbn [projT2].
  apply (taken _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (inner (c_poll (c k) u) i) (with_mem kd w (c_pm (c m)))); [|exact W0 | exact R0].
  unfold inner. rewrite ON, FU. reflexivity.
Qed.

Lemma t_pending k1 k: (i0 <= k1)%nat -> (forall j, (k1 <= j)%nat -> ~ answers j) -> (k1 <= k)%nat -> exists m, (k <= m)%nat /\ pending (c m) u.
Proof.
  intros L1 NA LK. assert (IU: is_unit designs u) by (exists (kd, f); exact DU).
  assert (NR: forall j w, (k1 <= j)%nat -> c_dev (c j) u = existT _ kd w -> c_reading (snd (fst w)) = false).
  { intros j w LE WU. destruct (c_reading (snd (fst w))) eqn:RD; [destruct (NA j LE); exists w; auto | reflexivity]. }
  destruct (Z.eq_dec (Int.unsigned r) (kreg_index KRstatus)) as [R1|R1].
  2: { destruct (READS u r R1 k) as (m & LM & P). exists m. split; [exact LM | exact (P (AR m ltac:(lia)))]. }
  destruct (POLLS u r R1 k) as (j & LJ & P). destruct (dev_unit _ _ u kd f (REL j) DU) as (w1 & WU1).
  assert (ON: p_on (c_poll (c (S j)) u) = true).
  { destruct (P (AR j ltac:(lia))) as [(i & PI & kd1 & w & WU & _ & E)|[ON _]].
    2: { destruct (t_unit j u kd w1 ltac:(lia) WU1) as [(_ & B & _)|(i & _ & B & _)]; rewrite B; [exact ON|]. rewrite (NR j w1 ltac:(lia) WU1). apply next_on; [exact ON | apply t_not_ready; [exact IU | lia]]. }
    same_unit WU1. pose proof (NR j _ ltac:(lia) WU1) as RD. rewrite RD in E. rewrite E. destruct (p_on (c_poll (c j) u)) eqn:ON; [apply next_on; [exact ON | apply t_not_ready; [exact IU | lia]] | unfold p_next; rewrite ON, PI; reflexivity]. }
  destruct (p_full (c_poll (c (S j)) u)) eqn:FU.
  2: { destruct (t_accept (S j) ltac:(lia) ON FU) as (m & LM & X). exists m. split; [lia | exact X]. }
  (* the poller drops BUSY first *)
  destruct (t_next u (S j) IU ltac:(lia) (or_introl ON)) as (m & LM & E2 & DE & PE). destruct (dev_unit _ _ u kd f (REL m) DU) as (w2 & WU2).
  destruct (t_unit m u kd w2 ltac:(lia) WU2) as [(_ & _ & X)|(i2 & _ & B & _)]; [destruct (X E2)|]. rewrite (NR m _ ltac:(lia) WU2), PE in B.
  pose proof (t_not_ready u (S j) IU ltac:(lia)) as NRY. pose proof NRY as VB. unfold p_ready in VB. rewrite ON, FU in VB. cbn [andb] in VB. apply negb_false_iff in VB.
  destruct (next_on (shown kd w2) i2 _ ON NRY) as [ON2 _]. rewrite <- B in ON2.
  assert (FU2: p_full (c_poll (c (S m)) u) = false) by (rewrite B; unfold p_next; rewrite ON; cbn [p_full]; rewrite VB, FU; reflexivity).
  destruct (t_accept (S m) ltac:(lia) ON2 FU2) as (m2 & LM2 & X). exists m2. split; [lia | exact X].
Qed.

(** An answer comes, again and again: if not, the wrapper would be one of
    [UrsaBoardEndless] that does not answer for ever. *)
Lemma t_answers k1: (i0 <= k1)%nat -> exists k, (k1 <= k)%nat /\ answers k.
Proof.
  intros L1. apply NNPP. intros N. assert (NA: forall j, (k1 <= j)%nat -> ~ answers j) by (intros j LE X; apply N; eauto). clear N.
  assert (ONE: forall j v, (i0 <= j)%nat -> cpu_asks designs asm p1 (under (c j)) v -> v = u).
  { intros j v LE [IV (rs & m & kk & bb & jj & A)]. destruct (reg_same _ _ _ v jj (AR j LE)) as [X _]; [split; [exact IV | eauto] | exact X]. }
  destruct (cpu_often_held base designs asm lib p1 hold BOK ROK NOF HOLD (fun i => under (c (k1 + i)%nat)) (fun i => tr (k1 + i)%nat) (fun i => lb (k1 + i)%nat) (fun i => pr (k1 + i)%nat) (fun i => n (k1 + i)%nat))
    with (i0 := O) as (j & _ & M).
  - intros i. replace (k1 + S i)%nat with (S (k1 + i)) by lia. apply t_old; [lia|]. intros v kd1 w LV WU. destruct (c_reading (snd (fst w))) eqn:RD; [exfalso | reflexivity].
    assert (IV: is_unit designs v).
    { destruct (SIL (k1 + i)%nat ltac:(lia)) as (v' & kd' & w' & E' & IU' & _). congruence. }
    pose proof IV as [[kd2 f2] DV]. destruct (dev_unit _ _ v kd2 f2 (REL (k1 + i)%nat) DV) as (w2 & WV). same_unit WV.
    destruct (unit_state base designs asm p1 BOK ROK NOF _ (under (c (k1 + i)%nat)) v kd2 f2 _ (t_brel (k1 + i)%nat ltac:(lia)) DV WV) as (_ & _ & _ & _ & [(_ & A)|(_ & R0 & _)]).
    + pose proof (ONE (k1 + i)%nat v ltac:(lia) A). subst v. rewrite DU in DV. injection DV as <- <-. apply (NA (k1 + i)%nat ltac:(lia)). exists w2. auto.
    + change (c_reading (snd (fst w2)) = false) in R0. congruence.
  - intros i. apply t_brel. lia.
  - intros v kd1 f1 DV. exact (held_poll v kd1 f1 DV (k1 + 0)%nat).
  - intros i. exists i. split; [lia|]. right. exists u. destruct (AR (k1 + i)%nat ltac:(lia)) as [IU (rs & m & kk & b & A)]. split; [exact IU | exists rs, m, kk, b, r; exact A].
  - intros v i. destruct (t_pending k1 (k1 + i)%nat L1 NA ltac:(lia)) as (m & LM & X). exists (m - k1)%nat. split; [lia|]. intros A. rewrite (ONE (k1 + (m - k1))%nat v ltac:(lia) A). replace (k1 + (m - k1))%nat with m by lia. exact X.
  - intros v IV i. destruct (CLOCKS v IV (k1 + i)%nat) as (m & LM & P). exists (m - k1)%nat. split; [lia|]. replace (k1 + (m - k1))%nat with m by lia. intros X. exact (P (or_intror X)).
  - intros v w IV i. destruct (BUS v w IV (k1 + i)%nat) as (m & LM & P). exists (m - k1)%nat. split; [lia|]. replace (k1 + (m - k1))%nat with m by lia. exact P.
  - exact (t_still (k1 + j)%nat ltac:(lia) M).
Qed.

Lemma t_at_false: False.
Proof.
  destruct (t_answers i0 (le_n _)) as (k & LK & w & WU & RD). destruct (t_hears u kd f k w DU LK WU RD) as (_ & m & w' & LM & ON & WU' & W0 & R0).
  assert (IU: is_unit designs u) by (exists (kd, f); exact DU).
  destruct (on_asks _ _ _ (REL m) IU ON) as (r' & R1 & AR'). destruct (reg_same _ _ _ _ _ (AR m ltac:(lia)) AR') as [_ ->].
  destruct (first_from (fun j => (i0 <= j)%nat /\ answers j)) with (i := S m) as (k3 & L3 & (_ & w3 & WU3 & RD3) & NO).
  { intros i. destruct (t_answers (max i i0) ltac:(lia)) as (j & LJ & X). exists j. split; [lia|]. split; [lia | exact X]. }
  assert (NB: forall d, (S m + d <= k3)%nat -> forall w0, c_dev (c (S m + d)%nat) u = existT _ kd w0 -> not_busy kd (with_mem kd w0 (c_pm (c (S m + d)%nat)))).
  { induction d as [|d IH]; intros LD w0 WU0.
    - rewrite Nat.add_0_r in *. rewrite WU' in WU0. apply Eqdep.EqdepTheory.inj_pair2 in WU0. subst w0. apply quiet_not_busy; assumption.
    - replace (S m + S d)%nat with (S (S m + d)) in * by lia. set (j := (S m + d)%nat) in *. destruct (dev_unit _ _ u kd f (REL j) DU) as (w1 & WU1). specialize (IH ltac:(lia) w1 WU1).
      assert (RD1: c_reading (snd (fst w1)) = false).
      { destruct (c_reading (snd (fst w1))) eqn:X; [exfalso; apply (NO j ltac:(lia)); split; [lia | exists w1; auto] | reflexivity]. }
      destruct (t_unit j u kd w1 ltac:(lia) WU1) as [(A & _)|(i & A & _ & LB & CA & _ & _ & OW)]; rewrite A in WU0; apply Eqdep.EqdepTheory.inj_pair2 in WU0; subst w0; [exact IH|].
      pose proof (inner_calm (c_poll (c j) u) i CA) as CA'.
      apply (not_busy_cycle base designs asm p1 hold BOK ROK NOF HOLD (n j) (n (S j)) (under (c j)) (under (c (S j))) u kd f w1 (inner (c_poll (c j) u) i) (t_brel j ltac:(lia)) (t_brel (S j) ltac:(lia)) DU WU1 A OW (calm_ok _ CA') (proj2 (proj2 CA')) RD1); [|exact IH].
      destruct (SIL j ltac:(lia)) as (v & kd2 & w2 & E & _ & WV & NT). rewrite LB in E. injection E as <-. rewrite WU1 in WV. pose proof (f_equal (@projT1 _ _) WV) as EK. cbn [projT1] in EK. subst kd2. apply Eqdep.EqdepTheory.inj_pair2 in WV. subst w2.
      destruct NT as [X|[X|X]]; [congruence | rewrite (t_not_ready u j IU ltac:(lia)) in X; discriminate | exact X]. }
  replace k3 with (S m + (k3 - S m))%nat in WU3, NB by lia. pose proof (NB (k3 - S m)%nat ltac:(lia) w3 WU3) as [_ LA].
  replace (S m + (k3 - S m))%nat with k3 in WU3, LA by lia. destruct (t_hears u kd f k3 w3 DU ltac:(lia) WU3 RD3) as (LB & _).
  apply (LA RD3); [|exact LB].
  destruct (brel_unit base designs asm p1 _ (under (c k3)) u kd f w3 (t_brel k3 ltac:(lia)) DU WU3) as (e2 & e & _ & _ & [Q|(rs1 & m1 & j1 & AT & AC & WIN & PH)]).
  { pose proof (qu_read _ _ _ Q) as X. change (c_reading (snd (fst w3)) = false) in X. congruence. }
  destruct (AR k3 ltac:(lia)) as [_ (rs & m2 & kk & b & A)]. pose proof (asks_access _ _ _ _ _ _ _ _ _ A) as AC1. destruct A as (AT1 & _).
  pose proof (sd_at_external_determ DT _ _ _ AT AT1) as Q. injection Q as -> ->. pose proof (access_idx p1 _ _ _ _ _ _ AC1 AC). subst j1.
  inversion PH as [| | |O IM BY R P1 WA RE X PR JW SH IX|ch src nx za zd pm0 O IM BY MS ST0 R P1 WA RE X J0 BF PR LT];
    try (match goal with Y: c_reading (s_c _ (with_mem _ _ _)) = false |- _ => change (c_reading (snd (fst w3)) = false) in Y end; congruence).
  - exact (eq_trans IX R1).
  - change (latched kd (fst (fst (fst w3))) = Some st_idle) in LT. rewrite LT in LB. discriminate.
Qed.

End AT.

Lemma t_false: False.
Proof.
  destruct (MOVES i0) as (j & LJ & [M|(u & r & A)]); [exact (t_still j LJ M)|]. pose proof A as [[[kd f] DU] _].
  apply (t_at_false u r kd f); [|exact DU]. intros k LK. exact (t_reg j k u r LJ LK A).
Qed.

End TAIL.

(** [words] has steps for ever. *)
Theorem words_often i: exists j, (i <= j)%nat /\ ~ no_tick (c j) (lb j).
Proof. apply NNPP. intros N. apply (t_false i). intros j LE. apply NNPP. intros X. apply N. eauto. Qed.

End ENDLESS.

(** *** What waits, waits for the CPU *)

Lemma work_asks n c v: crel n c -> is_unit designs v -> at_work c v \/ (exists w, wants (fsm_of asm (under c) v) = Some w) -> exists r, at_reg c v r.
Proof.
  intros CR IV H. pose proof IV as [[kd f] DV]. destruct (dev_unit _ _ v kd f CR DV) as (w & WV).
  destruct (classic (p_on (c_poll c v) = true)) as [ON|OFF]; [destruct (on_asks _ _ _ CR IV ON) as (r & _ & A); eauto|].
  assert (H': pending c v \/ exists w, wants (fsm_of asm (under c) v) = Some w) by (destruct H as [[H|H]|H]; [contradiction | auto | auto]). clear H.
  assert (BR: brel n (under c) \/ exists r, at_reg c v r \/ exists e, quiet kd e (with_mem kd w (c_pm c))).
  { destruct CR as [_ BR | u0 rs m kk b j _ _ _ _ _ _ BR | u0 rs m kk b j kd0 f0 w0 e2 e DU ASK J RY OF EC WU PU PR OT K]; [auto | auto | right].
    destruct (Int.eq_dec v u0) as [->|N]; [exists j; left; split; [exact IV | eauto]|]. exists Int.zero. right.
    destruct (OT v kd f N DV) as (w1 & e3 & e4 & A & _ & _ & QQ). rewrite WV in A. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w1. exists e4. apply QQ. }
  assert (QF: c_waiting (snd (fst w)) = false /\ c_reading (snd (fst w)) = false /\ r_fsm (snd (fst (fst w))) = IDLE -> False).
  { intros (W0 & R0 & F0). unfold UrsaBoardEndless.pending, side_of, fsm_of, UrsaBoardPoll.under in H'. cbn [b_dev] in H'. rewrite WV in H'. cbn [projT2] in H'.
    destruct H' as [[X|X]|(x & X)]; [exact (diff_true_false (eq_trans (eq_sym X) W0)) | exact (diff_true_false (eq_trans (eq_sym X) R0)) | exact (wants_busy _ _ X F0)]. }
  destruct BR as [BR|(r & [A|(e & Q)])]; [|eauto|].
  - destruct (unit_state base designs asm p1 BOK ROK NOF _ (under c) v kd f w BR DV WV) as (_ & _ & _ & _ & [(_ & (_ & rs & m & kk & bb & j & A))|X]); [exists j; split; [exact IV | eauto] | destruct (QF X)].
  - exfalso. apply QF. split; [exact (qu_wait _ _ _ Q)|]. split; [exact (qu_read _ _ _ Q) | exact (re_fsm _ _ (qu_rest _ _ _ Q))].
Qed.

(** The wrapper's channels are as its registers say, and an answer is there
    for one cycle. *)
Lemma unit_wired n c v kd f w: crel n c -> dunit_of designs v = Some (kd, f) -> c_dev c v = existT _ kd w ->
  wired _ (with_mem kd w (c_pm c)) /\ (c_reading (snd (fst w)) = true -> c_waiting (snd (fst w)) = false).
Proof.
  intros CR DV WV.
  assert (BR: brel n (under c) \/ exists e, quiet kd e (with_mem kd w (c_pm c))).
  { destruct CR as [_ BR | u0 rs m kk b j _ _ _ _ _ _ BR | u0 rs m kk b j kd0 f0 w0 e2 e DU ASK J RY OF EC WU PU PR OT K]; [auto | auto | right].
    destruct (Int.eq_dec v u0) as [->|N].
    - same_unit WV. destruct K as [IM BY Q SH|ch src nx za zd pm0 IM BY MS ST Q V]; eauto.
    - destruct (OT v kd f N DV) as (w1 & e3 & e4 & A & _ & _ & QQ). rewrite WV in A. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w1. exists e4. apply QQ. }
  destruct BR as [BR|(e & Q)].
  - destruct (unit_state base designs asm p1 BOK ROK NOF _ (under c) v kd f w BR DV WV) as (A & _ & _ & B & _). split; [exact A | intros R; exact (proj1 (B R))].
  - split; [unfold wired; rewrite (re_fsm _ _ (qu_rest _ _ _ Q)); exact I | intros _; exact (qu_wait _ _ _ Q)].
Qed.

(** If the bus gives what the wrapper wants, in a clock cycle of it, then it
    wants something else. *)
Lemma served_poll n c c' v i w: crel n c -> is_unit designs v -> cycled asm hold v i c c' -> gives w i = true ->
  wants (fsm_of asm (under c) v) = Some w -> wants (fsm_of asm (under c') v) <> Some w.
Proof.
  intros CR [[kd f] DV] (kd1 & w1 & WV & WV' & _) G WA. destruct (dev_unit _ _ v kd f CR DV) as (w0 & WV0). same_unit WV0.
  destruct (unit_wired _ _ _ _ _ _ CR DV WV0) as [WI _]. unfold fsm_of, UrsaBoardPoll.under in *. cbn [b_dev] in *. rewrite WV0 in WA. rewrite WV'.
  apply (served _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (inner (c_poll c v) i) (with_mem kd w0 (c_pm c)) w WI WA). destruct w; exact G.
Qed.

End BOARD.

(** ** The words behind a run *)

Section RUNS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Variable pw: strategy asm.
Notation WS := (words base designs false asm lib p1 pw).
Notation wstep := (wstep base designs false asm lib p1 pw).
Notation crel := (crel base designs asm p1).
Notation facts := (facts base designs asm lib p1).
Notation direct := (direct designs asm).
Hypothesis PORTS: forall h0, Closed.initial_state WS h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e.
Hypothesis FACTS: forall h0 t h, Closed.initial_state WS h0 -> star (Closed.step WS) tt h0 t h -> facts (pw h) (now asm h).

(** As [UrsaBoardPoll.beside]; but [words] has no step only where [no_tick]
    says why.  It never reads BUSY. *)
Definition moves_words (w: hist asm) (t: trace) (w': hist asm) : Prop := exists l, (forall u, l <> Busy u) /\ wstep l w t w'.
Definition behind_poll (l: label) (c: cstate asm) (t: trace) (w w': hist asm) : Prop := (w' = w /\ t = E0 /\ no_tick designs asm c l) \/ moves_words w t w'.

Fixpoint words_by (h: chist asm) : option (hist asm) :=
  match h with
  | CStart _ c => beside base designs asm lib p1 pw (CStart asm c)
  | CThen _ h l t c =>
      match words_by h with
      | Some w => choose (fun w' => behind_poll l (cnow asm h) t w w' /\ crel (now asm w') c)
      | None => None
      end
  end.

Definition by_polls : cstrategy asm := fun h => match words_by h with Some w => pw w | None => None end.
Notation B := (polling base designs asm lib p1 hold by_polls).
Notation poll_run_step := (poll_run_step base designs asm lib p1 hold by_polls).

Lemma polls_init h: Closed.initial_state B h -> exists w, words_by h = Some w /\ Closed.initial_state WS w /\ crel (now asm w) (cnow asm h) /\ direct (cnow asm h).
Proof.
  intros I. destruct (beside_init base designs asm lib p1 hold pw PORTS h I) as (w & A & B0 & C). exists w. destruct I as (c & -> & (_ & _ & DEV & _) & _). split; [exact A|]. split; [exact B0|]. split; [exact C|].
  intros u kd w0 [[kd1 f] DU] WU _ PE. exfalso. destruct (DEV u kd1 f DU) as (w1 & E & (_ & _ & _ & WA & RD & _)). change (c_dev asm c u = existT _ kd1 w1) in E. cbn [cnow] in WU. rewrite WU in E.
  pose proof (f_equal (@projT1 _ _) E) as EK. cbn [projT1] in EK. subst kd1. apply Eqdep.EqdepTheory.inj_pair2 in E. subst w1. destruct PE; congruence.
Qed.

Lemma polls_step l h t h' w: words_by h = Some w -> crel (now asm w) (cnow asm h) -> direct (cnow asm h) -> facts (pw w) (now asm w) -> poll_run_step l h t h' ->
  exists w', words_by h' = Some w' /\ behind_poll l (cnow asm h) t w w' /\ crel (now asm w') (cnow asm h') /\ direct (cnow asm h').
Proof.
  intros SH CR DIR FA ST. inv ST. cbn [cnow words_by]. rewrite SH.
  match goal with X: cstep _ _ _ _ _ _ _ _ _ _ _, PL: cplaced _ _ _ _ |- _ => unfold by_polls in X; rewrite SH in X;
    pose proof (direct_step base designs asm lib p1 hold _ _ _ _ _ _ CR X DIR) as DIR'; pose proof (poll_follows_step base designs asm lib p1 hold BOK ROK NOF NREP RW _ _ _ _ _ _ FA CR DIR X PL) as F end.
  destruct (choose_some (fun w' => behind_poll l (cnow asm h) t w w' /\ crel (now asm w') c)) as (w' & A & X & Y); [|exists w'; auto].
  destruct F as [(-> & ID & CR')|(l' & n' & NB & X & PL & CR')].
  - exists w. split; [left; auto | exact CR'].
  - exists (Then asm w l' t n'). split; [right; exists l'; split; [exact NB | constructor; assumption] | exact CR'].
Qed.

Lemma behind_poll_star l c t w w' wi t0: behind_poll l c t w w' -> star (Closed.step WS) tt wi t0 w -> star (Closed.step WS) tt wi (t0 ** t) w'.
Proof.
  intros [(-> & -> & _)|(l' & _ & S1)] R; [rewrite E0_right; exact R|]. eapply star_right; [exact R | exists l'; exact S1 | reflexivity].
Qed.

Theorem polls_run h0 t h: star (Closed.step B) tt h0 t h -> forall w0 wi t0, words_by h0 = Some w0 -> crel (now asm w0) (cnow asm h0) -> direct (cnow asm h0) ->
  Closed.initial_state WS wi -> star (Closed.step WS) tt wi t0 w0 ->
  exists w, words_by h = Some w /\ star (Closed.step WS) tt wi (t0 ** t) w /\ crel (now asm w) (cnow asm h) /\ direct (cnow asm h).
Proof.
  induction 1 as [h|h1 t1 h2 t2 h3 t ST _ IH E]; intros w0 wi t0 SH CR DIR IW RW0; [exists w0; rewrite E0_right; auto|].
  cbn in ST. inv ST. match goal with X: cstep _ _ _ _ _ _ _ _ _ _ _, PL: cplaced _ _ _ _ |- _ => pose proof (poll_run_step_intro _ _ _ _ _ _ _ _ _ _ _ X PL) as ST end.
  destruct (polls_step _ _ _ _ _ SH CR DIR (FACTS _ _ _ IW RW0) ST) as (w1 & S1 & X & B1 & D1).
  destruct (IH w1 wi (t0 ** t1) S1 B1 D1 IW (behind_poll_star _ _ _ _ _ _ _ X RW0)) as (w & A & R & C). exists w. rewrite <- Eapp_assoc. auto.
Qed.

(** *** Infinite runs *)

Hypothesis HOLD: 0 < hold.
Variable src: Closed.semantics.
Hypothesis ENDLESS: forall (y: nat -> hist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state WS (y O) ->
  (forall i, wstep (lb i) (y i) (tr i) (y (S i))) -> fair_busy lb -> exists beh, program_behaves src beh /\ is_run tr beh.

Theorem polling_endless (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label):
  Closed.initial_state B (y O) -> (forall i, poll_run_step (lb i) (y i) (tr i) (y (S i))) -> fair_polling designs asm p1 hold y lb ->
  exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros IB ST FAIR. destruct (polls_init _ IB) as (w0 & W0 & IW & B0 & D0).
  assert (ALL: forall i, exists w t, words_by (y i) = Some w /\ star (Closed.step WS) tt w0 t w /\ crel (now asm w) (cnow asm (y i)) /\ direct (cnow asm (y i))).
  { induction i as [|i (w & t & A & R & BR & DI)]; [exists w0, E0; split; [exact W0 | split; [apply star_refl | auto]]|].
    destruct (polls_step _ _ _ _ _ A BR DI (FACTS _ _ _ IW R) (ST i)) as (w' & A' & BH & BR' & DI'). exists w', (t ** tr i).
    split; [exact A'|]. split; [exact (behind_poll_star _ _ _ _ _ _ _ BH R) | auto]. }
  set (w := fun i => match words_by (y i) with Some w => w | None => w0 end).
  assert (AT: forall i, words_by (y i) = Some (w i)) by (intros i; destruct (ALL i) as (x & _ & A & _); unfold w; rewrite A; reflexivity).
  assert (REL: forall i, crel (now asm (w i)) (cnow asm (y i)) /\ direct (cnow asm (y i))) by (intros i; destruct (ALL i) as (x & _ & A & _ & BR); rewrite AT in A; injection A as ->; exact BR).
  assert (REACH: forall i, exists t, star (Closed.step WS) tt w0 t (w i)) by (intros i; destruct (ALL i) as (x & t & A & R & _); rewrite AT in A; injection A as ->; eauto).
  assert (BH: forall i, behind_poll (lb i) (cnow asm (y i)) (tr i) (w i) (w (S i))).
  { intros i. destruct (REACH i) as (t & R). destruct (polls_step _ _ _ _ _ (AT i) (proj1 (REL i)) (proj2 (REL i)) (FACTS _ _ _ IW R) (ST i)) as (w' & A & X & _). rewrite AT in A. injection A as ->. exact X. }
  assert (STB: forall i, cstep base designs asm lib p1 hold (by_polls (y i)) (lb i) (cnow asm (y i)) (tr i) (cnow asm (y (S i)))).
  { intros i. pose proof (ST i) as X. inversion X as [h t b S1 PL E1 E2 E3]. cbn [cnow]. exact S1. }
  assert (ST0: forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, c_dev asm (cnow asm (y O)) u = existT _ kd w /\ c_waiting (snd (fst w)) = false).
  { intros u kd f DU. destruct IB as (c & E & (_ & _ & DEV & _) & _). rewrite E. cbn [cnow]. destruct (DEV u kd f DU) as (x & E1 & (_ & _ & _ & WA & _)). exists x. split; [exact E1 | exact WA]. }
  destruct FAIR as [F1 F2 F3 F4 F5].
  pose proof (words_often base designs asm lib p1 hold BOK ROK NOF HOLD (fun i => cnow asm (y i)) tr lb _ (fun i => now asm (w i)) STB (fun i => proj1 (REL i)) ST0 F1 F2 F3 F4 F5) as OFTEN.
  set (P := fun i => moves_words (w i) (tr i) (w (S i))).
  assert (INF: forall i, exists j, (i <= j)%nat /\ P j).
  { intros i. destruct (OFTEN i) as (j & LE & N). exists j. split; [exact LE|]. destruct (BH j) as [(_ & _ & X)|X]; [destruct (N X) | exact X]. }
  assert (IDLE: forall i, ~ P i -> w (S i) = w i /\ tr i = E0) by (intros i N; destruct (BH i) as [(A & A2 & _)|X]; [auto | destruct (N X)]).
  assert (STAY: forall m i, (forall j, (i <= j < i + m)%nat -> ~ P j) -> w (i + m)%nat = w i).
  { induction m as [|m IH]; intros i G; [f_equal; lia|]. replace (i + S m)%nat with (S (i + m)) by lia. rewrite (proj1 (IDLE (i + m)%nat (G (i + m)%nat ltac:(lia)))). apply IH. intros j J. apply G. lia. }
  set (g := pick P INF).
  assert (NXT: forall k, w (g (S k)) = w (S (g k))).
  { intros k. pose proof (pick_lt P INF k) as LT. fold g in LT. replace (g (S k)) with (S (g k) + (g (S k) - S (g k)))%nat by lia. apply STAY. intros j J. apply (pick_gap P INF k). fold g. lia. }
  set (lw := fun k => proj1_sig (constructive_indefinite_description _ (pick_in P INF k))).
  assert (LW: forall k, (forall u, lw k <> Busy u) /\ wstep (lw k) (w (g k)) (tr (g k)) (w (S (g k)))) by (intros k; exact (proj2_sig (constructive_indefinite_description _ (pick_in P INF k)))).
  destruct (ENDLESS (fun k => w (g k)) (fun k => tr (g k)) lw) as (beh & BE & RU).
  - assert (E: w (g O) = w O).
    { change (g O) with (O + g O)%nat. apply STAY. intros j J. apply (next_ok P INF O). exact J. }
    rewrite E. pose proof (AT O) as A. rewrite W0 in A. injection A as <-. exact IW.
  - intros k. rewrite NXT. exact (proj2 (LW k)).
  - intros u k. right. exists O. intros j _. exact (proj1 (LW j) u).
  - exists beh. split; [exact BE|]. apply (pick_run P INF tr beh); [intros j N; exact (proj2 (IDLE j N)) | exact RU].
Qed.

End RUNS.

(** ** The state of [words] behind a state, and what follows *)

Definition backed_poll base designs asm lib p1 (pi: cstrategy asm) (h: chist asm) : Prop :=
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) /\
  exists n, facts base designs asm lib p1 (pi h) n /\ crel base designs asm p1 n (cnow asm h) /\ direct designs asm (cnow asm h).

Lemma polls_faithful src base designs asm lib p1 hold (pi: cstrategy asm) t h pw w:
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) -> pi h = pw w ->
  faithful_words src base designs false asm lib p1 pw t w -> facts base designs asm lib p1 (pw w) (now asm w) -> crel base designs asm p1 (now asm w) (cnow asm h) ->
  faithful_polling src base designs asm lib p1 hold pi t h.
Proof.
  intros BOK RW PI [A E _ _ _] FW CR.
  assert (EC: fst (now asm w) = c_cpu asm (cnow asm h)) by (destruct CR as [? BR|? ? ? ? ? ? ? ? ? ? ? ? BR|]; [exact (proj1 BR) | exact (proj1 BR) | assumption]).
  constructor.
  - exact A.
  - intros r (rr & F1 & F2). apply E. exists rr. split; [exact F1|]. rewrite EC. exact F2.
  - intros WIN. rewrite PI. destruct (poll_cpu base designs asm lib p1 hold RW (pw w) _ _ FW CR WIN) as [C|[C|[C|C]]]; auto.
    right. right. right. exists (pw w), (now asm w). split; [exact EC | exact C].
  - intros u kd ww i IU WU CA BC q ONE S'. rewrite PI. exact (poll_clocks base designs asm lib p1 hold RW (pw w) _ _ u kd ww i FW CR IU WU CA BC ONE).
  - intros O.
    assert (OLD: brel base designs asm p1 (now asm w) (under asm (cnow asm h)) -> image base (c_mem asm (cnow asm h)) (c_pm asm (cnow asm h))).
    { intros [_ [(_ & IM & _)|(u & kd & f & ww & e2 & e & rs & m & j & _ & _ & _ & _ & AT & _ & _ & _ & PH)]]; [exact IM|].
      unfold c_mem. change (c_cpu asm (cnow asm h)) with (b_cpu asm (under asm (cnow asm h))). rewrite (at_mem asm _ _ _ AT). inversion PH; try (unfold under in *; cbn [b_own] in *; congruence); assumption. }
    destruct CR as [_ BR|u0 rs m kk b j _ _ _ _ _ _ BR|u0 rs m kk b j kd f ww e2 e _ (AT & _) _ _ _ _ _ _ _ _ K]; [exact (OLD BR) | exact (OLD BR) |].
    unfold c_mem. rewrite (at_mem asm _ _ _ AT). rewrite O in K. inversion K; assumption.
Qed.

(** ** There are fair runs *)

Section EXIST.

Variable src: Closed.semantics.
Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable pi: cstrategy asm.
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Notation B := (polling base designs asm lib p1 hold pi).
Notation L := (Asm.semantics asm (Genv.symboltbl (erased p1))).
Notation poll_run_step := (poll_run_step base designs asm lib p1 hold pi).
Notation cnow := (cnow asm).
Notation at_reg := (at_reg designs asm p1).
Notation at_work := (at_work asm).
Notation polls := (polls asm hold).
Notation pending c u := (UrsaBoardEndless.pending asm (under asm c) u).
Notation wants_of c u := (wants (fsm_of asm (under asm c) u)).
Hypothesis SOUND: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
  faithful_polling src base designs asm lib p1 hold pi t h /\ backed_poll base designs asm lib p1 pi h.

(** As in [UrsaBoardEndless]: the registers that the program uses are in the
    wrappers' window; and the run can end here. *)
Definition poll_in_window (h: chist asm) : Prop := forall q u j o, Smallstep.at_external L (c_cpu asm (cnow h)) q -> access p1 q u j o -> window (Int.unsigned j).
Definition poll_stops (h: chist asm) : Prop :=
  (exists i, cfinal asm p1 (cnow h) i) \/ exists a n, fst n = c_cpu asm (cnow h) /\ no_space base designs false asm lib p1 a n.

Definition answering (c: cstate asm) (u: int) : Prop := c_reading (side_of asm (under asm c) u) = true.

(** A step of a run in which nothing has to wait: the CPU goes on, or reads,
    in each cycle of the unit that it waits for. *)
Definition poll_eager (c: cstate asm) (l: label) (c': cstate asm) : Prop :=
  (cpu_moves l \/ exists u j, at_reg c u j) /\
  (forall u j, at_reg c u j ->
     (Int.unsigned j = kreg_index KRstatus -> polls u c c' \/ answering c u /\ ~ answering c' u) /\
     (Int.unsigned j <> kreg_index KRstatus -> ~ pending c u -> pending c' u)) /\
  forall u, is_unit designs u -> (at_work c u -> l = Clock u \/ cpu_moves l) /\ (forall w, wants_of c u = Some w -> wants_of c' u <> Some w).

Lemma poll_eager_fair (y: nat -> chist asm) (lb: nat -> label): (forall i, poll_eager (cnow (y i)) (lb i) (cnow (y (S i)))) -> fair_polling designs asm p1 hold y lb.
Proof.
  intros ALL. split.
  - intros i. exists i. split; [lia|]. exact (proj1 (ALL i)).
  - intros u j J i. destruct (classic (at_reg (cnow (y i)) u j)) as [A|N]; [|exists i; split; [lia | contradiction]].
    destruct (proj1 (proj1 (proj2 (ALL i)) u j A) J) as [P|[_ NA]]; [exists i; split; [lia | auto]|]. exists (S i). split; [lia|]. intros A'.
    destruct (proj1 (proj1 (proj2 (ALL (S i))) u j A') J) as [P|[X _]]; [left; exact P | contradiction].
  - intros u j J i. destruct (classic (at_reg (cnow (y i)) u j -> pending (cnow (y i)) u)) as [X|X]; [exists i; split; [lia | exact X]|].
    apply imply_to_and in X as [A NP]. exists (S i). split; [lia|]. intros _. exact (proj2 (proj1 (proj2 (ALL i)) u j A) J NP).
  - intros u IU i. exists i. split; [lia|]. exact (proj1 (proj2 (proj2 (ALL i)) u IU)).
  - intros u w IU i. destruct (classic (wants_of (cnow (y i)) u = Some w)) as [X|X]; [|exists i; split; [lia | exact X]].
    exists (S i). split; [lia|]. exact (proj2 (proj2 (proj2 (ALL i)) u IU) w X).
Qed.

Lemma poll_eager_step h0 t h: Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h -> poll_in_window h -> ~ poll_stops h ->
  exists l t' h', poll_run_step l h t' h' /\ poll_eager (cnow h) l (cnow h').
Proof.
  intros I ST WIN NS. destruct (SOUND _ _ _ I ST) as [FB (RW & n & FA & CR & DIR)].
  assert (ON: forall v, is_unit designs v -> at_work (cnow h) v \/ (exists w, wants_of (cnow h) v = Some w) -> exists r, at_reg (cnow h) v r)
    by (intros v IV X; exact (work_asks base designs asm p1 BOK ROK NOF _ _ _ CR IV X)).
  destruct (classic (exists u j, at_reg (cnow h) u j)) as [(u & j & AR)|NA].
  - pose proof AR as [IU (rs & m & kk & bb & AS)]. pose proof IU as [[kd f] DU]. destruct (dev_unit base designs asm p1 _ _ _ _ _ CR DU) as (w & WU).
    assert (WJ: window (Int.unsigned j)) by (eapply WIN; [exact (proj1 AS) | exact (asks_access _ _ _ _ _ _ _ _ _ AS)]).
    destruct (unit_wired base designs asm p1 BOK ROK NOF _ _ _ _ _ _ CR DU WU) as [WI RW0].
    set (go := negb (c_reading (snd (fst w)) && negb (p_on (c_poll asm (cnow h) u)))).
    set (ins := mkinputs true true true true true false 0 0 go (Int.unsigned j)).
    destruct (poll_clocks_label base designs asm lib p1 hold RW (pi h) n (cnow h) u kd w ins FA CR IU WU) as (l & c' & LB & S1 & PL & D' & P' & _).
    { split; [unfold window; cbn; lia|]. split; [exact WJ | reflexivity]. }
    { intros _. exists rs, m, kk, bb, j. auto. }
    { intros A R0. cbn. unfold go. rewrite A, R0. reflexivity. }
    exists l, E0, (CThen asm h l E0 c'). split; [constructor; assumption|]. cbn [UrsaBoardPoll.cnow]. split; [right; eauto|].
    assert (ONE: forall v r, at_reg (cnow h) v r -> v = u /\ r = j) by (intros v r A; exact (reg_same _ _ _ _ _ _ _ _ AR A)).
    assert (CY: cycled asm hold u ins (cnow h) c') by (exists kd, w; auto).
    split.
    + intros v r A. destruct (ONE v r A) as [-> ->]. split.
      * intros J. destruct (c_reading (snd (fst w)) && negb (p_on (c_poll asm (cnow h) u))) eqn:X.
        -- right. apply andb_prop in X as [R0 _]. unfold answering, side_of, under. cbn [b_dev]. rewrite WU, D'. cbn [projT2]. split; [exact R0|].
           change (snd (fst (parts_of kd (wcycle hold kd (inner (c_poll asm (cnow h) u) ins) (with_mem kd w (c_pm asm (cnow h))))))) with (cregs_next _ (uview_of kd) hold true (inner (c_poll asm (cnow h) u) ins) (with_mem kd w (c_pm asm (cnow h)))).
           cbn [cregs_next c_reading]. unfold latch. change (c_waiting (s_c _ (with_mem kd w (c_pm asm (cnow h))))) with (c_waiting (snd (fst w))). rewrite (RW0 R0). discriminate.
        -- left. exists ins. split; [|exact CY]. unfold polled. cbn [i_ar i_aridx ins]. unfold go. rewrite ?X, J. reflexivity.
      * intros J NP. unfold UrsaBoardEndless.pending, side_of, under in NP. cbn [b_dev] in NP. rewrite WU in NP. cbn [projT2] in NP. apply not_or_and in NP as [W0 R0]. apply not_true_iff_false in W0, R0.
        left. unfold side_of, under. cbn [b_dev]. rewrite D'. cbn [projT2].
        apply (taken _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold _ (with_mem kd w (c_pm asm (cnow h)))); [|exact W0 | exact R0].
        assert (OFF: p_on (c_poll asm (cnow h) u) = false).
        { destruct (p_on (c_poll asm (cnow h) u)) eqn:X; [|reflexivity]. destruct (on_asks base designs asm p1 _ _ _ CR IU X) as (r & R1 & A2). destruct (ONE u r A2) as [_ ->]. contradiction. }
        unfold inner, polled. rewrite OFF. cbn [i_ar i_aridx ins]. unfold go. change (c_reading (snd (fst w)) = false) in R0. rewrite R0. apply Z.eqb_neq in J. rewrite J. reflexivity.
    + intros v IV. split.
      * intros WK. destruct (ON v IV (or_introl WK)) as (r & A). destruct (ONE v r A) as [-> _]. destruct LB as [->| ->]; [left; reflexivity | right; intros ?; discriminate].
      * intros x WC. destruct (ON v IV (or_intror (ex_intro _ x WC))) as (r & A). destruct (ONE v r A) as [-> _].
        exact (served_poll base designs asm p1 hold BOK ROK NOF n _ _ _ _ x CR IU CY ltac:(destruct x; reflexivity) WC).
  - destruct (fp_cpu _ _ _ _ _ _ _ _ _ _ FB) as [F|[(t' & c' & S1 & PL)|[(rs & m & kk & bb & u & j & AS & IU)|(a & n' & E & N)]]].
    + intros q u j v AT AC. eapply WIN; eauto.
    + destruct NS. left. exact F.
    + exists Cpu, t', (CThen asm h Cpu t' c'). split; [constructor; assumption|]. cbn [UrsaBoardPoll.cnow]. split; [left; intros ?; discriminate|].
      split; [intros u j A; destruct NA; eauto|]. intros v IV. split.
      * intros WK. destruct NA. exists v. apply (ON v IV). auto.
      * intros x WC. destruct NA. exists v. apply (ON v IV). eauto.
    + destruct NA. exists u, j. split; [exact IU | eauto].
    + destruct NS. right. eauto.
Qed.

(** From any state of a run, there is a run to where it can end, or an
    infinite one that is fair. *)
Theorem polling_run_exists h0 t0 h1: Closed.initial_state B h0 -> star (Closed.step B) tt h0 t0 h1 ->
  (forall t h, star (Closed.step B) tt h1 t h -> poll_in_window h) ->
  (exists t h, star (Closed.step B) tt h1 t h /\ poll_stops h) \/
  exists (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label),
    y O = h1 /\ (forall i, poll_run_step (lb i) (y i) (tr i) (y (S i))) /\ fair_polling designs asm p1 hold y lb.
Proof.
  intros I R0 WIN. destruct (classic (exists t h, star (Closed.step B) tt h1 t h /\ poll_stops h)) as [X|N]; [left; exact X | right].
  set (Q := fun h => exists t, star (Closed.step B) tt h1 t h).
  assert (NEXT: forall h, Q h -> exists x: label * trace * chist asm, let (lt, h') := x in poll_run_step (fst lt) h (snd lt) h' /\ poll_eager (cnow h) (fst lt) (cnow h') /\ Q h').
  { intros h (t & R). destruct (poll_eager_step h0 (t0 ** t) h I (star_trans R0 R eq_refl) (WIN _ _ R)) as (l & t' & h' & S1 & E); [intros X; apply N; eauto|].
    exists (l, t', h'). split; [exact S1|]. split; [exact E|]. exists (t ** t'). eapply star_right; [exact R | | reflexivity]. inv S1. econstructor; eassumption. }
  set (nx := fun s: {h | Q h} => constructive_indefinite_description _ (NEXT (proj1_sig s) (proj2_sig s))).
  assert (NQ: forall s, Q (snd (proj1_sig (nx s)))) by (intros s; destruct (nx s) as [[[l t] h'] (A & B0 & C)]; exact C).
  set (ys := fix f i := match i with O => exist Q h1 (ex_intro _ E0 (star_refl _ _ _)) | S i => exist Q _ (NQ (f i)) end).
  exists (fun i => proj1_sig (ys i)), (fun i => snd (fst (proj1_sig (nx (ys i))))), (fun i => fst (fst (proj1_sig (nx (ys i))))).
  assert (ALL: forall i, let l := fst (fst (proj1_sig (nx (ys i)))) in poll_run_step l (proj1_sig (ys i)) (snd (fst (proj1_sig (nx (ys i))))) (proj1_sig (ys (S i))) /\ poll_eager (cnow (proj1_sig (ys i))) l (cnow (proj1_sig (ys (S i))))).
  { intros i. change (proj1_sig (ys (S i))) with (snd (proj1_sig (nx (ys i)))). destruct (nx (ys i)) as [[[l t] h'] (A & B0 & C)]. exact (conj A B0). }
  split; [reflexivity|]. split; [intros i; exact (proj1 (ALL i))|]. exact (poll_eager_fair _ _ (fun i => proj2 (ALL i))).
Qed.

(** The premise about the memory's bus follows if its ready and valid
    signals come often enough ([gives]), in clock cycles of the wrapper. *)
Theorem polling_signals (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label) t0 h0:
  Closed.initial_state B h0 -> star (Closed.step B) tt h0 t0 (y O) ->
  (forall i, poll_run_step (lb i) (y i) (tr i) (y (S i))) ->
  (forall u w, is_unit designs u -> often (fun i => wants_of (cnow (y i)) u = Some w -> exists ins, cycled asm hold u ins (cnow (y i)) (cnow (y (S i))) /\ gives w ins = true)) ->
  forall u w, is_unit designs u -> often (fun i => wants_of (cnow (y i)) u <> Some w).
Proof.
  intros I R0 ST G u w IU i. destruct (G u w IU i) as (j & LE & X).
  destruct (classic (wants_of (cnow (y j)) u = Some w)) as [WC|N]; [|exists j; auto]. destruct (X WC) as (ins & CY & GV). exists (S j). split; [lia|].
  assert (R: exists t, star (Closed.step B) tt h0 t (y j)).
  { clear - R0 ST. induction j as [|j (t & IH)]; [eauto|]. exists (t ** tr j). eapply star_right; [exact IH | | reflexivity]. pose proof (ST j) as S1. inv S1. econstructor; eassumption. }
  destruct R as (t & R). destruct (SOUND _ _ _ I R) as [_ (_ & n & _ & CR & _)].
  exact (served_poll base designs asm p1 hold BOK ROK NOF n _ _ _ _ w CR IU CY GV WC).
Qed.

End EXIST.

(** ** The theorems *)

(** One strategy for all: finite runs ([ursa_board_polling]); infinite runs
    that are fair; there are such runs, if the program does not end; and a
    memory bus whose signals come often enough is fair. *)
Theorem ursa_polling_runs_backed opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: cstrategy asm, let B := polling base designs asm lib p1 hold pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_polling src base designs asm lib p1 hold pi t h /\ backed_poll base designs asm lib p1 pi h) /\
        (forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_polling designs asm p1 hold y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> poll_in_window asm p1 h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ poll_stops base designs asm lib p1 h) \/
           exists (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) /\ fair_polling designs asm p1 hold y lb) /\
        (forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) ->
           (forall u w, is_unit designs u -> often (fun i => wants (fsm_of asm (under asm (cnow asm (y i))) u) = Some w ->
              exists ins, cycled asm hold u ins (cnow asm (y i)) (cnow asm (y (S i))) /\ gives w ins = true)) ->
           forall u w, is_unit designs u -> often (fun i => wants (fsm_of asm (under asm (cnow asm (y i))) u) <> Some w)).
Proof.
  intros PV T OKS.
  assert (BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true) by (intros kd f IN; exact (proj1 (OKS _ _ IN))).
  assert (ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true) by (intros kd f IN; exact (proj1 (proj2 (OKS _ _ IN)))).
  assert (NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true) by (intros kd f IN; exact (proj2 (proj2 (OKS _ _ IN)))).
  destruct (words_all_busy opts p asm designs PV T BOK) as (p1 & P1 & X). exists p1. split; [exact P1|]. intros base lib hold src SAFE HOLD.
  destruct (X base lib SAFE) as (NREP & RW & pw & PORTS & FA & INF). cbv zeta in PORTS, FA, INF.
  exists (by_polls base designs asm lib p1 pw). intros B.
  assert (FC: forall w0 t0 w, Closed.initial_state (words base designs false asm lib p1 pw) w0 -> star (Closed.step (words base designs false asm lib p1 pw)) tt w0 t0 w ->
            facts base designs asm lib p1 (pw w) (now asm w)) by (intros w0 t0 w I0 S0; exact (proj2 (FA _ _ _ I0 S0))).
  assert (FIN: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
            faithful_polling src base designs asm lib p1 hold (by_polls base designs asm lib p1 pw) t h /\ backed_poll base designs asm lib p1 (by_polls base designs asm lib p1 pw) h).
  { intros h0 t h I ST.
    destruct (polls_init base designs asm lib p1 hold pw PORTS h0 I) as (w0 & S0 & IW & B0 & D0).
    destruct (polls_run base designs asm lib p1 hold BOK ROK NOF NREP RW pw FC h0 t h ST w0 w0 E0 S0 B0 D0 IW (star_refl _ _ _)) as (w & SH & RW1 & CR & DIR).
    destruct (FA _ _ _ IW RW1) as [FW FT]. change (E0 ** t) with t in *.
    assert (PI: by_polls base designs asm lib p1 pw h = pw w) by (unfold by_polls; rewrite SH; reflexivity).
    split; [apply (polls_faithful src base designs asm lib p1 hold _ t h pw w BOK RW PI FW FT CR) | split; [exact RW | exists (now asm w); rewrite PI; auto]]. }
  split; [exact FIN|]. split; [|split].
  - exact (polling_endless base designs asm lib p1 hold BOK ROK NOF NREP RW pw PORTS FC HOLD src INF).
  - intros h0 I WIN. exact (polling_run_exists src base designs asm lib p1 hold _ BOK ROK NOF FIN h0 E0 h0 I (star_refl _ _ _) WIN).
  - intros y tr lb I ST. exact (polling_signals src base designs asm lib p1 hold _ BOK ROK NOF FIN y tr lb E0 (y O) I (star_refl _ _ _) ST).
Qed.

Theorem ursa_polling_runs opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: cstrategy asm, let B := polling base designs asm lib p1 hold pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_polling src base designs asm lib p1 hold pi t h) /\
        (forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_polling designs asm p1 hold y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> poll_in_window asm p1 h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ poll_stops base designs asm lib p1 h) \/
           exists (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) /\ fair_polling designs asm p1 hold y lb) /\
        (forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) ->
           (forall u w, is_unit designs u -> often (fun i => wants (fsm_of asm (under asm (cnow asm (y i))) u) = Some w ->
              exists ins, cycled asm hold u ins (cnow asm (y i)) (cnow asm (y (S i))) /\ gives w ins = true)) ->
           forall u w, is_unit designs u -> often (fun i => wants (fsm_of asm (under asm (cnow asm (y i))) u) <> Some w)).
Proof.
  intros PV T OKS. destruct (ursa_polling_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & F & Y). exists pi. split; [intros h0 t h I ST; exact (proj1 (F h0 t h I ST)) | exact Y].
Qed.

(** What a fair infinite run does, the source does. *)
Theorem ursa_polling_endless opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: cstrategy asm, let B := polling base designs asm lib p1 hold pi in
        forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
          (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_polling designs asm p1 hold y lb ->
          exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros PV T OKS. destruct (ursa_polling_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & _ & Y & _). exists pi. exact Y.
Qed.

(** The CPU gets its answer in the end: it makes steps for ever, or the
    source goes on for ever without an event ([Diverges]), as when the
    function of a unit never returns. *)
Corollary cpu_or_silent opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: cstrategy asm, let B := polling base designs asm lib p1 hold pi in
        forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
          (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_polling designs asm p1 hold y lb ->
          often (fun i => cpu_moves (lb i)) \/ exists t, program_behaves src (Diverges t).
Proof.
  intros PV T OKS. destruct (ursa_polling_endless opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & Y). exists pi. intros B y tr lb I ST FAIR.
  destruct (classic (often (fun i => cpu_moves (lb i)))) as [M|N]; [left; exact M | right].
  destruct (Y y tr lb I ST FAIR) as (beh & BE & RU). destruct beh as [t r|t|TT|t]; try contradiction; [eauto|]. exfalso. apply N. intros i.
  destruct (proj1 RU i) as (j & LE & NE). exists j. split; [exact LE|]. intros u E. apply NE. pose proof (ST j) as S1. rewrite E in S1. inversion S1 as [h t c S2 PL]. exact (clock_trace base designs asm lib p1 hold _ _ _ _ _ S2).
Qed.

(** So if the source always ends, the board does not run for ever. *)
Corollary ursa_polling_ends opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> exists t r, beh = Terminates t r) -> 0 < hold ->
      exists pi: cstrategy asm, let B := polling base designs asm lib p1 hold pi in
        (forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_polling designs asm p1 hold y lb) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> poll_in_window asm p1 h) ->
           exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ poll_stops base designs asm lib p1 h).
Proof.
  intros PV T OKS. destruct (ursa_polling_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src ENDS HOLD. destruct (X base lib hold) as (pi & _ & Y & Z & _); [intros beh BE; destruct (ENDS beh BE) as (t & r & ->); exact I | exact HOLD|].
  exists pi. intros B.
  assert (NO: forall (y: nat -> chist asm) tr lb, Closed.initial_state B (y O) -> (forall i, poll_run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_polling designs asm p1 hold y lb).
  { intros y tr lb IY ST FAIR. destruct (Y y tr lb IY ST FAIR) as (beh & BE & RU). destruct (ENDS beh BE) as (t & r & ->). exact RU. }
  split; [exact NO|]. intros h0 IH WIN. destruct (Z h0 IH WIN) as [E|(y & tr & lb & Y0 & ST & FAIR)]; [exact E | exfalso]. subst h0. exact (NO y tr lb IH ST FAIR).
Qed.

End ORDERED.
