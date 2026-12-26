(** * Ursa Major: the board does not wait for ever

    [UrsaBoard.ursa_board] is about finite runs, and leaves open that the
    CPU waits for a wrapper for ever.  Here are the infinite runs of the same
    system ([ursa_board_endless]): if they are fair ([fair_board]), what they
    do is a behavior of the source.  So a unit whose source ends gives DONE,
    and the CPU gets it.

    Fair is: what waits for the clock, for the CPU's bus or for the memory's
    bus does not wait for ever.  Nothing is assumed about how long it takes,
    nor about what the units and the wrappers do.  [fair_run_exists]: there
    are such runs, with a memory that answers in the next cycle and a clock
    for the unit that the CPU waits for. *)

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
Require Import UrsaBits UrsaReqs UrsaFlat UrsaCoherence UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts UrsaBoard UrsaBoardCT UrsaAdapterLive.

Local Open Scope Z_scope.

(** ** Fair runs *)

(** A step of a run ([UrsaBoard.bhstep]), with its label. *)
Inductive run_step {ORD: load_order} base designs asm lib p1 hold (pi: bstrategy asm) (l: label) : bhist asm -> trace -> bhist asm -> Prop :=
  | run_step_intro h t b: bstep base designs asm lib p1 hold (pi h) l (bnow asm h) t b -> bplaced base asm (bnow asm h) b ->
      run_step base designs asm lib p1 hold pi l h t (BThen asm h l t b).

Section FAIR.

Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable p1: Clight.program.
Notation bstate := (bstate asm).

(** The registers of the wrapper of unit [u]: of the state machine, and of
    the side of the CPU. *)
Definition fsm_of (b: bstate) (u: int) : regs := snd (fst (fst (projT2 (b_dev asm b u)))).
Definition side_of (b: bstate) (u: int) : cregs := snd (fst (projT2 (b_dev asm b u))).

(** The CPU is at a read of a register of unit [u]. *)
Definition cpu_asks (b: bstate) (u: int) : Prop :=
  is_unit designs u /\ exists rs m kk bb j, asks asm p1 (b_cpu asm b) rs m kk bb u j.
(** The wrapper has accepted a read of the CPU, and not answered it. *)
Definition pending (b: bstate) (u: int) : Prop := c_waiting (side_of b u) = true \/ c_reading (side_of b u) = true.
(** Not the clock cycle of a wrapper between two steps of the CPU. *)
Definition cpu_moves (l: label) : Prop := forall u, l <> Clock u.

(** A run: the states [y], and the label of the step from each one.  Again
    and again ([often]):
    - the CPU has a step, if it is not at a read of a unit;
    - such a read is accepted by the wrapper, if there is one;
    - the wrapper has a clock cycle, if it has accepted one (the CPU gets the
      answer in such a cycle, and then goes on);
    - the bus has done what the wrapper wants, if it wants something: it has
      accepted the transfer, or answered it. *)
Record fair_board (y: nat -> bhist asm) (lb: nat -> label) : Prop := {
  fair_cpu: often (fun i => cpu_moves (lb i) \/ exists u, cpu_asks (bnow asm (y i)) u);
  fair_ask: forall u, often (fun i => cpu_asks (bnow asm (y i)) u -> pending (bnow asm (y i)) u);
  fair_clock: forall u, is_unit designs u -> often (fun i => pending (bnow asm (y i)) u -> lb i = Clock u \/ cpu_moves (lb i));
  fair_bus: forall u c, is_unit designs u -> often (fun i => wants (fsm_of (bnow asm (y i)) u) <> Some c)
}.

End FAIR.

Section ORDER.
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
Notation bstate := (bstate asm).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation nstep := (nstep base designs false asm lib p1).
Notation wcycle := (wcycle hold).
Notation facts := (facts base designs asm lib p1).
Notation brel := (brel base designs asm p1).
Notation access := (access p1).
Notation asks := (asks asm p1).
Notation cpu_asks := (cpu_asks designs asm p1).
Notation pending := (pending asm).
Notation b_dev := (b_dev asm).
Notation b_pm := (b_pm asm).
Notation b_cpu := (b_cpu asm).
Notation b_own := (b_own asm).
Notation ce_of kd S := (ce (kenv (bus_design kd)) (uview_of kd) true S).

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Let DT := Asm.semantics_determinate asm se.

Lemma label_moves u j bits: cpu_moves (read_label u j bits).
Proof. intros v E. unfold read_label in E. destruct (_ && _); discriminate. Qed.

Lemma label_other u v j bits: v <> u -> read_label u j bits <> Busy v.
Proof. intros N E. unfold read_label in E. destruct (_ && _); [injection E as ->; auto | discriminate]. Qed.

Lemma idle_uv kd f: In (kd, f) designs -> forall w z xt u, c_ce w = 0 -> c_we w = 0 -> uview_of kd (ucyc_of kd w z xt u) = uview_of kd u.
Proof. intros IN. apply idle_uview; eauto. Qed.

(** *** A step, for one wrapper *)

Lemma unit_step a l b t b' u kd w: bstep a l b t b' -> b_dev b u = existT _ kd w ->
  (b_dev b' u = existT _ kd w /\ l <> Clock u /\ l <> Busy u) \/
  exists i, b_dev b' u = existT _ kd (parts_of kd (wcycle kd i (with_mem kd w (b_pm b)))) /\ in_ok i /\
    (l = Clock u /\ i_wr i = false /\ c_reading (snd (fst w)) = false /\ b_cpu b' = b_cpu b /\ (b_own b <> None -> b_own b' <> None) \/
     cpu_moves l /\ i_wr i = false /\ c_reading (snd (fst w)) = true \/
     cpu_moves l /\ i_wr i = true /\ i_ar i = false /\ exists q j v, Smallstep.at_external L (b_cpu b) q /\ access q u j (Some v)).
Proof.
  intros ST WU. inv ST; cbn [UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_cpu UrsaBoard.b_own] in *.
  - left. split; [exact WU | split; discriminate].
  - left. split; [exact WU | split; discriminate].
  - destruct (Int.eq_dec u u0) as [->|N]; [right | left; rewrite bupd_other by exact N; split; [exact WU | split; [congruence | discriminate]]].
    match goal with E: W u0 = _ |- _ => rewrite WU in E; pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst kd0; apply Eqdep.EqdepTheory.inj_pair2 in E; subst w0 end.
    match goal with C: calm i |- _ => pose proof (calm_ok i C); destruct C as (_ & _ & NW) end.
    exists i. rewrite bupd_same. split; [reflexivity|]. split; [assumption|]. left. split; [reflexivity|]. split; [exact NW|]. split; [assumption|]. split; [reflexivity|].
    intros O. destruct (posting _ _); [discriminate | exact O].
  - destruct (Int.eq_dec u u0) as [->|N]; [right | left; rewrite bupd_other by exact N; split; [exact WU | split; [apply label_moves | apply label_other; congruence]]].
    match goal with E: W u0 = _ |- _ => rewrite WU in E; pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst kd0; apply Eqdep.EqdepTheory.inj_pair2 in E; subst w0 end.
    match goal with C: calm i |- _ => pose proof (calm_ok i C); destruct C as (_ & _ & NW) end.
    exists i. rewrite bupd_same. split; [reflexivity|]. split; [assumption|]. right. left. split; [apply label_moves|]. auto.
  - destruct (Int.eq_dec u u0) as [->|N]; [right | left; rewrite bupd_other by exact N; split; [exact WU | split; discriminate]].
    match goal with E: W u0 = _ |- _ => rewrite WU in E; pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst kd0; apply Eqdep.EqdepTheory.inj_pair2 in E; subst w0 end.
    exists i. rewrite bupd_same. split; [reflexivity|]. split; [split; apply window_ix; [congruence | assumption]|]. right. right.
    split; [intros v0; discriminate|]. split; [assumption|]. split; [assumption|]. exists (rs, m), j, v. split; [assumption|]. eapply access_write; eauto.
Qed.

(** A clock cycle leaves the CPU where it is. *)
Lemma clock_cpu a u b t b': bstep a (Clock u) b t b' -> b_cpu b' = b_cpu b.
Proof.
  intros ST. remember (Clock u) as l eqn:E. destruct ST; try discriminate; [reflexivity|]. destruct (label_moves u0 j bits u E).
Qed.

(** *** What is true of a wrapper *)

Lemma phase_fsm kd f e S o m j: In (kd, f) designs -> phase base kd e S o m j ->
  wired _ S /\ in_reqs _ (uview_of kd) S /\ ix (c_idx (s_c _ S)) /\ (c_reading (s_c _ S) = true -> c_waiting (s_c _ S) = false /\ r_fsm (s_r _ S) = IDLE).
Proof.
  intros IN PH. unfold wired, in_reqs.
  inversion PH as [s0 O IM BY R0 P0 M0 LI PR WA RE IX JW|O IM BY R P WA RE IX J PR JW|s0 ch src nx za zd O IM BY P ST SI RE NI J PR|O IM BY R P WA RE X PR JW SH IX|ch src nx za zd pm0 O IM BY MS ST R P WA RE X J BF PR LT].
  - pose proof (li_fsm _ _ _ _ _ LI) as LF. pose proof (li_ix _ _ _ _ _ LI) as X. split; [|split; [|split; [exact X | congruence]]].
    + destruct (r_fsm (s_r _ S)); auto; try contradiction. destruct LF as (_ & _ & [[A B]|[A B]] & _); [left; auto | right; rewrite B; auto].
    + intros F. rewrite F in LF. destruct LF as (N & _). rewrite (linv_view _ _ _ (idle_uv kd f IN) _ _ LI). apply nth_error_Some. congruence.
  - rewrite (re_fsm _ _ R). split; [exact I|]. split; [discriminate|]. split; [rewrite IX; unfold ix; lia | congruence].
  - pose proof (si_fsm _ _ _ _ _ _ _ _ SI) as LF. pose proof (si_ix _ _ _ _ _ _ _ _ SI) as X. split; [|split; [|split; [exact X | congruence]]].
    + destruct (r_fsm (s_r _ S)); auto; try contradiction. destruct LF as (_ & _ & _ & AW & DW & _).
      split; [destruct AW as [[A B]|[A B]] | destruct DW as [[A B]|[A B]]]; rewrite B; auto.
    + intros F. rewrite F in LF. destruct LF.
  - rewrite (re_fsm _ _ R). split; [exact I|]. split; [discriminate|]. auto.
  - rewrite (re_fsm _ _ R). split; [exact I|]. split; [discriminate|]. auto.
Qed.

Lemma brel_unit n b u kd f w: brel n b -> dunit_of designs u = Some (kd, f) -> b_dev b u = existT _ kd w ->
  exists e2 e, snd n u = existT _ kd e2 /\ port_rel kd e2 e /\
    (quiet kd e (with_mem kd w (b_pm b)) \/
     exists rs m j, Smallstep.at_external L (b_cpu b) (rs, m) /\ access (rs, m) u j None /\ window (Int.unsigned j) /\
       phase base kd e (with_mem kd w (b_pm b)) (b_own b) m (Int.unsigned j)).
Proof. exact (brel_wrapper base designs asm p1 n b u kd f w). Qed.

Lemma unit_state n b u kd f w: brel n b -> dunit_of designs u = Some (kd, f) -> b_dev b u = existT _ kd w ->
  let S := with_mem kd w (b_pm b) in
  wired _ S /\ in_reqs _ (uview_of kd) S /\ ix (c_idx (s_c _ S)) /\
  (c_reading (s_c _ S) = true -> c_waiting (s_c _ S) = false /\ r_fsm (s_r _ S) = IDLE) /\
  (pending b u /\ cpu_asks b u \/ c_waiting (s_c _ S) = false /\ c_reading (s_c _ S) = false /\ r_fsm (s_r _ S) = IDLE).
Proof.
  intros BR DU WU S. pose proof (in_designs _ _ _ _ DU) as IN.
  pose proof (brel_unit n b u kd f w BR DU WU) as BU. fold S in BU. destruct BU as (e2 & e & _ & _ & [Q|(rs & m & j & AT & AC & WIN & PH)]).
  - destruct Q as [R P W RE X PR JW]. unfold wired, in_reqs. rewrite (re_fsm _ _ R). split; [exact I|]. split; [discriminate|]. split; [exact X|]. split; [congruence | auto].
  - destruct (phase_fsm kd f e S _ _ _ IN PH) as (A & B & C & D). repeat (split; [assumption|]). left. split.
    + unfold UrsaBoardEndless.pending, side_of. rewrite WU. exact (phase_waits base kd e S _ _ _ PH).
    + split; [exists (kd, f); exact DU|]. inv AC. exists rs, m, kk, b0, j. repeat split; assumption.
Qed.

Lemma asks_one s rs m kk bb u j rs' m' kk' bb' u' j': asks s rs m kk bb u j -> asks s rs' m' kk' bb' u' j' -> u = u'.
Proof.
  intros A B. pose proof (asks_access _ _ _ _ _ _ _ _ _ A) as AC. pose proof (asks_access _ _ _ _ _ _ _ _ _ B) as AC'. destruct A as (A & _), B as (B & _).
  pose proof (sd_at_external_determ DT _ _ _ A B) as E. injection E as <- <-. exact (names_same _ _ _ (access_arg p1 _ _ _ _ AC) (access_arg p1 _ _ _ _ AC')).
Qed.

(** ** Which step of [words] is behind a step of the board *)

(** The clock cycle of a wrapper in which its unit has none. *)
Definition cycle_idle (b: bstate) (l: label) : Prop :=
  exists u, l = Clock u /\ ce_of _ (with_mem _ (projT2 (b_dev b u)) (b_pm b)) = false.

(** The unit has a cycle: [words] has one. *)
Lemma tick_follows a n s W pm o u kd w i:
  facts a n -> brel n (mkb asm s W pm o) -> is_unit designs u -> W u = existT _ kd w -> calm i -> ce_of kd (with_mem kd w pm) = true ->
  let S := with_mem kd w pm in let S' := wcycle kd i S in
  let b' := mkb asm s (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') (match posting kd S with Some x => Some x | None => o end) in
  exists n', nstep a (Clock u) n E0 n' /\ fst n' = fst n /\ brel n' b'.
Proof.
  intros FA [EC MODE] [[kd0 f] DU] WU CA CE S S' b'. cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own] in *.
  assert (WR: c_waiting (s_c _ S) = true /\ posted _ (uview_of kd) S = false).
  { pose proof CE as CE'. fold S in CE'. unfold ce in CE'. rewrite !andb_true_iff in CE'. destruct CE' as [[_ NP] RU]. apply negb_true_iff in NP. split; [exact (proj1 (run_waits _ _ _ _ RU)) | exact NP]. }
  destruct WR as [WA PO].
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & P0 & PR & AT & AC & WIN & OT & PH)].
  - exfalso. destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. pose proof (qu_wait _ _ _ (QQ pm)). fold S in H. congruence.
  - destruct (Int.eq_dec u u0) as [->|NE].
    2: { exfalso. destruct (OT u kd0 f NE DU) as (w0 & e3 & e4 & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
         apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. pose proof (qu_wait _ _ _ (QQ pm)). fold S in H. congruence. }
    rewrite DU in D0. injection D0 as -> ->. rewrite WU in W0. pose proof (f_equal (@projT1 _ _) W0) as EK. cbn [projT1] in EK. subst kd1.
    apply Eqdep.EqdepTheory.inj_pair2 in W0. subst w1. fold S in PH. pose proof (in_designs _ _ _ _ DU) as INN.
    assert (ATN: Smallstep.at_external L (fst n) (rs, m)) by (rewrite EC; exact AT).
    assert (REAL: realizes base m).
    { pose proof (real_of _ _ _ _ _ _ _ FA) as X. unfold n_mem in X. rewrite EC, (at_mem asm _ _ _ AT) in X. exact X. }
    assert (o = None) as ->.
    { inversion PH as [|x1 x2 x3 x4 PT| | |]; auto; [|congruence]. exfalso.
      match goal with SI: sinv _ _ _ _ _ _ _ _ |- _ => rewrite (sinv_ce _ _ _ _ (idle_uv kd f1 INN) _ ltac:(eassumption) _ _ _ _ SI) in CE end. discriminate. }
    destruct (tick_cycle_ok base designs hold BOK ROK NOF NREP kd f1 INN e S m _ i PH PO CA CE REAL) as (J & NRY & PG & M' & xt & AO & (st & RD & K) & PH').
    { intros NRY xt AO. exact (fc_tick _ _ _ _ _ _ _ FA (rs, m) u0 j kd f1 e2 e xt ATN AC DU P0 PR NRY AO). }
    exists (fst n, pupd (snd n) u0 (pcyc (w_tick 0) 0 xt (snd n u0))). split; [|split; [reflexivity|]].
    + destruct n as [s0 p]. cbn [fst snd] in *. eapply n_clock_wait with (q := (rs, m)) (i := j); eauto; [discriminate | exists (kd, f1); exact DU | | unfold ix; lia].
      rewrite P0. intros X. apply NRY. apply (whole_ready _ _ _ PR). exact X.
    + split; [exact EC|]. right. unfold b'. cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own fst snd]. rewrite PG.
      exists u0, kd, f1, (parts_of kd S'), (ncyc (bus_design kd) (UrsaBusNet.words (w_tick 0) 0 xt) e2), (ncyc kd xt e), rs, m, j.
      rewrite with_parts, bupd_same, pupd_same, P0. split; [exact DU|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (proj1 (port_tick kd (BOK _ _ INN) xt st e2 e 0 0 ltac:(unfold ix; lia) RD K PR))|].
      split; [exact AT|]. split; [exact AC|]. split; [exact WIN|]. split; [|exact PH'].
      exact (others_upd _ _ _ _ _ _ OT).
Qed.

(** [UrsaBoard.board_follows], and which steps [words] does not have. *)
Theorem board_follows_step a n l b t b':
  facts a n -> brel n b -> bstep a l b t b' -> bplaced base asm b b' ->
  (t = E0 /\ cycle_idle b l /\ brel n b') \/ exists n', nstep a l n t n' /\ nplaced base asm n n' /\ brel n' b'.
Proof.
  intros FA BR ST PL. pose proof BR as [EC MODE].
  assert (PLN: forall n', fst n' = b_cpu b' -> nplaced base asm n n').
  { intros n' E. unfold nplaced, n_mem. rewrite EC, E. exact PL. }
  inv ST; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own] in *.
  - right. destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & _ & _ & _ & _ & AT1 & _)];
      [|exfalso; eapply (sd_at_external_nostep DT); eauto].
    destruct n as [s0 p]. cbn [fst snd] in *. subst s0. exists (s', p). split; [apply n_prog; assumption|]. split; [apply PLN; reflexivity|].
    split; [reflexivity|]. left. auto.
  - right. destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & _ & _ & _ & _ & AT1 & AC & _)].
    2: { exfalso. match goal with A: Smallstep.at_external _ _ q, N: ~ mmio_asm _ q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT1) in N; exact (N (access_mmio _ _ _ _ _ AC)) end. }
    destruct n as [s0 p]. cbn [fst snd] in *. subst s0. exists (s', p). split; [eapply n_lib; eauto|]. split; [apply PLN; reflexivity|].
    split; [reflexivity|]. left. auto.
  - destruct (ce_of kd (with_mem kd w pm)) eqn:CE.
    + right. destruct (tick_follows a n s W pm o u kd w i FA BR ltac:(assumption) ltac:(assumption) ltac:(assumption) CE) as (n' & X1 & X2 & X3).
      exists n'. split; [exact X1|]. split; [apply PLN; cbn [UrsaBoard.b_cpu]; congruence | exact X3].
    + destruct (cycle_follows base designs asm lib p1 hold BOK ROK NOF NREP RW a n s W pm o u kd w i FA BR ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [X|(n' & X1 & X2 & X3)].
      * left. split; [reflexivity|]. split; [|exact X]. exists u. split; [reflexivity|]. cbn [UrsaBoard.b_dev UrsaBoard.b_pm].
        match goal with E: W u = _ |- _ => rewrite E end. exact CE.
      * right. exists n'. split; [exact X1|]. split; [apply PLN; cbn [UrsaBoard.b_cpu]; congruence | exact X3].
  - right. edestruct (answer_follows base designs asm lib p1 hold BOK RW) as (n' & X1 & X2 & X3); [eassumption .. |]. exists n'. split; [exact X1|]. split; [apply PLN; exact X2 | exact X3].
  - right. edestruct (write_follows base designs asm lib p1 hold BOK RW) as (n' & X1 & X2 & X3); [eassumption .. |]. exists n'. split; [exact X1|]. split; [apply PLN; exact X2 | exact X3].
Qed.

(** ** BUSY only after a clock cycle of the unit *)

Hypothesis HOLD: 0 < hold.

(** The next answer of the wrapper is not BUSY, if its unit has no clock
    cycle before. *)
Definition not_busy (kd: kdesign) (S: sys (kenv (bus_design kd))) : Prop :=
  fresh _ (uview_of kd) S /\ (c_reading (s_c _ S) = true -> c_idx (s_c _ S) = 1 -> latched kd (s_u _ S) <> Some st_busy).

Lemma store_status kd e ch src nx za zd: storing kd e ch src nx za zd -> kget kd e (kreg_index KRstatus) = Some 0.
Proof.
  intros (_ & KPO & _). unfold kposted, kgetu in KPO. cbn [projT1 projT2] in KPO. destruct (kget kd e (kreg_index KRstatus)) as [z|]; [|discriminate].
  destruct (kget kd e (kreg_index KRpc)); [|discriminate]. destruct (Z.eqb_spec z st_idle) as [->|]; [reflexivity | discriminate].
Qed.

(** What the port has latched of a unit at rest. *)
Lemma rest_latched kd f e S m: In (kd, f) designs -> phase base kd e S None m 1 -> c_reading (s_c _ S) = true ->
  at_rest (uview_of kd (s_u _ S)) = true -> latched kd (s_u _ S) <> Some st_busy.
Proof.
  intros IN PH RD AR. inversion PH as [| | |O IM BY R P WA RE X PR JW SH IX|]; try congruence.
  rewrite (SH _ 0 (fun _ _ _ => 0) PR). unfold at_rest in AR. cbn [uview_of v_cmd v_status] in AR. apply andb_prop in AR as [A1 A2]. apply Z.eqb_eq in A1. apply negb_true_iff, Z.eqb_neq in A2.
  assert (ON: idx_on kd 1) by (intros r _ E; destruct r; try reflexivity; cbn [kreg_index] in E; lia).
  pose proof (proj2 (port_idle kd (BOK _ _ IN) (fun _ _ _ => 0) 1 0 _ e ltac:(unfold ix; lia) PR) _ ON (st_get kd _ _ PR)) as LA.
  rewrite LA. unfold UrsaBusNet.seen. rewrite (cmd_get kd _ _ PR), A1. intros E. injection E as E. exact (A2 E).
Qed.

Lemma not_busy_cycle n n' b b' u kd f w i: brel n b -> brel n' b' -> dunit_of designs u = Some (kd, f) -> b_dev b u = existT _ kd w ->
  let S := with_mem kd w (b_pm b) in
  b_dev b' u = existT _ kd (parts_of kd (wcycle kd i S)) -> (b_own b <> None -> b_own b' <> None) ->
  in_ok i -> i_wr i = false -> c_reading (snd (fst w)) = false -> ce_of kd S = false ->
  not_busy kd S -> not_busy kd (wcycle kd i S).
Proof.
  intros BR BR' DU WU S WU' OW IO NW RD CE [FR _]. pose proof (in_designs _ _ _ _ DU) as IN.
  destruct (unit_state _ _ _ _ _ _ BR DU WU) as (WI & IR & X & _). fold S in WI, IR, X.
  pose proof (brel_unit _ _ _ _ _ _ BR DU WU) as BU. fold S in BU. destruct BU as (e2 & e & _ & _ & [Q|(rs & m & j & AT & AC & WIN & PH)]).
  - split; [apply fresh_accept; [lia | exact (qu_wait _ _ _ Q)]|]. intros RE. cbn [UrsaBoard.wcycle step s_c cregs_next c_reading] in RE. unfold latch in RE. rewrite (qu_wait _ _ _ Q) in RE. discriminate.
  - assert (NEXT: c_reading (s_c _ (wcycle kd i S)) = true -> c_idx (s_c _ (wcycle kd i S)) = 1 ->
              exists e' m', phase base kd e' (with_mem kd (parts_of kd (wcycle kd i S)) (b_pm b')) (b_own b') m' 1).
    { intros RE IX. destruct (brel_unit _ _ _ _ _ _ BR' DU WU') as (e2' & e' & _ & _ & [Q|(rs' & m' & j' & _ & _ & _ & PH')]).
      - pose proof (qu_read _ _ _ Q) as Y. change (c_reading (s_c _ (wcycle kd i S)) = false) in Y. congruence.
      - exists e', m'. assert (Int.unsigned j' = 1); [|congruence].
        inversion PH'; try (match goal with Y: c_reading (s_c _ (with_mem _ _ _)) = false |- _ => change (c_reading (s_c _ (wcycle kd i S)) = false) in Y end; congruence); try assumption.
        match goal with Y: c_idx (s_c _ (with_mem _ _ _)) = Int.unsigned j' |- _ => change (c_idx (s_c _ (wcycle kd i S)) = Int.unsigned j') in Y end. congruence. }
    assert (DONE: b_own b <> None -> c_reading (s_c _ (wcycle kd i S)) = true -> c_idx (s_c _ (wcycle kd i S)) = 1 -> latched kd (s_u _ (wcycle kd i S)) <> Some st_busy).
    { intros O RE IX. destruct (NEXT RE IX) as (e' & m' & PH'). specialize (OW O).
      inversion PH'; try congruence;
        [match goal with Y: c_reading (s_c _ (with_mem _ _ _)) = false |- _ => change (c_reading (s_c _ (wcycle kd i S)) = false) in Y end; congruence|].
      match goal with Y: latched _ _ = Some st_idle |- _ => change (latched kd (s_u _ (wcycle kd i S)) = Some st_idle) in Y; rewrite Y end. discriminate. }
    inversion PH as [s0 O IM BY R0 P0 M0 LI PR WA RE IX JW|O IM BY R P WA RE IX J PR JW|s0 ch src nx za zd O IM BY P ST SI RE NI J PR|O IM BY R P WA RE|ch src nx za zd pm0 O IM BY MS ST R P WA RE];
      try (change (c_reading (snd (fst w)) = true) in RE; congruence).
    + (* the unit works *)
      pose proof (linv_posted _ _ _ (idle_uv kd f IN) _ P0 _ LI) as PO.
      assert (FS: r_fsm (s_r _ S) = IDLE \/ r_fsm (s_r _ S) = READ).
      { pose proof (li_fsm _ _ _ _ _ LI) as LF. destruct (r_fsm (s_r _ S)); auto; contradiction. }
      destruct (fresh_cycle _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (idle_uv kd f IN) i S IR IO X NW WA FS PO CE FR) as (FR' & VI & LA).
      split; [exact FR'|]. intros RE' IX'. destruct (b_own b) as [x|] eqn:OB; [discriminate|].
      destruct (NEXT RE' IX') as (e' & m' & PH').
      assert (IXS: c_idx (s_c _ S) = 1).
      { cbn [UrsaBoard.wcycle step s_c cregs_next c_idx] in IX'. unfold accept in IX'. rewrite WA, andb_false_r in IX'. exact IX'. }
      destruct (at_rest (uview_of kd (s_u _ S))) eqn:AR.
      * destruct (b_own b') as [x|] eqn:OB'.
        { inversion PH'; try congruence;
            [match goal with Y: c_reading (s_c _ (with_mem _ _ _)) = false |- _ => change (c_reading (s_c _ (wcycle kd i S)) = false) in Y end; congruence|].
          match goal with Y: latched _ _ = Some st_idle |- _ => change (latched kd (s_u _ (wcycle kd i S)) = Some st_idle) in Y; rewrite Y end. discriminate. }
        apply (rest_latched kd f e' _ m' IN PH' RE'). change (at_rest (uview_of kd (s_u _ (wcycle kd i S))) = true). unfold UrsaBoard.wcycle. rewrite VI. exact AR.
      * exfalso. specialize (LA IXS eq_refl). cbn [UrsaBoard.wcycle step s_c cregs_next c_reading] in RE'. congruence.
    + (* it has stopped at a store *)
      destruct (posted_cycle _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold i S WA IX (re_fsm _ _ R) P NW) as [C1 C2].
      split; [intros _ _ _ F'; exfalso; exact (eq_ind WRITE (fun x => match x with WRITE => True | _ => False end) I IDLE (eq_trans (eq_sym C2) F')) | intros RE'; exfalso; exact (diff_true_false (eq_trans (eq_sym RE') C1))].
    + (* the store is made *)
      split; [|apply DONE; congruence]. intros _ _ W' F'. exfalso.
      exact (store_cycle_busy _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (idle_uv kd f IN) i s0 S ch src nx P SI NI W' F').
Qed.

(** The answer BUSY. *)
Lemma busy_answer a u b t b': bstep a (Busy u) b t b' ->
  is_unit designs u /\ exists kd w, b_dev b u = existT _ kd w /\ c_reading (snd (fst w)) = true /\ latched kd (fst (fst (fst w))) = Some st_busy /\
    exists rs m kk bb j, asks (b_cpu b) rs m kk bb u j /\ Int.unsigned j = 1.
Proof.
  intros ST. remember (Busy u) as l eqn:E. destruct ST; try discriminate. unfold read_label in E.
  destruct (Z.eqb_spec (Int.unsigned j) (kreg_index KRstatus)) as [J|]; [|discriminate]. destruct (Z.eqb_spec bits st_busy) as [BB|]; [|discriminate]. injection E as <-.
  split; [assumption|]. exists kd, w. split; [assumption|]. split; [assumption|]. split; [rewrite <- BB; assumption|]. exists rs, m, kk, b, j. split; [assumption | exact J].
Qed.

Lemma busy_not a u n b t b' kd f w: bstep a (Busy u) b t b' -> brel n b -> dunit_of designs u = Some (kd, f) -> b_dev b u = existT _ kd w ->
  not_busy kd (with_mem kd w (b_pm b)) -> False.
Proof.
  intros ST BR DU WU [_ NB]. destruct (busy_answer _ _ _ _ _ ST) as (_ & kd1 & w1 & WU1 & RD & LA & rs & m & kk & bb & j & ASK & J).
  rewrite WU in WU1. pose proof (f_equal (@projT1 _ _) WU1) as EK. cbn [projT1] in EK. subst kd1. apply Eqdep.EqdepTheory.inj_pair2 in WU1. subst w1.
  apply (NB RD); [|exact LA].
  destruct (brel_unit _ _ _ _ _ _ BR DU WU) as (e2 & e & _ & _ & [Q|(rs1 & m1 & j1 & AT & AC & WIN & PH)]).
  { pose proof (qu_read _ _ _ Q) as Y. change (c_reading (snd (fst w)) = false) in Y. congruence. }
  pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC1. destruct ASK as (AT1 & _). pose proof (sd_at_external_determ DT _ _ _ AT AT1) as E. injection E as -> ->.
  pose proof (access_idx p1 _ _ _ _ _ _ AC1 AC). subst j1.
  inversion PH as [| | |O IM BY R P WA RE X PR JW SH IX|ch src nx za zd pm0 O IM BY MS ST0 R P WA RE X J0 BF PR LT];
    try (match goal with Y: c_reading (s_c _ (with_mem _ _ _)) = false |- _ => change (c_reading (snd (fst w)) = false) in Y end; congruence).
  - congruence.
  - change (latched kd (fst (fst (fst w))) = Some st_idle) in LT. rewrite LT in LA. discriminate.
Qed.

Lemma quiet_not_busy kd S: c_waiting (s_c _ S) = false -> c_reading (s_c _ S) = false -> not_busy kd S.
Proof. intros W R. split; [intros _ _ W'; congruence | congruence]. Qed.

(** ** The infinite runs *)

Definition count (b: bstate) (u: int) : nat * nat := measure _ (uview_of _) (with_mem _ (projT2 (b_dev b u)) (b_pm b)).

(** From any state in which a wrapper that waits has a count that is not
    negative. *)
Section HELD.

Variable b: nat -> bstate.
Variable tr: nat -> trace.
Variable lb: nat -> label.
Variable pr: nat -> prov.
Variable n: nat -> nstate asm.
Hypothesis STEP: forall i, bstep (pr i) (lb i) (b i) (tr i) (b (S i)).
Hypothesis REL: forall i, brel (n i) (b i).
Hypothesis START: forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b_dev (b O) u = existT _ kd w /\ (c_waiting (snd (fst w)) = true -> 0 <= c_held (snd (fst w))).
Hypothesis FAIR_CPU: often (fun i => cpu_moves (lb i) \/ exists u, cpu_asks (b i) u).
Hypothesis FAIR_ASK: forall u, often (fun i => cpu_asks (b i) u -> pending (b i) u).
Hypothesis FAIR_CLOCK: forall u, is_unit designs u -> often (fun i => pending (b i) u -> lb i = Clock u \/ cpu_moves (lb i)).
Hypothesis FAIR_BUS: forall u c, is_unit designs u -> often (fun i => wants (fsm_of asm (b i) u) <> Some c).

(** A wrapper that waits has a count that is not negative. *)
Lemma held_all u kd f: dunit_of designs u = Some (kd, f) -> forall i, exists w, b_dev (b i) u = existT _ kd w /\ (c_waiting (snd (fst w)) = true -> 0 <= c_held (snd (fst w))).
Proof.
  intros DU. induction i as [|i (w & WU & H)].
  - destruct (START _ _ _ DU) as (w & WU & W0). exists w. split; [exact WU | exact W0].
  - destruct (unit_step _ _ _ _ _ u kd w (STEP i) WU) as [(E & _)|(x & E & _ & _)]; [exists w; auto|]. eexists. split; [exact E|].
    exact (held_next _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold x (with_mem kd w (b_pm (b i))) HOLD H).
Qed.

(** The CPU does not wait for ever. *)
Lemma cpu_often_held i0: exists j, (i0 <= j)%nat /\ cpu_moves (lb j).
Proof.
  apply NNPP. intros N.
  assert (CL: forall j, (i0 <= j)%nat -> exists v, lb j = Clock v).
  { intros j LE. apply NNPP. intros X. apply N. exists j. split; [exact LE|]. intros v E. apply X. eauto. }
  assert (NM: forall j, (i0 <= j)%nat -> ~ cpu_moves (lb j)) by (intros j LE M; destruct (CL j LE) as (v & E); exact (M v E)).
  assert (SAME: forall j, (i0 <= j)%nat -> b_cpu (b j) = b_cpu (b i0)).
  { induction 1 as [|j LE IH]; [reflexivity|]. destruct (CL j LE) as (v & E). pose proof (STEP j) as ST. rewrite E in ST. rewrite (clock_cpu _ _ _ _ _ ST). exact IH. }
  destruct (FAIR_CPU i0) as (j0 & L0 & [M|(u & ASK)]); [exact (NM _ L0 M)|].
  assert (ASKS: forall j, (i0 <= j)%nat -> cpu_asks (b j) u).
  { intros j LE. unfold UrsaBoardEndless.cpu_asks in *. rewrite (SAME j LE), <- (SAME j0 L0). exact ASK. }
  pose proof ASK as [[[kd f] DU] _]. assert (IU: is_unit designs u) by (exists (kd, f); exact DU). pose proof (held_all u kd f DU) as DEV.
  assert (NR: forall j w, (i0 <= j)%nat -> b_dev (b j) u = existT _ kd w -> c_reading (snd (fst w)) = false).
  { intros j w LE WU. destruct (c_reading (snd (fst w))) eqn:RD; [exfalso|reflexivity].
    assert (STAY: forall k, (j <= k)%nat -> b_dev (b k) u = existT _ kd w).
    { induction 1 as [|k LK IH]; [exact WU|]. destruct (unit_step _ _ _ _ _ u kd w (STEP k) IH) as [(E & _)|(x & _ & _ & [(_ & _ & R & _)|[(M & _)|(M & _)]])]; [exact E | congruence | |]; exfalso; exact (NM k ltac:(lia) M). }
    destruct (FAIR_CLOCK u IU j) as (k & LK & P). pose proof (STAY k LK) as WK. unfold UrsaBoardEndless.pending, side_of in P. rewrite WK in P. destruct (P (or_intror RD)) as [E|M]; [|exact (NM k ltac:(lia) M)].
    destruct (unit_step _ _ _ _ _ u kd w (STEP k) WK) as [(_ & X & _)|(x & _ & _ & [(_ & _ & R & _)|[(M & _)|(M & _)]])]; [exact (X E) | congruence | |]; exact (NM k ltac:(lia) M). }
  destruct (FAIR_ASK u i0) as (j1 & L1 & P1). specialize (P1 (ASKS j1 L1)).
  assert (NEXT: forall j w, (i0 <= j)%nat -> b_dev (b j) u = existT _ kd w -> c_waiting (snd (fst w)) = true ->
            exists w', b_dev (b (S j)) u = existT _ kd w' /\ c_waiting (snd (fst w')) = true /\
              (lt2 (count (b (S j)) u) (count (b j) u) \/
               count (b (S j)) u = count (b j) u /\ wants (fsm_of asm (b (S j)) u) = wants (fsm_of asm (b j) u) /\ (lb j = Clock u -> exists c, wants (fsm_of asm (b j) u) = Some c))).
  { intros j w LE WU WA. destruct (unit_step _ _ _ _ _ u kd w (STEP j) WU) as [(E & X & _)|(x & E & IO & [(LJ & NW & R & _)|[(M & _)|(M & _)]])]; [| |exfalso; exact (NM j LE M)..].
    - exists w. split; [exact E|]. split; [exact WA|]. right. unfold count, fsm_of. rewrite E, WU. split; [reflexivity|]. split; [reflexivity | contradiction].
    - set (S0 := with_mem kd w (b_pm (b j))) in *. destruct (unit_state _ _ _ _ _ _ (REL j) DU WU) as (WI & _ & X & _). fold S0 in WI, X.
      assert (LA: latch _ (uview_of kd) true S0 = false).
      { pose proof (NR (S j) _ ltac:(lia) E) as R'. exact R'. }
      destruct (DEV j) as (w1 & WU1 & H0). rewrite WU in WU1. apply Eqdep.EqdepTheory.inj_pair2 in WU1. subst w1. specialize (H0 WA).
      destruct (cycle_down _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (idle_uv kd f (in_designs _ _ _ _ DU)) x S0 WI IO X NW WA LA H0) as (_ & D).
      eexists. split; [exact E|]. split; [exact (proj1 (waits_on _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true x S0 WA LA))|].
      unfold count, fsm_of. rewrite E, WU. destruct D as [D|(D & c & C1 & C2 & _)]; [left; exact D | right; split; [exact D|]].
      split; [etransitivity; [exact C2 | symmetry; exact C1] | intros _; exists c; exact C1]. }
  destruct (DEV j1) as (w1 & WU1 & _).
  assert (W1: c_waiting (snd (fst w1)) = true).
  { unfold UrsaBoardEndless.pending, side_of in P1. rewrite WU1 in P1. destruct P1 as [P1|P1]; [exact P1|]. exfalso. exact (diff_true_false (eq_trans (eq_sym P1) (NR j1 w1 L1 WU1))). }
  assert (WAIT: forall j, (j1 <= j)%nat -> exists w, b_dev (b j) u = existT _ kd w /\ c_waiting (snd (fst w)) = true).
  { induction 1 as [|j LE (w & WU & WA)]; [eauto|]. destruct (NEXT j w ltac:(lia) WU WA) as (w' & A & B & _). eauto. }
  assert (DOWN: forall x j, (j1 <= j)%nat -> count (b j) u = x -> False).
  { induction x as [x IH] using lt2_ind. intros j LE E.
    assert (STAY: forall k, (j <= k)%nat -> count (b k) u = x /\ wants (fsm_of asm (b k) u) = wants (fsm_of asm (b j) u)).
    { induction 1 as [|k LK [IC IW]]; [auto|]. destruct (WAIT k ltac:(lia)) as (w & WU & WA). destruct (NEXT k w ltac:(lia) WU WA) as (w' & _ & _ & [D|(D & D2 & _)]).
      - exfalso. rewrite IC in D. exact (IH _ D (S k) ltac:(lia) eq_refl).
      - split; congruence. }
    destruct (FAIR_CLOCK u IU j) as (k & LK & P). destruct (WAIT k ltac:(lia)) as (w & WU & WA).
    assert (CK: lb k = Clock u).
    { unfold UrsaBoardEndless.pending, side_of in P. rewrite WU in P. destruct (P (or_introl WA)) as [X|X]; [exact X | destruct (NM k ltac:(lia) X)]. }
    destruct (NEXT k w ltac:(lia) WU WA) as (w' & _ & _ & [D|(_ & _ & D)]).
    - rewrite (proj1 (STAY k LK)) in D. exact (IH _ D (S k) ltac:(lia) eq_refl).
    - destruct (D CK) as (c & WC). destruct (FAIR_BUS u c IU k) as (k' & LK' & F). apply F. rewrite (proj2 (STAY k' ltac:(lia))), <- (proj2 (STAY k LK)). exact WC. }
  exact (DOWN _ j1 (le_n _) eq_refl).
Qed.

End HELD.

Section ENDLESS.

Variable b: nat -> bstate.
Variable tr: nat -> trace.
Variable lb: nat -> label.
Variable pr: nat -> prov.
Variable n: nat -> nstate asm.
Hypothesis STEP: forall i, bstep (pr i) (lb i) (b i) (tr i) (b (S i)).
Hypothesis REL: forall i, brel (n i) (b i).
Hypothesis START: forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b_dev (b O) u = existT _ kd w /\ c_waiting (snd (fst w)) = false.
Hypothesis FAIR_CPU: often (fun i => cpu_moves (lb i) \/ exists u, cpu_asks (b i) u).
Hypothesis FAIR_ASK: forall u, often (fun i => cpu_asks (b i) u -> pending (b i) u).
Hypothesis FAIR_CLOCK: forall u, is_unit designs u -> often (fun i => pending (b i) u -> lb i = Clock u \/ cpu_moves (lb i)).
Hypothesis FAIR_BUS: forall u c, is_unit designs u -> often (fun i => wants (fsm_of asm (b i) u) <> Some c).

Lemma start_held u kd f: dunit_of designs u = Some (kd, f) -> exists w, b_dev (b O) u = existT _ kd w /\ (c_waiting (snd (fst w)) = true -> 0 <= c_held (snd (fst w))).
Proof. intros DU. destruct (START u kd f DU) as (w & WU & W0). exists w. split; [exact WU | congruence]. Qed.

(** A wrapper that waits has a count that is not negative. *)
Lemma held_ok u kd f: dunit_of designs u = Some (kd, f) -> forall i, exists w, b_dev (b i) u = existT _ kd w /\ (c_waiting (snd (fst w)) = true -> 0 <= c_held (snd (fst w))).
Proof. exact (held_all b tr lb pr STEP start_held u kd f). Qed.

(** The CPU does not wait for ever. *)
Lemma cpu_often i0: exists j, (i0 <= j)%nat /\ cpu_moves (lb j).
Proof. exact (cpu_often_held b tr lb pr n STEP REL start_held FAIR_CPU FAIR_ASK FAIR_CLOCK FAIR_BUS i0). Qed.

(** A unit of which the CPU reads BUSY for ever has clock cycles for ever. *)
Lemma busy_clock u i: (exists j, (i <= j)%nat /\ lb j = Clock u /\ ~ cycle_idle (b j) (lb j)) \/ exists m, forall j, (m <= j)%nat -> lb j <> Busy u.
Proof.
  destruct (classic (exists m, forall j, (m <= j)%nat -> lb j <> Busy u)) as [X|N1]; [right; exact X | left]. apply NNPP. intros N2.
  assert (BU: forall m, exists j, (m <= j)%nat /\ lb j = Busy u).
  { intros m. apply NNPP. intros X. apply N1. exists m. intros j LE E. apply X. eauto. }
  assert (ID: forall j, (i <= j)%nat -> lb j = Clock u -> cycle_idle (b j) (lb j)).
  { intros j LE E. apply NNPP. intros X. apply N2. eauto. }
  destruct (BU i) as (j1 & L1 & B1). pose proof (STEP j1) as S1. rewrite B1 in S1. destruct (proj1 (busy_answer _ _ _ _ _ S1)) as ([kd f] & DU).
  assert (ANSW: forall j w x, b_dev (b j) u = existT _ kd w -> c_reading (snd (fst w)) = true ->
            not_busy kd (wcycle kd x (with_mem kd w (b_pm (b j))))).
  { intros j w x WU RD. destruct (unit_state _ _ _ _ _ _ (REL j) DU WU) as (_ & _ & _ & RI & _). destruct (RI RD) as [W0 _].
    apply quiet_not_busy; cbn [UrsaBoard.wcycle step s_c cregs_next c_waiting c_reading]; unfold accept, latch; rewrite W0; [|reflexivity].
    change (c_reading (s_c _ (with_mem kd w (b_pm (b j))))) with (c_reading (snd (fst w))). rewrite RD, andb_false_r. reflexivity. }
  assert (STAY: forall k, (S j1 <= k)%nat -> forall w, b_dev (b k) u = existT _ kd w -> not_busy kd (with_mem kd w (b_pm (b k)))).
  { induction 1 as [|k LK IH]; intros w' WU'.
    - destruct (held_ok u kd f DU j1) as (w & WU & _). destruct (unit_step _ _ _ _ _ u kd w (STEP j1) WU) as [(_ & _ & X)|(x & E & _ & [(X & _)|[(_ & _ & RD)|(_ & _ & _ & q & j & v & AT & AC)]])]; [contradiction | congruence | |].
      + rewrite E in WU'. apply Eqdep.EqdepTheory.inj_pair2 in WU'. subst w'. exact (ANSW j1 w x WU RD).
      + exfalso. destruct (proj2 (busy_answer _ _ _ _ _ S1)) as (_ & _ & _ & _ & _ & rs & m & kk & bb & j' & ASK & _). pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC'. destruct ASK as (AT' & _).
        rewrite <- (sd_at_external_determ DT _ _ _ AT AT') in AC'. exact (read_or_write _ _ RW _ _ _ _ _ _ (some_design _ _ _ DU) AC AC').
    - destruct (held_ok u kd f DU k) as (w & WU & _). specialize (IH w WU).
      destruct (unit_step _ _ _ _ _ u kd w (STEP k) WU) as [(E & _)|(x & E & IO & [(LJ & NW & R & _ & OW)|[(_ & _ & RD)|(_ & _ & IA & q & j & v & AT & AC)]])]; rewrite E in WU'; apply Eqdep.EqdepTheory.inj_pair2 in WU'; subst w'.
      + exact IH.
      + assert (CE: ce_of kd (with_mem kd w (b_pm (b k))) = false).
        { destruct (ID k ltac:(lia) LJ) as (v & EV & CE). rewrite LJ in EV. injection EV as <-. rewrite WU in CE. exact CE. }
        exact (not_busy_cycle _ _ _ _ u kd f w x (REL k) (REL (S k)) DU WU E OW IO NW R CE IH).
      + exact (ANSW k w x WU RD).
      + assert (W0: c_waiting (snd (fst w)) = false).
        { destruct (unit_state _ _ _ _ _ _ (REL k) DU WU) as (_ & _ & _ & _ & [(_ & (_ & rs & m & kk & bb & j' & ASK))|(W0 & _)]); [exfalso | exact W0].
          pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC'. destruct ASK as (AT' & _).
          rewrite <- (sd_at_external_determ DT _ _ _ AT AT') in AC'. exact (read_or_write _ _ RW _ _ _ _ _ _ (some_design _ _ _ DU) AC AC'). }
        apply (quiet_not_busy kd (wcycle kd x (with_mem kd w (b_pm (b k))))); cbn [UrsaBoard.wcycle step s_c cregs_next c_waiting c_reading]; unfold accept, latch;
          change (c_waiting (s_c _ (with_mem kd w (b_pm (b k))))) with (c_waiting (snd (fst w))); rewrite W0, ?IA; reflexivity. }
  destruct (BU (S j1)) as (j2 & L2 & B2). pose proof (STEP j2) as S2. rewrite B2 in S2. destruct (held_ok u kd f DU j2) as (w & WU & _).
  exact (busy_not _ _ _ _ _ _ _ _ _ S2 (REL j2) DU WU (STAY j2 L2 w WU)).
Qed.

End ENDLESS.

End BOARD.

(** ** The steps of a run that count *)

Section PICK.

Variable P: nat -> Prop.
Hypothesis INF: forall i, exists j, (i <= j)%nat /\ P j.

Lemma first_from i: exists j, (i <= j)%nat /\ P j /\ forall k, (i <= k < j)%nat -> ~ P k.
Proof.
  destruct (INF i) as (j & LE & PJ). remember (j - i)%nat as d eqn:D. revert i LE D. induction d as [|d IH]; intros i LE D.
  - exists j. split; [exact LE|]. split; [exact PJ|]. intros k K. lia.
  - destruct (classic (P i)) as [PI|NP]; [exists i; split; [lia|]; split; [exact PI | intros; lia]|].
    destruct (IH (S i) ltac:(lia) ltac:(lia)) as (j2 & L2 & P2 & F). exists j2. split; [lia|]. split; [exact P2|].
    intros k K. destruct (Nat.eq_dec k i) as [->|]; [exact NP | apply F; lia].
Qed.

Definition next (i: nat) : nat := proj1_sig (constructive_indefinite_description _ (first_from i)).
Lemma next_ok i: (i <= next i)%nat /\ P (next i) /\ forall k, (i <= k < next i)%nat -> ~ P k.
Proof. unfold next. exact (proj2_sig (constructive_indefinite_description _ (first_from i))). Qed.

Fixpoint pick (k: nat) : nat := match k with O => next O | S k => next (S (pick k)) end.

Lemma pick_in k: P (pick k).
Proof. destruct k; apply next_ok. Qed.
Lemma pick_gap k j: (pick k < j < pick (S k))%nat -> ~ P j.
Proof. intros B. apply (next_ok (S (pick k))). cbn [pick] in B. lia. Qed.
Lemma pick_lt k: (pick k < pick (S k))%nat.
Proof. pose proof (proj1 (next_ok (S (pick k)))). cbn [pick]. lia. Qed.
Lemma pick_ge k: (k <= pick k)%nat.
Proof. induction k as [|k IH]; [lia|]. pose proof (pick_lt k). lia. Qed.
Lemma pick_all j: P j -> exists k, pick k = j.
Proof.
  intros PJ. assert (X: forall k, (j <= pick k)%nat -> exists k', pick k' = j); [|exact (X j (pick_ge j))].
  induction k as [|k IH]; intros LE.
  - exists O. destruct (Nat.eq_dec j (pick O)); [auto|]. exfalso. refine (proj2 (proj2 (next_ok O)) j _ PJ). cbn [pick] in *. lia.
  - destruct (Nat.le_gt_cases j (pick k)) as [L|G]; [auto|]. exists (S k). destruct (Nat.eq_dec j (pick (S k))); [auto|].
    exfalso. apply (pick_gap k j); [lia | exact PJ].
Qed.
Lemma pick_mono k k': (pick k <= pick k')%nat -> (k <= k')%nat.
Proof.
  intros LE. destruct (Nat.le_gt_cases k k') as [L|G]; [exact L|]. exfalso.
  assert (X: forall d, (pick k' < pick (S d + k'))%nat) by (induction d as [|d IH]; [apply pick_lt | pose proof (pick_lt (S d + k')); cbn [Nat.add] in *; lia]).
  specialize (X (k - k' - 1)%nat). replace (S (k - k' - 1) + k')%nat with k in X by lia. lia.
Qed.

(** What is said of the events of the steps that count is said of all. *)
Lemma pick_run tr beh: (forall j, ~ P j -> tr j = E0) -> is_run (fun k => tr (pick k)) beh -> is_run tr beh.
Proof.
  intros SIL.
  assert (GAP: forall m i, (forall j, (i <= j < i + m)%nat -> ~ P j) -> seg tr i m = E0).
  { induction m as [|m IH]; intros i G; [reflexivity|]. cbn [seg]. rewrite (SIL i) by (apply G; lia). apply IH. intros j B. apply G. lia. }
  assert (SEG: forall k, seg (fun k => tr (pick k)) O k = seg tr O (pick k)).
  { induction k as [|k IH].
    - cbn [seg]. symmetry. apply GAP. intros j B. apply (next_ok O). cbn [pick] in B. lia.
    - replace (S k) with (k + 1)%nat at 1 by lia. rewrite seg_app, IH. pose proof (pick_lt k).
      replace (pick (S k)) with (pick k + (1 + (pick (S k) - S (pick k))))%nat by lia. rewrite !seg_app. cbn [seg Nat.add]. rewrite E0_right.
      rewrite (GAP _ (pick k + 1)%nat) by (intros j B; apply (pick_gap k); lia). rewrite !E0_right. reflexivity. }
  destruct beh as [t r|t|T|t]; cbn; try contradiction.
  - intros (i & -> & Z). exists (pick i). split; [apply SEG|]. intros j LE. destruct (classic (P j)) as [PJ|NP]; [|auto].
    destruct (pick_all j PJ) as (k & <-). apply Z. exact (pick_mono _ _ LE).
  - intros [RE PF]. split.
    + intros i. destruct (RE i) as (j & LE & N). exists (pick j). split; [pose proof (pick_ge j); lia | exact N].
    + intros i. destruct (PF i) as (T' & ->). rewrite SEG. pose proof (pick_ge i). replace (pick i) with (i + (pick i - i))%nat by lia.
      rewrite seg_app, Eappinf_assoc. eauto.
Qed.

End PICK.

(** ** The words behind a run of the board *)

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
Notation brel := (brel base designs asm p1).
Notation facts := (facts base designs asm lib p1).
Hypothesis PORTS: forall h0, Closed.initial_state WS h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e.
Hypothesis FACTS: forall h0 t h, Closed.initial_state WS h0 -> star (Closed.step WS) tt h0 t h -> facts (pw h) (now asm h).

(** The run of [words] behind one of the board, as [UrsaBoard.shadow]; but a
    step of the board is one of [words] with the same label, or a cycle of a
    wrapper in which its unit has none. *)
Definition behind (l: label) (b: bstate asm) (t: trace) (w w': hist asm) : Prop := (w' = w /\ t = E0 /\ cycle_idle asm b l) \/ wstep l w t w'.

Fixpoint words_of (h: bhist asm) : option (hist asm) :=
  match h with
  | BStart _ b => shadow base designs asm lib p1 pw (BStart asm b)
  | BThen _ h l t b =>
      match words_of h with
      | Some w => choose (fun w' => behind l (bnow asm h) t w w' /\ brel (now asm w') b)
      | None => None
      end
  end.

Definition by_words : bstrategy asm := fun h => match words_of h with Some w => pw w | None => None end.
Notation B := (board base designs asm lib p1 hold by_words).
Notation run_step := (run_step base designs asm lib p1 hold by_words).

Lemma words_init h: Closed.initial_state B h -> exists w, words_of h = Some w /\ Closed.initial_state WS w /\ brel (now asm w) (bnow asm h).
Proof.
  intros I. pose proof (shadow_init base designs asm lib p1 hold pw PORTS h I) as X. destruct I as (b & -> & _). exact X.
Qed.

Lemma words_step l h t h' w: words_of h = Some w -> brel (now asm w) (bnow asm h) -> facts (pw w) (now asm w) -> run_step l h t h' ->
  exists w', words_of h' = Some w' /\ behind l (bnow asm h) t w w' /\ brel (now asm w') (bnow asm h').
Proof.
  intros SH BR FA ST. inv ST. cbn [bnow words_of]. rewrite SH.
  match goal with X: bstep _ _ _ _ _ _ _ _ _ _ _, PL: bplaced _ _ _ _ |- _ => unfold by_words in X; rewrite SH in X;
    pose proof (board_follows_step base designs asm lib p1 hold BOK ROK NOF NREP RW _ _ _ _ _ _ FA BR X PL) as F end.
  apply choose_some. destruct F as [(-> & ID & BR')|(n' & X & PL & BR')].
  - exists w. split; [left; auto | exact BR'].
  - exists (Then asm w l t n'). split; [right; constructor; assumption | exact BR'].
Qed.

Lemma behind_star l b t w w' wi t0: behind l b t w w' -> star (Closed.step WS) tt wi t0 w -> star (Closed.step WS) tt wi (t0 ** t) w'.
Proof.
  intros [(-> & -> & _)|S1] R; [rewrite E0_right; exact R|]. eapply star_right; [exact R | exists l; exact S1 | reflexivity].
Qed.

Theorem words_run h0 t h: star (Closed.step B) tt h0 t h -> forall w0 wi t0, words_of h0 = Some w0 -> brel (now asm w0) (bnow asm h0) ->
  Closed.initial_state WS wi -> star (Closed.step WS) tt wi t0 w0 ->
  exists w, words_of h = Some w /\ star (Closed.step WS) tt wi (t0 ** t) w /\ brel (now asm w) (bnow asm h).
Proof.
  induction 1 as [h|h1 t1 h2 t2 h3 t ST _ IH E]; intros w0 wi t0 SH BR IW RW0; [exists w0; rewrite E0_right; auto|].
  cbn in ST. inv ST. match goal with X: bstep _ _ _ _ _ _ _ _ _ _ _, PL: bplaced _ _ _ _ |- _ => pose proof (run_step_intro _ _ _ _ _ _ _ _ _ _ _ X PL) as ST end.
  destruct (words_step _ _ _ _ _ SH BR (FACTS _ _ _ IW RW0) ST) as (w1 & S1 & X & B1).
  destruct (IH w1 wi (t0 ** t1) S1 B1 IW (behind_star _ _ _ _ _ _ _ X RW0)) as (w & A & R & C). exists w. rewrite <- Eapp_assoc. auto.
Qed.

(** *** Infinite runs *)

Hypothesis HOLD: 0 < hold.
Variable src: Closed.semantics.
Hypothesis ENDLESS: forall (y: nat -> hist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state WS (y O) ->
  (forall i, wstep (lb i) (y i) (tr i) (y (S i))) -> fair_run lb -> exists beh, program_behaves src beh /\ is_run tr beh.

Theorem board_endless (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label):
  Closed.initial_state B (y O) -> (forall i, run_step (lb i) (y i) (tr i) (y (S i))) -> fair_board designs asm p1 y lb ->
  exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros IB ST FAIR. destruct (words_init _ IB) as (w0 & W0 & IW & B0).
  assert (ALL: forall i, exists w t, words_of (y i) = Some w /\ star (Closed.step WS) tt w0 t w /\ brel (now asm w) (bnow asm (y i))).
  { induction i as [|i (w & t & A & R & BR)]; [exists w0, E0; split; [exact W0 | split; [apply star_refl | exact B0]]|].
    destruct (words_step _ _ _ _ _ A BR (FACTS _ _ _ IW R) (ST i)) as (w' & A' & BH & BR'). exists w', (t ** tr i).
    split; [exact A'|]. split; [exact (behind_star _ _ _ _ _ _ _ BH R) | exact BR']. }
  set (w := fun i => match words_of (y i) with Some w => w | None => w0 end).
  assert (AT: forall i, words_of (y i) = Some (w i)) by (intros i; destruct (ALL i) as (x & _ & A & _); unfold w; rewrite A; reflexivity).
  assert (REL: forall i, brel (now asm (w i)) (bnow asm (y i))) by (intros i; destruct (ALL i) as (x & _ & A & _ & BR); rewrite AT in A; injection A as ->; exact BR).
  assert (REACH: forall i, exists t, star (Closed.step WS) tt w0 t (w i)) by (intros i; destruct (ALL i) as (x & t & A & R & _); rewrite AT in A; injection A as ->; eauto).
  assert (BH: forall i, behind (lb i) (bnow asm (y i)) (tr i) (w i) (w (S i))).
  { intros i. destruct (REACH i) as (t & R). destruct (words_step _ _ _ _ _ (AT i) (REL i) (FACTS _ _ _ IW R) (ST i)) as (w' & A & X & _). rewrite AT in A. injection A as ->. exact X. }
  assert (STB: forall i, bstep base designs asm lib p1 hold (by_words (y i)) (lb i) (bnow asm (y i)) (tr i) (bnow asm (y (S i)))).
  { intros i. pose proof (ST i) as X. inversion X as [h t b S1 PL E1 E2 E3]. cbn [bnow]. exact S1. }
  assert (ST0: forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b_dev asm (bnow asm (y O)) u = existT _ kd w /\ c_waiting (snd (fst w)) = false).
  { intros u kd f DU. destruct IB as (b & E & _ & _ & DEV & _). rewrite E. cbn [bnow]. destruct (DEV u kd f DU) as (x & E1 & (_ & _ & _ & WA & _)). exists x. split; [exact E1 | exact WA]. }
  destruct FAIR as [F1 F2 F3 F4].
  pose proof (cpu_often base designs asm lib p1 hold BOK ROK NOF HOLD (fun i => bnow asm (y i)) tr lb _ (fun i => now asm (w i)) STB REL ST0 F1 F2 F3 F4) as OFTEN.
  pose proof (busy_clock base designs asm lib p1 hold BOK ROK NOF RW HOLD (fun i => bnow asm (y i)) tr lb _ (fun i => now asm (w i)) STB REL ST0) as BUSY.
  set (P := fun i => wstep (lb i) (w i) (tr i) (w (S i))).
  assert (MOVE: forall i, cpu_moves (lb i) -> P i).
  { intros i M. destruct (BH i) as [(_ & _ & (u & E & _))|X]; [destruct (M u E) | exact X]. }
  assert (INF: forall i, exists j, (i <= j)%nat /\ P j) by (intros i; destruct (OFTEN i) as (j & LE & M); eauto).
  assert (IDLE: forall i, ~ P i -> w (S i) = w i /\ tr i = E0) by (intros i N; destruct (BH i) as [(A & A2 & _)|X]; [auto | destruct (N X)]).
  assert (STAY: forall m i, (forall j, (i <= j < i + m)%nat -> ~ P j) -> w (i + m)%nat = w i).
  { induction m as [|m IH]; intros i G; [f_equal; lia|]. replace (i + S m)%nat with (S (i + m)) by lia. rewrite (proj1 (IDLE (i + m)%nat (G (i + m)%nat ltac:(lia)))). apply IH. intros j J. apply G. lia. }
  set (g := pick P INF).
  assert (NXT: forall k, w (g (S k)) = w (S (g k))).
  { intros k. pose proof (pick_lt P INF k) as LT. fold g in LT. replace (g (S k)) with (S (g k) + (g (S k) - S (g k)))%nat by lia. apply STAY. intros j J. apply (pick_gap P INF k). fold g. lia. }
  destruct (ENDLESS (fun k => w (g k)) (fun k => tr (g k)) (fun k => lb (g k))) as (beh & BE & RU).
  - assert (E: w (g O) = w O).
    { change (g O) with (O + g O)%nat. apply STAY. intros j J. apply (next_ok P INF O). exact J. }
    rewrite E. pose proof (AT O) as A. rewrite W0 in A. injection A as <-. exact IW.
  - intros k. rewrite NXT. exact (pick_in P INF k).
  - split.
    + intros k. destruct (OFTEN (g k)) as (j & LE & M). destruct (pick_all P INF j (MOVE j M)) as (k' & E). fold g in E. exists k'. rewrite E.
      split; [apply (pick_mono P INF); fold g; lia | exact M].
    + intros u k. destruct (BUSY u (g k)) as [(j & LE & CK & NI)|(m & X)].
      * left. assert (PJ: P j) by (destruct (BH j) as [(_ & _ & C)|Y]; [destruct (NI C) | exact Y]). destruct (pick_all P INF j PJ) as (k' & E). fold g in E. exists k'. rewrite E.
        split; [apply (pick_mono P INF); fold g; lia | exact CK].
      * right. exists m. intros k' LE. apply X. pose proof (pick_ge P INF k'). fold g in H. lia.
  - exists beh. split; [exact BE|]. apply (pick_run P INF tr beh); [intros j N; exact (proj2 (IDLE j N)) | exact RU].
Qed.

End RUNS.

(** [UrsaBoard.words_facts], and the infinite runs of [words], for one
    strategy. *)
Theorem words_all_busy opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      (forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd)) /\
      (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) /\
      exists pi: strategy asm, let W := words base designs false asm lib p1 pi in
        (forall h0, Closed.initial_state W h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e) /\
        (forall h0 t h, Closed.initial_state W h0 -> star (Closed.step W) (Closed.globalenv W) h0 t h ->
           faithful_words src base designs false asm lib p1 pi t h /\ facts base designs asm lib p1 (pi h) (now asm h)) /\
        (forall (y: nat -> hist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state W (y O) ->
           (forall i, wstep base designs false asm lib p1 pi (lb i) (y i) (tr i) (y (S i))) -> fair_busy lb ->
           exists beh, program_behaves src beh /\ is_run tr beh).
Proof.
  intros PV T BOK. destruct (compiled_hosted (Some opts) p asm designs PV T BOK) as (p1 & P1 & HO).
  destruct (ursa_hardware (Some opts) p asm designs PV T BOK) as (p1' & P1' & FIN). rewrite P1 in P1'. injection P1' as <-.
  destruct (ursa_hardware_endless_busy (Some opts) p asm designs PV T BOK) as (p1' & P1' & INF). rewrite P1 in P1'. injection P1' as <-.
  exists p1. split; [exact P1|]. intros base lib src SAFE.
  pose proof (HO base lib SAFE) as HS. pose proof HS as [NREP RINJ WINJ RW ANSW READS STORES (HINV & I1 & I2 & I3 & I4 & I5)].
  split; [exact NREP|]. split; [exact RW|].
  specialize (FIN base lib SAFE). specialize (INF base lib SAFE). cbv zeta in FIN, INF. subst src. cbn [runs_free] in *.
  set (tick2 := spec_tick (Some opts) (units_of designs)) in *. set (ans2 := spec_answer (Some opts) (units_of designs)) in *.
  exists (from_hardware base designs false tick2 ans2 asm lib p1 HINV). cbv zeta. split; [|split].
  - intros h0 I u kd f e' DU PU.
    edestruct (stands_init base designs false tick2 ans2 asm lib p1) as (k0 & IK & S0); try eassumption.
    destruct S0 as (_ & (_ & EP & _) & HI). destruct (I3 _ HI) as (b & PR). destruct (PR _ _ _ DU) as (e & e2 & A & _ & X).
    rewrite EP, PU in A. pose proof (Eqdep.EqdepTheory.inj_pair2 _ _ _ _ _ A) as A2. subst e2. eauto.
  - intros h0 t h I ST.
    edestruct (stands_init base designs false tick2 ans2 asm lib p1) as (k0 & IK & S0); try eassumption.
    edestruct (stands_run base designs false tick2 ans2 asm lib p1) as (k & RK & SK); try eassumption.
    destruct (FIN _ _ _ IK RK) as [[A B _] _].
    assert (LAY: layout base (n_mem asm (now asm h))) by exact (proj2 (proj2 (proj1 (proj2 SK)))).
    split; [split; [exact A | | | |]|].
    + intros r F. apply B. eapply (stands_end base designs false tick2 ans2 asm lib p1); eassumption.
    + eapply (stands_on base designs false tick2 ans2 asm lib p1); eassumption.
    + apply clocks. exact LAY.
    + apply layout_realizes. exact LAY.
    + exact (stand_facts base designs asm lib p1 tick2 ans2 BOK HS HINV h k I3 I4 (I5 eq_refl) SK).
  - intros y tr lb I ST FAIR.
    edestruct (stands_forever base designs false tick2 ans2 asm lib p1) as (x & IX & SX); try eassumption.
    apply (INF x tr lb IX SX); [discriminate | exact FAIR].
Qed.

Theorem words_all opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      (forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd)) /\
      (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) /\
      exists pi: strategy asm, let W := words base designs false asm lib p1 pi in
        (forall h0, Closed.initial_state W h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e) /\
        (forall h0 t h, Closed.initial_state W h0 -> star (Closed.step W) (Closed.globalenv W) h0 t h ->
           faithful_words src base designs false asm lib p1 pi t h /\ facts base designs asm lib p1 (pi h) (now asm h)) /\
        (forall (y: nat -> hist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state W (y O) ->
           (forall i, wstep base designs false asm lib p1 pi (lb i) (y i) (tr i) (y (S i))) -> fair_run lb ->
           exists beh, program_behaves src beh /\ is_run tr beh).
Proof.
  intros PV T BOK. destruct (words_all_busy opts p asm designs PV T BOK) as (p1 & P1 & X). exists p1. split; [exact P1|]. intros base lib src SAFE.
  destruct (X base lib SAFE) as (NREP & RW & pi & A & B & C). split; [exact NREP|]. split; [exact RW|]. exists pi. split; [exact A|]. split; [exact B|].
  intros y tr lb I ST FAIR. exact (C y tr lb I ST (proj2 FAIR)).
Qed.

(** What [UrsaBoard.ursa_board_backed] says of a state, from the state of
    [words] behind it. *)
Lemma backed_faithful src base designs asm lib p1 hold (pi: bstrategy asm) t h pw w:
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) -> pi h = pw w ->
  faithful_words src base designs false asm lib p1 pw t w -> facts base designs asm lib p1 (pw w) (now asm w) -> brel base designs asm p1 (now asm w) (bnow asm h) ->
  faithful_board src base designs asm lib p1 hold pi t h.
Proof.
  intros RW PI [A E _ _ _] FW BR. constructor.
  - exact A.
  - intros r (rr & F1 & F2). apply E. exists rr. split; [exact F1|]. rewrite (proj1 BR). exact F2.
  - intros WIN. rewrite PI. destruct (board_cpu base designs asm lib p1 hold RW (pw w) _ _ FW BR WIN) as [C|[C|[C|C]]]; auto.
    right. right. right. exists (pw w), (now asm w). split; [exact (proj1 BR) | exact C].
  - intros u kd ww i IU WU CA AR S'. rewrite PI.
    destruct (board_clocks base designs asm lib p1 hold RW (pw w) _ _ u kd ww i FW BR IU WU CA AR) as (l & b' & S1 & _ & S2 & S3). eauto.
  - intros O. destruct BR as [_ [(_ & IM & _)|(u & kd & f & ww & e2 & e & rs & m & j & _ & _ & _ & _ & AT & _ & _ & _ & PH)]]; [exact IM|].
    unfold b_mem. rewrite (at_mem asm _ _ _ AT). inversion PH; try congruence; assumption.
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
Variable pi: bstrategy asm.
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Notation B := (board base designs asm lib p1 hold pi).
Notation L := (Asm.semantics asm (Genv.symboltbl (erased p1))).
Notation run_step := (run_step base designs asm lib p1 hold pi).
Notation bnow := (bnow asm).
Notation cpu_asks := (cpu_asks designs asm p1).
Notation pending := (pending asm).
Hypothesis SOUND: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
  faithful_board src base designs asm lib p1 hold pi t h /\ backed base designs asm lib p1 pi h.

(** The registers that the program uses are in the wrappers' window. *)
Definition in_window (h: bhist asm) : Prop := forall q u j o, Smallstep.at_external L (b_cpu asm (bnow h)) q -> access p1 q u j o -> window (Int.unsigned j).

(** The run can end here: the program has ended, or needs a block for which
    there is no room. *)
Definition stops (h: bhist asm) : Prop :=
  (exists i, bfinal asm p1 (bnow h) i) \/ exists a n, fst n = b_cpu asm (bnow h) /\ no_space base designs false asm lib p1 a n.

(** A step of a run in which nothing has to wait: the CPU goes on, or the
    wrapper that it waits for has a clock cycle, in which the buses do what
    is wanted. *)
Definition eager (b: bstate asm) (l: label) (b': bstate asm) : Prop :=
  (cpu_moves l \/ exists u, cpu_asks b u) /\
  forall u, is_unit designs u ->
    (cpu_asks b u -> ~ pending b u -> pending b' u) /\
    (pending b u -> l = Clock u \/ cpu_moves l) /\
    (forall c, wants (fsm_of asm b u) = Some c -> wants (fsm_of asm b' u) <> Some c).

(** Such steps make a fair run. *)
Lemma eager_fair (y: nat -> bhist asm) (lb: nat -> label): (forall i, eager (bnow (y i)) (lb i) (bnow (y (S i)))) -> fair_board designs asm p1 y lb.
Proof.
  intros ALL. split.
  - intros i. exists i. split; [lia|]. exact (proj1 (ALL i)).
  - intros u i. destruct (classic (cpu_asks (bnow (y i)) u -> pending (bnow (y i)) u)) as [X|X]; [exists i; split; [lia | exact X]|].
    apply imply_to_and in X as [A NP]. exists (S i). split; [lia|]. intros _. exact (proj1 (proj2 (ALL i) u (proj1 A)) A NP).
  - intros u IU i. exists i. split; [lia|]. exact (proj1 (proj2 (proj2 (ALL i) u IU))).
  - intros u c IU i. destruct (classic (wants (fsm_of asm (bnow (y i)) u) = Some c)) as [X|X]; [|exists i; split; [lia | exact X]].
    exists (S i). split; [lia|]. exact (proj2 (proj2 (proj2 (ALL i) u IU)) c X).
Qed.

Lemma same_support_placed m m': Mem.support m' = Mem.support m -> placed base m m'.
Proof.
  intros E. assert (X: forall b o, live m' b o -> Mem.valid_block m b) by (intros b o LV; apply Mem.perm_valid_block in LV; unfold Mem.valid_block in *; rewrite <- E; exact LV).
  constructor; [intros b o N LV; destruct (N (X _ _ LV)) | intros b1 o1 b2 o2 N _ LV; destruct (N (X _ _ LV))].
Qed.

Lemma asked_placed a l b b' rs m kk bb u j: designs <> nil -> (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  bstep base designs asm lib p1 hold a l b E0 b' -> asks asm p1 (b_cpu asm b) rs m kk bb u j -> bplaced base asm b b'.
Proof.
  intros NE RW ST ASK. pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC. destruct ASK as (AT & _). pose proof (Asm.semantics_determinate asm (Genv.symboltbl (erased p1))) as DT.
  unfold bplaced, b_mem. inv ST; cbn [b_cpu] in *.
  - exfalso. eapply (sd_at_external_nostep DT); eauto.
  - exfalso. match goal with A: Smallstep.at_external _ _ q, N: ~ mmio_asm _ q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N (access_mmio _ _ _ _ _ AC)) end.
  - apply placed_refl.
  - match goal with A: asks _ _ _ _ _ _ _ _ _, F: Smallstep.after_external _ _ _ _ |- _ => destruct A as (A & _); destruct (ext_mem asm p1 _ _ _ _ A F) as [M1 M2]; rewrite M1, M2 end. cbn [snd].
    match goal with C: cpu_sees _ _ _ _ _ |- _ => unfold cpu_sees in C; destruct o as [[[ch za] zd]|]; [destruct C as (bl & ofs & _ & _ & MS) | subst; apply placed_refl] end.
    apply same_support_placed. exact (Mem.support_store _ _ _ _ _ _ MS).
  - exfalso. match goal with A: Smallstep.at_external _ _ (?rs1, ?m1), F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: ?rs1 Asm.PC = _, E: asm_args (mmio_write_sig ?k) ?rs1 ?m1 = _ |- _ =>
      pose proof (access_write p1 _ _ _ _ _ _ _ F P E) as AC2; pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ end. injection EQ as -> ->.
    exact (read_or_write _ _ RW _ _ _ _ _ _ NE AC2 AC).
Qed.

Lemma dev_there n b u kd f: brel base designs asm p1 n b -> dunit_of designs u = Some (kd, f) -> exists w, b_dev asm b u = existT _ kd w.
Proof.
  intros [_ [(_ & _ & _ & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & _ & _ & _ & _ & _ & OT & _)]] DU.
  - destruct (Q u kd f I DU) as (w & _ & _ & A & _). eauto.
  - destruct (Int.eq_dec u u0) as [->|NE]; [rewrite DU in D0; injection D0 as <- <-; eauto | destruct (OT u kd f NE DU) as (w & _ & _ & A & _); eauto].
Qed.

(** The inputs of a cycle in which the buses do all that is wanted. *)
Definition all_given (j: Z) : inputs := mkinputs true true true true true false 0 0 true j.

Lemma eager_step h0 t h: Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h -> in_window h -> ~ stops h ->
  exists l t' h', run_step l h t' h' /\ eager (bnow h) l (bnow h').
Proof.
  intros I ST WIN NS. destruct (SOUND _ _ _ I ST) as [FB (RW & n & FA & BR)].
  assert (ON: forall u, is_unit designs u -> pending (bnow h) u \/ (exists c, wants (fsm_of asm (bnow h) u) = Some c) -> pending (bnow h) u /\ cpu_asks (bnow h) u).
  { intros u [[kd f] DU] X. destruct (dev_there _ _ _ _ _ BR DU) as (w & WU). destruct (unit_state base designs asm p1 BOK ROK NOF _ _ _ _ _ _ BR DU WU) as (_ & _ & _ & _ & [Y|(W0 & R0 & F0)]); [exact Y | exfalso].
    unfold UrsaBoardEndless.pending, side_of, fsm_of in X. rewrite WU in X. destruct X as [[X|X]|(c & X)].
    - exact (diff_true_false (eq_trans (eq_sym X) W0)).
    - exact (diff_true_false (eq_trans (eq_sym X) R0)).
    - exact (wants_busy _ _ X F0). }
  destruct (classic (exists u, cpu_asks (bnow h) u)) as [(u & ASK)|NA].
  - pose proof ASK as (IU & rs & m & kk & bb & j & AS). pose proof IU as [[kd f] DU]. destruct (dev_there _ _ _ _ _ BR DU) as (w & WU).
    assert (WJ: window (Int.unsigned j)) by (eapply WIN; [exact (proj1 AS) | exact (asks_access _ _ _ _ _ _ _ _ _ AS)]).
    destruct (board_clocks base designs asm lib p1 hold RW (pi h) n (bnow h) u kd w (all_given (Int.unsigned j)) FA BR IU WU) as (l & b' & S1 & LB & D' & _).
    { split; [unfold window; cbn; lia|]. split; [exact WJ | reflexivity]. }
    { intros _ _. exists rs, m, kk, bb, j. auto. }
    pose proof (asked_placed _ _ _ _ _ _ _ _ _ _ (some_design _ _ _ DU) RW S1 AS) as PL.
    exists l, E0, (BThen asm h l E0 b'). split; [constructor; assumption|]. cbn [UrsaBoard.bnow]. split; [right; exists u; exact ASK|].
    assert (ONE: forall v, cpu_asks (bnow h) v -> v = u) by (intros v (_ & rs' & m' & kk' & bb' & j' & AS'); exact (asks_one asm p1 _ _ _ _ _ _ _ _ _ _ _ _ _ AS' AS)).
    set (S0 := with_mem kd w (b_pm asm (bnow h))) in *.
    destruct (unit_state base designs asm p1 BOK ROK NOF _ _ _ _ _ _ BR DU WU) as (WI & _). fold S0 in WI.
    intros v IV. split; [|split].
    + intros AV NP. rewrite (ONE v AV) in *. left. unfold side_of. rewrite D'. unfold UrsaBoardEndless.pending, side_of in NP. rewrite WU in NP. cbn [projT2] in NP.
      destruct (c_waiting (snd (fst w))) eqn:W0; [destruct (NP (or_introl W0))|]. destruct (c_reading (snd (fst w))) eqn:R0; [destruct (NP (or_intror R0))|].
      exact (taken _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (all_given (Int.unsigned j)) S0 eq_refl W0 R0).
    + intros PV. rewrite (ONE v (proj2 (ON v IV (or_introl PV)))). destruct LB as [LB|(j' & bits & LB)]; [left; exact LB | right; rewrite LB; apply label_moves].
    + intros c WC. pose proof (ONE v (proj2 (ON v IV (or_intror (ex_intro _ c WC))))) as ->. unfold fsm_of in *. rewrite D'. rewrite WU in WC.
      exact (served _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (all_given (Int.unsigned j)) S0 c WI WC ltac:(destruct c; reflexivity)).
  - destruct (fb_cpu _ _ _ _ _ _ _ _ _ _ FB) as [F|[(t' & b' & S1 & PL)|[(rs & m & kk & bb & u & j & AS & IU)|(a & n' & E & N)]]].
    + intros q u j v AT AC. eapply WIN; eauto.
    + destruct NS. left. exact F.
    + exists Cpu, t', (BThen asm h Cpu t' b'). split; [constructor; assumption|]. cbn [UrsaBoard.bnow]. split; [left; intros v; discriminate|].
      intros v IV. split; [|split].
      * intros AV. destruct NA. eauto.
      * intros PV. destruct NA. exists v. apply (ON v IV). auto.
      * intros c WC. destruct NA. exists v. apply (ON v IV). eauto.
    + destruct NA. exists u. split; [exact IU | eauto 8].
    + destruct NS. right. eauto.
Qed.

(** From any state of a run, there is a run to where it can end, or an
    infinite one that is fair. *)
Theorem fair_run_exists h0 t0 h1: Closed.initial_state B h0 -> star (Closed.step B) tt h0 t0 h1 ->
  (forall t h, star (Closed.step B) tt h1 t h -> in_window h) ->
  (exists t h, star (Closed.step B) tt h1 t h /\ stops h) \/
  exists (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label),
    y O = h1 /\ (forall i, run_step (lb i) (y i) (tr i) (y (S i))) /\ fair_board designs asm p1 y lb.
Proof.
  intros I R0 WIN. destruct (classic (exists t h, star (Closed.step B) tt h1 t h /\ stops h)) as [X|N]; [left; exact X | right].
  set (Q := fun h => exists t, star (Closed.step B) tt h1 t h).
  assert (NEXT: forall h, Q h -> exists x: label * trace * bhist asm, let (lt, h') := x in run_step (fst lt) h (snd lt) h' /\ eager (bnow h) (fst lt) (bnow h') /\ Q h').
  { intros h (t & R). destruct (eager_step h0 (t0 ** t) h I (star_trans R0 R eq_refl) (WIN _ _ R)) as (l & t' & h' & S1 & E); [intros X; apply N; eauto|].
    exists (l, t', h'). split; [exact S1|]. split; [exact E|]. exists (t ** t'). eapply star_right; [exact R | | reflexivity]. inv S1. econstructor; eassumption. }
  set (nx := fun s: {h | Q h} => constructive_indefinite_description _ (NEXT (proj1_sig s) (proj2_sig s))).
  assert (NQ: forall s, Q (snd (proj1_sig (nx s)))) by (intros s; destruct (nx s) as [[[l t] h'] (A & B0 & C)]; exact C).
  set (ys := fix f i := match i with O => exist Q h1 (ex_intro _ E0 (star_refl _ _ _)) | S i => exist Q _ (NQ (f i)) end).
  exists (fun i => proj1_sig (ys i)), (fun i => snd (fst (proj1_sig (nx (ys i))))), (fun i => fst (fst (proj1_sig (nx (ys i))))).
  assert (ALL: forall i, let l := fst (fst (proj1_sig (nx (ys i)))) in run_step l (proj1_sig (ys i)) (snd (fst (proj1_sig (nx (ys i))))) (proj1_sig (ys (S i))) /\ eager (bnow (proj1_sig (ys i))) l (bnow (proj1_sig (ys (S i))))).
  { intros i. change (proj1_sig (ys (S i))) with (snd (proj1_sig (nx (ys i)))). destruct (nx (ys i)) as [[[l t] h'] (A & B0 & C)]. exact (conj A B0). }
  split; [reflexivity|]. split; [intros i; exact (proj1 (ALL i))|]. exact (eager_fair _ _ (fun i => proj2 (ALL i))).
Qed.

(** Of the memory's bus: it is fair if it says often enough, in a clock cycle
    of the wrapper that wants something, that it does it ([gives]: the ready
    and valid signals).  [x]: whose cycles the steps are, and the inputs. *)
Theorem fair_signals (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label) (x: nat -> option (int * inputs)) t0 h0:
  Closed.initial_state B h0 -> star (Closed.step B) tt h0 t0 (y O) ->
  (forall i, run_step (lb i) (y i) (tr i) (y (S i))) ->
  (forall i, bstep_in base designs asm lib p1 hold (pi (y i)) (x i) (lb i) (bnow (y i)) (tr i) (bnow (y (S i)))) ->
  (forall u c, is_unit designs u -> often (fun i => wants (fsm_of asm (bnow (y i)) u) = Some c -> exists ins, x i = Some (u, ins) /\ gives c ins = true)) ->
  forall u c, is_unit designs u -> often (fun i => wants (fsm_of asm (bnow (y i)) u) <> Some c).
Proof.
  intros I R0 ST SI G u c IU i. destruct (G u c IU i) as (j & LE & X).
  destruct (classic (wants (fsm_of asm (bnow (y j)) u) = Some c)) as [WC|N]; [|exists j; auto]. destruct (X WC) as (ins & XJ & GV).
  exists (S j). split; [lia|]. intros WC'.
  assert (R: exists t, star (Closed.step B) tt h0 t (y j)).
  { clear - R0 ST. induction j as [|j (t & IH)]; [eauto|]. exists (t ** tr j). eapply star_right; [exact IH | | reflexivity]. pose proof (ST j) as S1. inv S1. econstructor; eassumption. }
  destruct R as (t & R). destruct (SOUND _ _ _ I R) as [_ (RW & n & FA & BR)]. pose proof IU as [[kd f] DU].
  destruct (dev_there _ _ _ _ _ BR DU) as (w & WU). destruct (unit_state base designs asm p1 BOK ROK NOF _ _ _ _ _ _ BR DU WU) as (WI & _).
  pose proof (SI j) as S1. rewrite XJ in S1.
  assert (D: b_dev asm (bnow (y (S j))) u = existT _ kd (parts_of kd (wcycle hold kd ins (with_mem kd w (b_pm asm (bnow (y j))))))).
  { clear - S1 WU. inv S1; cbn [b_dev b_pm] in *; rewrite bupd_same; match goal with P: mkb _ _ ?W1 _ _ = bnow _, E: ?W1 u = _ |- _ => rewrite <- P in WU; cbn [b_dev] in WU; rewrite WU in E end;
      match goal with E: existT _ kd w = existT _ _ _ |- _ => pose proof (f_equal (@projT1 _ _) E) as EK; cbn [projT1] in EK; subst; apply Eqdep.EqdepTheory.inj_pair2 in E; subst end; reflexivity. }
  unfold fsm_of in WC, WC'. rewrite WU in WC. rewrite D in WC'.
  exact (served _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold ins (with_mem kd w (b_pm asm (bnow (y j)))) c WI WC GV WC').
Qed.

End EXIST.

(** ** The theorems *)

(** What [ursa_board_runs] says, and the state of [words] behind each state
    of a finite run ([UrsaBoard.backed]). *)
Theorem ursa_board_runs_backed opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board src base designs asm lib p1 hold pi t h /\ backed base designs asm lib p1 pi h) /\
        (forall (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_board designs asm p1 y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> in_window asm p1 h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ stops base designs asm lib p1 h) \/
           exists (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) /\ fair_board designs asm p1 y lb) /\
        secret_free hold (mksystem base designs asm lib p1 pi) (mksystem base designs asm lib p1 pi).
Proof.
  intros PV T OKS.
  assert (BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true) by (intros kd f IN; exact (proj1 (OKS _ _ IN))).
  assert (ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true) by (intros kd f IN; exact (proj1 (proj2 (OKS _ _ IN)))).
  assert (NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true) by (intros kd f IN; exact (proj2 (proj2 (OKS _ _ IN)))).
  destruct (words_all opts p asm designs PV T BOK) as (p1 & P1 & X). exists p1. split; [exact P1|]. intros base lib hold src SAFE HOLD.
  destruct (X base lib SAFE) as (NREP & RW & pw & PORTS & FA & INF). cbv zeta in PORTS, FA, INF.
  exists (by_words base designs asm lib p1 pw). intros B.
  assert (FC: forall w0 t0 w, Closed.initial_state (words base designs false asm lib p1 pw) w0 -> star (Closed.step (words base designs false asm lib p1 pw)) tt w0 t0 w ->
            facts base designs asm lib p1 (pw w) (now asm w)) by (intros w0 t0 w I0 S0; exact (proj2 (FA _ _ _ I0 S0))).
  assert (FIN: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
            faithful_board src base designs asm lib p1 hold (by_words base designs asm lib p1 pw) t h /\ backed base designs asm lib p1 (by_words base designs asm lib p1 pw) h).
  { intros h0 t h I ST.
    destruct (words_init base designs asm lib p1 hold pw PORTS h0 I) as (w0 & S0 & IW & B0).
    destruct (words_run base designs asm lib p1 hold BOK ROK NOF NREP RW pw FC h0 t h ST w0 w0 E0 S0 B0 IW (star_refl _ _ _)) as (w & SH & RW1 & BR).
    destruct (FA _ _ _ IW RW1) as [FW FT]. change (E0 ** t) with t in *.
    assert (PI: by_words base designs asm lib p1 pw h = pw w) by (unfold by_words; rewrite SH; reflexivity).
    split; [apply (backed_faithful src base designs asm lib p1 hold _ t h pw w RW PI FW FT BR) | split; [exact RW | exists (now asm w); rewrite PI; auto]]. }
  split; [exact FIN|]. split; [|split].
  - exact (board_endless base designs asm lib p1 hold BOK ROK NOF NREP RW pw PORTS FC HOLD src INF).
  - intros h0 I WIN. exact (fair_run_exists src base designs asm lib p1 hold _ BOK ROK NOF FIN h0 E0 h0 I (star_refl _ _ _) WIN).
  - assert (SO: sound hold (mksystem base designs asm lib p1 (by_words base designs asm lib p1 pw))).
    { split; [|exact OKS]. intros h (h0 & t & I & ST). exact (proj2 (FIN h0 t h I ST)). }
    exact (boards_secret_free _ _ _ SO SO).
Qed.

(** One strategy for all: finite runs ([ursa_board]); infinite runs that are
    fair; there are such runs, if the program does not end; and constant
    time ([ursa_board_ct]). *)
Theorem ursa_board_runs opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board src base designs asm lib p1 hold pi t h) /\
        (forall (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_board designs asm p1 y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> in_window asm p1 h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ stops base designs asm lib p1 h) \/
           exists (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) /\ fair_board designs asm p1 y lb) /\
        secret_free hold (mksystem base designs asm lib p1 pi) (mksystem base designs asm lib p1 pi).
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & FIN & Y). exists pi. split; [|exact Y].
  intros h0 t h I ST. exact (proj1 (FIN h0 t h I ST)).
Qed.

(** What a fair infinite run of the board does, the source does: the same
    events for ever, or the same last event and then none, for ever. *)
Theorem ursa_board_endless opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        forall (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
          (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> fair_board designs asm p1 y lb ->
          exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros PV T OKS. destruct (ursa_board_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & _ & Y & _). exists pi. exact Y.
Qed.

(** So if the source always ends, the board does not run for ever: a program
    does not hang in its hardware. *)
Corollary ursa_board_ends opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> exists t r, beh = Terminates t r) -> 0 < hold ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        (forall (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_board designs asm p1 y lb) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> in_window asm p1 h) ->
           exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ stops base designs asm lib p1 h).
Proof.
  intros PV T OKS. destruct (ursa_board_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src ENDS HOLD. destruct (X base lib hold) as (pi & _ & Y & Z & _); [intros beh BE; destruct (ENDS beh BE) as (t & r & ->); exact I | exact HOLD|].
  exists pi. intros B.
  assert (NO: forall (y: nat -> bhist asm) tr lb, Closed.initial_state B (y O) -> (forall i, run_step base designs asm lib p1 hold pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_board designs asm p1 y lb).
  { intros y tr lb IY ST FAIR. destruct (Y y tr lb IY ST FAIR) as (beh & BE & RU). destruct (ENDS beh BE) as (t & r & ->). exact RU. }
  split; [exact NO|]. intros h0 IH WIN. destruct (Z h0 IH WIN) as [E|(y & tr & lb & Y0 & ST & FAIR)]; [exact E | exfalso]. subst h0. exact (NO y tr lb IH ST FAIR).
Qed.

End ORDER.
