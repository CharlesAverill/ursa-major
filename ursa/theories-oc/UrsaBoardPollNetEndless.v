(** * Ursa Major: the board of netlists with pollers does not wait for ever

    [UrsaBoardPollNet.ursa_board_polling_net] is about finite runs, and
    [UrsaBoardPollEndless.ursa_polling_runs] about the infinite ones of state
    machines.  Here are the infinite runs of the board with three netlists for
    each unit ([ursa_polling_net_runs]): if they are fair ([fair_poll_net]),
    what they do is a behavior of the source; and there are such runs.

    Fair says something about the surroundings only: the processor makes
    steps; while it wants a register of a unit, its side of the bus offers
    the read again and again, in no particular cycle, and takes the answers;
    the memory's bus does what the wrapper wants.  That the poller hears the
    read, and that the CPU sees the unit's answer, follows
    ([asked_is_heard]). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject Extends Ext Eventsrel.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require UrsaXtick.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Import UrsaFrontOC UrsaBackOC UrsaSplitFastproof UrsaFastEnd.
Require Asm Asmrel Clight RTLtyping UrsaStubspecPro.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical ClassicalEpsilon.
Require Import UrsaNetlist UrsaWords.
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts.
Require Import UrsaBoard UrsaBoardPoll UrsaOneReq UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaPoller UrsaBoardNet.
Import ListNotations.
Local Open Scope Z_scope.
Require Import UrsaBoardCT UrsaAdapterLive UrsaBoardEndless UrsaBoardPollEndless UrsaBoardPollNet UrsaBoardNetEndless.

Section ORDER.
Context {ORD: load_order}.

(** ** What the registers of a wrapper and its poller say *)

Section UNIT.

Variable hold: Z.
Variable kd: kdesign.
Variable single: bool.
Notation polldev := (polldev hold kd single).
Notation reg w r := (reg_of (wrap (load_codes kd) (kd_stores kd) hold true true single) (snd (fst (fst (w: polldev)))) r).

(** The poller reads the status for the CPU; the CPU has not taken an answer. *)
Definition net_on (w: polldev) : bool := on (reg_of poller_design (snd w) (rg G_on)).
Definition net_av (w: polldev) : bool := on (reg_of poller_design (snd w) (rg G_av)).
(** The wrapper has an answer; and one that the poller waits for. *)
Definition net_rv (w: polldev) : bool := s_rvalid hold kd single (fst w).
Definition net_ready (w: polldev) : bool := net_on w && net_rv w && negb (Z.eqb (s_rdata hold kd single (fst w)) st_busy).
(** The wrapper has accepted a read; it answers it. *)
Definition net_wait (w: polldev) : bool := on (reg w (rg R_waiting)).
Definition net_read (w: polldev) : bool := on (reg w (rg R_reading)).

Lemma poll_regs g e: poll_holds g e -> on (reg_of poller_design e (rg G_on)) = g_on g /\ on (reg_of poller_design e (rg G_av)) = g_av g.
Proof. intros (st & K & A & B & _). rewrite !(reg_krel _ st) by (exact K || reflexivity). rewrite A, B, !on_b2z. auto. Qed.

Lemma side_regs w S f: stands hold kd single (fst w) S f -> net_wait w = c_waiting (s_c _ S) /\ net_read w = c_reading (s_c _ S).
Proof.
  intros [_ _ H _ _]. destruct (held_krel hold kd single _ _ _ H) as (st & K & _ & CR & _). unfold net_wait, net_read.
  rewrite !(reg_krel _ st) by (exact K || reflexivity || (apply mapped_rg; rewrite !in_app_iff; cbn [In]; tauto)).
  rewrite (cr_waiting _ _ _ CR), (cr_reading _ _ _ CR), !on_b2z. auto.
Qed.

(** They are those of the state machines. *)
Lemma views w p g S f: stands hold kd single (fst w) S f -> poller_is hold kd single w p g S ->
  net_on w = p_on p /\ net_ready w = p_ready p /\ net_av w = g_av g /\ net_rv w = f_rvalid f.
Proof.
  intros ST [H ON LK _]. destruct (poll_regs _ _ H) as [A B]. destruct (shown_ok hold kd single _ _ _ ST) as (_ & R & _).
  unfold net_ready, net_rv. unfold net_on in *. unfold net_av. rewrite A, B, ON. split; [reflexivity|]. split; [|auto]. unfold p_ready. rewrite ON.
  destruct (g_on g); [|reflexivity]. destruct (LK ON) as [F V]. rewrite F. destruct (s_rvalid hold kd single (fst w)); [|reflexivity]. rewrite V by exact F. reflexivity.
Qed.

Hypothesis OK: bus_ok kd = true.
Hypothesis ROK: reqs_ok kd = true.
Hypothesis NF: no_fpu kd = true.
Hypothesis WOK: wrap_ok (load_codes kd) (kd_stores kd) hold true true single = true.
Hypothesis SOK: single = true -> single_ok kd = true.

(** The wrapper has nothing to do, and no answer is left. *)
Definition idle_side (w: polldev) : Prop := net_rv w = false /\ net_wait w = false /\ net_read w = false.

(** A clock cycle.  [b]: the poller hears a read of the status. *)
Lemma net_tick x w S f p g f': fits_bus x -> stands hold kd single (fst w) S f -> poller_is hold kd single w p g S ->
  let w' := fst (poll_net_cycle hold kd single x w (s_m _ S)) in
  stands hold kd single (fst w') (wcycle hold kd (in_of (wrapper_gets hold kd single x w (s_m _ S)) f) S) f' ->
  f' = front_next (wr _ (in_of (wrapper_gets hold kd single x w (s_m _ S)) f) S) (c_reading (s_c _ S)) (pins_of kd (wrapper_gets hold kd single x w (s_m _ S)) (fst (fst (fst w)))) f ->
  exists b,
    net_on w' = (if net_on w then negb (net_ready w && b) else b) /\
    net_av w' = b && net_on w || net_av w && negb (x_rready x) /\
    (net_on w = false -> net_rv w' = net_read w || net_rv w && negb (x_rready x)) /\
    (net_read w' = true -> net_wait w = true) /\
    (x_arvalid x = true -> x_aridx x = 1 -> net_av w = false -> net_ready w = true \/ net_on w = false /\ idle_side w -> b = true) /\
    (x_arvalid x = true -> x_aridx x <> 1 -> net_av w = false -> net_on w = false -> idle_side w -> net_wait w' = true).
Proof.
  intros FB ST PI w' ST' ->. exists (g_polled (poll_pins hold kd single x (fst w) (s_m _ S)) g).
  set (q := poll_pins hold kd single x (fst w) (s_m _ S)) in *. set (x' := wrapper_gets hold kd single x w (s_m _ S)) in *.
  pose proof (poller_next hold kd single OK ROK NF WOK SOK x w S f p g FB ST PI ST') as PN. fold q w' in PN.
  destruct (poll_regs _ _ (pi_holds _ _ _ _ _ _ _ PN)) as [N1 N2]. destruct (poll_regs _ _ (pi_holds _ _ _ _ _ _ _ PI)) as [A1 A2].
  destruct (views w p g S f ST PI) as (V1 & V2 & V3 & V4). destruct (side_regs w S f ST) as [W1 W2]. destruct (side_regs w' _ _ ST') as [W1' W2'].
  destruct (shown_ok hold kd single _ _ _ ST') as (_ & R' & _). destruct (q_wrapper hold kd single OK ROK NF WOK SOK x w S f p g FB ST PI) as (Q1 & Q2 & Q3). fold q in Q1, Q2, Q3.
  assert (RY: p_ready p = g_ready q g) by (eapply ready_is; eassumption). rewrite <- V2 in RY.
  assert (GX: x' = via (fun j => nth j (g_out q g) 0) x) by (eapply gets_ok; eassumption).
  assert (ON: net_on w = g_on g) by exact A1. rewrite <- V3, <- ON in *.
  assert (QX: q_arvalid q = x_arvalid x /\ q_aridx q = x_aridx x /\ q_rready q = x_rready x) by (split; [reflexivity | split; reflexivity]). destruct QX as (X1 & X2 & X3).
  split; [change (net_on w') with (on (reg_of poller_design (snd w') (rg G_on))); rewrite N1; cbn [g_next g_on]; rewrite <- ON, <- RY; reflexivity|].
  split; [change (net_av w') with (on (reg_of poller_design (snd w') (rg G_av))); rewrite N2; cbn [g_next g_av]; unfold g_taken; rewrite <- ON, <- V3, X3; reflexivity|].
  split; [|split; [|split]].
  - intros O. unfold net_rv at 1. rewrite R'. cbn [front_next f_rvalid pins_of p_rready]. rewrite W2, V4, GX. cbn [via x_rready nth g_out]. rewrite on_b2z. unfold c_rready. rewrite <- ON, O, X3. reflexivity.
  - rewrite W2', W1. cbn [step wcycle s_c cregs_next c_reading]. unfold latch. intros E. apply andb_prop in E as [E _]. exact E.
  - intros AV IX NA C. unfold g_polled, g_reads, g_go, g_status. rewrite <- RY, <- V3, <- ON, X1, X2, AV, IX, NA. cbn [Z.eqb negb andb orb].
    destruct C as [C|(C & I1 & I2 & I3)].
    + rewrite C. assert (O: net_on w = true) by (unfold net_ready in C; destruct (net_on w); [reflexivity | discriminate C]). rewrite O. reflexivity.
    + rewrite C, Q1, Q3, <- V4, <- W1, <- W2, I1, I2, I3. reflexivity.
  - intros AV IX NA O (I1 & I2 & I3). rewrite W1'. apply (taken _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold (in_of x' f) S); [|congruence | congruence].
    cbn [in_of i_ar]. rewrite GX. cbn [via x_arvalid nth g_out]. rewrite on_b2z. unfold c_arvalid, g_status. rewrite <- V3, <- ON, X1, X2, AV, NA, O, <- V4, I1. apply Z.eqb_neq in IX. rewrite IX. reflexivity.
Qed.

End UNIT.

(** ** Fair runs *)

(** A step of a run ([pnhstep]), with its label. *)
Unset Elimination Schemes.
Inductive poll_net_run_step base designs asm lib p1 hold single (pi: pnhist asm hold single -> prov) (l: label) : pnhist asm hold single -> trace -> pnhist asm hold single -> Prop :=
  | poll_net_run_step_intro h t b: poll_net_step base designs asm lib p1 hold single (pi h) l (pnow _ _ _ h) t b -> poll_net_placed base asm hold single (pnow _ _ _ h) b ->
      poll_net_run_step base designs asm lib p1 hold single pi l h t (PThen _ _ _ h l t b).
Set Elimination Schemes.

Section FAIR.

Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Notation pbstate := (pbstate asm hold single).
Notation L := (Asm.semantics asm (Genv.symboltbl (erased p1))).
Notation pn_dev := (pn_dev asm hold single).
Notation pn_cpu := (pn_cpu asm hold single).
Notation pn_pm := (pn_pm asm hold single).

(** The CPU is at a read of register [j] of unit [u]; at a write. *)
Definition at_read (b: pbstate) (u j: int) : Prop := is_unit designs u /\ exists rs m kk bb, asks asm p1 (pn_cpu b) rs m kk bb u j.
Definition at_write (b: pbstate) (u: int) : Prop := is_unit designs u /\ exists q j v, Smallstep.at_external L (pn_cpu b) q /\ access p1 q u j (Some v).
(** [s_rvalid] and [s_bvalid] of [u]; what its wrapper wants from the memory's bus. *)
Definition d_rvalid (b: pbstate) (u: int) : bool := c_valid _ _ _ (projT2 (pn_dev b u)).
Definition d_bvalid (b: pbstate) (u: int) : bool := s_bvalid _ _ _ (fst (projT2 (pn_dev b u))).
Definition d_wants (b: pbstate) (u: int) : option want := net_wants _ _ _ (fst (projT2 (pn_dev b u))).
(** The step is a clock cycle of [u] in which the outside does [Q]. *)
Definition ticked (Q: outside -> Prop) (u: int) (l: label) (b b': pbstate) : Prop :=
  (l = Clock u \/ cpu_moves l) /\ exists kd w x, pn_dev b u = existT _ kd w /\ fits_bus x /\ Q x /\
    pn_dev b' u = existT _ kd (fst (poll_net_cycle hold kd (single kd) x w (pn_pm b))).
(** The CPU's side offers a read of register [j]; it takes the answer to one. *)
Definition offers (j: int) (x: outside) : Prop := x_arvalid x = true /\ x_aridx x = Int.unsigned j.
Definition takes (x: outside) : Prop := x_rready x = true.

(** A run: the states [y], and the label of the step from each one.  Again and
    again:
    - the CPU has a step, if it is not at a read of a unit, or at a write that
      waits for the response to the last one to be taken;
    - it is not at such a write;
    - if it wants a register, its side of the bus offers the read;
    - and takes an answer that is there;
    - the memory's bus has done what the wrapper wants, if it wants something. *)
Record fair_poll_net (y: nat -> pnhist asm hold single) (lb: nat -> label) : Prop := {
  pf_cpu: often (fun i => let b := pnow _ _ _ (y i) in cpu_moves (lb i) \/ (exists u j, at_read b u j) \/ exists u, at_write b u /\ d_bvalid b u = true);
  pf_response: forall u, often (fun i => let b := pnow _ _ _ (y i) in at_write b u -> d_bvalid b u = false);
  pf_ask: forall u j, often (fun i => let b := pnow _ _ _ (y i) in at_read b u j -> ticked (offers j) u (lb i) b (pnow _ _ _ (y (S i))));
  pf_take: forall u j, often (fun i => let b := pnow _ _ _ (y i) in at_read b u j -> d_rvalid b u = true -> ticked takes u (lb i) b (pnow _ _ _ (y (S i))));
  pf_bus: forall u c, is_unit designs u -> often (fun i => d_wants (pnow _ _ _ (y i)) u <> Some c)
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
Variable single: kdesign -> bool.
Hypothesis CK: checked designs hold single.
Notation L := (Asm.semantics asm (Genv.symboltbl (erased p1))).
Notation pnow := (pnow asm hold single).
Notation cnow := (cnow asm).
Notation prel := (prel designs asm hold single).
Notation crel := (UrsaBoardPoll.crel base designs asm p1).
Notation direct := (direct designs asm).
Notation cstep := (cstep base designs asm lib p1 hold).
Notation poll_net_step := (poll_net_step base designs asm lib p1 hold single).
Notation at_read := (at_read designs asm p1 hold single).
Notation at_write := (at_write designs asm p1 hold single).
Notation at_reg := (at_reg designs asm p1).
Notation d_rvalid := (d_rvalid asm hold single).
Notation d_bvalid := (d_bvalid asm hold single).
Notation d_wants := (d_wants asm hold single).
Notation ticked := (ticked asm hold single).
Notation fair_poll_net := (fair_poll_net designs asm p1 hold single).
Notation cycle kd := (poll_net_cycle hold kd (single kd)).
Notation pn_dev := (pn_dev asm hold single).
Notation pn_cpu := (pn_cpu asm hold single).
Notation pn_pm := (pn_pm asm hold single).
Notation c_poll := (c_poll asm).
Notation c_dev := (c_dev asm).
Notation pending c u := (UrsaBoardEndless.pending asm (under asm c) u).
Notation polls := (polls asm hold).
Notation net_on kd := (net_on hold kd (single kd)).
Notation net_ready kd := (net_ready hold kd (single kd)).
Notation net_av kd := (net_av hold kd (single kd)).
Notation net_rv kd := (net_rv hold kd (single kd)).
Notation net_wait kd := (net_wait hold kd (single kd)).
Notation net_read kd := (net_read hold kd (single kd)).

Let BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Proof. intros kd f IN. exact (proj1 (proj1 (CK _ _ IN))). Qed.
Let ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Proof. intros kd f IN. exact (proj1 (proj2 (proj1 (CK _ _ IN)))). Qed.
Let NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Proof. intros kd f IN. exact (proj2 (proj2 (proj1 (CK _ _ IN)))). Qed.
Let DT := Asm.semantics_determinate asm (Genv.symboltbl (erased p1)).

(** ** One unit of the board *)

Lemma read_same b c u j: prel b c -> at_read b u j <-> at_reg c u j.
Proof. intros R. unfold UrsaBoardPollNetEndless.at_read, UrsaBoardPollEndless.at_reg. rewrite (pr_cpu _ _ _ _ _ _ R). reflexivity. Qed.

(** The state machine and the poller that the netlists are. *)
Lemma poll_state b c u kd f0: prel b c -> dunit_of designs u = Some (kd, f0) ->
  exists w wb f g, pn_dev b u = existT _ kd w /\ c_dev c u = existT _ kd wb /\
    stands hold kd (single kd) (fst w) (with_mem kd wb (pn_pm b)) f /\ poller_is hold kd (single kd) w (c_poll c u) g (with_mem kd wb (pn_pm b)).
Proof.
  intros [EC EP EO BY D PO] DU. destruct (D u kd f0 DU) as (n & wb & f & EW & EB & ST). destruct (pn_dev b u) as [kd1 w] eqn:EW1.
  unfold strip in EW. rewrite EW1 in EW. cbn [projT1 projT2] in EW. pose proof (f_equal (@projT1 _ _) EW) as K. cbn [projT1] in K. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in EW. subst n. destruct (PO u kd f0 w wb DU EW1 EB) as (g & PI0).
  exists w, wb, f, g. split; [reflexivity|]. split; [exact EB|]. split; [exact ST|]. destruct PI0; constructor; assumption.
Qed.

Lemma board_views b c u kd f0 w: prel b c -> dunit_of designs u = Some (kd, f0) -> pn_dev b u = existT _ kd w ->
  net_on kd w = p_on (c_poll c u) /\ net_ready kd w = p_ready (c_poll c u) /\ (net_wait kd w = true \/ net_read kd w = true <-> pending c u) /\
  d_wants b u = wants (fsm_of asm (under asm c) u) /\ d_rvalid b u = net_av kd w || (negb (net_on kd w) && net_rv kd w) /\
  exists wb, c_dev c u = existT _ kd wb /\ net_wait kd w = c_waiting (snd (fst wb)) /\ net_read kd w = c_reading (snd (fst wb)).
Proof.
  intros R DU WU. destruct (poll_state _ _ _ _ _ R DU) as (w1 & wb & f & g & WU1 & EB & ST & PI). rewrite WU in WU1. apply Eqdep.EqdepTheory.inj_pair2 in WU1. subst w1.
  destruct (views hold kd (single kd) w _ g _ f ST PI) as (V1 & V2 & V3 & V4). destruct (side_regs hold kd (single kd) w _ f ST) as [W1 W2].
  split; [exact V1|]. split; [exact V2|]. split; [|split; [|split]].
  - unfold UrsaBoardEndless.pending, side_of, under. cbn [b_dev]. rewrite EB, W1, W2. reflexivity.
  - unfold UrsaBoardPollNetEndless.d_wants, fsm_of, under. cbn [b_dev]. rewrite WU, EB. exact (proj2 (state_ok hold kd (single kd) _ _ _ ST)).
  - unfold UrsaBoardPollNetEndless.d_rvalid. rewrite WU. cbn [projT1 projT2]. destruct (shows hold kd (single kd) (fst w) (snd w) g _ f ST (pi_holds _ _ _ _ _ _ _ PI)) as [C _].
    rewrite <- surjective_pairing in C. rewrite C, V3, V4, V1, (pi_on _ _ _ _ _ _ _ PI). reflexivity.
  - exists wb. auto.
Qed.

(** A clock cycle of it: [net_tick]. *)
Lemma board_tick b c u kd f0 w x: prel b c -> dunit_of designs u = Some (kd, f0) -> pn_dev b u = existT _ kd w -> fits_bus x ->
  let w' := fst (cycle kd x w (pn_pm b)) in
  exists h,
    net_on kd w' = (if net_on kd w then negb (net_ready kd w && h) else h) /\
    net_av kd w' = h && net_on kd w || net_av kd w && negb (x_rready x) /\
    (net_on kd w = false -> net_rv kd w' = net_read kd w || net_rv kd w && negb (x_rready x)) /\
    (net_read kd w' = true -> net_wait kd w = true) /\
    (x_arvalid x = true -> x_aridx x = 1 -> net_av kd w = false -> net_ready kd w = true \/ net_on kd w = false /\ idle_side hold kd (single kd) w -> h = true) /\
    (x_arvalid x = true -> x_aridx x <> 1 -> net_av kd w = false -> net_on kd w = false -> idle_side hold kd (single kd) w -> net_wait kd w' = true).
Proof.
  intros R DU WU FB w'. destruct (poll_state _ _ _ _ _ R DU) as (w1 & wb & f & g & WU1 & EB & ST & PI). rewrite WU in WU1. apply Eqdep.EqdepTheory.inj_pair2 in WU1. subst w1.
  pose proof (pr_dev _ _ _ _ _ _ R) as D. assert (IU: is_unit designs u) by (exists (kd, f0); exact DU). assert (SU: strip hold single (pn_dev b) u = existT _ kd (fst w)) by (unfold strip; rewrite WU; reflexivity).
  destruct (dev_of designs hold single _ _ _ _ _ _ D IU SU) as ((g0 & IN) & _). destruct (CK _ _ IN) as ((OK & RQ & NF) & WK & SK).
  assert (FB': fits_bus (wrapper_gets hold kd (single kd) x w (pn_pm b))) by (exact (gets_fits hold kd (single kd) OK RQ NF WK SK x w _ f _ g FB ST PI)).
  destruct (net_cycle hold kd (single kd) (wrapper_gets hold kd (single kd) x w (pn_pm b)) (fst w) (pn_pm b)) as [n' pm2] eqn:NC.
  destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU SU FB' NC) as (wb1 & f1 & EB1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST1 & ST').
  rewrite EB in EB1. apply Eqdep.EqdepTheory.inj_pair2 in EB1. subst wb1.
  assert (E: fst w' = n') by (unfold w', poll_net_cycle; rewrite NC; reflexivity). rewrite <- E in ST'.
  exact (net_tick hold kd (single kd) OK RQ NF WK SK x w (with_mem kd wb (pn_pm b)) f1 (c_poll c u) g _ FB ST1 PI ST' eq_refl).
Qed.

(** In a step, a unit has a clock cycle or is as it was. *)
Lemma unit_step a l b t b' u kd w: poll_net_step a l b t b' -> pn_dev b u = existT _ kd w ->
  pn_dev b' u = existT _ kd w \/ exists x, fits_bus x /\ pn_dev b' u = existT _ kd (fst (cycle kd x w (pn_pm b))).
Proof.
  intros ST WU. inversion ST as [| |s W pm o u0 kd0 w0 x w' pm' IU0 WU0 FB NC|s rs m m' s' W pm o u0 kd0 w0 x w' pm' kk bb j bits ASK IU0 WU0 FB NC|s rs m s' W pm o u0 kd0 w0 x w' pm' kk bb j v AT FS PC ARG IU0 WU0 FB NC]; subst;
    cbn [UrsaBoardPollNet.pn_dev UrsaBoardPollNet.pn_pm] in *; [left; exact WU | left; exact WU | ..].
  all: unfold pnupd; destruct (Int.eq_dec u u0) as [->|N]; [right | left; exact WU]; rewrite WU in WU0; pose proof (f_equal (@projT1 _ _) WU0) as K; cbn [projT1] in K; subst kd0;
    apply Eqdep.EqdepTheory.inj_pair2 in WU0; subst w0; exists x; rewrite NC; auto.
Qed.

(** Without its poller, a wrapper does not wait for a read of the status:
    the CPU is at one. *)
Lemma off_waits_not n c u j kd f0 wb: crel n c -> direct c -> at_reg c u j -> Int.unsigned j = 1 -> dunit_of designs u = Some (kd, f0) -> c_dev c u = existT _ kd wb ->
  p_on (c_poll c u) = false -> c_waiting (snd (fst wb)) = false.
Proof.
  intros CR DIR AR J DU EB OFF. destruct (c_waiting (snd (fst wb))) eqn:W; [exfalso | reflexivity]. pose proof AR as [IU _].
  pose proof (DIR u kd wb IU EB OFF (or_introl W)) as NE.
  assert (BR: brel base designs asm p1 n (under asm c)).
  { destruct CR as [_ BR|u0 rs m kk bb j0 _ _ _ _ _ _ BR|u0 rs m kk bb j0 kd0 f1 w0 e2 e DU0 ASK J0 RY]; [exact BR | exact BR | exfalso].
    assert (A2: at_reg c u0 j0) by (split; [eexists; exact DU0 | eauto]). destruct (reg_same designs asm p1 _ _ _ _ _ AR A2) as [-> _]. rewrite (proj1 (ready_on _ RY)) in OFF. discriminate. }
  destruct (brel_unit base designs asm p1 n (under asm c) u kd f0 wb BR DU EB) as (e2 & e & _ & _ & [Q|(rs1 & m1 & j1 & AT & AC & _ & PH)]).
  { pose proof (qu_wait _ _ _ Q) as X. change (c_waiting (snd (fst wb)) = false) in X. congruence. }
  destruct AR as [_ (rs & m2 & kk & bb & A)]. pose proof (asks_access _ _ _ _ _ _ _ _ _ A) as AC1. destruct A as (AT1 & _).
  pose proof (sd_at_external_determ DT _ _ _ AT AT1) as Q. injection Q as -> ->. pose proof (access_idx p1 _ _ _ _ _ _ AC1 AC). subst j1. apply NE.
  inversion PH as [s0 O IM BY R P1 EQM LI PR WA RE IX JW|O IM BY R P1 WA RE IX J1 PR JW|s0 ch src nx za zd O IM BY P1 STO SI RE FS J1 PR|O IM BY R P1 WA RE|ch src nx za zd pm0 O IM BY MS STO R P1 WA RE];
    [exact (eq_trans IX J) | exact IX | exact (proj2 (si_wait _ _ _ _ _ _ _ _ SI)) | |];
    change (c_waiting (snd (fst wb)) = false) in WA; congruence.
Qed.

(** ** What is asked is heard *)

Section HEARD.

Variable y: nat -> pnhist asm hold single.
Variable c: nat -> cstate asm.
Variable tr: nat -> trace.
Variable lb: nat -> label.
Notation b i := (pnow (y i)).
Hypothesis REL: forall i, prel (b i) (c i).
Hypothesis NST: forall i, exists a, poll_net_step a (lb i) (b i) (tr i) (b (S i)).
Hypothesis CST: forall i, exists a, cstep a (lb i) (c i) (tr i) (c (S i)).
Hypothesis INV: forall i, (exists n, crel n (c i)) /\ direct (c i).
Hypothesis FAIR: fair_poll_net y lb.

Section TAIL.

Variables (u j: int) (kd: kdesign) (f0: RTL.function) (i0: nat).
Hypothesis DU: dunit_of designs u = Some (kd, f0).
Hypothesis AR: forall k, (i0 <= k)%nat -> at_read (b k) u j.

Lemma there k: exists w, pn_dev (b k) u = existT _ kd w.
Proof. destruct (poll_state _ _ _ _ _ (REL k) DU) as (w & _ & _ & _ & A & _). eauto. Qed.
Let W k := proj1_sig (constructive_indefinite_description _ (there k)).
Let WE k : pn_dev (b k) u = existT _ kd (W k) := proj2_sig (constructive_indefinite_description _ (there k)).

(** While the CPU waits, the poller stays off, or has the answer; and its
    wrapper accepts nothing. *)
Notation unit_at k w := (pn_dev (b k) u = existT _ kd w).
Hypothesis SAME0: forall k w w', (i0 <= k)%nat -> unit_at k w -> unit_at (S k) w' -> net_on kd w' = net_on kd w.
Hypothesis READY0: forall k w, (i0 <= k)%nat -> unit_at k w -> net_on kd w = true -> net_ready kd w = true.
Hypothesis FREE0: forall k w, (i0 <= k)%nat -> unit_at k w -> net_on kd w = false -> net_wait kd w = false.
Hypothesis OTHER0: Int.unsigned j <> 1 -> forall k w, (i0 <= k)%nat -> unit_at k w -> net_on kd w = false.

Let SAME k (LK: (i0 <= k)%nat) : net_on kd (W (S k)) = net_on kd (W k) := SAME0 k _ _ LK (WE k) (WE (S k)).
Let READY k (LK: (i0 <= k)%nat) : net_on kd (W k) = true -> net_ready kd (W k) = true := READY0 k _ LK (WE k).
Let FREE k (LK: (i0 <= k)%nat) : net_on kd (W k) = false -> net_wait kd (W k) = false := FREE0 k _ LK (WE k).
Let OTHER (J: Int.unsigned j <> 1) k (LK: (i0 <= k)%nat) : net_on kd (W k) = false := OTHER0 J k _ LK (WE k).

Lemma w_step k: W (S k) = W k \/ exists x, fits_bus x /\ W (S k) = fst (cycle kd x (W k) (pn_pm (b k))).
Proof.
  destruct (NST k) as (a & ST). destruct (unit_step _ _ _ _ _ _ _ _ ST (WE k)) as [E|(x & FB & E)]; rewrite WE in E; apply Eqdep.EqdepTheory.inj_pair2 in E; eauto.
Qed.
Lemma w_ticked Q k: ticked Q u (lb k) (b k) (b (S k)) -> exists x, fits_bus x /\ Q x /\ W (S k) = fst (cycle kd x (W k) (pn_pm (b k))).
Proof.
  intros (_ & kd1 & w & x & E1 & FB & QX & E2). rewrite WE in E1. pose proof (f_equal (@projT1 _ _) E1) as K. cbn [projT1] in K. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in E1. subst w. rewrite WE in E2. apply Eqdep.EqdepTheory.inj_pair2 in E2. eauto.
Qed.

(** A clock cycle in which the poller hears nothing. *)
Lemma w_deaf k x: (i0 <= k)%nat -> fits_bus x -> W (S k) = fst (cycle kd x (W k) (pn_pm (b k))) ->
  net_av kd (W (S k)) = net_av kd (W k) && negb (x_rready x) /\
  (net_on kd (W k) = false -> net_rv kd (W (S k)) = net_read kd (W k) || net_rv kd (W k) && negb (x_rready x)) /\
  (net_on kd (W k) = false -> net_read kd (W (S k)) = false) /\
  (offers j x -> net_av kd (W k) = false -> (net_on kd (W k) = false -> idle_side hold kd (single kd) (W k)) -> False).
Proof.
  intros LK FB E. destruct (board_tick _ _ _ _ _ _ _ (REL k) DU (WE k) FB) as (h & T1 & T2 & T3 & T4 & T5 & T6). rewrite <- E in *.
  assert (h = false) as ->. { pose proof (SAME k LK) as SM. rewrite T1 in SM. destruct (net_on kd (W k)) eqn:O; [|exact SM]. rewrite (READY k LK O) in SM. destruct h; [discriminate SM | reflexivity]. }
  split; [exact T2|]. split; [exact T3|]. split.
  - intros O. destruct (net_read kd (W (S k))) eqn:R; [|reflexivity]. pose proof (T4 eq_refl). pose proof (FREE k LK O). congruence.
  - intros [AV IX] NA I. destruct (Z.eq_dec (Int.unsigned j) 1) as [J|J].
    + rewrite J in IX. enough (false = true) by discriminate. apply (T5 AV IX NA). destruct (net_on kd (W k)) eqn:O; [left; exact (READY k LK O) | right; auto].
    + pose proof (OTHER J k LK) as O. rewrite <- IX in J. pose proof (T6 AV J NA O (I O)) as X. pose proof (FREE (S k) ltac:(lia) (OTHER ltac:(congruence) (S k) ltac:(lia))) as Y. congruence.
Qed.

Lemma tail_false: False.
Proof.
  assert (ON: forall k, (i0 <= k)%nat -> net_on kd (W k) = net_on kd (W i0)) by (induction 1 as [|k LE IH]; [reflexivity | rewrite SAME by exact LE; exact IH]).
  (* the wrapper answers nothing any more *)
  destruct (pf_ask _ _ _ _ _ _ _ FAIR u j i0) as (k1 & L1 & T1). destruct (w_ticked _ _ (T1 (AR k1 L1))) as (x1 & FB1 & _ & E1).
  assert (RD: forall k, (S k1 <= k)%nat -> net_on kd (W k) = false -> net_read kd (W k) = false).
  { induction 1 as [|k LE IH]; intros O.
    - apply (w_deaf k1 x1 L1 FB1 E1). rewrite <- (SAME k1 L1). exact O.
    - rewrite SAME in O by lia. destruct (w_step k) as [E|(x & FB & E)]; [rewrite E; auto | apply (w_deaf k x ltac:(lia) FB E); exact O]. }
  (* its last answer is taken *)
  destruct (pf_take _ _ _ _ _ _ _ FAIR u j (S k1)) as (k2 & L2 & T2). specialize (T2 (AR k2 ltac:(lia))). cbv zeta in T2.
  assert (CLR: exists k3, (S k1 <= k3)%nat /\ net_av kd (W k3) = false /\ (net_on kd (W k3) = false -> net_rv kd (W k3) = false)).
  { destruct (board_views _ _ _ _ _ _ (REL k2) DU (WE k2)) as (_ & _ & _ & _ & V & _). destruct (d_rvalid (b k2) u) eqn:RV.
    - destruct (w_ticked _ _ (T2 eq_refl)) as (x & FB & TK & E). destruct (w_deaf k2 x ltac:(lia) FB E) as (A & B & _). unfold takes in TK. rewrite TK in A, B. cbn [negb] in A, B. rewrite andb_false_r in A, B.
      exists (S k2). split; [lia|]. split; [exact A|]. intros O. rewrite SAME in O by lia. rewrite (B O), (RD k2 L2 O). reflexivity.
    - symmetry in V. apply orb_false_elim in V as [V1 V2]. exists k2. split; [exact L2|]. split; [exact V1|]. intros O. rewrite O in V2. exact V2. }
  destruct CLR as (k3 & L3 & A3 & V3).
  assert (CL: forall k, (k3 <= k)%nat -> net_av kd (W k) = false /\ (net_on kd (W k) = false -> net_rv kd (W k) = false)).
  { induction 1 as [|k LE [IH1 IH2]]; [auto|]. destruct (w_step k) as [E|(x & FB & E)]; [rewrite E; auto|]. destruct (w_deaf k x ltac:(lia) FB E) as (A & B & _).
    split; [rewrite A, IH1; reflexivity|]. intros O. rewrite SAME in O by lia. rewrite (B O), (RD k ltac:(lia) O), (IH2 O). reflexivity. }
  (* so the next offer is heard *)
  destruct (pf_ask _ _ _ _ _ _ _ FAIR u j k3) as (k4 & L4 & T4). destruct (w_ticked _ _ (T4 (AR k4 ltac:(lia)))) as (x & FB & OF & E). destruct (CL k4 L4) as [A4 V4].
  apply (w_deaf k4 x ltac:(lia) FB E); [exact OF | exact A4|]. intros O. split; [exact (V4 O)|]. split; [exact (FREE k4 ltac:(lia) O) | exact (RD k4 ltac:(lia) O)].
Qed.

End TAIL.

(** If the CPU is at a read for ever, the poller hears it, or has heard it. *)
Lemma heard_status u j: Int.unsigned j = kreg_index KRstatus -> often (fun i => at_reg (c i) u j -> polls u (c i) (c (S i)) \/ waits asm (c i) u).
Proof.
  intros J i0. apply NNPP. intros NO. change (kreg_index KRstatus) with 1 in J.
  assert (ALL: forall k, (i0 <= k)%nat -> at_reg (c k) u j /\ ~ polls u (c k) (c (S k)) /\ ~ waits asm (c k) u).
  { intros k LK. assert (X: ~ (at_reg (c k) u j -> polls u (c k) (c (S k)) \/ waits asm (c k) u)) by (intros X; apply NO; exists k; auto). apply imply_to_and in X as [X Y]. apply not_or_and in Y. tauto. }
  destruct (ALL i0 (le_n _)) as [[[[kd f0] DU] _] _].
  assert (WV: forall k w, pn_dev (b k) u = existT _ kd w -> net_on kd w = p_on (c_poll (c k) u) /\ net_ready kd w = p_ready (c_poll (c k) u)) by (intros k w E; destruct (board_views _ _ _ _ _ _ (REL k) DU E) as (A & B & _); auto).
  apply (tail_false u j kd f0 i0 DU).
  - intros k LK. apply (read_same _ _ _ _ (REL k)), ALL, LK.
  - intros k w w' LK E1 E2. rewrite (proj1 (WV _ _ E2)), (proj1 (WV _ _ E1)). destruct (ALL k LK) as (_ & NP & NW).
    destruct (poll_state _ _ _ _ _ (REL k) DU) as (_ & wb & _ & _ & _ & EB & _). destruct (CST k) as (a & ST).
    destruct (cunit_step base designs asm lib p1 hold _ _ _ _ _ u kd wb ST EB) as [(_ & E & _)|(i & A & B & _)]; [rewrite E; reflexivity|].
    assert (PI: polled i = false). { destruct (polled i) eqn:PI; [|reflexivity]. destruct NP. exists i. split; [exact PI|]. exists kd, wb. auto. }
    rewrite B. unfold p_next. rewrite PI, andb_false_r. destruct (p_on (c_poll (c k) u)) eqn:O; [reflexivity | exact O].
  - intros k w LK E O. rewrite (proj1 (WV _ _ E)) in O. rewrite (proj2 (WV _ _ E)). destruct (ALL k LK) as (_ & _ & NW).
    destruct (p_ready (c_poll (c k) u)) eqn:RY; [reflexivity | destruct NW; split; assumption].
  - intros k w LK E O. rewrite (proj1 (WV _ _ E)) in O. destruct (board_views _ _ _ _ _ _ (REL k) DU E) as (_ & _ & _ & _ & _ & wb & EB & E2 & _).
    rewrite E2. destruct (INV k) as [(n & CR) DI]. exact (off_waits_not n (c k) u j kd f0 wb CR DI (proj1 (ALL k LK)) J DU EB O).
  - intros X. contradiction.
Qed.

(** A read of another register is accepted by the wrapper. *)
Lemma heard_other u j: Int.unsigned j <> kreg_index KRstatus -> often (fun i => at_reg (c i) u j -> pending (c i) u).
Proof.
  intros J i0. apply NNPP. intros NO. change (kreg_index KRstatus) with 1 in J.
  assert (ALL: forall k, (i0 <= k)%nat -> at_reg (c k) u j /\ ~ pending (c k) u).
  { intros k LK. apply imply_to_and. intros X. apply NO. exists k. auto. }
  destruct (ALL i0 (le_n _)) as [[[[kd f0] DU] _] _].
  assert (OFF: forall k w, (i0 <= k)%nat -> pn_dev (b k) u = existT _ kd w -> net_on kd w = false /\ net_wait kd w = false).
  { intros k w LK E. destruct (board_views _ _ _ _ _ _ (REL k) DU E) as (A & _ & P & _). destruct (ALL k LK) as [AT NP]. split.
    - rewrite A. destruct (p_on (c_poll (c k) u)) eqn:O; [exfalso | reflexivity]. destruct (INV k) as [(n & CR) _].
      destruct (on_asks base designs asm p1 n _ u CR (proj1 AT) O) as (r & R1 & A2). destruct (reg_same designs asm p1 _ _ _ _ _ AT A2) as [_ ->]. contradiction.
    - destruct (net_wait kd w); [destruct NP; apply P; auto | reflexivity]. }
  apply (tail_false u j kd f0 i0 DU).
  - intros k LK. apply (read_same _ _ _ _ (REL k)), ALL, LK.
  - intros k w w' LK E1 E2. rewrite (proj1 (OFF _ _ LK E1)). exact (proj1 (OFF (S k) _ ltac:(lia) E2)).
  - intros k w LK E O. rewrite (proj1 (OFF _ _ LK E)) in O. discriminate.
  - intros k w LK E _. exact (proj2 (OFF _ _ LK E)).
  - intros _ k w LK E. exact (proj1 (OFF _ _ LK E)).
Qed.

(** Then the unit's clock runs, too. *)
Lemma asked_is_clocked u: is_unit designs u -> often (fun i => at_work asm (c i) u -> lb i = Clock u \/ cpu_moves (lb i)).
Proof.
  intros IU i0. apply NNPP. intros NO.
  assert (ALL: forall k, (i0 <= k)%nat -> at_work asm (c k) u /\ ~ (lb k = Clock u \/ cpu_moves (lb k))).
  { intros k LK. apply imply_to_and. intros X. apply NO. exists k. auto. }
  destruct (ALL i0 (le_n _)) as [WK _]. destruct (INV i0) as [(n & CR) _].
  destruct (work_asks base designs asm p1 BOK ROK NOF n _ _ CR IU (or_introl WK)) as (r & AT).
  assert (STAY: forall k, (i0 <= k)%nat -> pn_cpu (b k) = pn_cpu (b i0)).
  { induction 1 as [|k LE IH]; [reflexivity|]. rewrite <- IH. destruct (ALL k LE) as [_ NM]. destruct (NST k) as (a & ST).
    assert (CL: exists v, lb k = Clock v) by (apply NNPP; intros X; apply NM; right; intros v E; apply X; eauto). destruct CL as (v & E). rewrite E in ST. inversion ST; reflexivity. }
  apply (read_same _ _ _ _ (REL i0)) in AT. destruct (pf_ask _ _ _ _ _ _ _ FAIR u r i0) as (k & LK & T). destruct (ALL k LK) as [_ NM]. apply NM.
  refine (proj1 (T _)). destruct AT as [_ AT]. split; [exact IU|]. rewrite (STAY k LK). exact AT.
Qed.

(** *** A write does not wait for ever *)

Lemma d_bvalid_stays a u b1 t b2 c1 v: prel b1 c1 -> poll_net_step a (Clock u) b1 t b2 -> is_unit designs v -> d_bvalid b1 v = false -> d_bvalid b2 v = false.
Proof.
  intros R ST IV BV. inversion ST as [| |s Wd pm o u0 kd w x w' pm' IU WU FB NC RA AW NA| |]; subst. unfold UrsaBoardPollNetEndless.d_bvalid in *. cbn [UrsaBoardPollNet.pn_dev] in *. unfold pnupd.
  destruct (Int.eq_dec v u) as [->|NE]; [|exact BV]. rewrite WU in BV. cbn [projT1 projT2] in *. destruct R as [EC EP EO BY D PO]. cbn [UrsaBoardPollNet.pn_dev UrsaBoardPollNet.pn_pm] in *.
  destruct (poll_one designs hold single CK _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & _ & _ & _ & _ & _ & (_ & A) & _). rewrite A, AW, BV. reflexivity.
Qed.

Lemma cpu_goes_on: often (fun i => cpu_moves (lb i) \/ exists u j, at_reg (c i) u j).
Proof.
  intros i0. apply NNPP. intros NO. destruct FAIR as [F1 F2 _ _ _].
  assert (NO1: forall k, (i0 <= k)%nat -> ~ cpu_moves (lb k) /\ forall u j, ~ at_read (b k) u j).
  { intros k LK. split; [intros X; apply NO; exists k; auto|]. intros u j X. apply NO. exists k. split; [exact LK|]. right. exists u, j. apply (read_same _ _ _ _ (REL k)). exact X. }
  assert (CL: forall k, (i0 <= k)%nat -> exists u, lb k = Clock u).
  { intros k LK. destruct (NO1 k LK) as [X _]. apply NNPP. intros Y. apply X. intros u E. apply Y. eauto. }
  assert (STAY: forall k, (i0 <= k)%nat -> pn_cpu (b k) = pn_cpu (b i0)).
  { induction 1 as [|k LE IH]; [reflexivity|]. rewrite <- IH. destruct (CL k LE) as (v & E). destruct (NST k) as (a & ST). rewrite E in ST. inversion ST; reflexivity. }
  assert (WR: forall k u, (i0 <= k)%nat -> at_write (b k) u -> forall m, (i0 <= m)%nat -> at_write (b m) u).
  { intros k u LK [IU X] m LM. split; [exact IU|]. rewrite (STAY m LM), <- (STAY k LK). exact X. }
  destruct (F1 i0) as (i1 & L1 & X). destruct (NO1 i1 L1) as [M1 A1]. destruct X as [X|[(u & j & X)|(u & WU & _)]]; [exact (M1 X) | exact (A1 u j X)|].
  destruct (F2 u i1) as (i2 & L2 & X2). pose proof (X2 (WR i1 u L1 WU i2 ltac:(lia))) as BV2.
  assert (DOWN: forall k, (i2 <= k)%nat -> d_bvalid (b k) u = false).
  { induction 1 as [|k LE IH]; [exact BV2|]. destruct (CL k ltac:(lia)) as (v & E). destruct (NST k) as (a & ST). rewrite E in ST. exact (d_bvalid_stays _ _ _ _ _ _ _ (REL k) ST (proj1 WU) IH). }
  destruct (F1 i2) as (i3 & L3 & X3). destruct (NO1 i3 ltac:(lia)) as [M3 A3]. destruct X3 as [X|[(v & j & X)|(v & W3 & BV3)]]; [exact (M3 X) | exact (A3 v j X)|].
  assert (v = u) as ->.
  { pose proof (WR i3 v ltac:(lia) W3 i1 L1) as (_ & q & r & z & AT & AC). destruct WU as (_ & q' & r' & z' & AT' & AC').
    pose proof (sd_at_external_determ DT _ _ _ AT AT') as <-. exact (names_same _ _ _ (access_arg p1 _ _ _ _ AC) (access_arg p1 _ _ _ _ AC')). }
  rewrite (DOWN i3 L3) in BV3. discriminate.
Qed.

(** So the run of the state machines behind it is fair. *)
Theorem asked_is_heard (z: nat -> chist asm): (forall i, cnow (z i) = c i) -> fair_polling designs asm p1 hold z lb.
Proof.
  intros E. constructor.
  - intros i. destruct (cpu_goes_on i) as (k & LK & X). exists k. rewrite E. auto.
  - intros u j J i. destruct (heard_status u j J i) as (k & LK & X). exists k. rewrite !E. auto.
  - intros u j J i. destruct (heard_other u j J i) as (k & LK & X). exists k. rewrite !E. auto.
  - intros u IU i. destruct (asked_is_clocked u IU i) as (k & LK & X). exists k. rewrite E. auto.
  - intros u q IU i. destruct (pf_bus _ _ _ _ _ _ _ FAIR u q IU i) as (k & LK & X). exists k. split; [exact LK|]. rewrite E. pose proof IU as [[kd f0] DU].
    destruct (poll_state _ _ _ _ _ (REL k) DU) as (w & _ & _ & _ & WU & _). rewrite <- (proj1 (proj2 (proj2 (proj2 (board_views _ _ _ _ _ _ (REL k) DU WU))))). exact X.
Qed.

End HEARD.

(** ** Runs *)

Section RUNS.

Variable pi: cstrategy asm.
Notation B := (polling base designs asm lib p1 hold pi).
Notation pn := (on_poll_nets base designs asm lib p1 hold single pi).
Notation N := (poll_net_board base designs asm lib p1 hold single pn).
Notation poll_run_step := (poll_run_step base designs asm lib p1 hold pi).
Notation net_run_step := (poll_net_run_step base designs asm lib p1 hold single pn).
Notation behind := (poll_behind base designs asm lib p1 hold single pi).
Hypothesis BACKED: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h -> backed_poll base designs asm lib p1 pi h.

Lemma poll_run_inv l h t h': net_run_step l h t h' -> exists b, h' = PThen _ _ _ h l t b /\ poll_net_step (pn h) l (pnow h) t b /\ poll_net_placed base asm hold single (pnow h) b.
Proof. intros S1. inversion S1; subst. eauto. Qed.

(** The run of state machines behind an infinite run. *)
Theorem poll_behind_run (y: nat -> pnhist asm hold single) tr lb: Closed.initial_state N (y O) -> (forall i, net_run_step (lb i) (y i) (tr i) (y (S i))) ->
  exists w: nat -> chist asm, Closed.initial_state B (w O) /\ (forall i, poll_run_step (lb i) (w i) (tr i) (w (S i))) /\ forall i, prel (pnow (y i)) (cnow (w i)).
Proof.
  intros (b & Y0 & I) ST. destruct (poll_behind_start base designs asm lib p1 hold single pi b I) as (w0 & C0 & I0 & R0).
  set (w := fun i => match behind (y i) with Some x => x | None => w0 end). exists w.
  assert (NX: forall i x, behind (y i) = Some x -> prel (pnow (y i)) (cnow x) -> exists x', behind (y (S i)) = Some x' /\ poll_run_step (lb i) x (tr i) x' /\ prel (pnow (y (S i))) (cnow x')).
  { intros i x BH R. destruct (poll_run_inv _ _ _ _ (ST i)) as (b' & E3 & S2 & PL).
    destruct (poll_behind_next base designs asm lib p1 hold single CK pi _ _ _ _ _ BH R S2 PL) as (x' & BH' & (c & BS & BP & ->) & R'). rewrite E3. eexists. split; [exact BH'|]. split; [constructor; assumption | exact R']. }
  assert (ALL: forall i, behind (y i) = Some (w i) /\ prel (pnow (y i)) (cnow (w i))).
  { induction i as [|i [BH R]]; unfold w; [rewrite Y0, C0; auto|]. destruct (NX i _ BH R) as (x' & BH' & _ & R'). rewrite BH'. auto. }
  split; [unfold w; rewrite Y0, C0; exact I0|]. split; [|intros i; apply ALL]. intros i. destruct (ALL i) as [BH R]. destruct (NX i _ BH R) as (x' & BH' & S1 & _).
  destruct (ALL (S i)) as [BH2 _]. rewrite BH' in BH2. injection BH2 as <-. exact S1.
Qed.

(** What the fair infinite runs of [polling] do, those of the netlists do. *)
Theorem poll_net_endless src:
  (forall (y: nat -> chist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
     (forall i, poll_run_step (lb i) (y i) (tr i) (y (S i))) -> fair_polling designs asm p1 hold y lb -> exists beh, program_behaves src beh /\ is_run tr beh) ->
  forall (y: nat -> pnhist asm hold single) tr lb, Closed.initial_state N (y O) -> (forall i, net_run_step (lb i) (y i) (tr i) (y (S i))) ->
    fair_poll_net y lb -> exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros INF y tr lb I ST FAIR. destruct (poll_behind_run y tr lb I ST) as (w & I0 & S0 & R).
  assert (REACH: forall i, exists t, star (Closed.step B) tt (w O) t (w i)).
  { induction i as [|i (t & IH)]; [exists E0; apply star_refl|]. exists (t ** tr i). eapply star_right; [exact IH | | reflexivity]. pose proof (S0 i) as X. inversion X; subst. constructor; assumption. }
  refine (INF w tr lb I0 S0 (asked_is_heard y (fun i => cnow (w i)) tr lb R _ _ _ FAIR w (fun i => eq_refl))).
  - intros i. destruct (poll_run_inv _ _ _ _ (ST i)) as (b & -> & S1 & _). eauto.
  - intros i. pose proof (S0 i) as X. inversion X as [h t c A P E1 E2 E3]. exists (pi (w i)). exact A.
  - intros i. destruct (REACH i) as (t & X). destruct (BACKED _ _ _ I0 X) as (_ & n & _ & CR & DI). split; [exists n; exact CR | exact DI].
Qed.

(** *** There are fair runs *)

(** The registers that the program uses are in the wrappers' window. *)
Definition poll_net_in_window (h: pnhist asm hold single) : Prop :=
  forall q u j o, Smallstep.at_external L (pn_cpu (pnow h)) q -> access p1 q u j o -> window (Int.unsigned j).

(** The run can end here ([UrsaBoardPollEndless.poll_stops]). *)
Definition poll_net_stops (h: pnhist asm hold single) : Prop :=
  (exists i, poll_net_final asm p1 hold single (pnow h) i) \/ exists a n, fst n = pn_cpu (pnow h) /\ no_space base designs false asm lib p1 a n.

(** A step in which nothing has to wait. *)
Definition poll_net_eager (b: pbstate asm hold single) (l: label) (b': pbstate asm hold single) : Prop :=
  (cpu_moves l \/ (exists u j, at_read b u j) \/ exists u, at_write b u /\ d_bvalid b u = true) /\
  (forall u, at_write b u -> d_bvalid b u = true -> d_bvalid b' u = false) /\
  (forall u j, at_read b u j -> ticked (fun x => offers j x /\ takes x) u l b b') /\
  (forall u q, is_unit designs u -> d_wants b u = Some q -> d_wants b' u <> Some q).

Lemma poll_net_eager_fair (y: nat -> pnhist asm hold single) (lb: nat -> label): (forall i, poll_net_eager (pnow (y i)) (lb i) (pnow (y (S i)))) -> fair_poll_net y lb.
Proof.
  intros ALL.
  assert (W: forall (P Q: outside -> Prop) u l b b', (forall x, P x -> Q x) -> ticked P u l b b' -> ticked Q u l b b').
  { intros P Q u l b b' H (A & kd & w & x & C & D & E & F). split; [exact A|]. exists kd, w, x. auto. }
  constructor.
  - intros i. exists i. split; [lia|]. exact (proj1 (ALL i)).
  - intros u i. destruct (classic (at_write (pnow (y i)) u -> d_bvalid (pnow (y i)) u = false)) as [X|X]; [exists i; split; [lia | exact X]|].
    apply imply_to_and in X as [A NP]. exists (S i). split; [lia|]. cbv zeta. intros _. apply (proj1 (proj2 (ALL i)) u A). destruct (d_bvalid _ u); congruence.
  - intros u j i. exists i. split; [lia|]. cbv zeta. intros A. refine (W _ _ _ _ _ _ _ (proj1 (proj2 (proj2 (ALL i))) u j A)). tauto.
  - intros u j i. exists i. split; [lia|]. cbv zeta. intros A _. refine (W _ _ _ _ _ _ _ (proj1 (proj2 (proj2 (ALL i))) u j A)). tauto.
  - intros u q IU i. destruct (classic (d_wants (pnow (y i)) u = Some q)) as [X|X]; [|exists i; split; [lia | exact X]].
    exists (S i). split; [lia|]. exact (proj2 (proj2 (proj2 (ALL i))) u q IU X).
Qed.

(** A cycle without a write; and one in which the memory's bus does all. *)
Lemma no_write b c u kd f0 w x: prel b c -> dunit_of designs u = Some (kd, f0) -> pn_dev b u = existT _ kd w -> fits_bus x -> x_awvalid x = false ->
  c_awready hold kd (single kd) x w (pn_pm b) = false /\
  (forall n q, crel n c -> x_arready x = true -> x_rgo x = true -> x_awready x = true -> x_wready x = true -> x_bgo x = true ->
     net_wants hold kd (single kd) (fst w) = Some q -> net_wants hold kd (single kd) (fst (fst (cycle kd x w (pn_pm b)))) <> Some q).
Proof.
  intros R DU WU FB AV. destruct (poll_state _ _ _ _ _ R DU) as (w1 & wb & f & g & WU1 & EB & ST & PI). rewrite WU in WU1. apply Eqdep.EqdepTheory.inj_pair2 in WU1. subst w1.
  pose proof (pr_dev _ _ _ _ _ _ R) as D. assert (IU: is_unit designs u) by (exists (kd, f0); exact DU). assert (SU: strip hold single (pn_dev b) u = existT _ kd (fst w)) by (unfold strip; rewrite WU; reflexivity).
  destruct (dev_of designs hold single _ _ _ _ _ _ D IU SU) as ((g0 & IN) & _). destruct (CK _ _ IN) as ((OK & RQ & NF) & WK & SK).
  assert (FB': fits_bus (wrapper_gets hold kd (single kd) x w (pn_pm b))) by (exact (gets_fits hold kd (single kd) OK RQ NF WK SK x w _ f _ g FB ST PI)).
  destruct (net_cycle hold kd (single kd) (wrapper_gets hold kd (single kd) x w (pn_pm b)) (fst w) (pn_pm b)) as [n' pm2] eqn:NC.
  destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU SU FB' NC) as (wb1 & f1 & EB1 & _ & _ & _ & _ & AW & _ & _ & _ & _ & _ & _ & ST1 & ST').
  rewrite EB in EB1. apply Eqdep.EqdepTheory.inj_pair2 in EB1. subst wb1. cbv zeta in *.
  split; [unfold c_awready; rewrite AW; unfold wr, in_of, wrapper_gets, via; cbn [i_wr x_awvalid]; rewrite AV; reflexivity|].
  intros n q CR G1 G2 G3 G4 G5 WA. assert (E: fst (fst (cycle kd x w (pn_pm b))) = n') by (unfold poll_net_cycle; rewrite NC; reflexivity). rewrite E.
  rewrite (proj2 (state_ok hold kd (single kd) _ _ _ ST1)) in WA. rewrite (proj2 (state_ok hold kd (single kd) _ _ _ ST')).
  destruct (unit_wired base designs asm p1 BOK ROK NOF _ _ _ _ _ _ CR DU EB) as [WI _]. rewrite (pr_pm _ _ _ _ _ _ R) in WI.
  refine (served _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold _ _ q WI WA _). unfold in_of, wrapper_gets, via. destruct q; assumption.
Qed.

Lemma poll_net_eager_step h0 t h: Closed.initial_state N h0 -> star (Closed.step N) tt h0 t h -> poll_net_in_window h -> ~ poll_net_stops h ->
  exists l t' h', net_run_step l h t' h' /\ poll_net_eager (pnow h) l (pnow h').
Proof.
  intros I ST WIN NS. destruct (poll_net_run base designs asm lib p1 hold single CK pi h0 t h I ST) as (w0 & w & I0 & S0 & BH & NR).
  destruct (BACKED _ _ _ I0 S0) as (RW & n & FA & CR & DIR). assert (PI: pn h = pi w) by (unfold on_poll_nets; rewrite BH; reflexivity).
  set (b := pnow h) in *. set (c := cnow w) in *.
  assert (ON: forall v q, is_unit designs v -> d_wants b v = Some q -> exists r, at_read b v r).
  { intros v q IV X. pose proof IV as [[kd f0] DU]. destruct (poll_state _ _ _ _ _ NR DU) as (wn & _ & _ & _ & WU & _). rewrite (proj1 (proj2 (proj2 (proj2 (board_views _ _ _ _ _ _ NR DU WU))))) in X.
    destruct (work_asks base designs asm p1 BOK ROK NOF n _ _ CR IV (or_intror (ex_intro _ q X))) as (r & A). exists r. apply (read_same _ _ _ _ NR). exact A. }
  destruct (classic (exists u j, at_read b u j)) as [(u & j & AR)|NA].
  - (* the CPU is at a read: a clock cycle in which everybody does what is wanted *)
    pose proof AR as (IU & rs & m & kk & bb & AS). pose proof IU as [[kd f0] DU]. destruct (poll_state _ _ _ _ _ NR DU) as (wn & _ & _ & _ & WU & _).
    assert (WJ: window (Int.unsigned j)) by (eapply WIN; [exact (proj1 AS) | exact (asks_access _ _ _ _ _ _ _ _ _ AS)]).
    set (x := mkout true true true true true false false 0 0 true true (Int.unsigned j) true).
    assert (FB: fits_bus x) by (split; [split; reflexivity || lia|]; split; [exact WJ | cbn; lia]).
    destruct (no_write _ _ _ _ _ _ _ NR DU WU FB eq_refl) as [AW SV].
    assert (RA: reads_if_asked asm p1 (pn_cpu b) u x) by (intros _; exists rs, m, kk, bb, j; auto).
    destruct (poll_net_clocks_label base designs asm lib p1 hold single CK (pi w) n b c u kd wn x FA CR NR RW IU WU FB RA AW) as (l & b' & S1 & N' & _ & PL & LB).
    exists l, E0, (PThen _ _ _ h l E0 b'). split; [constructor; [rewrite PI; exact S1 | exact PL]|]. cbn [UrsaBoardPollNet.pnow]. fold b.
    assert (ONE: forall v r, at_read b v r -> v = u /\ r = j) by (intros v r A; exact (reg_same designs asm p1 _ _ _ _ _ (proj1 (read_same _ _ _ _ NR) AR) (proj1 (read_same _ _ _ _ NR) A))).
    split; [right; left; eauto|]. split; [|split].
    + intros v (_ & q & r & z & AT & AC) _. exfalso. pose proof (sd_at_external_determ DT _ _ _ AT (proj1 AS)) as ->.
      exact (read_or_write _ _ RW _ _ _ _ _ _ (some_design _ _ _ DU) AC (asks_access _ _ _ _ _ _ _ _ _ AS)).
    + intros v r A. destruct (ONE v r A) as [-> ->]. split; [destruct LB as [[-> _]|[-> _]]; [left; reflexivity | right; intros ?; discriminate]|].
      exists kd, wn, x. split; [exact WU|]. split; [exact FB|]. split; [repeat split | exact N'].
    + intros v q IV WA. destruct (ON v q IV WA) as (r & A). destruct (ONE v r A) as [-> _]. unfold UrsaBoardPollNetEndless.d_wants in *. rewrite WU in WA. rewrite N'. cbn [projT1 projT2] in *.
      exact (SV n q CR eq_refl eq_refl eq_refl eq_refl eq_refl WA).
  - assert (QU: forall v q, is_unit designs v -> d_wants b v <> Some q) by (intros v q IV X; destruct (ON v q IV X) as (r & A); apply NA; eauto).
    destruct (classic (exists u, at_write b u /\ d_bvalid b u = true)) as [(u & WR & BV)|NB].
    + (* a write waits for the response to the last one: the CPU's side takes it *)
      pose proof (proj1 WR) as IU. pose proof IU as [[kd f0] DU]. destruct (poll_state _ _ _ _ _ NR DU) as (wn & _ & _ & _ & WU & _).
      set (x := mkout false false false false false false false 0 0 true false 0 false).
      assert (FB: fits_bus x) by (split; [split; reflexivity || lia|]; split; [split; reflexivity || lia | cbn; lia]).
      destruct (no_write _ _ _ _ _ _ _ NR DU WU FB eq_refl) as [AW _].
      assert (RA: reads_if_asked asm p1 (pn_cpu b) u x) by (intros E; discriminate E).
      destruct (poll_net_clocks_label base designs asm lib p1 hold single CK (pi w) n b c u kd wn x FA CR NR RW IU WU FB RA AW) as (l & b' & S1 & N' & _ & PL & LB).
      exists l, E0, (PThen _ _ _ h l E0 b'). split; [constructor; [rewrite PI; exact S1 | exact PL]|]. cbn [UrsaBoardPollNet.pnow]. fold b.
      destruct (poll_net_follows base designs asm lib p1 hold single CK _ _ _ _ _ _ NR S1) as (c' & _ & NR').
      split; [right; right; eauto|]. split; [|split].
      * intros v WR' _. assert (v = u) as ->.
        { destruct WR as (_ & q & r & z & AT & AC), WR' as (_ & q' & r' & z' & AT' & AC'). pose proof (sd_at_external_determ DT _ _ _ AT AT') as <-.
          exact (names_same _ _ _ (access_arg p1 _ _ _ _ AC') (access_arg p1 _ _ _ _ AC)). }
        unfold UrsaBoardPollNetEndless.d_bvalid. rewrite N'. cbn [projT1 projT2]. pose proof NR as [EC EP EO BY D PO]. destruct (cycle kd x wn (pn_pm b)) as [w' pm'] eqn:NC.
        destruct (poll_one designs hold single CK _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & _ & _ & _ & _ & _ & (_ & A) & _). cbn [fst]. rewrite A, AW. apply andb_false_r.
      * intros v r A. destruct NA. eauto.
      * intros v q IV WA. destruct (QU v q IV WA).
    + (* the CPU goes on *)
      destruct (poll_net_cpu base designs asm lib p1 hold single CK (pi w) n b c FA CR NR RW) as [F|[(t' & b' & S1 & PL)|[(rs & m & kk & bb & u & j & AS & IU)|[(q & u & j & z & kd & wn & AT & AC & IU & WU & BV)|N1]]]].
      * intros q u j z AT AC. eapply WIN; eauto.
      * destruct NS. left. exact F.
      * exists Cpu, t', (PThen _ _ _ h Cpu t' b'). split; [constructor; [rewrite PI; exact S1 | exact PL]|]. cbn [UrsaBoardPollNet.pnow]. fold b. split; [left; intros v; discriminate|]. split; [|split].
        -- intros v A X. destruct NB. eauto.
        -- intros v r A. destruct NA. eauto.
        -- intros v q IV WA. destruct (QU v q IV WA).
      * destruct NA. exists u, j. split; [exact IU | eauto].
      * destruct NB. exists u. split; [split; [exact IU | exists q, j, z; auto]|]. unfold UrsaBoardPollNetEndless.d_bvalid. rewrite WU. exact BV.
      * destruct NS. right. exists (pi w), n. split; [|exact N1]. fold b. rewrite <- (pr_cpu _ _ _ _ _ _ NR).
        destruct CR as [? BR|? ? ? ? ? ? ? ? ? ? ? ? BR|]; [exact (proj1 BR) | exact (proj1 BR) | assumption].
Qed.

(** From any state of a run, there is a run to where it can end, or an
    infinite one that is fair. *)
Theorem poll_net_run_exists h0 t0 h1: Closed.initial_state N h0 -> star (Closed.step N) tt h0 t0 h1 ->
  (forall t h, star (Closed.step N) tt h1 t h -> poll_net_in_window h) ->
  (exists t h, star (Closed.step N) tt h1 t h /\ poll_net_stops h) \/
  exists (y: nat -> pnhist asm hold single) (tr: nat -> trace) (lb: nat -> label),
    y O = h1 /\ (forall i, net_run_step (lb i) (y i) (tr i) (y (S i))) /\ fair_poll_net y lb.
Proof.
  intros I R0 WIN. destruct (classic (exists t h, star (Closed.step N) tt h1 t h /\ poll_net_stops h)) as [X|NO]; [left; exact X | right].
  set (Q := fun h => exists t, star (Closed.step N) tt h1 t h).
  assert (NEXT: forall h, Q h -> exists x: label * trace * pnhist asm hold single, let (lt, h') := x in net_run_step (fst lt) h (snd lt) h' /\ poll_net_eager (pnow h) (fst lt) (pnow h') /\ Q h').
  { intros h (t & R). destruct (poll_net_eager_step h0 (t0 ** t) h I (star_trans R0 R eq_refl) (WIN _ _ R)) as (l & t' & h' & S1 & E); [intros X; apply NO; eauto|].
    exists (l, t', h'). split; [exact S1|]. split; [exact E|]. exists (t ** t'). eapply star_right; [exact R | | reflexivity]. inversion S1; subst. constructor; assumption. }
  set (nx := fun s: {h | Q h} => constructive_indefinite_description _ (NEXT (proj1_sig s) (proj2_sig s))).
  assert (NQ: forall s, Q (snd (proj1_sig (nx s)))) by (intros s; destruct (nx s) as [[[l t] h'] (A & B0 & C)]; exact C).
  set (ys := fix f i := match i with O => exist Q h1 (ex_intro _ E0 (star_refl _ _ _)) | S i => exist Q _ (NQ (f i)) end).
  exists (fun i => proj1_sig (ys i)), (fun i => snd (fst (proj1_sig (nx (ys i))))), (fun i => fst (fst (proj1_sig (nx (ys i))))).
  assert (ALL: forall i, let l := fst (fst (proj1_sig (nx (ys i)))) in net_run_step l (proj1_sig (ys i)) (snd (fst (proj1_sig (nx (ys i))))) (proj1_sig (ys (S i))) /\ poll_net_eager (pnow (proj1_sig (ys i))) l (pnow (proj1_sig (ys (S i))))).
  { intros i. change (proj1_sig (ys (S i))) with (snd (proj1_sig (nx (ys i)))). destruct (nx (ys i)) as [[[l t] h'] (A & B0 & C)]. exact (conj A B0). }
  split; [reflexivity|]. split; [intros i; exact (proj1 (ALL i))|]. exact (poll_net_eager_fair _ _ (fun i => proj2 (ALL i))).
Qed.

End RUNS.

End BOARD.

(** ** The theorems *)

(** The program next to the netlists of its units, their wrappers and pollers,
    with one strategy for all: its finite runs ([ursa_board_polling_net]); its
    infinite runs, if they are fair, do what the source does; and there are
    such runs, if the program does not end. *)
Theorem ursa_polling_net_runs opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (* and these, before it prints the wrapper; with -poll, [single] is false *)
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: pnhist asm hold single -> prov, let B := poll_net_board base designs asm lib p1 hold single pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_poll_net src base designs asm lib p1 hold single pi t h) /\
        (forall (y: nat -> pnhist asm hold single) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) -> fair_poll_net designs asm p1 hold single y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> poll_net_in_window asm p1 hold single h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ poll_net_stops base designs asm lib p1 hold single h) \/
           exists (y: nat -> pnhist asm hold single) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, poll_net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) /\ fair_poll_net designs asm p1 hold single y lb).
Proof.
  intros PV T OKS. destruct (ursa_polling_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & FIN & INF & _). exists (on_poll_nets base designs asm lib p1 hold single pi). intros B.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  assert (BK: forall h0 t h, Closed.initial_state (polling base designs asm lib p1 hold pi) h0 -> star (Closed.step (polling base designs asm lib p1 hold pi)) tt h0 t h -> backed_poll base designs asm lib p1 pi h)
    by (intros h0 t h I ST; exact (proj2 (FIN h0 t h I ST))).
  split; [|split].
  - apply (poll_net_faithful src base designs asm lib p1 hold single pi CK). intros h0 t h I ST. destruct (FIN h0 t h I ST) as [A (RW & n & FA & CR & _)]. split; [exact A|]. split; [exact RW | eauto].
  - exact (poll_net_endless base designs asm lib p1 hold single CK pi BK src INF).
  - intros h0 I WIN. exact (poll_net_run_exists base designs asm lib p1 hold single CK pi BK h0 E0 h0 I (star_refl _ _ _) WIN).
Qed.

(** So if the source always ends, the circuits do not make it hang. *)
Corollary ursa_polling_net_ends opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> exists t r, beh = Terminates t r) -> 0 < hold ->
      exists pi: pnhist asm hold single -> prov, let B := poll_net_board base designs asm lib p1 hold single pi in
        (forall (y: nat -> pnhist asm hold single) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, poll_net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_poll_net designs asm p1 hold single y lb) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> poll_net_in_window asm p1 hold single h) ->
           exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ poll_net_stops base designs asm lib p1 hold single h).
Proof.
  intros PV T OKS. destruct (ursa_polling_net_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK ENDS HOLD. destruct (X base lib hold single WOK) as (pi & _ & Y & Z); [intros beh BE; destruct (ENDS beh BE) as (t & r & ->); exact I | exact HOLD|].
  exists pi. intros B.
  assert (NO: forall (y: nat -> pnhist asm hold single) tr lb, Closed.initial_state B (y O) -> (forall i, poll_net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_poll_net designs asm p1 hold single y lb).
  { intros y tr lb IY ST FAIR. destruct (Y y tr lb IY ST FAIR) as (beh & BE & RU). destruct (ENDS beh BE) as (t & r & ->). exact RU. }
  split; [exact NO|]. intros h0 IH WIN. destruct (Z h0 IH WIN) as [E|(y & tr & lb & Y0 & ST & FAIR)]; [exact E | exfalso]. subst h0. exact (NO y tr lb IH ST FAIR).
Qed.

End ORDERED.
