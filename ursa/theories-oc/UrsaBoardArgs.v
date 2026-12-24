(** * Ursa Major: constant time, in terms of what the CPU writes

    [UrsaBoardCT.secret_free] asks that the public registers of two units
    hold the same when they have got START.  Here is why they do: a register
    holds the word of the CPU's last write to it ([sent_holds]).  So it is
    enough that the CPU has written the same words to the public registers
    ([secret_free_words]).  Which argument of the call this word is:
    [UrsaStubArgs]. *)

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
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet UrsaCTPort UrsaCTStart UrsaErase UrsaBoardFacts UrsaBoard UrsaBoardCT UrsaBoardErase UrsaOneReq UrsaOneAnswer UrsaBoardOne.
Import ListNotations.

Local Open Scope Z_scope.

Section SENT.

Variable hold: Z.
Variable Y: system.
Notation bhist := (bhist (y_asm Y)).
Notation now h := (bnow (y_asm Y) h).
Notation step_in h := (bstep_in (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) hold (y_pi Y h)).

(** The last write of the CPU to register [r] of unit [u] was of the word
    [w], and it has read nothing from the unit since.  (A unit is clocked
    only while the CPU reads.) *)
Inductive sent (u: int) (r: positive) : bhist -> Z -> Prop :=
  | sent_now h i l t b:
      reached hold Y h -> step_in h (Some (u, i)) l (now h) t b -> bplaced (y_base Y) _ (now h) b ->
      i_wr i = true -> i_widx i = kreg_index (KRpseudo r) -> sent u r (BThen _ h l t b) (i_wdata i)
  | sent_before h x l t b w:
      sent u r h w -> step_in h x l (now h) t b -> bplaced (y_base Y) _ (now h) b ->
      (forall i, x = Some (u, i) -> i_ar i = false /\ (i_wr i = true -> i_widx i <> kreg_index (KRpseudo r))) ->
      sent u r (BThen _ h l t b) w.

Hypothesis BACK: forall h, reached hold Y h -> backed (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) (y_pi Y) h.
Hypothesis OKS: forall kd f, In (kd, f) (y_designs Y) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.

Variables (u: int) (kd: kdesign) (f: RTL.function) (r: positive).
Hypothesis DU: dunit_of (y_designs Y) u = Some (kd, f).
Hypothesis MR: kd_mapped kd (KRpseudo r) = true.

Lemma kreg_of_idx_index z r': kreg_of_idx z = Some r' -> kreg_index r' = z.
Proof.
  unfold kreg_of_idx. repeat match goal with |- context [Coqlib.zeq ?a ?b] => destruct (Coqlib.zeq a b) | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end; intros E; try (injection E as <-; cbn [kreg_index] in *; congruence).
  match type of E with (if ?c then _ else _) = _ => destruct c; [|discriminate] end. injection E as <-. cbn [kreg_index]. rewrite Z2Pos.id by lia. lia.
Qed.

(** A write of the port, and register [r]. *)
Lemma put_reg e idx z: regs_of kd (kput kd e idx z) (KRpseudo r) = if Z.eqb idx (kreg_index (KRpseudo r)) then mask 64 z else regs_of kd e (KRpseudo r).
Proof.
  rewrite (regs_krel kd _ _ (KRpseudo r) (krel_put kd _ _ idx z (krel_regs kd e))), kwrite_idx.
  destruct (kmap kd (KRpseudo r)) as [k|] eqn:K; [|destruct (kmap_mapped kd _ MR K)].
  destruct (Z.eqb_spec idx (kreg_index (KRpseudo r))) as [->|N].
  - unfold kreg_of_widx. rewrite kreg_of_pseudo. unfold kset. destruct (kreg_eq _ _); [reflexivity | congruence].
  - destruct (kreg_of_widx idx) as [r'|] eqn:W; [|reflexivity]. unfold kset. destruct (kreg_eq (KRpseudo r) r') as [<-|]; [|reflexivity]. exfalso. apply N.
    unfold kreg_of_widx in W. destruct (kreg_of_idx idx) as [r1|] eqn:R1; [|discriminate]. symmetry. apply kreg_of_idx_index. rewrite R1. destruct r1; congruence.
Qed.

(** The unit's register, and the CPU, which does not wait. *)
Definition holds (h: bhist) (z: Z) : Prop :=
  exists w, b_dev _ (now h) u = existT _ kd w /\ c_waiting (snd (fst w)) = false /\ c_reading (snd (fst w)) = false /\ stB kd (fst (fst (fst w))) (KRpseudo r) = z.

(** A write to the unit. *)
Lemma after_write h i l t b w: reached hold Y h -> step_in h (Some (u, i)) l (now h) t b -> i_wr i = true -> b_dev _ (now h) u = existT _ kd w ->
  exists w', b_dev _ b u = existT _ kd w' /\ c_waiting (snd (fst w')) = false /\ c_reading (snd (fst w')) = false /\
    stB kd (fst (fst (fst w'))) (KRpseudo r) = if Z.eqb (i_widx i) (kreg_index (KRpseudo r)) then mask 64 (i_wdata i) else stB kd (fst (fst (fst w))) (KRpseudo r).
Proof.
  intros RE ST IW WU. destruct (BACK _ RE) as (RW & n & FA & BR). pose proof (proj1 (OKS _ _ (in_designs _ _ _ _ DU))) as BK.
  destruct (brel_wrapper _ _ _ _ n _ u kd f w BR DU WU) as (e2 & e & P0 & PR & MODE).
  revert ST WU BR MODE. generalize (now h). intros B ST WU BR MODE.
  inversion ST as [| |s W pm o u1 kd1 w1 i1 IU W1 CA RD AR|s rs m m' s' W pm o u1 kd1 w1 i1 kk bb j bits ASK IU W1 CA RD PL SE AF|s rs m s' W pm o u1 kd1 w1 i1 kk bb j v AT FS PC ARG IU W1 WIN WX IW1 IX1 IA FI EN AF]; subst;
    try (destruct CA as (_ & _ & X); congruence).
  cbn [b_dev b_pm b_cpu b_own] in *. rewrite WU in W1. pose proof (f_equal (@projT1 _ _) W1) as EK. cbn [projT1] in EK. subst kd1. apply Eqdep.EqdepTheory.inj_pair2 in W1. subst w1.
  set (S := with_mem kd w pm) in *. pose proof (access_write (y_prog Y) kk _ _ _ _ _ _ FS PC ARG) as AC2.
  destruct MODE as [Q|(rs1 & m1 & j1 & AT1 & AC1 & _ & PH)].
  2: { exfalso. pose proof (sd_at_external_determ (Asm.semantics_determinate _ _) _ _ _ AT AT1) as EQ. injection EQ as <- <-. exact (read_or_write _ _ RW _ _ _ _ _ _ (some_design _ _ _ DU) AC2 AC1). }
  assert (EC: fst n = s) by exact (proj1 BR).
  destruct (fc_acc _ _ _ _ _ _ _ FA (rs, m) u j (Some v) kd f ltac:(rewrite EC; exact AT) AC2 DU) as [ON _]. rewrite <- IX1 in ON.
  destruct (calm_next hold kd i S (qu_wait _ _ _ Q)) as [C1 C2]. rewrite IA in C1.
  exists (parts_of kd (wcycle hold kd i S)). split; [apply bupd_same|]. split; [exact C1|]. split; [exact C2|].
  destruct (rest_write _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i S (qu_rest _ _ _ Q) IW) as (_ & _ & U').
  assert (X0: ix (i_widx i)) by (rewrite IX1; unfold ix, window in *; lia).
  pose proof (proj1 (port_write kd BK (given _ (uview_of kd) S) _ _ (i_wdata i) _ e X0 (qu_ix _ _ _ Q) ON (qu_port _ _ _ Q))) as P1.
  change (stB kd (s_u _ (step _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i S)) (KRpseudo r) =
          if Z.eqb (i_widx i) (kreg_index (KRpseudo r)) then mask 64 (i_wdata i) else stB kd (s_u _ S) (KRpseudo r)).
  rewrite U', (stB_regs kd _ e (KRpseudo r) (qu_port _ _ _ Q) MR). etransitivity; [exact (stB_regs kd _ _ _ P1 MR) | apply put_reg].
Qed.

(** Another step. *)
Lemma after_other h x l t b z: reached hold Y h -> step_in h x l (now h) t b ->
  (forall i, x = Some (u, i) -> i_ar i = false /\ (i_wr i = true -> i_widx i <> kreg_index (KRpseudo r))) ->
  holds h z -> exists w, b_dev _ b u = existT _ kd w /\ c_waiting (snd (fst w)) = false /\ c_reading (snd (fst w)) = false /\ stB kd (fst (fst (fst w))) (KRpseudo r) = z.
Proof.
  intros RE ST N (w & WU & WA & RD0 & V).
  assert (D: (exists i, x = Some (u, i)) \/ forall i, x <> Some (u, i)).
  { destruct x as [[u' i]|]; [|right; discriminate]. destruct (Int.eq_dec u' u) as [->|NE]; [eauto | right; intros j E; injection E as E _; auto]. }
  destruct D as [(i & ->)|D]; [|exists w; rewrite (others_leave _ _ _ _ _ _ _ _ _ _ _ _ _ ST D); auto].
  destruct (N i eq_refl) as [IA NW]. destruct (i_wr i) eqn:IW.
  { destruct (after_write h i l t b w RE ST IW WU) as (w' & A & B & C & E). exists w'. specialize (NW eq_refl). apply Z.eqb_neq in NW. rewrite NW in E. rewrite E. auto. }
  destruct (BACK _ RE) as (RW & n & FA & BR). pose proof (proj1 (OKS _ _ (in_designs _ _ _ _ DU))) as BK.
  destruct (brel_wrapper _ _ _ _ n _ u kd f w BR DU WU) as (e2 & e & P0 & PR & MODE).
  revert ST WU BR MODE. generalize (now h). intros B ST WU BR MODE.
  inversion ST as [| |s W pm o u1 kd1 w1 i1 IU W1 CA RD AR|s rs m m' s' W pm o u1 kd1 w1 i1 kk bb j bits ASK IU W1 CA RD PL SE AF|s rs m s' W pm o u1 kd1 w1 i1 kk bb j v AT FS PC ARG IU W1 WIN WX IW1 IX1 IA1 FI EN AF]; subst; try congruence;
    cbn [b_dev b_pm b_cpu b_own] in *; rewrite WU in W1; pose proof (f_equal (@projT1 _ _) W1) as EK; cbn [projT1] in EK; subst kd1; apply Eqdep.EqdepTheory.inj_pair2 in W1; subst w1; [|congruence].
  set (S := with_mem kd w pm) in *.
  destruct MODE as [Q|(rs1 & m1 & j1 & _ & _ & _ & PH)]; [|exfalso; destruct (phase_waits _ _ _ _ _ _ _ PH) as [K|K]; [change (c_waiting (snd (fst w)) = true) in K | change (c_reading (snd (fst w)) = true) in K]; congruence].
  destruct (calm_next hold kd i S WA) as [C1 C2]. rewrite IA in C1.
  exists (parts_of kd (wcycle hold kd i S)). split; [apply bupd_same|]. split; [exact C1|]. split; [exact C2|].
  pose proof (still_same hold kd e i S BK CA (qu_ix _ _ _ Q) (re_fsm _ _ (qu_rest _ _ _ Q)) WA (qu_port _ _ _ Q)) as P1.
  change (stB kd (s_u _ (wcycle hold kd i S)) (KRpseudo r) = stB kd (s_u _ S) (KRpseudo r)). rewrite (stB_regs kd _ e _ P1 MR), (stB_regs kd _ e _ (qu_port _ _ _ Q) MR). reflexivity.
Qed.

Theorem sent_holds h w: sent u r h w -> holds_reg Y u h r = mask 64 w.
Proof.
  intros S. enough (H: reached hold Y h /\ holds h (mask 64 w)).
  { destruct H as (_ & w0 & E & _ & _ & V). unfold holds_reg. rewrite E. exact V. }
  induction S as [h i l t b RE ST PL IW IX|h x l t b w S (RE & H) ST PL N].
  - split; [exact (reached_then hold Y _ _ _ _ _ RE ST PL)|].
    assert (WU: exists w, b_dev _ (now h) u = existT _ kd w).
    { destruct (BACK _ RE) as (_ & n & _ & [_ [(_ & _ & _ & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & _ & _ & _ & _ & _ & OT & _)]]).
      - destruct (Q u kd f I DU) as (w0 & _ & _ & A & _). eauto.
      - destruct (Int.eq_dec u u0) as [->|NE]; [rewrite DU in D0; injection D0 as <- <-; eauto|]. destruct (OT u kd f NE DU) as (w0 & _ & _ & A & _). eauto. }
    destruct WU as (w & WU). destruct (after_write h i l t b w RE ST IW WU) as (w' & A & B & C & E). exists w'. rewrite IX, Z.eqb_refl in E. auto.
  - split; [exact (reached_then hold Y _ _ _ _ _ RE ST PL)|]. exact (after_other h x l t b _ RE ST N H).
Qed.

End SENT.

(** Two units of the same accepted design have just got START, and the last
    words that the CPU has written to the public registers are the same.
    Then what is seen of them is alike. *)
Definition secret_free_words (hold: Z) (Y1 Y2: system) : Prop :=
  forall u1 u2 kd f1 f2 pub, dunit_of (y_designs Y1) u1 = Some (kd, f1) -> dunit_of (y_designs Y2) u2 = Some (kd, f2) -> accepted kd pub ->
  forall h1 h2, just_started hold Y1 u1 h1 -> just_started hold Y2 u2 h2 ->
    (forall r, In r pub -> kd_mapped kd (KRpseudo r) = true /\ exists w, sent hold Y1 u1 r h1 w /\ sent hold Y2 u2 r h2 w) ->
  forall cs1 h1' cs2 h2', watched hold Y1 u1 h1 cs1 h1' -> watched hold Y2 u2 h2 cs2 h2' -> alike cs1 cs2.

Theorem boards_words hold Y1 Y2: sound hold Y1 -> sound hold Y2 -> secret_free_words hold Y1 Y2.
Proof.
  intros S1 S2 u1 u2 kd f1 f2 pub D1 D2 A h1 h2 J1 J2 PB. apply (boards_secret_free hold Y1 Y2 S1 S2 u1 u2 kd f1 f2 pub D1 D2 A h1 h2 J1 J2).
  intros r IN. destruct (PB r IN) as (M & w & W1 & W2).
  rewrite (sent_holds hold Y1 (proj1 S1) (proj2 S1) u1 kd f1 r D1 M h1 w W1), (sent_holds hold Y2 (proj1 S2) (proj2 S2) u2 kd f2 r D2 M h2 w W2). reflexivity.
Qed.

(** With the correctness of the program. *)
Theorem ursa_board_words opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        let Y := mksystem base designs asm lib p1 pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board src base designs asm lib p1 hold pi t h) /\
        secret_free hold Y Y /\ secret_free_words hold Y Y.
Proof.
  intros PV T OKS. destruct (sound_board opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE. destruct (X base lib hold SAFE) as (pi & F & S). exists pi.
  split; [exact F|]. split; [exact (boards_secret_free _ _ _ S S) | exact (boards_words _ _ _ S S)].
Qed.
