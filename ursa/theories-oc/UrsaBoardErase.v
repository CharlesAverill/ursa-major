(** * Ursa Major: what a call leaves in a unit, on the board

    [UrsaBoardCT] is about what is seen during a call.  Here is what is
    left when the CPU gets the answer DONE, in the same two runs: of all
    registers that the unit's port can read, only [ret] can differ
    ([nothing_left]).  The design has to pass [erase_ok]; those compiled
    with -fhw-erase are made to. *)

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
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet UrsaCTPort UrsaCTStart UrsaErase UrsaBoardFacts UrsaBoard UrsaBoardCT.
Import ListNotations.

Local Open Scope Z_scope.

Section ONE.

Variable hold: Z.
Variable Y: system.
Notation now h := (bnow (y_asm Y) h).
Hypothesis BACK: forall h, reached hold Y h -> backed (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) (y_pi Y) h.
Hypothesis OKS: forall kd f, In (kd, f) (y_designs Y) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.

(** A register of the unit in the wrapper of [u]. *)
Definition port_reg (u: int) (h: bhist (y_asm Y)) (r: kreg) : Z :=
  let w := b_dev _ (now h) u in stB (projT1 w) (fst (fst (fst (projT2 w)))) r.

(** Between two cycles of the wrapper. *)
Lemma no_cycle u kd h h' w: watched hold Y u h nil h' -> at_work hold Y u kd h w -> at_work hold Y u kd h' w.
Proof.
  intros WT. remember (@nil (bus_wires * inputs)) as l eqn:EL. induction WT as [h|h x l t b h' cs ST PL N WT IH|]; intros (RE & WU & WK); [split; auto | | discriminate].
  apply (IH EL). split; [exact (reached_then _ _ _ _ _ _ _ RE ST PL)|]. cbn [bnow].
  rewrite (others_leave _ _ _ _ _ _ _ _ _ _ _ _ _ ST N). split; [exact WU | exact WK].
Qed.

(** The answer DONE is given only for a unit that is DONE. *)
Lemma done_rests u kd f h w: dunit_of (y_designs Y) u = Some (kd, f) -> at_work hold Y u kd h w ->
  let S := with_mem kd w (b_pm _ (now h)) in says_done (seen kd S true) ->
  r_fsm (s_r _ S) = IDLE /\ stB kd (s_u _ S) KRstatus = st_done /\ stB kd (s_u _ S) KRcmd = cmd_none.
Proof.
  intros DU (RE & WU & [WI _]) S [AN SD]. destruct (BACK _ RE) as (RW & n & FA & BR).
  pose proof (proj1 (OKS _ _ (in_designs _ _ _ _ DU))) as BK.
  destruct (brel_wrapper _ _ _ _ n _ u kd f w BR DU WU) as (e2 & e & P0 & PR & MODE). fold S in MODE, WI.
  unfold seen in AN, SD. cbn [w_answer w_state] in AN, SD. rewrite AN, (WI (or_intror AN)) in SD. cbn [andb kreg_index Z.eqb Pos.eqb] in SD.
  destruct MODE as [Q|(rs1 & m1 & j1 & AT1 & AC1 & WIN & PH)]; [pose proof (qu_read _ _ _ Q); congruence|].
  inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE1|O IM BY R P1 WA RE1|s1 ch src nx za zd O IM BY P1 STO SI RE1|O IM BY R PO WA _ X PS JW SH CI|ch src nx za zd pm0 O IM BY MS STO R PO WA _ X J BF PS LT]; try congruence.
  - split; [exact (re_fsm _ _ R)|]. assert (J1: Int.unsigned j1 = 1) by (rewrite <- CI; exact (WI (or_intror AN))).
    rewrite (SH e2 0 (fun _ _ _ => 0) PR), J1 in SD. destruct (port_idle kd BK (fun _ _ _ => 0) 1 0 e2 e ltac:(unfold ix; lia) PR) as [_ RD]. cbv zeta in RD.
    assert (ON: idx_on kd 1) by (intros r _ E; destruct r; try reflexivity; cbn [kreg_index] in E; lia).
    rewrite (RD (stB kd (s_u _ S) KRstatus) ON (st_get kd _ _ PS)) in SD. unfold UrsaBusNet.seen in SD. rewrite (cmd_get kd _ _ PS) in SD.
    cbn [kreg_index Z.eqb Pos.eqb] in SD. destruct (Z.eqb_spec (stB kd (s_u _ S) KRcmd) 0) as [K|]; [|discriminate]. injection SD as SD. auto.
  - rewrite LT in SD. discriminate.
Qed.

End ONE.

(** In a run of each of two boards, units of the same accepted design have
    got START, with the same public registers ([UrsaBoardCT.secret_free]).
    The bus had the same timing in all clock cycles since, and now the CPU
    gets the answer DONE, for the first time.  Then the units hold the same
    in all registers, but for [ret]. *)
Definition nothing_left (hold: Z) (Y1 Y2: system) : Prop :=
  forall u1 u2 kd f1 f2 pub, dunit_of (y_designs Y1) u1 = Some (kd, f1) -> dunit_of (y_designs Y2) u2 = Some (kd, f2) ->
  accepted kd pub -> erase_ok kd = true ->
  forall h1 h2, just_started hold Y1 u1 h1 -> just_started hold Y2 u2 h2 ->
    (forall r, In r pub -> holds_reg Y1 u1 h1 r = holds_reg Y2 u2 h2 r) ->
  forall cs1 h1' cs2 h2', watched hold Y1 u1 h1 cs1 h1' -> watched hold Y2 u2 h2 cs2 h2' ->
    Forall2 (fun x1 x2 => same_bus (snd x1) (snd x2)) cs1 cs2 ->
    (forall x, In x cs1 -> ~ says_done (fst x)) -> says_done (wires_at Y1 u1 h1') ->
  forall r, kd_mapped kd r = true -> r <> KRret -> port_reg Y1 u1 h1' r = port_reg Y2 u2 h2' r.

Theorem boards_nothing_left hold Y1 Y2: sound hold Y1 -> sound hold Y2 -> nothing_left hold Y1 Y2.
Proof.
  intros [K1 O1] [K2 O2] u1 u2 kd f1 f2 pub D1 D2 (y & c & NL & CK & NC & SO) EO h1 h2 S1 S2 PB cs1 h1' cs2 h2' W1 W2 T ND DN.
  pose proof (check_no_upcalls _ _ _ _ NL CK NC) as OK. destruct (O1 _ _ (in_designs _ _ _ _ D1)) as (BO & RO & NF).
  destruct (started_ongoing hold Y1 Y2 K1 O1 K2 O2 u1 u2 kd f1 f2 c pub D1 D2 h1 h2 S1 S2 PB) as (w1 & w2 & A1 & A2 & ON & CM1 & CM2).
  assert (CL: forall w, (forall pm, stB kd (s_u _ (with_mem kd w pm)) KRcmd <> cmd_none /\ exists e, port_rel kd (s_u _ (with_mem kd w pm)) e) -> forall pm, clean kd (with_mem kd w pm)).
  { intros w H pm. destruct (H pm) as (N & e & P). exists e. split; [exact P|]. intros _ C. exfalso. apply N. rewrite (stB_regs kd _ e KRcmd P eq_refl). exact C. }
  pose proof (CL w1 CM1) as C1. pose proof (CL w2 CM2) as C2. clear CL CM1 CM2 S1 S2 PB CK.
  revert h1 h2 w1 w2 W1 W2 A1 A2 ON C1 C2. induction T as [|x1 x2 cs1 cs2 T0 _ IH]; intros h1 h2 w1 w2 W1 W2 A1 A2 ON C1 C2.
  - pose proof (no_cycle hold Y1 u1 kd h1 h1' w1 W1 A1) as (R1 & U1 & Q1). pose proof (no_cycle hold Y2 u2 kd h2 h2' w2 W2 A2) as (_ & U2 & _).
    unfold wires_at in DN. rewrite U1 in DN. cbn [projT1 projT2] in DN.
    destruct (done_rests hold Y1 K1 O1 u1 kd f1 h1' w1 D1 (conj R1 (conj U1 Q1)) DN) as (F & ST & CM).
    intros r M N. unfold port_reg. rewrite U1, U2. cbn [projT1 projT2].
    exact (clean_same kd no_upcalls c pub RO NF _ _ (ON (b_pm _ (bnow _ h1')) (b_pm _ (bnow _ h2'))) F (C1 _) (C2 _) ST CM r M N).
  - destruct (next_cycle hold Y1 K1 O1 u1 kd f1 _ _ _ _ _ D1 W1 A1) as (pm1 & g1 & g1' & G1 & _ & W1' & E1 & X1).
    destruct (next_cycle hold Y2 K2 O2 u2 kd f2 _ _ _ _ _ D2 W2 A2) as (pm2 & g2 & g2' & G2 & _ & W2' & E2 & X2).
    pose proof (ongoing_seen kd no_upcalls c pub SO RO NF true _ _ (ON pm1 pm2)) as SE.
    pose proof (ongoing_fsm kd c pub _ _ (ON pm1 pm2)) as FF. pose proof (ND x1 (or_introl eq_refl)) as N1.
    destruct (X1 (fun F => proj1 (ongoing_own kd c pub _ _ (ON pm1 pm2) F))) as [P1 [D|(w1' & A1' & Q1)]]; [contradiction|].
    destruct (X2 (fun F => proj2 (ongoing_own kd c pub _ _ (ON pm1 pm2) (eq_trans FF F)))) as [P2 [D|(w2' & A2' & Q2)]]; [exfalso; apply N1; rewrite E1, SE, <- E2; exact D|].
    pose proof (ongoing_step kd no_upcalls c pub OK SO BO RO NF hold true _ _ _ _ (ON pm1 pm2) T0 P1 P2 (no_data kd no_upcalls true _ _ eq_refl)) as ON'.
    apply (IH ltac:(intros x I; apply ND; right; exact I) g1' g2' w1' w2' W1' W2' A1' A2').
    + intros q1 q2. rewrite Q1, Q2. exact (ongoing_mem kd c pub _ _ q1 q2 ON').
    + intros q. rewrite Q1. exact (clean_step kd no_upcalls c pub OK SO EO BO hold true _ _ _ (ON pm1 pm2) P1 (C1 pm1)).
    + intros q. rewrite Q2. exact (clean_step kd no_upcalls c pub OK SO EO BO hold true _ _ _ (ongoing_sym kd no_upcalls c pub _ _ (ON pm1 pm2)) P2 (C2 pm2)).
Qed.

(** ** With the correctness of the program *)

Theorem ursa_board_erase opts p asm designs:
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
        secret_free hold Y Y /\ nothing_left hold Y Y.
Proof.
  intros PV T OKS. destruct (sound_board opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE. destruct (X base lib hold SAFE) as (pi & F & S). exists pi.
  split; [exact F|]. split; [exact (boards_secret_free _ _ _ S S) | exact (boards_nothing_left _ _ _ S S)].
Qed.
