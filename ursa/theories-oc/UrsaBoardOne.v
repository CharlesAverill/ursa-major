(** * Ursa Major: the board, with wrappers that keep one answer

    [UrsaBoard.board] has the wrappers of [UrsaAdapterFsm.step], with a
    register per load.  ursa-hwgen prints one with a single register for the
    answers if [single_ok] accepts the design ([UrsaOneAnswer.step1]).
    [board1] is the board on which each wrapper is of the one kind or the
    other.  Its rules ([bstep1]) are those of [UrsaBoardCT.bstep_in], but for
    the wrapper's clock cycle ([cycle1]).

    [run_full], [step_back]: read with the wires in place of the registers
    ([full_b]), its runs are those of [board], step by step.  So
    [ursa_board_one]: what is proved of [board] (the program does what its
    source does; the timing is the same for all secrets; the units are
    cleared) holds for [board1]. *)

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
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet UrsaCTPort UrsaCTStart UrsaErase UrsaBoardFacts UrsaBoard UrsaBoardCT UrsaBoardErase UrsaOneReq UrsaOneAnswer.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The wrappers *)

(** A register per load, or one for all. *)
Inductive aregs : Type := Each (r: regs) | One (r: regs1).

Definition parts1 (kd: kdesign) : Type := (kenv (bus_design kd) * aregs * cregs * slave)%type.
Definition wrapper1 : Type := { kd: kdesign & parts1 kd }.

Section WRAPPER.

Variable hold: Z.
Variable kd: kdesign.
Notation U := (kenv (bus_design kd)).

Definition sys1_of (u: U) (r: regs1) (c: cregs) (b: slave) (pm: Z -> Z) : sys1 U := mksys1 U u r c b pm.

(** A clock cycle: the wrapper, and the memory. *)
Definition cycle1 (i: inputs) (w: parts1 kd) (pm: Z -> Z) : parts1 kd * (Z -> Z) :=
  let '(u, r, c, b) := w in
  match r with
  | Each r => let s := wcycle hold kd i (mksys _ u r c b pm) in ((s_u _ s, Each (s_r _ s), s_c _ s, s_b _ s), s_m _ s)
  | One r => let s := step1 U (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i (sys1_of u r c b pm) in
             ((s1_u _ s, One (s1_r _ s), s1_c _ s, s1_b _ s), s1_m _ s)
  end.

(** With the wires [lat] in place of registers. *)
Definition full_w (w: parts1 kd) : parts kd :=
  let '(u, r, c, b) := w in (u, match r with Each r => r | One r => regs_of1 (v_reqs (uview_of kd u)) r end, c, b).

(** What is true of the wrapper. *)
Definition ok_w (w: parts1 kd) : Prop :=
  let '(u, r, c, b) := w in
  match r with Each _ => True | One r => single_ok kd = true /\ forall pm, inv1 U (uview_of kd) (sys1_of u r c b pm) end.

Hypothesis OK: bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.

Lemma one_made: single_ok kd = true -> forall u, (made (v_reqs (uview_of kd u)) <= 1)%nat.
Proof. intros S u. exact (single_sound kd S (stB kd u)). Qed.

Lemma inv1_mem u r c b pm pm': inv1 U (uview_of kd) (sys1_of u r c b pm) -> inv1 U (uview_of kd) (sys1_of u r c b pm').
Proof. intros [X I]. constructor; [exact X | exact I]. Qed.

Lemma cycle_full i w pm: ok_w w -> in_ok i ->
  let S' := wcycle hold kd i (with_mem kd (full_w w) pm) in
  full_w (fst (cycle1 i w pm)) = parts_of kd S' /\ snd (cycle1 i w pm) = s_m _ S' /\ ok_w (fst (cycle1 i w pm)).
Proof.
  destruct w as [[[u r] c] b]. intros O IO S'. destruct OK as (BK & RQ & NF). destruct r as [r|r]; [split; [reflexivity|]; split; [reflexivity | exact I]|].
  destruct O as [SO IV].
  destruct (one_step U (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true (one_made SO) (args_ok kd RQ NF)
              (fun w z xt u => idle_uview kd BK RQ NF w z xt u) i (sys1_of u r c b pm) (IV pm) IO) as [E V].
  change (step U (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i (full U (uview_of kd) (sys1_of u r c b pm))) with S' in E.
  split; [rewrite <- E; reflexivity|]. split; [rewrite <- E; reflexivity|]. split; [exact SO|]. intros pm'. exact (inv1_mem _ _ _ _ _ pm' V).
Qed.

End WRAPPER.

(** ** The board *)

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation bstate := (bstate asm).
Notation mkb := (mkb asm).
Notation asks := (asks asm p1).
Notation bstep_in := (bstep_in base designs asm lib p1 hold).

Definition bdev1 : Type := int -> wrapper1.
Definition bupd1 (W: bdev1) (u: int) (x: wrapper1) : bdev1 := fun v => if Int.eq_dec v u then x else W v.
Record bstate1 : Type := mkb1 { b1_cpu: cpu; b1_dev: bdev1; b1_pm: Z -> Z; b1_own: option (memory_chunk * Z * Z) }.

(** The rules of [bstep_in]; [cycle1] is the clock cycle. *)
Inductive bstep1 (a: prov) : option (int * inputs) -> label -> bstate1 -> trace -> bstate1 -> Prop :=
  | o_prog s t s' W pm pm' o:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> image base (asm_mem (snd s')) pm' -> bytes pm' ->
      bstep1 a None Cpu (mkb1 s W pm o) t (mkb1 s' W pm' o)
  | o_lib s q t r s' W pm pm' o:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      image base (asm_mem (snd s')) pm' -> bytes pm' ->
      bstep1 a None Cpu (mkb1 s W pm o) t (mkb1 s' W pm' o)
  | o_cycle s W pm o u kd w i:
      is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = false ->
      (i_ar i = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) ->
      bstep1 a (Some (u, i)) (Clock u) (mkb1 s W pm o) E0
        (mkb1 s (bupd1 W u (existT _ kd (fst (cycle1 hold kd i w pm)))) (snd (cycle1 hold kd i w pm))
           (match posting kd (with_mem kd (full_w kd w) pm) with Some x => Some x | None => o end))
  | o_answer s rs m m' s' W pm o u kd w i kk b j bits:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = true ->
      plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees base a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      bstep1 a (Some (u, i)) (read_label u j bits) (mkb1 s W pm o) E0
        (mkb1 s' (bupd1 W u (existT _ kd (fst (cycle1 hold kd i w pm)))) (snd (cycle1 hold kd i w pm)) None)
  | o_write s rs m s' W pm o u kd w i kk b j v:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false ->
      r_fsm (snd (fst (fst (full_w kd w)))) = IDLE -> encodes (penc base) v (i_wdata i) ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      bstep1 a (Some (u, i)) Cpu (mkb1 s W pm o) E0
        (mkb1 s' (bupd1 W u (existT _ kd (fst (cycle1 hold kd i w pm)))) (snd (cycle1 hold kd i w pm)) o).

(** The start.  A wrapper keeps one answer only for a design that passes
    [single_ok]; its registers are 0. *)
Definition reset_ok1 (kd: kdesign) (w: parts1 kd) : Prop :=
  reset_ok kd (full_w kd w) /\ match snd (fst (fst w)) with Each _ => True | One _ => single_ok kd = true end.

Definition binit1 (b: bstate1) : Prop :=
  (exists q, start_asm (erased p1) q /\ Smallstep.initial_state L q (b1_cpu b)) /\ layout base (asm_mem (snd (b1_cpu b))) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b1_dev b u = existT _ kd w /\ reset_ok1 kd w) /\
  image base (asm_mem (snd (b1_cpu b))) (b1_pm b) /\ bytes (b1_pm b) /\ b1_own b = None.

(** *** As a state of [board] *)

Definition full_x (x: wrapper1) : wrapper := existT _ (projT1 x) (full_w _ (projT2 x)).
Definition full_b (b: bstate1) : bstate := mkb (b1_cpu b) (fun u => full_x (b1_dev b u)) (b1_pm b) (b1_own b).

Hypothesis OKS: forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.

Definition ok_b (b: bstate1) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b1_dev b u = existT _ kd w /\ ok_w kd w.

Lemma full_upd W u kd w: (fun v => full_x (bupd1 W u (existT _ kd w) v)) = bupd (fun v => full_x (W v)) u (existT _ kd (full_w kd w)).
Proof. apply FunctionalExtensionality.functional_extensionality. intros v. unfold bupd1, bupd. destruct (Int.eq_dec v u); reflexivity. Qed.

Lemma ok_unit b u kd w: ok_b b -> is_unit designs u -> b1_dev b u = existT _ kd w -> (bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) /\ ok_w kd w.
Proof.
  intros O ((kd0 & f) & D) E. destruct (O _ _ _ D) as (w0 & E0 & V). rewrite E in E0. pose proof (f_equal (@projT1 _ _) E0) as K. cbn [projT1] in K. subst kd0.
  apply Eqdep.EqdepTheory.inj_pair2 in E0. subst w0. split; [exact (OKS _ _ (dunit_of_in _ _ _ _ D)) | exact V].
Qed.

Lemma ok_upd b s' u kd w w' pm o: ok_b b -> b1_dev b u = existT _ kd w -> ok_w kd w' -> ok_b (mkb1 s' (bupd1 (b1_dev b) u (existT _ kd w')) pm o).
Proof.
  intros O E V v kd1 f D. cbn [b1_dev]. unfold bupd1. destruct (Int.eq_dec v u) as [->|]; [|exact (O _ _ _ D)].
  destruct (O _ _ _ D) as (w1 & E1 & _). rewrite E in E1. pose proof (f_equal (@projT1 _ _) E1) as K. cbn [projT1] in K. subst kd1. eauto.
Qed.

Lemma calm_in i: calm i -> in_ok i.
Proof. intros (A & B & _). unfold in_ok, ix, window in *. lia. Qed.

(** The parts of a wrapper that the rules look at are the same. *)
Lemma full_unit kd w: fst (fst (fst (full_w kd w))) = fst (fst (fst w)).
Proof. destruct w as [[[? ?] ?] ?]. reflexivity. Qed.
Lemma full_cregs kd w: snd (fst (full_w kd w)) = snd (fst w).
Proof. destruct w as [[[? ?] ?] ?]. reflexivity. Qed.

(** The state after a clock cycle of the wrapper [w] of [u]. *)
Lemma full_after s' W u kd w pm i o: (bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) -> ok_w kd w -> in_ok i ->
  let S' := wcycle hold kd i (with_mem kd (full_w kd w) pm) in
  full_b (mkb1 s' (bupd1 W u (existT _ kd (fst (cycle1 hold kd i w pm)))) (snd (cycle1 hold kd i w pm)) o) =
  mkb s' (bupd (fun v => full_x (W v)) u (existT _ kd (parts_of kd S'))) (s_m _ S') o.
Proof.
  intros K O I S'. destruct (cycle_full hold kd K i w pm O I) as (E1 & E2 & _). fold S' in E1, E2. unfold full_b. cbn [b1_cpu b1_dev b1_pm b1_own].
  rewrite full_upd, E1, E2. reflexivity.
Qed.

Theorem step_full a x l b t b': ok_b b -> bstep1 a x l b t b' -> bstep_in a x l (full_b b) t (full_b b') /\ ok_b b'.
Proof.
  intros O ST. inversion ST as [s t0 s' W pm pm' o S1 IM BY|s q t0 r s' W pm pm' o A N E F IM BY|s W pm o u kd w i IU WU CA RE AR|s rs m m' s' W pm o u kd w i kk bb j bits ASK IU WU CA RE PL SE AF|s rs m s' W pm o u kd w i kk bb j v AT FS PC ARG IU WU WIN WX IW IX IA FI EN AF]; subst.
  - split; [apply i_prog; assumption | exact O].
  - split; [eapply i_lib; eassumption | exact O].
  - destruct (ok_unit _ _ _ _ O IU WU) as [K V]. pose proof (calm_in _ CA) as I. split; [|exact (ok_upd _ _ _ _ _ _ _ _ O WU (proj2 (proj2 (cycle_full hold kd K i w pm V I))))].
    rewrite full_after by assumption. eapply i_cycle; eauto; [cbn [b1_dev]; rewrite WU; reflexivity | rewrite full_cregs; exact RE].
  - destruct (ok_unit _ _ _ _ O IU WU) as [K V]. pose proof (calm_in _ CA) as I. split; [|exact (ok_upd _ _ _ _ _ _ _ _ O WU (proj2 (proj2 (cycle_full hold kd K i w pm V I))))].
    rewrite full_after by assumption. eapply i_answer; eauto; [cbn [b1_dev]; rewrite WU; reflexivity | rewrite full_cregs; exact RE | rewrite full_unit; exact PL].
  - destruct (ok_unit _ _ _ _ O IU WU) as [K V]. assert (I: in_ok i) by (unfold in_ok, ix, window in *; lia).
    split; [|exact (ok_upd _ _ _ _ _ _ _ _ O WU (proj2 (proj2 (cycle_full hold kd K i w pm V I))))].
    rewrite full_after by assumption. eapply i_write; eauto. cbn [b1_dev]; rewrite WU; reflexivity.
Qed.

Lemma full_inv (W: bdev1) u kd w: full_x (W u) = existT _ kd w -> exists w1, W u = existT _ kd w1 /\ w = full_w kd w1.
Proof.
  destruct (W u) as [kd1 w1]. unfold full_x. cbn [projT1 projT2]. intros E. pose proof (f_equal (@projT1 _ _) E) as K. cbn [projT1] in K. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in E. eauto.
Qed.

Theorem step_back a x l b t B': ok_b b -> bstep_in a x l (full_b b) t B' -> exists b', bstep1 a x l b t b' /\ full_b b' = B'.
Proof.
  intros O ST. destruct b as [s0 W0 pm0 o0]. unfold full_b in ST. cbn [b1_cpu b1_dev b1_pm b1_own] in ST.
  inversion ST as [s t0 s' W pm pm' o S1 IM BY|s q t0 r s' W pm pm' o A N E F IM BY|s W pm o u kd w i IU WU CA RE AR|s rs m m' s' W pm o u kd w i kk bb j bits ASK IU WU CA RE PL SE AF|s rs m s' W pm o u kd w i kk bb j v AT FS PC ARG IU WU WIN WX IW IX IA FI EN AF]; subst.
  - eexists. split; [apply o_prog; eassumption | reflexivity].
  - eexists. split; [eapply o_lib; eassumption | reflexivity].
  - destruct (full_inv _ _ _ _ WU) as (w1 & W1 & ->). destruct (ok_unit _ _ _ _ O IU W1) as [K V]. pose proof (calm_in _ CA) as I. rewrite full_cregs in RE.
    eexists. split; [eapply o_cycle; eauto | apply full_after; assumption].
  - destruct (full_inv _ _ _ _ WU) as (w1 & W1 & ->). destruct (ok_unit _ _ _ _ O IU W1) as [K V]. pose proof (calm_in _ CA) as I. rewrite full_cregs in RE. rewrite full_unit in PL.
    eexists. split; [eapply o_answer; eauto | apply full_after; assumption].
  - destruct (full_inv _ _ _ _ WU) as (w1 & W1 & ->). destruct (ok_unit _ _ _ _ O IU W1) as [K V]. assert (I: in_ok i) by (unfold in_ok, ix, window in *; lia).
    eexists. split; [eapply o_write; eauto | apply full_after; assumption].
Qed.

(** *** The start *)

Lemma init_full b: binit1 b -> binit base designs asm p1 (full_b b) /\ ok_b b.
Proof.
  intros (Q & LA & D & IM & BY & OW). split.
  - split; [exact Q|]. split; [exact LA|]. split; [|split; [exact IM|]; split; [exact BY | exact OW]].
    intros u kd f DU. destruct (D u kd f DU) as (w & E & R & _). exists (full_w kd w). split; [|exact R]. unfold full_b. cbn [b_dev]. rewrite E. reflexivity.
  - intros u kd f DU. destruct (D u kd f DU) as (w & E & R & S). exists w. split; [exact E|]. destruct w as [[[e r] c] b0]. destruct r as [r|r]; [exact I|].
    cbn [fst snd] in S. split; [exact S|]. intros pm. destruct R as (_ & RE & _ & _ & _ & X). apply inv1_rest; [exact (RE pm)|].
    cbn in X. unfold ix. cbn [sys1_of s1_c]. rewrite X. lia.
Qed.

(** Every start of [board] is one of [board1] in which the wrappers of the
    designs that pass [single_ok] keep one answer: as ursa-hwgen prints them. *)
Definition keeps_one (b: bstate1) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> single_ok kd = true -> exists e r c s, b1_dev b u = existT _ kd (e, One r, c, s).

Definition one_of (r: regs) : regs1 :=
  mkregs1 (r_fsm r) (r_done r) 0 (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r).

Theorem init_one B: binit base designs asm p1 B ->
  exists b, binit1 b /\ keeps_one b /\ b1_cpu b = b_cpu asm B /\ b1_pm b = b_pm asm B /\
    forall u, is_unit designs u -> full_x (b1_dev b u) = b_dev asm B u.
Proof.
  intros (Q & LA & D & IM & BY & OW).
  set (f := fun x: wrapper => match x with existT _ kd (e, r, c, s) => existT parts1 kd (e, if single_ok kd then One (one_of r) else Each r, c, s) end).
  assert (X: forall u kd g, dunit_of designs u = Some (kd, g) -> exists e r c s, b_dev asm B u = existT _ kd (e, r, c, s) /\ reset_ok kd (e, r, c, s) /\
             f (b_dev asm B u) = existT _ kd (e, if single_ok kd then One (one_of r) else Each r, c, s) /\ full_w kd (e, if single_ok kd then One (one_of r) else Each r, c, s) = (e, r, c, s)).
  { intros u kd g DU. destruct (D u kd g DU) as ([[[e r] c] s] & E & R). exists e, r, c, s. split; [exact E|]. split; [exact R|]. rewrite E. split; [reflexivity|].
    destruct (single_ok kd); [|reflexivity]. unfold full_w. destruct R as (_ & RE & _). destruct (RE (fun _ => 0)) as [_ _ _ _ _ DN LT]. cbn [with_mem s_r fst snd] in DN, LT.
    destruct r as [r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13]. cbn [r_done r_lat] in DN, LT. unfold regs_of1, one_of. cbn [r_fsm r_done r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv o_fsm o_done o_busy o_cur o_addr o_wdat o_size o_second o_low o_arv o_awv o_wv].
    do 4 f_equal. rewrite lat_none by exact DN. apply FunctionalExtensionality.functional_extensionality. intros k. symmetry. apply LT. }
  exists (mkb1 (b_cpu asm B) (fun u => f (b_dev asm B u)) (b_pm asm B) (b_own asm B)). split; [|split; [|split; [reflexivity|]; split; [reflexivity|]]].
  - split; [exact Q|]. split; [exact LA|]. split; [|split; [exact IM|]; split; [exact BY | exact OW]].
    intros u kd g DU. destruct (X u kd g DU) as (e & r & c & s & E & R & FE & FF). eexists. split; [exact FE|]. split; [rewrite FF; exact R|].
    cbn [fst snd]. destruct (single_ok kd); auto.
  - intros u kd g DU SO. destruct (X u kd g DU) as (e & r & c & s & E & R & FE & FF). rewrite SO in FE. exists e, (one_of r), c, s. exact FE.
  - intros u ((kd & g) & DU). destruct (X u kd g DU) as (e & r & c & s & E & R & FE & FF). cbn [b1_dev]. rewrite FE. unfold full_x. cbn [projT1 projT2]. rewrite FF. symmetry. exact E.
Qed.

(** *** Its runs *)

Inductive bhist1 : Type :=
  | BStart1 (b: bstate1)
  | BThen1 (h: bhist1) (l: label) (t: trace) (b: bstate1).
Definition bnow1 (h: bhist1) : bstate1 := match h with BStart1 b => b | BThen1 _ _ _ b => b end.
Fixpoint full_h (h: bhist1) : bhist asm :=
  match h with BStart1 b => BStart asm (full_b b) | BThen1 h l t b => BThen asm (full_h h) l t (full_b b) end.
Definition bplaced1 (b b': bstate1) : Prop := placed base (asm_mem (snd (b1_cpu b))) (asm_mem (snd (b1_cpu b'))).

Lemma now_full h: bnow asm (full_h h) = full_b (bnow1 h).
Proof. destruct h; reflexivity. Qed.

Inductive bhstep1 (pi: bhist1 -> prov) : bhist1 -> trace -> bhist1 -> Prop :=
  | bhstep1_intro h x l t b: bstep1 (pi h) x l (bnow1 h) t b -> bplaced1 (bnow1 h) b -> bhstep1 pi h t (BThen1 h l t b).

Definition board1 (pi: bhist1 -> prov) : Closed.semantics :=
  {| Closed.state := bhist1;
     Closed.genvtype := unit;
     Closed.step _ := bhstep1 pi;
     Closed.initial_state h := exists b, h = BStart1 b /\ binit1 b;
     Closed.final_state h i := exists r, finish_asm r i /\ Smallstep.final_state L (b1_cpu (bnow1 h)) r;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

(** The strategy of [board], for the same histories. *)
Definition over (pi: bstrategy asm) : bhist1 -> prov := fun h => pi (full_h h).

Theorem run_full pi h0 t h: Closed.initial_state (board1 (over pi)) h0 -> star (Closed.step (board1 (over pi))) tt h0 t h ->
  Closed.initial_state (board base designs asm lib p1 hold pi) (full_h h0) /\
  star (Closed.step (board base designs asm lib p1 hold pi)) tt (full_h h0) t (full_h h) /\ ok_b (bnow1 h).
Proof.
  intros (b & -> & I) ST. destruct (init_full b I) as [I' O]. split; [exists (full_b b); auto|].
  assert (O0: ok_b (bnow1 (BStart1 b))) by exact O. revert ST O0. generalize (BStart1 b). clear - OKS.
  assert (G: forall g h0 t h, g = tt -> star (Closed.step (board1 (over pi))) g h0 t h -> ok_b (bnow1 h0) ->
             star (Closed.step (board base designs asm lib p1 hold pi)) tt (full_h h0) t (full_h h) /\ ok_b (bnow1 h)); [|intros h0 ST O; exact (G tt h0 t h eq_refl ST O)].
  intros g h0 t0 h1 -> ST. induction ST as [h2|h2 t1 h3 t2 h4 t3 S1 ST IH ->]; intros O; [split; [apply star_refl | exact O]|].
  cbn in S1. inversion S1 as [h' x l t' b1 S2 PL]; subst. destruct (step_full _ _ _ _ _ _ O S2) as [S3 O'].
  destruct (IH O') as [R O2]. split; [|exact O2]. eapply star_step; [|exact R | reflexivity].
  constructor; [rewrite now_full; apply bstep_inputs; eauto | rewrite now_full; exact PL].
Qed.

End BOARD.

(** ** What an observer sees of a wrapper *)

(** The same definitions as in [UrsaBoardCT] and [UrsaBoardErase], for the
    runs of [board1]. *)
Section WATCH.

Variable hold: Z.
Variable Y: system.
Notation bhist1 := (bhist1 (y_asm Y)).
Notation bnow1 := (bnow1 (y_asm Y)).
Notation full_h := (full_h (y_asm Y)).
Notation B1 := (board1 (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) hold (over (y_asm Y) (y_pi Y))).
Notation step_in1 h := (bstep1 (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) hold (y_pi Y (full_h h))).

Definition reached1 (h: bhist1) : Prop := exists h0 t, Closed.initial_state B1 h0 /\ star (Closed.step B1) (Closed.globalenv B1) h0 t h.

(** The wires of the wrapper of [u] ([seen]), and its unit's registers. *)
Definition wires_at1 (u: int) (h: bhist1) : bus_wires :=
  let w := b1_dev _ (bnow1 h) u in seen (projT1 w) (with_mem _ (full_w _ (projT2 w)) (b1_pm _ (bnow1 h))) true.
Definition port_reg1 (u: int) (h: bhist1) (r: kreg) : Z :=
  let w := b1_dev _ (bnow1 h) u in stB (projT1 w) (fst (fst (fst (projT2 w)))) r.

Inductive watched1 (u: int) : bhist1 -> list (bus_wires * inputs) -> bhist1 -> Prop :=
  | w1_end h: watched1 u h nil h
  | w1_other h x l t b h' cs:
      step_in1 h x l (bnow1 h) t b -> bplaced1 (y_base Y) _ (bnow1 h) b -> (forall i, x <> Some (u, i)) ->
      watched1 u (BThen1 _ h l t b) cs h' -> watched1 u h cs h'
  | w1_cycle h i l t b h' cs:
      step_in1 h (Some (u, i)) l (bnow1 h) t b -> bplaced1 (y_base Y) _ (bnow1 h) b ->
      watched1 u (BThen1 _ h l t b) cs h' -> watched1 u h ((wires_at1 u h, i) :: cs) h'.

Definition just_started1 (u: int) (h: bhist1) : Prop := exists h0 i l t b, h = BThen1 _ h0 l t b /\ reached1 h0 /\
  step_in1 h0 (Some (u, i)) l (bnow1 h0) t b /\ bplaced1 (y_base Y) _ (bnow1 h0) b /\
  i_wr i = true /\ i_widx i = kreg_index KRcmd /\ mask ctl_width (i_wdata i) = cmd_start.

Hypothesis OKS: forall kd f, In (kd, f) (y_designs Y) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.
Notation ok h := (ok_b (y_designs Y) (y_asm Y) (bnow1 h)).

Lemma wires_full u h: wires_at1 u h = wires_at Y u (full_h h).
Proof. unfold wires_at1, wires_at. rewrite now_full. reflexivity. Qed.

Lemma port_full u h r: port_reg1 u h r = port_reg Y u (full_h h) r.
Proof. unfold port_reg1, port_reg. rewrite now_full. cbn [full_b b_dev]. unfold full_x. cbn [projT1 projT2]. rewrite full_unit. reflexivity. Qed.

Lemma reached_full h: reached1 h -> reached hold Y (full_h h) /\ ok h.
Proof. intros (h0 & t & I & ST). destruct (run_full _ _ _ _ _ _ OKS _ _ _ _ I ST) as (A & B & C). split; [exists (full_h h0), t; auto | exact C]. Qed.

Lemma started_full u h: just_started1 u h -> just_started hold Y u (full_h h) /\ ok h.
Proof.
  intros (h0 & i & l & t & b & -> & R & ST & PL & X). destruct (reached_full h0 R) as [R' O]. destruct (step_full _ _ _ _ _ _ OKS _ _ _ _ _ _ O ST) as [ST' O'].
  split; [|exact O']. exists (full_h h0), i, l, t, (full_b (y_asm Y) b). split; [reflexivity|]. split; [exact R'|]. rewrite now_full. split; [exact ST'|]. split; [exact PL | exact X].
Qed.

Lemma watched_full u h cs h': watched1 u h cs h' -> ok h -> watched hold Y u (full_h h) cs (full_h h').
Proof.
  induction 1 as [h|h x l t b h' cs ST PL N _ IH|h i l t b h' cs ST PL _ IH]; intros O; [constructor|destruct (step_full _ _ _ _ _ _ OKS _ _ _ _ _ _ O ST) as [ST' O']..].
  - eapply w_other; [rewrite now_full; exact ST' | rewrite now_full; exact PL | exact N | exact (IH O')].
  - rewrite wires_full. eapply w_cycle; [rewrite now_full; exact ST' | rewrite now_full; exact PL | exact (IH O')].
Qed.

End WATCH.

(** [UrsaBoardCT.secret_free] and [UrsaBoardErase.nothing_left] of the
    runs of [board1]. *)
Definition secret_free1 (hold: Z) (Y1 Y2: system) : Prop :=
  forall u1 u2 kd f1 f2 pub, dunit_of (y_designs Y1) u1 = Some (kd, f1) -> dunit_of (y_designs Y2) u2 = Some (kd, f2) -> accepted kd pub ->
  forall h1 h2, just_started1 hold Y1 u1 h1 -> just_started1 hold Y2 u2 h2 ->
    (forall r, In r pub -> port_reg1 Y1 u1 h1 (KRpseudo r) = port_reg1 Y2 u2 h2 (KRpseudo r)) ->
  forall cs1 h1' cs2 h2', watched1 hold Y1 u1 h1 cs1 h1' -> watched1 hold Y2 u2 h2 cs2 h2' -> alike cs1 cs2.

Definition nothing_left1 (hold: Z) (Y1 Y2: system) : Prop :=
  forall u1 u2 kd f1 f2 pub, dunit_of (y_designs Y1) u1 = Some (kd, f1) -> dunit_of (y_designs Y2) u2 = Some (kd, f2) ->
  accepted kd pub -> erase_ok kd = true ->
  forall h1 h2, just_started1 hold Y1 u1 h1 -> just_started1 hold Y2 u2 h2 ->
    (forall r, In r pub -> port_reg1 Y1 u1 h1 (KRpseudo r) = port_reg1 Y2 u2 h2 (KRpseudo r)) ->
  forall cs1 h1' cs2 h2', watched1 hold Y1 u1 h1 cs1 h1' -> watched1 hold Y2 u2 h2 cs2 h2' ->
    Forall2 (fun x1 x2 => same_bus (snd x1) (snd x2)) cs1 cs2 ->
    (forall x, In x cs1 -> ~ says_done (fst x)) -> says_done (wires_at1 Y1 u1 h1') ->
  forall r, kd_mapped kd r = true -> r <> KRret -> port_reg1 Y1 u1 h1' r = port_reg1 Y2 u2 h2' r.

Theorem boards_one hold Y1 Y2: sound hold Y1 -> sound hold Y2 -> secret_free1 hold Y1 Y2 /\ nothing_left1 hold Y1 Y2.
Proof.
  intros S1 S2. pose proof (proj2 S1) as O1. pose proof (proj2 S2) as O2.
  assert (H: forall Y u r (h: bhist1 (y_asm Y)), holds_reg Y u (full_h (y_asm Y) h) r = port_reg1 Y u h (KRpseudo r)) by (intros; rewrite port_full; reflexivity).
  split.
  - intros u1 u2 kd f1 f2 pub D1 D2 A h1 h2 J1 J2 PB cs1 h1' cs2 h2' W1 W2.
    destruct (started_full hold Y1 O1 _ _ J1) as [J1' K1], (started_full hold Y2 O2 _ _ J2) as [J2' K2].
    eapply (boards_secret_free hold Y1 Y2 S1 S2 u1 u2 kd f1 f2 pub D1 D2 A _ _ J1' J2'); eauto using watched_full.
    intros r IN. rewrite !H. auto.
  - intros u1 u2 kd f1 f2 pub D1 D2 A EO h1 h2 J1 J2 PB cs1 h1' cs2 h2' W1 W2 T ND DN r M N.
    destruct (started_full hold Y1 O1 _ _ J1) as [J1' K1], (started_full hold Y2 O2 _ _ J2) as [J2' K2].
    rewrite !port_full. rewrite wires_full in DN.
    eapply (boards_nothing_left hold Y1 Y2 S1 S2 u1 u2 kd f1 f2 pub D1 D2 A EO _ _ J1' J2'); eauto using watched_full.
    intros r0 IN. rewrite !H. auto.
Qed.

(** ** The theorem to read *)

(** A program compiled with -fhw-fast, next to its units in the wrappers
    that ursa-hwgen prints.  Each run is a run of [board], with the same
    events, that does what the source does; and what [board] can do next,
    this board can. *)
Theorem ursa_board_one opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these, and [single_ok] before it prints a wrapper with one answer *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: bstrategy asm,
        let B := board base designs asm lib p1 hold pi in
        let B1 := board1 base designs asm lib p1 hold (over asm pi) in
        let Y := mksystem base designs asm lib p1 pi in
        (forall h0 t h, Closed.initial_state B1 h0 -> star (Closed.step B1) (Closed.globalenv B1) h0 t h ->
           star (Closed.step B) (Closed.globalenv B) (full_h asm h0) t (full_h asm h) /\
           faithful_board src base designs asm lib p1 hold pi t (full_h asm h) /\
           (forall t' g, Closed.step B (Closed.globalenv B) (full_h asm h) t' g ->
              exists h', Closed.step B1 (Closed.globalenv B1) h t' h' /\ full_h asm h' = g)) /\
        secret_free1 hold Y Y /\ nothing_left1 hold Y Y.
Proof.
  intros PV T OKS. destruct (sound_board opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE. destruct (X base lib hold SAFE) as (pi & F & S). exists pi. intros B B1 Y.
  split; [|exact (boards_one hold Y Y S S)]. intros h0 t h I ST. destruct (run_full base designs asm lib p1 hold OKS pi h0 t h I ST) as (I' & ST' & O).
  split; [exact ST'|]. split; [exact (F _ _ _ I' ST')|]. intros t' g G. cbn in G. inversion G as [h2 l t2 b S2 PL]; subst.
  apply bstep_inputs in S2. destruct S2 as (x & S2). rewrite now_full in S2, PL.
  destruct (step_back base designs asm lib p1 hold OKS _ _ _ _ _ _ O S2) as (b1 & S3 & <-).
  exists (BThen1 asm h l t' b1). split; [|reflexivity]. econstructor; [exact S3 | exact PL].
Qed.
