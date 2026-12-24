(** * Ursa Major: infinite runs, with wrappers that keep one answer

    [UrsaBoardEndless.ursa_board_endless] for the board of [UrsaBoardOne]:
    its runs are those of [board], step by step.  Fairness is about the
    clock, the CPU's side and the memory's bus, which are the same in both
    kinds of wrapper: it is that of [board] ([full_h]). *)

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
Require Import UrsaBits UrsaReqs UrsaFlat UrsaCoherence UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts UrsaBoard UrsaBoardCT UrsaAdapterLive UrsaBoardEndless UrsaBoardOne.

Local Open Scope Z_scope.

(** A step of a run, with its label. *)
Inductive run_step1 base designs asm lib p1 hold (pi: bhist1 asm -> prov) (l: label) : bhist1 asm -> trace -> bhist1 asm -> Prop :=
  | run_step1_intro h x t b: bstep1 base designs asm lib p1 hold (pi h) x l (bnow1 asm h) t b -> bplaced1 base asm (bnow1 asm h) b ->
      run_step1 base designs asm lib p1 hold pi l h t (BThen1 asm h l t b).

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable pi: bstrategy asm.
Hypothesis OKS: forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.
Notation ok h := (ok_b designs asm (bnow1 asm h)).
Notation run1 := (run_step1 base designs asm lib p1 hold (over asm pi)).
Notation run := (run_step base designs asm lib p1 hold pi).

Lemma run_step_full l h t h': ok h -> run1 l h t h' -> run l (full_h asm h) t (full_h asm h') /\ ok h'.
Proof.
  intros O ST. inv ST. match goal with S: bstep1 _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct (step_full base designs asm lib p1 hold OKS _ _ _ _ _ _ O S) as [S' O'] end.
  split; [|exact O']. constructor; rewrite now_full; [apply bstep_inputs; eauto | assumption].
Qed.

Lemma run_step_back l h t g: ok h -> run l (full_h asm h) t g -> exists h', run1 l h t h' /\ full_h asm h' = g.
Proof.
  intros O ST. inversion ST as [h2 t2 b S2 PL]; subst. rewrite now_full in S2, PL. apply bstep_inputs in S2. destruct S2 as (x & S2).
  destruct (step_back base designs asm lib p1 hold OKS _ _ _ _ _ _ O S2) as (b1 & S3 & <-).
  exists (BThen1 asm h l t b1). split; [econstructor; [exact S3 | exact PL] | reflexivity].
Qed.

(** Every infinite run of [board] from here is one of [board1]. *)
Lemma run_back (y: nat -> bhist asm) tr lb h0: ok h0 -> y O = full_h asm h0 -> (forall i, run (lb i) (y i) (tr i) (y (S i))) ->
  exists y1, y1 O = h0 /\ (forall i, run1 (lb i) (y1 i) (tr i) (y1 (S i))) /\ forall i, full_h asm (y1 i) = y i.
Proof.
  intros O0 Y0 ST. set (Q := fun i h => ok h /\ full_h asm h = y i).
  assert (NX: forall i h, Q i h -> exists h', run1 (lb i) h (tr i) h' /\ Q (S i) h').
  { intros i h [O E]. pose proof (ST i) as S1. rewrite <- E in S1. destruct (run_step_back _ _ _ _ O S1) as (h' & A & B). exists h'. split; [exact A|]. split; [apply (run_step_full _ _ _ _ O A) | exact B]. }
  set (nx := fun i (s: {h | Q i h}) => constructive_indefinite_description _ (NX i (proj1_sig s) (proj2_sig s))).
  set (ys := fix f i : {h | Q i h} := match i with O => exist (Q O) h0 (conj O0 (eq_sym Y0)) | S i => exist (Q (S i)) _ (proj2 (proj2_sig (nx i (f i)))) end).
  exists (fun i => proj1_sig (ys i)). split; [reflexivity|]. split; [|intros i; exact (proj2 (proj2_sig (ys i)))].
  intros i. exact (proj1 (proj2_sig (nx i (ys i)))).
Qed.

End BOARD.

(** A fair infinite run does what the source does; and if the program does
    not end, there is one. *)
Theorem ursa_board_one_endless opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: bstrategy asm,
        let B := board base designs asm lib p1 hold pi in
        let B1 := board1 base designs asm lib p1 hold (over asm pi) in
        let fair y lb := fair_board designs asm p1 (fun i => full_h asm (y i)) lb in
        (forall (y: nat -> bhist1 asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B1 (y O) ->
           (forall i, run_step1 base designs asm lib p1 hold (over asm pi) (lb i) (y i) (tr i) (y (S i))) -> fair y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B1 h0 ->
           (forall t h, star (Closed.step B) (Closed.globalenv B) (full_h asm h0) t h -> in_window asm p1 h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) (full_h asm h0) t h /\ stops base designs asm lib p1 h) \/
           exists y tr lb, y O = h0 /\
             (forall i, run_step1 base designs asm lib p1 hold (over asm pi) (lb i) (y i) (tr i) (y (S i))) /\ fair y lb).
Proof.
  intros PV T OKS. destruct (ursa_board_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & _ & INF & EX & _). exists pi. intros B B1 fair. split.
  - intros y tr lb I ST FA. destruct (run_full base designs asm lib p1 hold OKS pi (y O) E0 (y O) I (star_refl _ _ _)) as (I' & _ & O0).
    assert (ALL: forall i, ok_b designs asm (bnow1 asm (y i))) by (induction i as [|i IH]; [exact O0 | exact (proj2 (run_step_full _ _ _ _ _ _ _ OKS _ _ _ _ IH (ST i)))]).
    apply (INF (fun i => full_h asm (y i)) tr lb I'); [|exact FA]. intros i. exact (proj1 (run_step_full _ _ _ _ _ _ _ OKS _ _ _ _ (ALL i) (ST i))).
  - intros h0 I WIN. destruct (run_full base designs asm lib p1 hold OKS pi h0 E0 h0 I (star_refl _ _ _)) as (I' & _ & O0).
    destruct (EX _ I' WIN) as [E|(y & tr & lb & Y0 & ST & FA)]; [left; exact E | right].
    destruct (run_back base designs asm lib p1 hold pi OKS y tr lb h0 O0 Y0 ST) as (y1 & Z0 & S1 & F1). exists y1, tr, lb.
    split; [exact Z0|]. split; [exact S1|]. unfold fair. replace (fun i => full_h asm (y1 i)) with y; [exact FA|].
    apply FunctionalExtensionality.functional_extensionality. intros i. symmetry. apply F1.
Qed.
