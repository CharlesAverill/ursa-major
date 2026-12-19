(** * Devices with memory-resident state

    A device whose state lives in memory (in a block of its own) rather
    than in a private component of the product state.  This is the form
    in which device state survives CompCertO's simulation conventions:
    the memory relation of every external call carries it.

    The product [mproduct] of an open component [L] with such a device:
    - an MMIO call of [L] is served by the device: zero or more clock
      cycles ([mtick], each one updating the memory of the pending
      query), then an answer ([manswer]);
    - every other outgoing call of [L] stays an outgoing call;
    - at each incoming call the device is reset ([mreset], on the
      incoming query).

    [mproduct_fsim]: the product preserves simulations whose conventions
    are *transparent* for the device. *)

Require Import Coqlib.
Require Import Events.
Require Import Globalenvs.
Require Import Memory.
Require Import LanguageInterface.
Require Import Smallstep.

Notation symtbl := Genv.symtbl.

(** ** Devices *)

Record mdevice (liA liB: language_interface) := {
  md_mem: query liA -> mem;
  md_setmem: query liA -> mem -> query liA;
  md_mmio: symtbl -> query liA -> Prop;
  md_tick: symtbl -> query liA -> mem -> Prop;
  md_answer: symtbl -> query liA -> reply liA -> Prop;
  md_reset: symtbl -> query liB -> query liB -> Prop;

  md_setmem_setmem q m m': md_setmem (md_setmem q m) m' = md_setmem q m';
  md_mmio_setmem se q m: md_mmio se (md_setmem q m) <-> md_mmio se q;
}.

Arguments md_mem {liA liB}.
Arguments md_setmem {liA liB}.
Arguments md_mmio {liA liB}.
Arguments md_tick {liA liB}.
Arguments md_answer {liA liB}.
Arguments md_reset {liA liB}.

Section PRODUCT.

Context {liA liB: language_interface} (D: mdevice liA liB) (L: semantics liA liB).

Definition mpstate : Type := (state L * option mem)%type.

Definition cur (q: query liA) (mo: option mem) : query liA :=
  match mo with Some m => md_setmem D q m | None => q end.

Section WITH_SE.

Context (se: symtbl).

Inductive mpstep : mpstate -> trace -> mpstate -> Prop :=
  | mpstep_internal s t s':
      Step (L se) s t s' ->
      mpstep (s, None) t (s', None)
  | mpstep_tick s q mo m':
      at_external (L se) s q ->
      md_mmio D se q ->
      md_tick D se (cur q mo) m' ->
      mpstep (s, mo) E0 (s, Some m')
  | mpstep_answer s q mo r s':
      at_external (L se) s q ->
      md_mmio D se q ->
      md_answer D se (cur q mo) r ->
      after_external (L se) s r s' ->
      mpstep (s, mo) E0 (s', None).

Inductive mpinitial (q: query liB) : mpstate -> Prop :=
  | mpinitial_intro q' s:
      md_reset D se q q' ->
      initial_state (L se) q' s ->
      mpinitial q (s, None).

Inductive mpat_external : mpstate -> query liA -> Prop :=
  | mpat_external_intro s q:
      at_external (L se) s q ->
      ~ md_mmio D se q ->
      mpat_external (s, None) q.

Inductive mpafter_external : mpstate -> reply liA -> mpstate -> Prop :=
  | mpafter_external_intro s r s':
      after_external (L se) s r s' ->
      mpafter_external (s, None) r (s', None).

Inductive mpfinal : mpstate -> reply liB -> Prop :=
  | mpfinal_intro s r:
      final_state (L se) s r ->
      mpfinal (s, None) r.

End WITH_SE.

Definition mproduct : semantics liA liB :=
  {| skel := skel L;
     state := mpstate;
     activate se :=
       {| genvtype := unit;
          step _ := mpstep se;
          valid_query := valid_query (L se);
          initial_state := mpinitial se;
          at_external := mpat_external se;
          after_external := mpafter_external se;
          final_state := mpfinal se;
          globalenv := tt |} |}.

Lemma mproduct_star se s t s':
  Star (L se) s t s' -> Star (mproduct se) (s, None) t (s', None).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht].
  - apply star_refl.
  - apply star_step with (t1 := t1) (s2 := (s2, None)) (t2 := t2); auto.
    cbn. apply mpstep_internal; auto.
Qed.

Lemma mproduct_plus se s t s':
  Plus (L se) s t s' -> Plus (mproduct se) (s, None) t (s', None).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, None)) (t2 := t2); auto.
  cbn. apply mpstep_internal; auto.
  apply mproduct_star; auto.
Qed.

End PRODUCT.

(** ** Transparency *)

(** The outgoing convention [ccA] is transparent for the devices [D1]
    (source) and [D2] (target) when it relates MMIO calls to MMIO calls,
    and the devices' cycles and answers on related queries are related.
    A clock cycle may move to another world [w'], whose replies are
    replies of the original world. *)

Definition reply_sub {liA1 liA2} (cc: callconv liA1 liA2) (w' w: ccworld cc) : Prop :=
  forall r1 r2, match_reply cc w' r1 r2 -> match_reply cc w r1 r2.

Record transparent {liA1 liA2 liB1 liB2} (ccA: callconv liA1 liA2)
       (D1: mdevice liA1 liB1) (D2: mdevice liA2 liB2) : Prop := {
  tr_mmio w se1 se2 q1 q2:
    match_senv ccA w se1 se2 -> match_query ccA w q1 q2 ->
    (md_mmio D1 se1 q1 <-> md_mmio D2 se2 q2);
  tr_tick w se1 se2 q1 q2 m1':
    match_senv ccA w se1 se2 -> match_query ccA w q1 q2 ->
    md_mmio D1 se1 q1 -> md_tick D1 se1 q1 m1' ->
    exists m2' w', md_tick D2 se2 q2 m2' /\
      match_senv ccA w' se1 se2 /\
      match_query ccA w' (md_setmem D1 q1 m1') (md_setmem D2 q2 m2') /\
      reply_sub ccA w' w;
  tr_answer w se1 se2 q1 q2 r1:
    match_senv ccA w se1 se2 -> match_query ccA w q1 q2 ->
    md_mmio D1 se1 q1 -> md_answer D1 se1 q1 r1 ->
    exists r2, md_answer D2 se2 q2 r2 /\ match_reply ccA w r1 r2;
}.

(** The incoming convention is transparent for the reset. *)
Definition reset_transparent {liA1 liA2 liB1 liB2} (ccB: callconv liB1 liB2)
       (D1: mdevice liA1 liB1) (D2: mdevice liA2 liB2) : Prop :=
  forall w se1 se2 q1 q2 q1',
    match_senv ccB w se1 se2 -> match_query ccB w q1 q2 ->
    md_reset D1 se1 q1 q1' ->
    exists q2' w', md_reset D2 se2 q2 q2' /\
      match_senv ccB w' se1 se2 /\
      match_query ccB w' q1' q2' /\
      reply_sub ccB w' w.

Definition at_external_determ {liA liB} (L: semantics liA liB) : Prop :=
  forall se s q q', at_external (L se) s q -> at_external (L se) s q' -> q = q'.

(** ** Simulation *)

Section PRODUCT_FSIM.

Context {liA1 liA2 liB1 liB2: language_interface}.
Context (ccA: callconv liA1 liA2) (ccB: callconv liB1 liB2).
Context (D1: mdevice liA1 liB1) (D2: mdevice liA2 liB2).
Context (L1: semantics liA1 liB1) (L2: semantics liA2 liB2).

Hypothesis TA: transparent ccA D1 D2.
Hypothesis TB: reset_transparent ccB D1 D2.
Hypothesis DET1: at_external_determ L1.

Section MS.

Context {index: Type} (ms: symtbl -> symtbl -> ccworld ccB -> index -> state L1 -> state L2 -> Prop).
Context (se1 se2: symtbl).

(** States of the products: running, or waiting at an MMIO call. In the
    latter case [w'] relates the pending queries, with the memories the
    device cycles produced so far. *)
Inductive pms (wB: ccworld ccB) : index -> mpstate L1 -> mpstate L2 -> Prop :=
  | pms_run i s1 s2:
      ms se1 se2 wB i s1 s2 ->
      pms wB i (s1, None) (s2, None)
  | pms_wait i s1 s2 q1 q2 wA w' m1 m2:
      at_external (L1 se1) s1 q1 ->
      at_external (L2 se2) s2 q2 ->
      md_mmio D1 se1 q1 ->
      (forall r1 r2 s1', match_reply ccA wA r1 r2 -> after_external (L1 se1) s1 r1 s1' ->
         exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wB i' s1' s2') ->
      match_senv ccA w' se1 se2 ->
      match_query ccA w' (md_setmem D1 q1 m1) (md_setmem D2 q2 m2) ->
      reply_sub ccA w' wA ->
      pms wB i (s1, Some m1) (s2, Some m2).

End MS.

Lemma cur_setmem {liA liB} (D: mdevice liA liB) q mo m:
  md_setmem D (cur D q mo) m = md_setmem D q m.
Proof. destruct mo; cbn; auto. apply md_setmem_setmem. Qed.

Lemma cur_mmio {liA liB} (D: mdevice liA liB) se q mo:
  md_mmio D se (cur D q mo) <-> md_mmio D se q.
Proof. destruct mo; cbn; [apply md_mmio_setmem | tauto]. Qed.

Theorem mproduct_fsim:
  forward_simulation ccA ccB L1 L2 ->
  forward_simulation ccA ccB (mproduct D1 L1) (mproduct D2 L2).
Proof.
  intros [[index order ms Hsk props wf]].
  constructor.
  apply (@Forward_simulation _ _ ccA _ _ ccB (mproduct D1 L1) (mproduct D2 L2) index order
           (fun se1 se2 wB i s1 s2 =>
              exists w', match_senv ccB w' se1 se2 /\ reply_sub ccB w' wB /\
                         pms ms se1 se2 w' i s1 s2)); auto.
  intros se1 se2 wB HseB VALID.
  constructor.
  - (* valid queries *)
    intros q1 q2 Hq. cbn. eapply fsim_match_valid_query; eauto.
  - (* initial states *)
    intros q1 q2 [s1 mo] Hq Hs1. cbn in Hs1. inv Hs1.
    edestruct TB as (q2' & w' & R2 & Hse' & Hq' & SUB); eauto.
    edestruct (@fsim_match_initial_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (props se1 se2 w' Hse' VALID))
      as (i & s2 & A & B); eauto.
    exists i, (s2, None). split. econstructor; eauto.
    exists w'. split; auto. split; auto. constructor; auto.
  - (* final states *)
    intros i [s1 mo1] [s2 mo2] r1 (w' & Hse' & SUB & Hms) Hf. cbn in Hf. inv Hf.
    inv Hms.
    edestruct (@fsim_match_final_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (props se1 se2 w' Hse' VALID))
      as (r2 & A & B); eauto.
    exists r2. split. constructor; auto. apply SUB; auto.
  - (* outgoing calls *)
    intros i [s1 mo1] [s2 mo2] q1 (w' & Hse' & SUB & Hms) Hq. cbn in Hq. inv Hq.
    inv Hms.
    edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (props se1 se2 w' Hse' VALID))
      as (wA & q2 & A & B & C & E); eauto.
    exists wA, q2. split.
    { constructor; auto. rewrite <- (tr_mmio _ _ _ TA wA se1 se2 q1 q2 C B). auto. }
    split; auto. split; auto.
    intros r1 r2 [s1' mo1'] Hr Haft. inv Haft.
    edestruct E as (i' & s2' & F & G); eauto.
    exists i', (s2', None). split. constructor; auto.
    exists w'. split; auto. split; auto. constructor; auto.
  - (* steps *)
    intros s1m t s1m' Hstep i [s2 mo2] (w' & Hse' & SUB & Hms). cbn in Hstep.
    pose proof (props se1 se2 w' Hse' VALID) as P.
    destruct Hstep as [s1 t s1' STEP | s1 q mo1 m1' AT MM TK | s1 q mo1 r1 s1' AT MM AN AF].
    + (* internal step *)
      inv Hms.
      edestruct (@fsim_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P)
        as (i' & s2' & A & B); eauto.
      exists i', (s2', None). split.
      * destruct A as [A | [A C]].
        -- left. apply mproduct_plus; auto.
        -- right. split; auto. apply mproduct_star; auto.
      * exists w'. split; auto. split; auto. constructor; auto.
    + (* a clock cycle *)
      assert (W: exists q1' q2 wA wq,
                 at_external (L1 se1) s1 q1' /\ at_external (L2 se2) s2 q2 /\
                 md_mmio D1 se1 q1' /\
                 (forall r1 r2 s1', match_reply ccA wA r1 r2 -> after_external (L1 se1) s1 r1 s1' ->
                    exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 w' i' s1' s2') /\
                 match_senv ccA wq se1 se2 /\
                 match_query ccA wq (cur D1 q1' mo1) (cur D2 q2 mo2) /\
                 reply_sub ccA wq wA).
      { inv Hms.
        - edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P)
            as (wA & q2 & A & B & C & E); eauto.
          exists q, q2, wA, wA. repeat (split; auto). intros r1 r2 HR; auto.
        - exists q1, q2, wA, w'0. repeat (split; auto). }
      destruct W as (q1' & q2 & wA & wq & A1 & A2 & M1 & K & Hseq & Hq & SUBq).
      assert (q1' = q) by (eapply DET1; eauto). subst q1'.
      edestruct (tr_tick _ _ _ TA wq se1 se2) as (m2' & w'' & T2 & Hse'' & Hq'' & SUB'');
        eauto. apply cur_mmio; auto.
      exists i, (s2, Some m2'). split.
      * left. apply plus_one. cbn. eapply mpstep_tick; eauto.
        apply (cur_mmio D2 se2 q2 mo2).
        rewrite <- (tr_mmio _ _ _ TA wq se1 se2 _ _ Hseq Hq). apply cur_mmio. auto.
      * exists w'. split; auto. split; auto.
        eapply pms_wait with (wA := wA) (w' := w''); eauto.
        -- rewrite !cur_setmem in Hq''. exact Hq''.
        -- intros r1 r2 HR. apply SUBq. apply SUB''. auto.
    + (* an answer *)
      assert (W: exists q1' q2 wA wq,
                 at_external (L1 se1) s1 q1' /\ at_external (L2 se2) s2 q2 /\
                 md_mmio D1 se1 q1' /\
                 (forall r1 r2 s1', match_reply ccA wA r1 r2 -> after_external (L1 se1) s1 r1 s1' ->
                    exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 w' i' s1' s2') /\
                 match_senv ccA wq se1 se2 /\
                 match_query ccA wq (cur D1 q1' mo1) (cur D2 q2 mo2) /\
                 reply_sub ccA wq wA).
      { inv Hms.
        - edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P)
            as (wA & q2 & A & B & C & E); eauto.
          exists q, q2, wA, wA. repeat (split; auto). intros r1x r2x HR; auto.
        - exists q1, q2, wA, w'0. repeat (split; auto). }
      destruct W as (q1' & q2 & wA & wq & A1 & A2 & M1 & K & Hseq & Hq & SUBq).
      assert (q1' = q) by (eapply DET1; eauto). subst q1'.
      edestruct (tr_answer _ _ _ TA wq se1 se2) as (r2 & R2 & HR2); eauto.
      apply cur_mmio; auto.
      edestruct K as (i' & s2' & F & G); eauto.
      exists i', (s2', None). split.
      * left. apply plus_one. cbn. eapply mpstep_answer; eauto.
        apply (cur_mmio D2 se2 q2 mo2).
        rewrite <- (tr_mmio _ _ _ TA wq se1 se2 _ _ Hseq Hq). apply cur_mmio. auto.
      * exists w'. split; auto. split; auto. constructor; auto.
Qed.

End PRODUCT_FSIM.
