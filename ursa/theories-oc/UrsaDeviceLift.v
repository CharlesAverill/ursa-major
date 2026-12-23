(** * Ursa Major: lifting a compiler's simulation to a program with a device

    A program that shares a machine with a device is a component whose
    calls to some functions are answered by the device, which also has
    clock cycles of its own.  The state of the device is part of the
    component's interface ([li_dev]): it is passed along at every call out
    of the component and back in, like the memory.  So the environment,
    and the calls that come back into the program from it, find the device
    as the program left it, in the middle of a computation or not.

    [device_lift]: a simulation from [L1] to [L2], from any compiler
    proved in CompCertO's style, lifts to [L1] next to one device and [L2]
    next to another.  What it takes:
    - of the devices, a relation [dr] of their states, indexed by the
      worlds of the calling convention, that holds on as worlds evolve
      ([dr_acc]), and two diagrams: for a clock cycle ([dev_tick]) and for
      an answered access ([dev_answer]);
    - of the convention, that an access to the device in the target is one
      in the source ([mm_reflect]);
    - of [L1], that a state that waits for a call does nothing else.

    Nothing is assumed about [L1], [L2] or the compiler between them, the
    language interfaces, or what the devices are.  The two lifting
    theorems of Ursa Major ([UrsaKAsmProof.kasm_fsim],
    [UrsaFastLift.kasm_fsim_fast]) are instances: value-level units on one
    side, Kôika circuits on the other. *)

Require Import Coqlib AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig.
Require Import UrsaDevice.

(** ** Programs next to a device *)

Section IS_PRODUCT.

Context {li: language_interface} (DS: Type) (L: semantics li li).

(** Which calls are the device's; its clock cycle while an access waits;
    its answer to an access. *)
Variable mm: symtbl -> query li -> Prop.
Variable tick: symtbl -> DS -> query li -> DS -> Prop.
Variable ans: symtbl -> DS -> query li -> reply li -> DS -> Prop.

Variable act: symtbl -> lts (li_dev li DS) (li_dev li DS) (state L * DS).

Record is_product : Prop := {
  ip_valid: forall se q, valid_query (act se) q = valid_query (L se) (fst q);
  ip_initial: forall se q s, initial_state (act se) q s <-> initial_state (L se) (fst q) (fst s) /\ snd s = snd q;
  ip_external: forall se s q, at_external (act se) s q <->
    at_external (L se) (fst s) (fst q) /\ ~ mm se (fst q) /\ snd q = snd s;
  ip_after: forall se s r s', after_external (act se) s r s' <-> after_external (L se) (fst s) (fst r) (fst s') /\ snd s' = snd r;
  ip_final: forall se s r, final_state (act se) s r <-> final_state (L se) (fst s) (fst r) /\ snd r = snd s;
  ip_step: forall se s t s', Step (act se) s t s' <->
    (Step (L se) (fst s) t (fst s') /\ snd s' = snd s)
    \/ (t = E0 /\ fst s' = fst s /\ exists q, at_external (L se) (fst s) q /\ mm se q /\ tick se (snd s) q (snd s'))
    \/ (t = E0 /\ exists q r, at_external (L se) (fst s) q /\ mm se q /\ ans se (snd s) q r (snd s') /\
          after_external (L se) (fst s) r (fst s'))
}.

Hypothesis IP: is_product.

Lemma ip_star se s t s' d: Star (L se) s t s' -> Star (act se) (s, d) t (s', d).
Proof.
  induction 1; [apply star_refl|]. eapply star_step; eauto. apply (ip_step IP). left. auto.
Qed.

Lemma ip_plus se s t s' d: Plus (L se) s t s' -> Plus (act se) (s, d) t (s', d).
Proof.
  intros P. inv P. eapply plus_left; eauto; [|apply ip_star; eauto]. apply (ip_step IP). left. auto.
Qed.

End IS_PRODUCT.

(** ** The convention *)

(** [cc], with related device states attached to queries and replies. *)
Definition cc_dev {li1 li2} (cc: GS.callconv li1 li2) {DS1 DS2} (dr: GS.gworld cc -> DS1 -> DS2 -> Prop)
  : GS.callconv (li_dev li1 DS1) (li_dev li2 DS2) :=
  @GS.mk_callconv (li_dev li1 DS1) (li_dev li2 DS2)
    (GS.ccworld cc) (GS.ccworld_world cc) (GS.match_senv cc)
    (fun w (q1: query (li_dev li1 DS1)) (q2: query (li_dev li2 DS2)) =>
       GS.match_query cc w (fst q1) (fst q2) /\ dr (get w) (snd q1) (snd q2))
    (fun w (r1: reply (li_dev li1 DS1)) (r2: reply (li_dev li2 DS2)) =>
       GS.match_reply cc w (fst r1) (fst r2) /\ dr (get w) (snd r1) (snd r2))
    (GS.match_senv_public_preserved cc) (GS.match_senv_valid_for cc).

(** ** The lifting *)

Section LIFT.

Context {li1 li2: language_interface} (cc: GS.callconv li1 li2).
Context {DS1 DS2: Type}.
Variables (L1: semantics li1 li1) (L2: semantics li2 li2).

Variable mm1: symtbl -> query li1 -> Prop.
Variable tick1: symtbl -> DS1 -> query li1 -> DS1 -> Prop.
Variable ans1: symtbl -> DS1 -> query li1 -> reply li1 -> DS1 -> Prop.
Variable act1: symtbl -> lts (li_dev li1 DS1) (li_dev li1 DS1) (state L1 * DS1).
Hypothesis IP1: is_product DS1 L1 mm1 tick1 ans1 act1.

Variable mm2: symtbl -> query li2 -> Prop.
Variable tick2: symtbl -> DS2 -> query li2 -> DS2 -> Prop.
Variable ans2: symtbl -> DS2 -> query li2 -> reply li2 -> DS2 -> Prop.
Variable act2: symtbl -> lts (li_dev li2 DS2) (li_dev li2 DS2) (state L2 * DS2).
Hypothesis IP2: is_product DS2 L2 mm2 tick2 ans2 act2.

(** A state that waits for a call does nothing else. *)
Hypothesis ext_nostep: forall se s q t s', at_external (L1 se) s q -> Step (L1 se) s t s' -> False.
Hypothesis ext_det: forall se s q q', at_external (L1 se) s q -> at_external (L1 se) s q' -> q = q'.
Hypothesis ext_nofinal: forall se s q r, at_external (L1 se) s q -> final_state (L1 se) s r -> False.

Hypothesis mm_reflect: forall w se1 se2 q1 q2,
  GS.match_senv cc w se1 se2 -> GS.match_query cc w q1 q2 -> mm2 se2 q2 -> mm1 se1 q1.

Variable dr: GS.gworld cc -> DS1 -> DS2 -> Prop.
Hypothesis dr_acc: forall gw gw' d1 d2, gw *-> gw' -> dr gw d1 d2 -> dr gw' d1 d2.

(** The calls that [L1] makes ([accs]) can be used in the diagrams. *)
Definition accs (se: symtbl) (q: query li1) : Prop :=
  Genv.valid_for (skel L1) se /\ exists s, at_external (L1 se) s q.

Hypothesis dev_tick: forall w se1 se2 q1 q2 d1 d1' d2,
  GS.match_senv cc w se1 se2 -> GS.match_query cc w q1 q2 -> accs se1 q1 -> mm1 se1 q1 ->
  tick1 se1 d1 q1 d1' -> dr (get w) d1 d2 ->
  exists d2', mm2 se2 q2 /\ tick2 se2 d2 q2 d2' /\ dr (get w) d1' d2'.
(** The answer may change the memory, so the world too: to one that the
    caller accepts ([o->]) and that the program can reach ([*->]). *)
Hypothesis dev_answer: forall w se1 se2 q1 q2 r1 d1 d1' d2,
  GS.match_senv cc w se1 se2 -> GS.match_query cc w q1 q2 -> accs se1 q1 -> mm1 se1 q1 ->
  ans1 se1 d1 q1 r1 d1' -> dr (get w) d1 d2 ->
  exists r2 d2' gw, mm2 se2 q2 /\ ans2 se2 d2 q2 r2 d2' /\ get w o-> gw /\ get w *-> gw /\
    dr gw d1' d2' /\ GS.match_reply cc (set w gw) r1 r2.

Theorem device_lift:
  GS.forward_simulation cc L1 L2 ->
  GS.forward_simulation (cc_dev cc dr)
    {| skel := skel L1; state := state L1 * DS1; activate := act1 |}
    {| skel := skel L2; state := state L2 * DS2; activate := act2 |}.
Proof.
  intros [FS]. destruct FS as [ind ord ms SK LTS WFo]. constructor.
  (* [M]: related programs and devices; or the program waits for the device *)
  set (PM := fun se1 se2 wb gw (i: ind) (p1: state L1 * DS1) (p2: state L2 * DS2) =>
    (exists gw', gw *-> gw' /\ ms se1 se2 wb gw' i (fst p1) (fst p2) /\ dr gw' (snd p1) (snd p2))
    \/ (exists wa q1 q2, gw *-> get wa /\ at_external (L1 se1) (fst p1) q1 /\ mm1 se1 q1 /\
          at_external (L2 se2) (fst p2) q2 /\ GS.match_query cc wa q1 q2 /\
          GS.match_senv cc wa se1 se2 /\ dr (get wa) (snd p1) (snd p2) /\
          forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc (set wa gw2) r1 r2 ->
          after_external (L1 se1) (fst p1) r1 s1' ->
          exists i' s2', after_external (L2 se2) (fst p2) r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2')).
  apply (@GS.Forward_simulation _ _ (cc_dev cc dr)
           {| skel := skel L1; state := state L1 * DS1; activate := act1 |}
           {| skel := skel L2; state := state L2 * DS2; activate := act2 |} ind ord PM); auto.
  intros se1 se2 wb Hse VF. specialize (LTS se1 se2 wb Hse VF) as FP.
  constructor.
  - intros [q1 d1] [q2 d2] [Hq _]. cbn [activate]. rewrite (ip_valid _ _ _ _ _ _ IP1), (ip_valid _ _ _ _ _ _ IP2).
    eapply GS.fsim_match_valid_query; eauto.
  - intros [q1 d1] [q2 d2] [s1 d1'] [Hq R] INIT Hse'.
    apply (ip_initial _ _ _ _ _ _ IP1) in INIT. cbn [fst snd] in *. destruct INIT as [INIT ->].
    edestruct (GS.fsim_match_initial_states FP) as (i & s2 & INIT2 & M); eauto.
    exists i, (s2, d2). split; [apply (ip_initial _ _ _ _ _ _ IP2); auto|].
    left. exists (get wb). split; [reflexivity | auto].
  - intros gw i [s1 d1] [s2 d2] [r1 dr1] M F. apply (ip_final _ _ _ _ _ _ IP1) in F. cbn [fst snd] in F. destruct F as [F ->].
    destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)]; cbn [fst snd] in *; [|exfalso; eauto].
    edestruct (GS.fsim_match_final_states FP) as (r2 & gw'' & F2 & A1 & A2 & MR); eauto.
    exists (r2, d2), gw''. split; [apply (ip_final _ _ _ _ _ _ IP2); auto|]. split; auto. split; [etransitivity; eauto|].
    split; [exact MR|]. cbn [snd]. rewrite get_set. eapply dr_acc; eauto.
  - intros gw i [s1 d1] [s2 d2] [q1 dq1] M X. apply (ip_external _ _ _ _ _ _ IP1) in X. cbn [fst snd] in X.
    destruct X as (AT & NM & ->).
    destruct M as [(gw' & ACC & M & R) | (wa & q1' & q2 & _ & AT' & MM & _)]; cbn [fst snd] in *.
    + destruct (GS.fsim_match_external FP gw' i s1 s2 q1 M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
      exists wa, (q2, d2). split; [apply (ip_external _ _ _ _ _ _ IP2); cbn [fst snd]; eauto 6|].
      split; [etransitivity; eauto|]. split; [split; [exact MQ | eapply dr_acc; eauto]|]. split; auto.
      intros [r1 e1] [r2 e2] [s1' f1] gw'' ACC' [MR R'] AFT. apply (ip_after _ _ _ _ _ _ IP1) in AFT. cbn [fst snd] in *.
      destruct AFT as [AFT ->]. edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
      exists i', (s2', e2). split; [apply (ip_after _ _ _ _ _ _ IP2); auto|].
      left. exists gw''. split; [reflexivity|]. rewrite get_set in R'. auto.
    + exfalso. assert (q1 = q1') by eauto. subst. auto.
  - intros [s1 d1] t [s1' d1'] STEP gw i [s2 d2] M. apply (ip_step _ _ _ _ _ _ IP1) in STEP. cbn [fst snd] in STEP.
    (* the external calls of the source, as the compiler relates them *)
    assert (WAIT: forall q, at_external (L1 se1) s1 q -> mm1 se1 q ->
              exists wa q2, gw *-> get wa /\ at_external (L2 se2) s2 q2 /\ GS.match_query cc wa q q2 /\
                GS.match_senv cc wa se1 se2 /\ dr (get wa) d1 d2 /\
                forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc (set wa gw2) r1 r2 ->
                after_external (L1 se1) s1 r1 s1' ->
                exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2').
    { intros q AT MM. destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & _ & REST)]; cbn [fst snd] in *.
      - destruct (GS.fsim_match_external FP gw' i s1 s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        exists wa, q2. split; [etransitivity; eauto|]. repeat (split; eauto).
      - assert (q1 = q) by eauto. subst q1. exists wa, q2. auto. }
    destruct STEP as [[ST ->] | [(-> & -> & q & AT & MM & TK) | (-> & q & r & AT & MM & AN & AFT)]].
    + destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)]; cbn [fst snd] in *; [|exfalso; eauto].
      edestruct (GS.fsim_simulation FP) as (i' & s2' & STEPS & M'); eauto.
      exists i', (s2', d2). split; [|left; exists gw'; auto].
      destruct STEPS as [P | [S O]]; [left; eapply ip_plus; eauto | right; split; auto; eapply ip_star; eauto].
    + destruct (WAIT q AT MM) as (wa & q2 & ACC & AT2 & MQ & MS & R & CONT).
      edestruct (dev_tick wa se1 se2 q q2 d1 d1' d2) as (d2' & MM2 & KT & R'); eauto; [split; eauto|].
      exists i, (s2, d2'). split; [left; apply plus_one; apply (ip_step _ _ _ _ _ _ IP2); cbn [fst snd]; right; left; eauto 8|].
      right. exists wa, q, q2. cbn [fst snd]. auto 10.
    + destruct (WAIT q AT MM) as (wa & q2 & ACC & AT2 & MQ & MS & R & CONT).
      edestruct (dev_answer wa se1 se2 q q2 r d1 d1' d2) as (r2 & d2' & gw2 & MM2 & KA & AE & AI & R' & MR); eauto; [split; eauto|].
      edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
      exists i', (s2', d2'). split; [left; apply plus_one; apply (ip_step _ _ _ _ _ _ IP2); cbn [fst snd]; right; right; split; auto; exists q2, r2; auto|].
      left. exists gw2. split; [etransitivity; eauto | auto].
Qed.

End LIFT.

(** The product of [UrsaDevice] is one. *)
Lemma product_is {DS} tick ans (L: semantics li_c li_c):
  is_product DS L mmio_query tick ans (fun se => product DS tick ans L se).
Proof.
  constructor.
  - reflexivity.
  - intros se [q d] [s d']. cbn. split; [intros I; inv I; auto | intros [I ->]; constructor; auto].
  - intros se [s d] [q d']. cbn. split; [intros X; inv X; auto | intros (X & N & ->); constructor; auto].
  - intros se [s d] [r d'] [s' d'']. cbn. split; [intros X; inv X; auto | intros (X & ->); constructor; auto].
  - intros se [s d] [r d']. cbn. split; [intros X; inv X; auto | intros (X & ->); constructor; auto].
  - intros se [s d] t [s' d']. cbn. split.
    + intros X. inv X; eauto 12.
    + intros [[X ->] | [(-> & -> & q & A & M & T) | (-> & q & r & A & M & T & F)]].
      * apply pstep_internal; auto.
      * eapply pstep_tick; eauto.
      * eapply pstep_mmio; eauto.
Qed.
