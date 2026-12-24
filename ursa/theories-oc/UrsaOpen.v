(** * Ursa Major: every behavior of an open program next to its circuits

    [UrsaTheorem.ursa_open] covers environments that call back into the
    program, such as [qsort] with a comparator in hardware, but only as a
    forward simulation: some behavior of the circuits is the source's.
    Here is the other direction: whatever the assembly program and the
    circuits do, the source program does, unless it goes wrong.  The
    environment may call back, at any depth, and use the units.

    The system ([gopen]) is [UrsaCircuitsWhole.gproduct_asm], with open
    activations.  The circuits compute on addresses, and what their cycles
    do is known if the memory's blocks have addresses that are apart
    ([UrsaCircuit.realizes]).  An environment can call, or return, with a
    memory for which this is false of [base], and a program can allocate a
    block where there is no room.  So:
    - a clock cycle in a memory that [base] realizes is that of the
      netlists, and nothing else ([open_net]);
    - in another memory, the cycle leaves the unit that runs with some
      registers that encode what its specification says.
    [placed_run_net]: if the memory of each query and reply is laid out,
    and new blocks go where there is room, the second case never occurs.

    [refine_backward] is the proof: a system that can do only what another
    one does, and gets stuck only if it does, takes over its backward
    simulation. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require Import Compopts CallConv Compiler.
Require SimplExpr Clight RTL Asm.
From Stdlib Require Import Classical.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnits UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaFrontOC HWFast UrsaAdapter UrsaFastLift UrsaSplitFastproof UrsaValues UrsaValuesDev.
Require Import UrsaEnd UrsaFastEnd UrsaBackward UrsaLayout UrsaBus UrsaBusAsm UrsaBusWhole UrsaCircuitsWhole UrsaTheorem.

Local Open Scope Z_scope.

(** ** Backward simulations and refinement *)

Section REFINE.

Context {li1 li2 li3: language_interface}.
Variable cc: GS.callconv li1 li2.
Variable eq: query li3 -> query li2.
Variable er: reply li3 -> reply li2.
Variable Iq: query li3 -> Prop.
Variable Ir: reply li3 -> Prop.
Variable mq: GS.ccworld cc -> query li1 -> query li3 -> Prop.
Variable mr: GS.ccworld cc -> reply li1 -> reply li3 -> Prop.
Hypothesis mq_eq: forall w q1 q3, mq w q1 q3 <-> GS.match_query cc w q1 (eq q3) /\ Iq q3.
Hypothesis mr_eq: forall w r1 r3, mr w r1 r3 <-> GS.match_reply cc w r1 (er r3) /\ Ir r3.

Variable L1: semantics li1 li1.
Variable L2: semantics li2 li2.
Variable L3: semantics li3 li3.
Variable es: state L3 -> state L2.
Variable Is: state L3 -> Prop.

(** [L3] does what [L2] does. *)
Record refines (se: Genv.symtbl) : Prop := {
  rf_valid: forall q, valid_query (L3 se) q = valid_query (L2 se) (eq q);
  rf_init: forall q s, Iq q -> initial_state (L3 se) q s -> initial_state (L2 se) (eq q) (es s) /\ Is s;
  rf_final: forall s r, Is s -> final_state (L3 se) s r -> final_state (L2 se) (es s) (er r) /\ Ir r;
  rf_ext: forall s q, Is s -> at_external (L3 se) s q -> at_external (L2 se) (es s) (eq q) /\ Iq q;
  rf_after: forall s r s', Is s -> Ir r -> after_external (L3 se) s r s' ->
    after_external (L2 se) (es s) (er r) (es s') /\ Is s';
  rf_step: forall s t s', Is s -> Step (L3 se) s t s' -> Step (L2 se) (es s) t (es s') /\ Is s';
  (* and is stuck only if [L2] is *)
  rf_init2: forall q s2, Iq q -> initial_state (L2 se) (eq q) s2 -> exists s, initial_state (L3 se) q s;
  rf_final2: forall s r2, Is s -> final_state (L2 se) (es s) r2 -> exists r, final_state (L3 se) s r;
  rf_ext2: forall s q2, Is s -> at_external (L2 se) (es s) q2 -> exists q, at_external (L3 se) s q;
  rf_after2: forall s r s2, Is s -> Ir r -> after_external (L2 se) (es s) (er r) s2 -> exists s', after_external (L3 se) s r s';
  rf_step2: forall s t s2, Is s -> Step (L2 se) (es s) t s2 -> exists t' s', Step (L3 se) s t' s'
}.

Hypothesis SK: skel L3 = skel L2.
Hypothesis RF: forall se, refines se.

Theorem refine_backward p1 p2:
  GS.backward_simulation cc L1 L2 ->
  GS.backward_simulation (@GS.mk_callconv li1 li3 (GS.ccworld cc) (GS.ccworld_world cc) (GS.match_senv cc) mq mr p1 p2) L1 L3.
Proof.
  intros [BS]. destruct BS as [ind ord ms SK12 LTS WF]. constructor.
  eapply GS.Backward_simulation with (bsim_order := ord)
    (bsim_match_states := fun se1 se2 w gw i s1 s3 => ms se1 se2 w gw i s1 (es s3) /\ Is s3); [congruence | | exact WF].
  intros se1 se2 w SE VF. specialize (LTS se1 se2 w SE VF). destruct (RF se2). constructor.
  - intros q1 q3 Q. apply mq_eq in Q. destruct Q as [Q I]. rewrite rf_valid0. exact (GS.bsim_match_valid_query LTS _ _ Q).
  - intros q1 q3 Q. apply mq_eq in Q. destruct Q as [Q I]. destruct (GS.bsim_match_initial_states LTS _ _ Q) as [E M]. split.
    + intros s1 I1. destruct (E s1 I1) as (s2 & I2). eauto.
    + intros s1 s3 I1 I3. destruct (rf_init0 _ _ I I3) as [I2 IS]. destruct (M _ _ I1 I2) as (s1' & I1' & i & X).
      exists s1'. split; [exact I1'|]. exists i. split; [exact X | exact IS].
  - intros gw i s1 s3 r3 [M IS] SAFE F. destruct (rf_final0 _ _ IS F) as [F2 IR].
    edestruct (GS.bsim_match_final_states LTS) as (s1' & r1 & gw' & A & B & C & D & MR); [exact M | exact SAFE | exact F2 |].
    exists s1', r1, gw'. repeat (split; [assumption|]). apply mr_eq. auto.
  - intros gw i s1 s3 q3 [M IS] SAFE X. destruct (rf_ext0 _ _ IS X) as [X2 IQ].
    edestruct (GS.bsim_match_external LTS) as (wA & s1' & q1 & A & B & C & MQ & MS & CONT); [exact M | exact SAFE | exact X2 |].
    exists wA, s1', q1. split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [apply mq_eq; auto|]. split; [exact MS|].
    intros r1 r3 gw' ACC MR. apply mr_eq in MR. destruct MR as [MR IR]. destruct (CONT _ _ _ ACC MR) as [E N]. split.
    + intros s1'' A1. destruct (E _ A1) as (s2 & A2). eauto.
    + intros s1'' s3' A1 A3. destruct (rf_after0 _ _ _ IS IR A3) as [A2 IS']. destruct (N _ _ A1 A2) as (s1x & A1x & j & Y).
      exists s1x. split; [exact A1x|]. exists j. split; [exact Y | exact IS'].
  - intros gw i s1 s3 [M IS] SAFE. edestruct (GS.bsim_progress LTS) as [(r & F) | [(q & X) | (t & s2 & ST)]]; [exact M | exact SAFE | | |]; eauto.
  - intros s3 t s3' ST gw i s1 [M IS] SAFE. destruct (rf_step0 _ _ _ IS ST) as [ST2 IS'].
    edestruct (GS.bsim_simulation LTS) as (i' & s1' & X & M'); [exact ST2 | exact M | exact SAFE |]. exists i', s1'. auto.
Qed.

End REFINE.

(** ** The system *)

Section OPEN.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Notation H := (units_of designs).
Notation R := (kdev_rel base designs).

Inductive otick (se: Genv.symtbl) : gdev -> query Asm.li_asm -> gdev -> Prop :=
  | otick_net g q g': realizes base (snd q) -> gtick_asm base designs tick2 se g q g' -> otick se g q g'
  | otick_unplaced d k q d' k':
      ~ realizes base (snd q) -> vtick_asm tick2 se d q d' -> ktick_asm base designs se k q k' -> R d' k' ->
      otick se (d, k) q (d', k').

Variable asm: Asm.program.
Notation L := (Asm.semantics asm).

Notation gst := (gstate L).

Inductive ostep (se: Genv.symtbl) : gst -> trace -> gst -> Prop :=
  | ostep_internal s t s' g o: Step (L se) s t s' -> ostep se (s, g, o) t (s', g, o)
  | ostep_tick s q g g' o:
      at_external (L se) s q -> o O = O -> otick se g q g' -> ostep se (s, g, o) E0 (s, g', tnext o)
  | ostep_busy s q r s' g (o: timing) n:
      at_external (L se) s q -> o O = Datatypes.S n -> gbusy_asm designs se g q r ->
      after_external (L se) s r s' -> ostep se (s, g, o) E0 (s', g, tless o)
  | ostep_mmio s q r s' g g' o:
      at_external (L se) s q -> gans_asm base designs ans2 se g q r g' -> after_external (L se) s r s' ->
      ostep se (s, g, o) E0 (s', g', o).

Variable o0: timing.

(** [gproduct_asm] with these steps.  The state of the circuits is passed
    in queries and replies: other activations and the environment use the
    same ones. *)
Definition gopen : semantics (li_dev Asm.li_asm gdev) (li_dev Asm.li_asm gdev) :=
  {| skel := skel L;
     state := gst;
     activate se :=
       {| genvtype := unit;
          step _ := ostep se;
          valid_query := valid_query (gproduct_asm base designs tick2 ans2 L o0 se);
          initial_state := initial_state (gproduct_asm base designs tick2 ans2 L o0 se);
          at_external := at_external (gproduct_asm base designs tick2 ans2 L o0 se);
          after_external := after_external (gproduct_asm base designs tick2 ans2 L o0 se);
          final_state := final_state (gproduct_asm base designs tick2 ans2 L o0 se);
          globalenv := tt |} |}.

Definition o_mem (s: gst) : mem := asm_mem (snd (fst (fst s))).

(** *** Where the memory has addresses, the circuits are the netlists *)

Theorem open_net se s t s': realizes base (o_mem s) ->
  (ostep se s t s' <-> gstep base designs tick2 ans2 L se s t s').
Proof.
  intros RE. split; intros ST; inv ST.
  - apply gstep_internal; auto.
  - eapply gstep_tick; eauto. match goal with T: otick _ _ _ _ |- _ => inv T end; auto. exfalso.
    match goal with N: ~ _, A: at_external _ _ _ |- _ => apply N; rewrite <- (at_mem asm _ _ _ A); exact RE end.
  - eapply gstep_busy; eauto.
  - eapply gstep_mmio; eauto.
  - apply ostep_internal; auto.
  - eapply ostep_tick; eauto. apply otick_net; auto.
    match goal with A: at_external _ _ _ |- _ => rewrite <- (at_mem asm _ _ _ A); exact RE end.
  - eapply ostep_busy; eauto.
  - eapply ostep_mmio; eauto.
Qed.

Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).

Lemma ostep_shrinks se s t s': ostep se s t s' -> shrinks (o_mem s) (o_mem s').
Proof.
  unfold o_mem. intros ST. inv ST; cbn [fst].
  - match goal with X: Step _ _ _ _ |- _ => destruct s0 as [n a], s'0 as [n' a']; destruct X as [X _];
      cbn [snd]; eapply asm_step_shrinks; exact X end.
  - apply shrinks_refl.
  - match goal with A: at_external _ _ _, B: after_external _ _ _ _, C: gbusy_asm _ _ _ _ _ |- _ =>
      rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B); inversion C; subst; cbn [snd];
      match goal with D: vbusy _ _ _ _ _ |- _ => inversion D; subst; apply shrinks_refl end end.
  - match goal with A: at_external _ _ _, B: after_external _ _ _ _, C: gans_asm _ _ _ _ _ _ _ _ |- _ =>
      rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B); inversion C; subst; cbn [snd];
      match goal with D: ans2 _ _ _ _ _ |- _ => exact (ans_shrinks _ _ _ _ _ D) end end.
Qed.

(** An activation: steps, and calls to the environment, which returns
    what it likes.  [K] says how each step is made. *)
Inductive activation (K: gst -> trace -> gst -> Prop) (se: Genv.symtbl) : gst -> gst -> Prop :=
  | act_nil s: activation K se s s
  | act_step s1 t s2 s3: K s1 t s2 -> activation K se s2 s3 -> activation K se s1 s3
  | act_call s1 q r s2 s3:
      at_external (gopen se) s1 q -> after_external (gopen se) s1 r s2 -> layout base (snd (fst r)) ->
      activation K se s2 s3 -> activation K se s1 s3.

(** The premise is about [base] and allocation only: the program is
    called, and returned to, in memories whose live blocks are apart, and
    each block that it allocates goes where there is room. *)
Theorem placed_run_net se s s':
  layout base (o_mem s) ->
  activation (fun s t s' => ostep se s t s' /\ placed base (o_mem s) (o_mem s')) se s s' ->
  activation (gstep base designs tick2 ans2 L se) se s s' /\ layout base (o_mem s').
Proof.
  intros LAY A. induction A as [s | s1 t s2 s3 [ST PL] A IH | s1 q r s2 s3 X AF LR A IH].
  - split; [constructor | exact LAY].
  - destruct IH as [B LAY'].
    { eapply layout_step; [exact LAY | eapply ostep_shrinks; exact ST | exact PL]. }
    split; [|exact LAY']. eapply act_step; [apply open_net; [apply layout_realizes; exact LAY | exact ST] | exact B].
  - destruct IH as [B LAY'].
    { destruct AF as (AF & _). unfold o_mem. rewrite (after_mem asm _ _ _ _ AF). exact LR. }
    split; [|exact LAY']. eapply act_call; eauto.
Qed.

(** ** The convention

    That of [ursa_backward], and the bits of the circuits' registers
    encode the recorded values.  An environment that calls back must keep
    this, as it must keep the registers and the memory related. *)
Definition cc_compcert_g : GS.callconv (li_dev li_c vdev) (li_dev Asm.li_asm gdev) :=
  @GS.mk_callconv (li_dev li_c vdev) (li_dev Asm.li_asm gdev)
    (GS.ccworld cc_compcert) (GS.ccworld_world cc_compcert)
    (GS.match_senv cc_compcert)
    (fun w (q1: query (li_dev li_c vdev)) (q2: query (li_dev Asm.li_asm gdev)) =>
       GS.match_query cc_compcert w (fst q1) (fst q2) /\ drelv (wj w) (snd q1) (fst (snd q2)) /\ R (fst (snd q2)) (snd (snd q2)))
    (fun w (r1: reply (li_dev li_c vdev)) (r2: reply (li_dev Asm.li_asm gdev)) =>
       GS.match_reply cc_compcert w (fst r1) (fst r2) /\ drelv (wj w) (snd r1) (fst (snd r2)) /\ R (fst (snd r2)) (snd (snd r2)))
    (GS.match_senv_public_preserved cc_compcert)
    (GS.match_senv_valid_for cc_compcert).

(** ** The circuits do what the units do *)

Hypothesis tick_ok: forall se d q d' k,
  tick2 se d q d' -> R d k -> realizes base (cq_mem q) ->
  (exists k', ktick_x base designs se k q k') /\ (forall k', ktick_x base designs se k q k' -> R d' k').
Hypothesis tick_any: forall se d q d' k,
  tick2 se d q d' -> R d k -> exists k', ktick base designs se k q k' /\ R d' k'.
Hypothesis ans_ok: forall se d q r d' k,
  ans2 se d q r d' -> R d k -> exists k', kanswer base designs se k q r k' /\ R d' k'.
Hypothesis ans_keeps: forall se d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.

Notation V := (nbproduct_asm H tick2 ans2 L o0).

Definition oerase (s: gst) : state V := (fst (fst s), fst (snd (fst s)), snd s).
Definition oinv (s: gst) : Prop := R (fst (snd (fst s))) (snd (snd (fst s))).
Definition eraseq (q: query (li_dev Asm.li_asm gdev)) : query (li_dev Asm.li_asm vdev) := (fst q, fst (snd q)).
Definition eraser (r: reply (li_dev Asm.li_asm gdev)) : reply (li_dev Asm.li_asm vdev) := (fst r, fst (snd r)).

Lemma busy_circuits se d q r k: vbusy H se d q r -> R d k -> kbusy designs se k q r.
Proof.
  intros B REL. inv B.
  match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd & D) end.
  destruct (REL _ _ _ D) as (e & st & KU & E & KR).
  econstructor; eauto. rewrite KU, <- (kready_iff _ _ _ _ _ _ E KR). auto.
Qed.

Lemma ostep_values se s t s': oinv s -> ostep se s t s' -> nbstep_asm H tick2 ans2 L se (oerase s) t (oerase s') /\ oinv s'.
Proof.
  unfold oinv, oerase. intros I ST. inv ST; cbn [fst snd] in *.
  - split; [apply nbstep_asm_internal; auto | exact I].
  - match goal with T: otick _ _ _ _ |- _ => inv T end.
    + match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => inv T end. cbn [fst snd] in *.
      split; [eapply nbstep_asm_tick; eauto; econstructor; eauto|].
      match goal with T: tick2 _ _ _ _, X: ktick_x _ _ _ _ _ _ |- _ => exact (proj2 (tick_ok _ _ _ _ _ T I ltac:(assumption)) _ X) end.
    + split; [eapply nbstep_asm_tick; eauto | assumption].
  - match goal with T: gbusy_asm _ _ _ _ _ |- _ => inv T end. cbn [fst snd] in *.
    split; [eapply nbstep_asm_busy; eauto; econstructor; eauto | exact I].
  - match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => inv T end; cbn [fst snd] in *;
      (split; [eapply nbstep_asm_mmio; eauto; first [eapply vans_asm_read; eauto; fail | eapply vans_asm_write; eauto; fail]
              | eapply ans_keeps; eauto]).
Qed.

Lemma ostep_follow se s t v: oinv s -> nbstep_asm H tick2 ans2 L se (oerase s) t v -> exists s', ostep se s t s'.
Proof.
  destruct s as [[s [d k]] o]. unfold oinv, oerase. cbn [fst snd]. intros I ST. inv ST.
  - eexists. apply ostep_internal; eauto.
  - match goal with T: vtick_asm _ _ _ _ _ |- _ => pose proof T as VT; inv T end.
    match goal with T: tick2 _ _ (cview _ _ _ ?m0) _ |- _ => rename T into T0; destruct (classic (realizes base m0)) as [RE|NR] end.
    + destruct (tick_ok _ _ _ _ k T0 I RE) as ((k' & X) & _).
      eexists. eapply ostep_tick; eauto. apply otick_net; [exact RE|]. econstructor; eauto.
    + destruct (tick_any _ _ _ _ k T0 I) as (k' & X & I').
      eexists. eapply ostep_tick; eauto. eapply otick_unplaced; eauto. econstructor; eauto.
  - match goal with T: vbusy_asm _ _ _ _ _ |- _ => inv T end.
    match goal with T: vbusy _ _ _ _ _ |- _ => pose proof (busy_circuits _ _ _ _ _ T I) as KB end.
    eexists. eapply ostep_busy; eauto. econstructor; eauto.
  - match goal with T: vans_asm _ _ _ _ _ _ |- _ => inv T end;
    match goal with T: ans2 _ _ _ _ _ |- _ => destruct (ans_ok _ _ _ _ _ k T I) as (k' & X & _) end;
    eexists; eapply ostep_mmio; eauto; first [eapply gans_asm_read; eauto; fail | eapply gans_asm_write; eauto; fail].
Qed.

Lemma open_refines se: refines eraseq eraser (fun q => R (fst (snd q)) (snd (snd q))) (fun r => R (fst (snd r)) (snd (snd r))) V gopen oerase oinv se.
Proof.
  constructor.
  - reflexivity.
  - intros [q g] [[s g'] o] I (A & B & C). cbn in *. subst. split; [split; [constructor; auto | reflexivity] | exact I].
  - intros [[s g] o] [r g'] I (A & B). cbn in *. subst. split; [constructor; auto | exact I].
  - intros [[s g] o] [q g'] I (A & N & B). cbn in *. subst. split; [constructor; auto | exact I].
  - intros [[s g] o] [r gr] [[s' g'] o'] I I' (A & B & C). cbn in *. subst. split; [split; [constructor; auto | reflexivity] | exact I'].
  - intros s t s' I ST. exact (ostep_values se s t s' I ST).
  - intros [q g] [[s d] o] I [A B]. inv A. exists (s, g, o0). cbn. auto.
  - intros [[s g] o] r I F. inv F. eexists (_, g). cbn. eauto.
  - intros [[s g] o] q I F. inv F. eexists (_, g). cbn. eauto.
  - intros [[s g] o] [r gr] s2 I I' [F _]. inv F. eexists (_, gr, o). cbn. eauto.
  - intros s t s2 I ST. destruct (ostep_follow se s t s2 I ST) as (s' & X). exists t, s'. exact X.
Qed.

Lemma open_backward {li li'} (c1: GS.callconv li li') (c2: GS.callconv li' (li_dev li_c vdev)) S:
  GS.backward_simulation (c1 @ c2 @ cc_compcert_v) S V ->
  GS.backward_simulation (c1 @ c2 @ cc_compcert_g) S gopen.
Proof.
  refine (refine_backward (c1 @ c2 @ cc_compcert_v) eraseq eraser _ _
    (GS.match_query (c1 @ c2 @ cc_compcert_g)) (GS.match_reply (c1 @ c2 @ cc_compcert_g)) _ _
    S V gopen oerase oinv eq_refl open_refines _ _).
  - intros [se [w1 [se' [w2 w3]]]] q1 q3. split.
    + intros (a & A & b & B & C & D & E). exact (conj (ex_intro _ a (conj A (ex_intro _ b (conj B (conj C D))))) E).
    + intros ((a & A & b & B & C & D) & E). exact (ex_intro _ a (conj A (ex_intro _ b (conj B (conj C (conj D E)))))).
  - intros [se [w1 [se' [w2 w3]]]] q1 q3. split.
    + intros (a & A & b & B & C & D & E). exact (conj (ex_intro _ a (conj A (ex_intro _ b (conj B (conj C D))))) E).
    + intros ((a & A & b & B & C & D) & E). exact (ex_intro _ a (conj A (ex_intro _ b (conj B (conj C (conj D E)))))).
Qed.

End OPEN.

(** ** The theorem *)

(** Every behavior, for every setting, any addresses and any timing. *)
Theorem ursa_open_backward fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base o, let H := units_of designs in
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_g base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (gopen base designs (spec_tick fast H) (spec_answer fast H) asm o).
Proof.
  destruct fast as [opts|]; intros P T; cbn [proved compile] in P, T; cbn [spec_tick spec_answer].
  - destruct P as [NM NF]. destruct (ursa_fast_bus_forward opts NM NF p asm designs (fun _ => O) T) as (p1 & P1 & _).
    exists p1. split; [exact P1|]. intros base o.
    destruct (ursa_fast_bus_forward opts NM NF p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-.
    destruct (transf_c_program_hw_fast_inv opts NM _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
    apply open_backward.
    + intros. eapply tick_ok_f; eauto.
    + intros. eapply tick_sim_f; eauto.
    + intros. eapply answer_sim_f; eauto.
    + intros. eapply ans_keeps_f; eauto.
    + apply GS.forward_to_backward_simulation; [exact F | | exact (bus_determinate_fast opts NM p asm designs o T)].
      apply reserve_receptive. apply Clight.semantics_receptive.
  - destruct (ursa_bus_forward p asm designs (fun _ => O) T) as (p1 & P1 & _).
    exists p1. split; [exact P1|]. intros base o.
    destruct (ursa_bus_forward p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-.
    destruct (transf_c_program_hw_inv _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
    apply open_backward.
    + intros. eapply tick_ok_d; eauto.
    + intros. eapply tick_sim; eauto.
    + intros. eapply answer_sim; eauto.
    + intros. eapply ans_keeps_d; eauto.
    + apply GS.forward_to_backward_simulation; [exact F | | exact (bus_determinate p asm designs o T)].
      apply reserve_receptive. apply Clight.semantics_receptive.
Qed.

(** What the units' answers do to the memory, for [placed_run_net]. *)
Lemma spec_answer_shrinks fast H se d q r d': spec_answer fast H se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Proof. destruct fast as [opts|]; [apply vanswer_f_shrinks | apply vanswer_shrinks]. Qed.
