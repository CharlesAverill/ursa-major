(** * Ursa Major in CompCertO: open semantics, device product, correctness

    This file states Ursa Major's correctness in the framework of CompCertO
    (Koenig & Shao, PLDI 2021; ported in LanguageInterface.v,
    OpenSmallstep.v and OpenLinking.v).

    1. [RTLo.semantics p : semantics li_c li_c]: CompCert's RTL as an
       *open* component. It is activated by a C-level query (function
       pointer, signature, arguments, memory), answers with a C-level reply,
       and suspends on calls to external functions ([at_external]) instead
       of executing them.

    2. [product U L]: the *device product* of an open component [L] with the
       hardware units [U]. Calls of [L] to the MMIO functions
       [__ursa_mmio_*] are answered by the device LTS of Device.v
       (registers of Kôika units, clock ticks between bus operations) and
       never leave the product. All other calls, such as [printf], are
       still outgoing calls of the product. The device state is private to
       the product: this is the hardware-encapsulation operator.

    3. [product_fsim] (proved): the device product is monotone. An open
       simulation [L1 ≤ L2] gives [product U L1 ≤ product U L2]. So any
       open-simulation-verified compiler for the CPU side can be composed
       with Ursa Major's split: the hardware is linked in *after*
       compilation, without reverifying the compiler.

    4. [ursa_split_open_correct] (the main obligation, admitted with a
       plan): the RTL program [p] is simulated by the product of the split
       program [p'] (stubs) with the hardware units [U] that Ursa Major
       generated: [RTLo p ≤ product U (RTLo p')].

    Simplifications of this first version (see docs/correctness.md):
    - the simulation conventions are the identity [cc_id] (no memory
      injection), which matches the split: the stubs keep the original
      stack frames and memory layout;
    - global environments are built from the program alone (CompCert
      master has no CompCertO-style symbol-table-indexed environments);
      symbol tables only identify the MMIO functions. *)

Require Import Coqlib.
Require Import Maps.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import Memory.
Require Import Events.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import KIR.
Require Import HWStub.
Require Import Device.
Require Import HWStubproof.
Require Import UrsaCompiler.
Require Import LanguageInterface.
Require Import OpenSmallstep.

(** ** Program skeletons *)

Definition erase_globdef {F V: Type} (g: globdef F V) : globdef unit unit :=
  match g with
  | Gfun _ => Gfun tt
  | Gvar v => Gvar {| gvar_info := tt; gvar_init := gvar_init v;
                      gvar_readonly := gvar_readonly v; gvar_volatile := gvar_volatile v |}
  end.

Definition erase_program {F V: Type} (p: AST.program F V) : AST.program unit unit :=
  {| prog_defs := List.map (fun '(id, g) => (id, erase_globdef g)) (prog_defs p);
     prog_public := prog_public p;
     prog_main := prog_main p |}.

(** ** 1. RTL as an open component *)

Module RTLo.

Section WITH_PROGRAM.

Variable p: RTL.program.
Let ge := Genv.globalenv p.

(** Calls to external functions are not executed: they are the outgoing
    queries of the component. *)

Definition external_call_state (s: RTL.state) : Prop :=
  exists stk name sg args m,
    s = Callstate stk (External (EF_external name sg)) args m.

Inductive step (g: RTL.genv) : RTL.state -> trace -> RTL.state -> Prop :=
  | step_intro s t s':
      RTL.step g s t s' ->
      ~ external_call_state s ->
      step g s t s'.

Inductive initial_state: c_query -> RTL.state -> Prop :=
  | initial_state_intro vf f vargs m:
      Genv.find_funct ge vf = Some (Internal f) ->
      initial_state (cq vf (fn_sig f) vargs m) (Callstate nil (Internal f) vargs m).

Inductive at_external: RTL.state -> c_query -> Prop :=
  | at_external_intro stk b name sg vargs m:
      Genv.find_funct_ptr ge b = Some (External (EF_external name sg)) ->
      at_external (Callstate stk (External (EF_external name sg)) vargs m)
                  (cq (Vptr b Ptrofs.zero) sg vargs m).

Inductive after_external: RTL.state -> c_reply -> RTL.state -> Prop :=
  | after_external_intro stk fd vargs m vres m':
      after_external (Callstate stk fd vargs m) (cr vres m') (Returnstate stk vres m').

Inductive final_state: RTL.state -> c_reply -> Prop :=
  | final_state_intro r m:
      final_state (Returnstate nil r m) (cr r m).

Definition valid_query (q: c_query) : bool :=
  match Genv.find_funct ge (cq_vf q) with
  | Some (Internal _) => true
  | _ => false
  end.

End WITH_PROGRAM.

Definition semantics (p: RTL.program) : OpenSmallstep.semantics li_c li_c :=
  {| skel := erase_program p;
     state := RTL.state;
     activate se :=
       {| genvtype := RTL.genv;
          OpenSmallstep.step := step;
          OpenSmallstep.valid_query := valid_query p;
          OpenSmallstep.initial_state := initial_state p;
          OpenSmallstep.at_external := at_external p;
          OpenSmallstep.after_external := after_external;
          OpenSmallstep.final_state := final_state;
          globalenv := Genv.globalenv p |} |}.

End RTLo.

(** ** 2. The device product *)

(** An MMIO call, seen as an outgoing C-level query of the CPU-side
    component, and the bus operation it performs. *)

Inductive mmio_query (se: symtbl) : c_query -> Prop :=
  | mmio_query_read k b sg args m:
      Senv.find_symbol se (mmio_read_ident k) = Some b ->
      mmio_query se (cq (Vptr b Ptrofs.zero) sg args m)
  | mmio_query_write k b sg args m:
      Senv.find_symbol se (mmio_write_ident k) = Some b ->
      mmio_query se (cq (Vptr b Ptrofs.zero) sg args m).

(** Any number of clock ticks. *)

Inductive dev_ticks (U: units) : dstate -> dstate -> Prop :=
  | dev_ticks_refl ds: dev_ticks U ds ds
  | dev_ticks_step ds ds' ds'':
      dev_step U ds None ds' -> dev_ticks U ds' ds'' -> dev_ticks U ds ds''.

(** The devices answer an MMIO query, after any number of clock ticks.
    MMIO functions do not touch memory. *)

Inductive dev_answer (U: units) (se: symtbl) : dstate -> c_query -> c_reply -> dstate -> Prop :=
  | dev_answer_read ds ds1 k b sg u i m v:
      Senv.find_symbol se (mmio_read_ident k) = Some b ->
      dev_ticks U ds ds1 ->
      dev_step U ds1 (Some (MRead (Int.signed u) (Int.signed i) v)) ds1 ->
      dev_answer U se ds (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                         (cr (val_of_bits k v) m) ds1
  | dev_answer_write ds ds1 ds2 k b sg u i a v m:
      Senv.find_symbol se (mmio_write_ident k) = Some b ->
      bits_of_val k a = Some v ->
      dev_ticks U ds ds1 ->
      dev_step U ds1 (Some (MWrite (Int.signed u) (Int.signed i) v)) ds2 ->
      dev_answer U se ds (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: a :: nil) m)
                         (cr Vundef m) ds2.

Section PRODUCT.

Context {liB: language_interface} (U: units) (L: OpenSmallstep.semantics li_c liB).

Section WITH_SE.

Context (se: symtbl).

Definition pstate : Type := (OpenSmallstep.state L * dstate)%type.

Inductive pstep : pstate -> trace -> pstate -> Prop :=
  | pstep_internal s t s' ds:
      Step (L se) s t s' ->
      pstep (s, ds) t (s', ds)
  | pstep_mmio s q r s' ds ds':
      OpenSmallstep.at_external (L se) s q ->
      mmio_query se q ->
      dev_answer U se ds q r ds' ->
      OpenSmallstep.after_external (L se) s r s' ->
      pstep (s, ds) E0 (s', ds').

Inductive pinitial (q: query liB) : pstate -> Prop :=
  | pinitial_intro s ds:
      OpenSmallstep.initial_state (L se) q s ->
      pinitial q (s, ds).

Inductive pat_external : pstate -> c_query -> Prop :=
  | pat_external_intro s ds q:
      OpenSmallstep.at_external (L se) s q ->
      ~ mmio_query se q ->
      pat_external (s, ds) q.

Inductive pafter_external : pstate -> c_reply -> pstate -> Prop :=
  | pafter_external_intro s ds r s':
      OpenSmallstep.after_external (L se) s r s' ->
      pafter_external (s, ds) r (s', ds).

Inductive pfinal : pstate -> reply liB -> Prop :=
  | pfinal_intro s ds r:
      OpenSmallstep.final_state (L se) s r ->
      pfinal (s, ds) r.

End WITH_SE.

Definition product : OpenSmallstep.semantics li_c liB :=
  {| skel := skel L;
     state := pstate;
     activate se :=
       {| genvtype := unit;
          OpenSmallstep.step _ := pstep se;
          OpenSmallstep.valid_query := OpenSmallstep.valid_query (L se);
          OpenSmallstep.initial_state := pinitial se;
          OpenSmallstep.at_external := pat_external se;
          OpenSmallstep.after_external := pafter_external se;
          OpenSmallstep.final_state := pfinal se;
          globalenv := tt |} |}.

Lemma product_star se s t s' ds:
  Star (L se) s t s' -> Star (product se) (s, ds) t (s', ds).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht].
  - apply star_refl.
  - apply star_step with (t1 := t1) (s2 := (s2, ds)) (t2 := t2); auto.
    cbn. apply pstep_internal; auto.
Qed.

Lemma product_plus se s t s' ds:
  Plus (L se) s t s' -> Plus (product se) (s, ds) t (s', ds).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, ds)) (t2 := t2); auto.
  cbn. apply pstep_internal; auto.
  apply product_star; auto.
Qed.

End PRODUCT.

(** ** 3. The device product preserves open simulations *)

Section PRODUCT_FSIM.

Context {liB: language_interface} (U: units).
Context (L1 L2: OpenSmallstep.semantics li_c liB).

Theorem product_fsim:
  forward_simulation cc_id cc_id L1 L2 ->
  forward_simulation cc_id cc_id (product U L1) (product U L2).
Proof.
  intros [[index order ms Hsk props wf]].
  constructor.
  eapply Forward_simulation with
    (fsim_match_states := fun se1 se2 w i (s1: state (product U L1)) (s2: state (product U L2)) =>
       ms se1 se2 w i (fst s1) (fst s2) /\ snd s1 = snd s2); eauto.
  intros se1 se2 w Hse Hse1. cbn in Hse. subst se2.
  specialize (props se1 se1 w eq_refl Hse1).
  constructor.
  - (* valid queries *)
    intros q1 q2 Hq. cbn in Hq. subst q2. cbn.
    eapply fsim_match_valid_query; eauto. reflexivity.
  - (* initial states *)
    intros q1 q2 [s1 ds] Hq Hs1. cbn in Hq. subst q2. inv Hs1.
    edestruct (@fsim_match_initial_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (i & s2 & A & B); eauto. reflexivity.
    exists i, (s2, ds). split. constructor; auto. split; auto.
  - (* final states *)
    intros i [s1 ds1] [s2 ds2] r1 [Hms Hds] Hf. cbn in *. inv Hf.
    edestruct (@fsim_match_final_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (r2 & A & B); eauto.
    cbn in B. subst r2. exists r1. split; auto. constructor; auto.
  - (* outgoing calls (other than MMIO) *)
    intros i [s1 ds1] [s2 ds2] q1 [Hms Hds] Hq. cbn in *. subst ds2. inv Hq.
    edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (wA & q2 & A & B & C & D); eauto.
    cbn in B, C. subst q2.
    exists wA, q1. split; [constructor; auto|]. split; [reflexivity|]. split; [exact C|].
    intros r1 r2 [s1' ds1'] Hr Haft. cbn in Hr. subst r2. inv Haft.
    edestruct D as (i' & s2' & E & F); eauto. reflexivity.
    exists i', (s2', ds1'). split. constructor; auto. split; auto.
  - (* steps *)
    intros [s1 ds] t [s1' ds'] Hstep i [s2 ds2] [Hms Hds]. cbn in *. subst ds2.
    inv Hstep.
    + (* internal step of the CPU side *)
      edestruct (@fsim_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (i' & s2' & A & B); eauto.
      exists i', (s2', ds'). split; [|split; auto].
      destruct A as [A | [A C]].
      * left. apply product_plus; auto.
      * right. split; auto. apply product_star; auto.
    + (* an MMIO call answered by the devices *)
      edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (wA & q2 & A & B & C & D); eauto.
      cbn in B. subst q2.
      edestruct D as (i' & s2' & E & F); eauto. reflexivity.
      exists i', (s2', ds'). split; [|split; auto].
      left. apply plus_one. eapply pstep_mmio; eauto.
Qed.

End PRODUCT_FSIM.

(** *** General simulation conventions

    The device product preserves simulations under any convention on the
    outgoing C interface that is *MMIO-transparent*: it relates MMIO calls
    only to MMIO calls, and the devices answer related MMIO calls with
    related replies, leaving them in the same state. MMIO calls pass only
    integers and leave memory unchanged, which is why conventions such as
    memory injections should satisfy this (to be shown once CompCertO's
    CKLR conventions are ported). The identity convention satisfies it
    trivially ([cc_id_mmio_transparent]). *)

Definition mmio_transparent (U: units) (cc: callconv li_c li_c) : Prop :=
  forall w se1 se2 q1 q2,
  match_senv cc w se1 se2 ->
  match_query cc w q1 q2 ->
  (mmio_query se1 q1 <-> mmio_query se2 q2) /\
  (forall ds r1 ds', dev_answer U se1 ds q1 r1 ds' ->
   exists r2, dev_answer U se2 ds q2 r2 ds' /\ match_reply cc w r1 r2).

Lemma cc_id_mmio_transparent U: mmio_transparent U cc_id.
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq. subst. split. tauto.
  intros. exists r1. split; auto. reflexivity.
Qed.

Section PRODUCT_FSIM_CC.

Context (U: units).
Context {liB1 liB2: language_interface} (ccA: callconv li_c li_c) (ccB: callconv liB1 liB2).
Context (L1: OpenSmallstep.semantics li_c liB1) (L2: OpenSmallstep.semantics li_c liB2).

Theorem product_fsim_cc:
  mmio_transparent U ccA ->
  forward_simulation ccA ccB L1 L2 ->
  forward_simulation ccA ccB (product U L1) (product U L2).
Proof.
  intros HT [[index order ms Hsk props wf]].
  constructor.
  eapply Forward_simulation with
    (fsim_match_states := fun se1 se2 w i (s1: state (product U L1)) (s2: state (product U L2)) =>
       ms se1 se2 w i (fst s1) (fst s2) /\ snd s1 = snd s2); eauto.
  intros se1 se2 w Hse Hse1.
  specialize (props se1 se2 w Hse Hse1).
  constructor.
  - (* valid queries *)
    intros q1 q2 Hq. cbn. eapply fsim_match_valid_query; eauto.
  - (* initial states *)
    intros q1 q2 [s1 ds] Hq Hs1. inv Hs1.
    edestruct (@fsim_match_initial_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (i & s2 & A & B); eauto.
    exists i, (s2, ds). split. constructor; auto. split; auto.
  - (* final states *)
    intros i [s1 ds1] [s2 ds2] r1 [Hms Hds] Hf. cbn in *. inv Hf.
    edestruct (@fsim_match_final_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (r2 & A & B); eauto.
    exists r2. split; auto. constructor; auto.
  - (* outgoing calls (other than MMIO) *)
    intros i [s1 ds1] [s2 ds2] q1 [Hms Hds] Hq. cbn in *. subst ds2. inv Hq.
    edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (wA & q2 & A & B & C & D); eauto.
    destruct (HT wA se1 se2 q1 q2 C B) as [Hiff _].
    exists wA, q2. split; [constructor; auto; rewrite <- Hiff; auto|].
    split; [exact B|]. split; [exact C|].
    intros r1 r2 [s1' ds1'] Hr Haft. inv Haft.
    edestruct D as (i' & s2' & E & F); eauto.
    exists i', (s2', ds1'). split. constructor; auto. split; auto.
  - (* steps *)
    intros [s1 ds] t [s1' ds'] Hstep i [s2 ds2] [Hms Hds]. cbn in *. subst ds2.
    inv Hstep.
    + (* internal step of the CPU side *)
      edestruct (@fsim_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (i' & s2' & A & B); eauto.
      exists i', (s2', ds'). split; [|split; auto].
      destruct A as [A | [A C]].
      * left. apply product_plus; auto.
      * right. split; auto. apply product_star; auto.
    + (* an MMIO call answered by the devices *)
      edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (wA & q2 & A & B & C & D); eauto.
      destruct (HT wA se1 se2 q q2 C B) as [Hiff Hans].
      edestruct Hans as (r2 & Hr2 & Hrr); eauto.
      edestruct D as (i' & s2' & E & F); eauto.
      exists i', (s2', ds'). split; [|split; auto].
      left. apply plus_one. eapply pstep_mmio; eauto. apply Hiff; auto.
Qed.

End PRODUCT_FSIM_CC.

(** The general composition theorem: the split composes with any back
    end verified by an open simulation whose outgoing convention is
    MMIO-transparent. *)

Corollary ursa_compose_cc:
  forall (Lp Lp' Ltp: OpenSmallstep.semantics li_c li_c) (U: units)
         (ccA ccB: callconv li_c li_c),
  mmio_transparent U ccA ->
  forward_simulation cc_id cc_id Lp (product U Lp') ->
  forward_simulation ccA ccB Lp' Ltp ->
  forward_simulation (cc_id @ ccA) (cc_id @ ccB) Lp (product U Ltp).
Proof.
  intros Lp Lp' Ltp U ccA ccB HT H1 H2.
  eapply compose_forward_simulations; eauto.
  apply product_fsim_cc; auto.
Qed.

(** ** 4. Correctness of the split, in CompCertO form *)

(** [ursa_split] (UrsaCompiler.v) turns the RTL program [p] into the RTL
    program [p'] (hardware functions replaced by stubs that talk to their
    unit over MMIO) and the hardware designs [ds]. Its correctness, as an
    open simulation, under the unit-number assumption of correctness.md
    §6: *)

Definition unit_ids_injective (ds: list kdesign) : Prop :=
  forall d1 d2, In d1 ds -> In d2 ds ->
  unit_id_of (kd_name d1) = unit_id_of (kd_name d2) -> d1 = d2.

Theorem ursa_split_open_correct:
  forall p p' ds,
  ursa_split p = OK (p', ds) ->
  unit_ids_injective (List.map fst ds) ->
  forward_simulation cc_id cc_id (RTLo.semantics p)
                     (product (units_of (List.map fst ds)) (RTLo.semantics p')).
Proof.
  (* Plan (the open counterpart of HWStubproof.ursa_split_correct):
     - software functions: lock-step, identical code in p and p';
     - an activation of hardware function f (a Callstate of f in p) is
       matched by the stub of f in p' together with an idle unit;
     - each RTL instruction of f executed natively by the unit corresponds
       to one clock tick ([dev_ticks], RTLtoKIRproof: tr_operation_correct,
       tr_condition_correct), stuttering on the CPU side, which is spinning
       on a status read (a pstep_mmio step);
     - an upcall instruction of f corresponds to the stub's service code:
       MMIO reads of the used registers, the same RTL instruction executed
       on the CPU, MMIO writes of the results (Device.v: reg_of_index,
       dev_read_deterministic);
     - a call made by f is an outgoing call of the product (or an internal
       call of p'), with the registers live across it saved in the stub's
       frame (HWStub.live_after).
     The measure is the number of native instructions until the next
     upcall (bounded, as every RTL loop through native code alone is a
     real loop of f, which the stub mirrors by spinning: this needs the
     [order] of the simulation to count unit cycles). *)
Admitted.

(** Composition with the CPU-side compiler: if the RTL program [p'] is
    compiled to [tp] by an open-simulation-verified back end (such as
    CompCertO's RTL → Asm), the original program [p] is simulated by the
    compiled program together with the hardware. *)

Corollary ursa_compose:
  forall (Lp Lp' Ltp: OpenSmallstep.semantics li_c li_c) (U: units),
  forward_simulation cc_id cc_id Lp (product U Lp') ->
  forward_simulation cc_id cc_id Lp' Ltp ->
  forward_simulation (cc_id @ cc_id) (cc_id @ cc_id) Lp (product U Ltp).
Proof.
  intros Lp Lp' Ltp U H1 H2.
  eapply compose_forward_simulations; eauto.
  apply product_fsim; auto.
Qed.
