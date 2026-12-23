(** * Ursa Major: the theorems, for every setting of the compiler

    The compiler has two ways to make a unit: the default one, one RTL
    instruction per clock cycle, and that of [-fhw-fast], blocks of them
    with optional passes, that access memory through an adapter.  They
    are proved separately (UrsaEnd.v and UrsaFastEnd.v, and the files after
    them).  Here a setting is [fast: option options], [None] without
    [-fhw-fast], and there is one theorem of each kind:
    - [ursa_open]: the forward simulation, for a module, next to the circuits;
    - [ursa_backward]: the backward simulation;
    - [ursa_program]: whole programs, from CompCert C, next to the units'
      specification;
    - [ursa_circuits]: whole programs next to the circuits.

    [ursa_linked] is [ursa_open] for two files.

    None of them has a premise about memory.  A default unit asks the CPU
    for every access.  A unit of [-fhw-fast] reads memory in its clock
    cycles, and that it finds the CPU's memory there is part of the system
    next to which the program runs ([UrsaAdapter.adapter_ok] in
    [UrsaLayer3.ktick] and [UrsaCircuitsWhole.ktick_x]).
    [flat_memory_answers]: one flat array of bytes, which holds the CPU's
    memory, is enough for that. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require Import Compopts CallConv Compiler.
Require Clight RTL Asm.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2.
Require Import UrsaKAsm UrsaKAsmProof UrsaFrontOC UrsaCircuit UrsaUnits HWFast UrsaAdapter UrsaFastLift UrsaValues.
Require HCompBig.
From Stdlib Require Classical_Prop ClassicalEpsilon.
Require Import Linking UrsaLink.
Require UrsaEnd UrsaFastEnd.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose.
Require Import UrsaClosed UrsaFromC UrsaLayout UrsaFlat UrsaBus UrsaBusAsm UrsaBusWhole UrsaCircuitsWhole.

(** A setting of the compiler, and what is proved: everything but
    [-fhw-memport] and its FPU ports, which are off unless asked for. *)
Definition setting : Type := option options.

Definition proved (fast: setting) : Prop :=
  match fast with
  | None => True
  | Some opts => o_memport opts = false /\ o_fports opts = O
  end.

Definition compile (fast: setting) (p: Csyntax.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  match fast with
  | None => transf_c_program_hw p
  | Some opts => transf_c_program_hw_fast opts p
  end.

(** The specification of the units [H] that it makes: what a clock cycle
    does, and how they answer the CPU. *)
Definition spec_tick (fast: setting) (H: int -> option RTL.function) : Genv.symtbl -> vdev -> c_query -> vdev -> Prop :=
  match fast with None => vtick_q H | Some opts => vtick_qf opts H end.

Definition spec_answer (fast: setting) (H: int -> option RTL.function) : Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop :=
  match fast with None => vanswer H | Some opts => vanswer_f opts H false end.

(** A memory whose blocks have addresses can be laid out in a flat one, and
    what that one answers is right.  In the other direction, a unit's
    stores keep it so ([UrsaCoherence.unit_store]). *)
Theorem image_exists base m: realizes base m -> exists pm, image base m pm.
Proof.
  intros REAL.
  assert (C: forall a, exists z, forall b o mv, base b + o = a -> Mem.loadbytes m b o 1 = Some (mv :: nil) -> byte_ok base mv z).
  { intros a. destruct (Classical_Prop.classic (exists b o mv, base b + o = a /\ Mem.loadbytes m b o 1 = Some (mv :: nil))) as [(b & o & mv & E & L)|N].
    - assert (Z0: exists z, byte_ok base mv z) by (destruct mv; cbn; [exists 0; exact Logic.I | eauto | eexists; right; reflexivity]).
      destruct Z0 as (z & Z0). exists z. intros b' o' mv' E' L'.
      destruct (Values.eq_block b b') as [<-|NE]; [replace o' with o in L' by lia; congruence|]. exfalso.
      assert (V: forall b0 o0 mv0, Mem.loadbytes m b0 o0 1 = Some (mv0 :: nil) -> Mem.valid_pointer m b0 o0 = true).
      { intros b0 o0 mv0 L0. apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [|apply perm_any_N].
        apply (Mem.loadbytes_range_perm _ _ _ _ _ L0). lia. }
      apply (real_disjoint _ _ REAL b o b' o' NE); eauto. lia.
    - exists 0. intros b o mv E L. exfalso. apply N. eauto. }
  exists (fun a => proj1_sig (ClassicalEpsilon.constructive_indefinite_description _ (C a))).
  intros b o mv L.
  exact (proj2_sig (ClassicalEpsilon.constructive_indefinite_description _ (C (base b + o))) b o mv eq_refl L).
Qed.

Theorem flat_memory_answers base m: realizes base m ->
  (exists pm, image base m pm) /\ (forall pm, image base m pm -> adapter_ok base m (flat_adapter base pm)).
Proof. intros R. split; [exact (image_exists base m R) | intros pm I; exact (flat_adapter_ok base m pm R I)]. Qed.

Theorem ursa_open fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base,
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base designs (Asm.semantics asm)).
Proof.
  destruct fast as [opts|]; intros P T.
  - destruct P as [NM NF]. exact (UrsaFastEnd.ursa_fast_correct opts NM NF p asm designs T).
  - exact (UrsaEnd.ursa_correct p asm designs T).
Qed.

Theorem ursa_backward fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    let H := units_of designs in
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (vproduct_asm (spec_tick fast H) (spec_answer fast H) (Asm.semantics asm)).
Proof.
  destruct fast as [opts|]; intros P T.
  - destruct P as [NM NF]. exact (ursa_fast_correct_backward opts NM NF p asm designs T).
  - exact (ursa_correct_backward p asm designs T).
Qed.

Theorem ursa_program fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall lib, let H := units_of designs in
      only_source_behaviors (source_c lib p)
        (compiled_whole lib p1 (vproduct_asm (spec_tick fast H) (spec_answer fast H) (Asm.semantics asm))).
Proof.
  destruct fast as [opts|]; intros P T.
  - destruct P as [NM NF]. exact (ursa_fast_correct_whole opts NM NF p asm designs T).
  - exact (ursa_correct_whole p asm designs T).
Qed.

(** The timing does not matter: how many reads of the status get BUSY before
    each clock cycle ([UrsaBus.timing]) changes nothing in what the program
    does. *)
Definition timing_free lib p p1 (sys: timing -> Smallstep.semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev)) : Prop :=
  (forall o, determinate (sys o)) /\
  (forall o, only_source_behaviors (source_c lib p) (compiled_whole lib p1 (sys o))) /\
  ((forall b, program_behaves (source_c lib p) b -> not_wrong b) ->
   forall o1 o2 beh, program_behaves (compiled_whole lib p1 (sys o1)) beh -> program_behaves (compiled_whole lib p1 (sys o2)) beh).

Lemma timing_free_intro lib p p1 sys: SimplExpr.transl_program p = OK p1 ->
  (forall o, GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v) (reserve_mmio (Clight.semantics1 p1)) (sys o)) ->
  (forall o, determinate (sys o)) -> timing_free lib p p1 sys.
Proof.
  intros P1 F D. split; [exact D|]. split.
  - intros o. split; [intros beh; apply c_improves; auto | intros NW beh; apply c_same; auto].
  - intros NW o1 o2 beh B. exact (c_every lib p p1 (sys o1) P1 (F o1) (D o1) (sys o2) beh (F o2) NW B).
Qed.

Lemma ursa_timing_default p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1, SimplExpr.transl_program p = OK p1 /\
    forall lib, let H := units_of designs in timing_free lib p p1 (nbproduct_asm H (vtick_q H) (vanswer H) (Asm.semantics asm)).
Proof.
  intros T. destruct (ursa_bus_forward p asm designs (fun _ => O) T) as (p1 & P1 & _).
  exists p1. split; [exact P1|]. intros lib H. apply timing_free_intro; [exact P1 | | intros o; exact (bus_determinate p asm designs o T)].
  intros o. destruct (ursa_bus_forward p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-. exact F.
Qed.

Theorem ursa_timing fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall lib, let H := units_of designs in timing_free lib p p1 (nbproduct_asm H (spec_tick fast H) (spec_answer fast H) (Asm.semantics asm)).
Proof.
  destruct fast as [opts|]; intros P T; [|exact (ursa_timing_default p asm designs T)]. destruct P as [NM NF].
  destruct (ursa_fast_bus_forward opts NM NF p asm designs (fun _ => O) T) as (p1 & P1 & _).
  exists p1. split; [exact P1|]. intros lib H. apply timing_free_intro; [exact P1 | | intros o; exact (bus_determinate_fast opts NM p asm designs o T)].
  intros o. destruct (ursa_fast_bus_forward opts NM NF p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-. exact F.
Qed.

Theorem ursa_circuits fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      only_source_unless (no_room base designs (spec_tick fast H) (spec_answer fast H) asm lib p1 o)
        (source_c lib p) (circuits_placed base designs (spec_tick fast H) (spec_answer fast H) asm lib p1 o).
Proof.
  destruct fast as [opts|]; intros P T.
  - destruct P as [NM NF]. exact (ursa_fast_circuits_whole opts p asm designs NM NF T).
  - exact (ursa_circuits_whole p asm designs T).
Qed.

(** Two files, compiled with the same setting and linked. *)
Theorem ursa_linked fast p1 p2 asm1 asm2 asm designs1 designs2:
  proved fast ->
  compile fast p1 = OK (asm1, designs1) -> compile fast p2 = OK (asm2, designs2) ->
  link asm1 asm2 = Some asm ->
  uids_distinct (unit_names (designs1 ++ designs2)) = true ->
  mmio_external asm -> mmio_sigs_ok designs1 asm1 -> mmio_sigs_ok designs2 asm2 ->
  exists c1 c2 spec,
    SimplExpr.transl_program p1 = OK c1 /\ SimplExpr.transl_program p2 = OK c2 /\
    HCompBig.compose (reserve_mmio (Clight.semantics1 c1)) (reserve_mmio (Clight.semantics1 c2)) = Some spec /\
    forall base,
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base (designs1 ++ designs2))
      spec (kproduct_asm base (designs1 ++ designs2) (Asm.semantics asm)).
Proof.
  destruct fast as [opts|]; intros P T1 T2 LK D EX M1 M2.
  - destruct P as [NM NF]. exact (ursa_fast_correct_linked opts p1 p2 asm1 asm2 asm designs1 designs2 NM NF T1 T2 LK D EX M1 M2).
  - exact (ursa_correct_linked p1 p2 asm1 asm2 asm designs1 designs2 T1 T2 LK D EX M1 M2).
Qed.
