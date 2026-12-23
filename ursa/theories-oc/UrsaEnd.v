(** * Ursa Major: the end-to-end correctness theorem

    For a C program that Ursa Major compiles into an assembly program
    [asm] and Kôika circuits [designs], the Clight program (in which
    direct calls to the MMIO functions are undefined behavior) is
    simulated by [asm] running next to the circuits:

<<
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base designs (Asm.semantics asm))
>>

    The simulation is a big-step open simulation of CompCertOC: worlds
    are accessible across external calls, which keeps the state of the
    circuits, holding pointers of the assembly program, related to the
    value-level units across every call to the environment.  The state of
    the circuits is passed in queries and replies ([li_dev]): the
    environment, including re-entrant activations of the program, sees
    the circuits as the program leaves them, and may leave them in any
    state related to a ready value-level device ([cc_ready]).  The
    pointer encoding [base] is arbitrary.

    The chain:
    - [front_gs]: CompCertOC's front end and RTL optimizations, lifted to
      [reserve_mmio] ([reserve_fsim]);
    - [ursa_split_correct] (Layer 1): the source RTL program against the
      split program next to the value-level units, as a big-step
      simulation by CompCertOC's [NEWSIM];
    - [kasm_fsim] with [backend_gs]: the split program next to the units,
      against the assembly program next to the circuits. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require CallconvAlgebra.
Require Clight RTL Asm RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require HWAddrproof.
Require Import UrsaAdapter UrsaUnits.

Theorem ursa_correct_in {AD: Adapter} p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall all, hosts designs_ok designs all -> mmio_sigs_ok designs asm ->
    forall base,
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base all)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base all (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & RA & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_wt; eauto. eapply transf_rtl_backend_wt; eauto. }
  exists p1. split; auto. intros all [ALLOK ALLWF ALLU] SIGS base.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM.
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split (Layer 1) *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved false); eauto.
         - eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_correct_in; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  apply kasm_fsim.
  - exact ALLOK.
  - exact ALLWF.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig_in with (designs := designs); [eapply ursa_split_mmio; eauto|].
    intros NIL id M. apply (mmio_names_erase asm tp id (backend_skel _ _ B)). exact (SIGS NIL id M).
  - eapply backend_gs; eauto.
Qed.

Theorem ursa_correct {AD: Adapter} p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base,
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base designs (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & RA & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_wt; eauto. eapply transf_rtl_backend_wt; eauto. }
  exists p1. split; auto. intros base.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM.
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split (Layer 1) *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved false); eauto.
         - eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_correct; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  apply kasm_fsim.
  - eapply ursa_split_designs_ok; eauto.
  - eapply ursa_split_designs_wf; eauto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_mmio; eauto.
  - eapply backend_gs; eauto.
Qed.
