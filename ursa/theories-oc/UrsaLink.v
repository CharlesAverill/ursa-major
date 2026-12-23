(** * Ursa Major: linking modules that have hardware

    A program is compiled one file at a time, and several files can have
    hardware functions.  The theorem of each file ([ursa_correct_in]) is
    open: it holds whatever the rest of the program does, and next to the
    units of the other files.  Here they are put together: if the
    assembly programs link, and no two units have the same number, then
    the linked program, next to all the units, simulates the source
    modules side by side ([ursa_correct_linked], [ursa_fast_correct_linked]).
    A function of one file can call into the other, on the CPU or from a
    unit, and back.

    The steps are CompCertO's horizontal composition ([HCompBig]) and
    linking of assembly programs ([AsmLinking]), lifted to programs next
    to circuits:
    - [product_compose]: two programs, each next to the circuits, are
      simulated by the two programs next to one copy of the circuits;
    - [product_id]: the product with the circuits preserves simulations. *)

Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require HCompBig AsmLinking Axioms Eqdep_dec.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require Clight RTL Asm.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC UrsaAdapter UrsaUnits.
Require Import HWFast UrsaFastLift UrsaCircuit UrsaAdapterRef.
Require UrsaEnd UrsaFastEnd.

Unset Program Cases.
Infix "@" := GS.cc_compose (at level 30, right associativity).
Local Open Scope Z_scope.

Section PRODUCT.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).

(** ** The product and composition *)

Section COMPOSE.

Variable A: bool -> semantics Asm.li_asm Asm.li_asm.
Variable sk: AST.program unit unit.

(** The modules do not define the MMIO functions. *)
Hypothesis EXT: forall i se q, Genv.valid_for sk se -> mmio_asm se q -> valid_query (A i se) q = false.

Let P (i: bool) := kproduct_asm base designs (A i).

Inductive mframes: list (HCompBig.frame P) -> list (HCompBig.frame A) -> Prop :=
  | mframes_nil: mframes nil nil
  | mframes_cons i s k l l': mframes l l' -> mframes (HCompBig.st P i (s, k) :: l) (HCompBig.st A i s :: l').

(** The circuits are as the running module sees them. *)
Inductive mstates: list (HCompBig.frame P) -> list (HCompBig.frame A) * kdev -> Prop :=
  | mstates_intro i s k l l': mframes l l' -> mstates (HCompBig.st P i (s, k) :: l) (HCompBig.st A i s :: l', k).

Lemma compose_after se i s l r s':
  after_external (A i se) s r s' ->
  HCompBig.after_external A se (HCompBig.st A i s :: l) r (HCompBig.st A i s' :: l).
Proof. constructor. auto. Qed.

Lemma valid_P i se q: valid_query (P i se) q = true -> valid_query (A i se) (fst q) = true.
Proof. exact (fun H => H). Qed.

Ltac vq := match goal with H: valid_query _ _ = true |- _ => apply valid_P in H; cbn [fst] in H end.

Ltac sd := repeat match goal with
  | H: existT _ _ _ = existT _ _ _ |- _ => apply (Eqdep_dec.inj_pair2_eq_dec _ Bool.bool_dec) in H; try subst
  | H: (_, _) = (_, _) |- _ => inv H end.

Theorem product_compose:
  forward_simulation cc_id cc_id (HCompBig.semantics P sk) (kproduct_asm base designs (HCompBig.semantics A sk)).
Proof.
  constructor. eapply Forward_simulation with
    (fsim_order := fun _ _ : unit => False) (fsim_match_states := fun _ _ _ _ s1 s2 => mstates s1 s2).
  - reflexivity.
  - intros se _ [] [] VALID. constructor.
    + intros q _ []. reflexivity.
    + intros q _ s1 [] I. inv I. exists tt.
      match goal with I: Smallstep.initial_state _ _ _ |- _ => inv I end.
      vq. eexists. split; [constructor; econstructor; eauto|]. constructor. constructor.
    + intros i s1 s2 r M F. inv F. inv M. sd.
      match goal with F: Smallstep.final_state _ _ _ |- _ => inv F end; sd.
      match goal with F: mframes nil _ |- _ => inv F end; sd.
      eexists. split; [constructor; constructor; eauto|]. reflexivity.
    + intros i s1 s2 q M X. inv X. inv M. sd.
      match goal with X: Smallstep.at_external _ _ _ |- _ => inv X end; sd.
      exists tt. eexists. split; [constructor; [constructor; [eauto|]|auto]|].
      { match goal with H: forall j, valid_query _ _ = false |- _ => intros j; exact (H j) end. } split; [reflexivity|]. split; [reflexivity|].
      intros r _ s1' [] AF. inv AF. sd.
      match goal with X: Smallstep.after_external _ _ _ _ |- _ => inv X end; sd.
      exists tt. eexists. split; [constructor; constructor; eauto|]. constructor. auto.
    + intros s1 t s1' ST i s2 M. exists tt.
      inv ST; inv M; sd.
      * match goal with X: Step _ _ _ _ |- _ => inv X end; sd.
        -- eexists. split; [left; apply plus_one; apply kstep_internal; constructor; eauto|]. constructor; auto.
        -- eexists. split; [left; apply plus_one; eapply kstep_tick; eauto|constructor; auto].
           constructor; eauto. intros j. apply EXT; auto.
           match goal with X: ktick_asm _ _ _ _ _ _ |- _ => inv X end; sd. econstructor; eauto.
        -- match goal with |- exists _, _ /\ mstates (HCompBig.st _ ?i (?s, ?kk) :: _) _ =>
             match goal with X: mframes _ ?l |- _ => exists (HCompBig.st A i s :: l, kk) end end.
           split; [left; apply plus_one|constructor; auto].
           eapply kstep_mmio; [|eauto|apply compose_after; eauto].
           constructor; [eauto|]. intros j. apply EXT; [exact VALID|].
           match goal with X: kanswer_asm _ _ _ _ _ _ _ |- _ => inv X end;
             first [eapply mmio_asm_read; eassumption | eapply mmio_asm_write; eassumption].
      * match goal with X: Smallstep.at_external _ _ _ |- _ => inv X end; sd.
        match goal with X: Smallstep.initial_state _ _ _ |- _ => inv X end; sd.
        vq. eexists. split; [left; apply plus_one; apply kstep_internal; eapply HCompBig.step_push; eauto|].
        constructor. constructor. auto.
      * match goal with X: Smallstep.final_state _ _ _ |- _ => inv X end; sd.
        match goal with X: mframes _ _ |- _ => inv X end; sd.
        match goal with X: Smallstep.after_external _ _ _ _ |- _ => inv X end; sd.
        eexists. split; [left; apply plus_one; apply kstep_internal; eapply HCompBig.step_pop; eauto|].
        constructor. auto.
  - constructor. intros y [].
Qed.

End COMPOSE.

(** ** The product and simulation *)

Theorem product_id (A B: semantics Asm.li_asm Asm.li_asm):
  forward_simulation cc_id cc_id A B ->
  forward_simulation cc_id cc_id (kproduct_asm base designs A) (kproduct_asm base designs B).
Proof.
  intros [[ind ord ms SK LTS WFo]]. constructor.
  eapply Forward_simulation with (fsim_order := ord)
    (fsim_match_states := fun se1 se2 w i (s1: kstate A) (s2: kstate B) =>
       ms se1 se2 tt i (fst s1) (fst s2) /\ snd s1 = snd s2); auto.
  intros se _ [] [] VALID. specialize (LTS se se tt eq_refl VALID). constructor.
  - intros q _ []. cbn. exact (fsim_match_valid_query LTS (fst q) (fst q) eq_refl).
  - intros q _ s1 [] I. inv I.
    edestruct (fsim_match_initial_states LTS) as (i & s2 & I2 & M); [reflexivity | eauto |].
    exists i, (s2, k). split; [constructor; auto|]. auto.
  - intros i [s1 k] [s2 k2] r [M E] F. cbn in M, E. subst k2. inv F.
    edestruct (fsim_match_final_states LTS) as (r2 & F2 & R); eauto. inv R.
    eexists. split; [constructor; eauto|]. reflexivity.
  - intros i [s1 k] [s2 k2] q [M E] X. cbn in M, E. subst k2. inv X.
    edestruct (fsim_match_external LTS) as (w & q2 & X2 & Q & _ & AF); eauto. inv Q.
    exists tt. eexists. split; [constructor; eauto|]. split; [reflexivity|]. split; [reflexivity|].
    intros r _ s1' [] A1. inv A1.
    edestruct AF as (i' & s2' & A2 & M'); [reflexivity | eauto |].
    exists i'. eexists. split; [constructor; eauto|]. auto.
  - intros s1 t s1' ST i [s2 k2] [M E]. inv ST; cbn in M, E; subst k2.
    + edestruct (fsim_simulation LTS) as (i' & s2' & ST2 & M'); eauto.
      exists i'. eexists (s2', _). split; [|split; cbn; eauto].
      destruct ST2 as [PL|[SR O]]; [left; apply kproduct_plus; auto | right; split; [apply kproduct_star|]; auto].
    + edestruct (fsim_match_external LTS) as (w & q2 & X2 & Q & _ & AF); eauto. inv Q.
      exists i. eexists (s2, _). split; [|split; cbn; eauto].
      left. apply plus_one. eapply kstep_tick; eauto.
    + edestruct (fsim_match_external LTS) as (w & q2 & X2 & Q & _ & AF); eauto. inv Q.
      edestruct AF as (i' & s2' & A2 & M'); [reflexivity | eauto |].
      exists i'. eexists (s2', _). split; [|split; cbn; eauto].
      left. apply plus_one. eapply kstep_mmio; eauto.
Qed.

(** ** Linking *)

(** The MMIO functions are the hardware's: the program does not define
    them. *)
Definition mmio_external (asm: Asm.program) : Prop :=
  forall id f, mmio_ident id -> (prog_defmap asm)!id <> Some (Gfun (Internal f)).

Lemma mmio_not_valid asm1 asm2 asm (i: bool) se q:
  link asm1 asm2 = Some asm -> mmio_external asm -> mmio_asm se q ->
  valid_query (Asm.semantics (if i then asm1 else asm2) se) q = false.
Proof.
  intros LK EX MM.
  assert (C: exists id b, mmio_ident id /\ Genv.find_symbol se id = Some b /\ fst q Asm.PC = Vptr b Ptrofs.zero).
  { inv MM; [exists (mmio_read_ident k), b | exists (mmio_write_ident k), b];
      (split; [exists k; auto|]); split; auto. }
  destruct C as (id & b & MI & FS & PC). destruct q as [rs m]. cbn [fst] in PC.
  change (Genv.is_internal (Genv.globalenv se (if i then asm1 else asm2)) (rs Asm.PC) = false).
  rewrite PC. unfold Genv.is_internal. rewrite Genv.find_funct_find_funct_ptr.
  destruct (Genv.find_funct_ptr (Genv.globalenv se (if i then asm1 else asm2)) b) as [[f|ef]|] eqn:FF; auto. exfalso.
  assert (LO: linkorder (if i then asm1 else asm2) asm).
  { destruct (link_linkorder _ _ _ LK). destruct i; auto. }
  pose proof (AsmLinking.find_internal_ptr_linkorder _ _ _ _ _ FF LO) as FL.
  apply Genv.find_funct_ptr_iff in FL. rewrite Genv.find_def_spec in FL.
  erewrite Genv.find_invert_symbol in FL by eauto. exact (EX id f MI FL).
Qed.

Theorem product_link asm1 asm2 asm:
  link asm1 asm2 = Some asm -> mmio_external asm ->
  exists tgt,
    HCompBig.compose (kproduct_asm base designs (Asm.semantics asm1)) (kproduct_asm base designs (Asm.semantics asm2)) = Some tgt /\
    GS.forward_simulation cc_id tgt (kproduct_asm base designs (Asm.semantics asm)).
Proof.
  intros LK EX. unfold HCompBig.compose. cbn [skel kproduct_asm Asm.semantics].
  rewrite (link_erase_program _ _ _ LK). cbn [option_map]. eexists. split; [reflexivity|].
  set (A := fun i: bool => Asm.semantics (match i with true => asm1 | false => asm2 end)).
  replace (fun i: bool => if i then kproduct_asm base designs (Asm.semantics asm1) else kproduct_asm base designs (Asm.semantics asm2))
    with (fun i => kproduct_asm base designs (A i)) by (apply Axioms.functional_extensionality; intros [|]; reflexivity).
  eapply compose_id_new_injp_2.
  - apply oldfsim_newfsim_ccid. apply product_compose.
    intros i se q VALID MM. unfold A.
    replace (match i with true => asm1 | false => asm2 end) with (if i then asm1 else asm2) by (destruct i; reflexivity).
    eapply mmio_not_valid; eauto.
  - apply product_id. exact (AsmLinking.asm_linking asm1 asm2 asm LK).
Qed.

(** Two modules, each simulated next to all the units, and linked. *)
Lemma linked_fsim {li} (cc: GS.callconv li (li_dev Asm.li_asm kdev)) L1 L2 asm1 asm2 asm:
  link asm1 asm2 = Some asm -> mmio_external asm ->
  GS.forward_simulation cc L1 (kproduct_asm base designs (Asm.semantics asm1)) ->
  GS.forward_simulation cc L2 (kproduct_asm base designs (Asm.semantics asm2)) ->
  forall spec, HCompBig.compose L1 L2 = Some spec ->
  GS.forward_simulation cc spec (kproduct_asm base designs (Asm.semantics asm)).
Proof.
  intros LK EX S1 S2 spec CS.
  destruct (product_link _ _ _ LK EX) as (tgt & CT & ST).
  rewrite <- cctrans_id_2. eapply st_fsim_vcomp; [|exact ST].
  exact (HCompBig.compose_simulation _ _ _ _ _ _ _ S1 S2 CS CT).
Qed.

Lemma linked_spec_exists {li} (cc: GS.callconv li (li_dev Asm.li_asm kdev)) L1 L2 asm1 asm2 asm:
  link asm1 asm2 = Some asm ->
  GS.forward_simulation cc L1 (kproduct_asm base designs (Asm.semantics asm1)) ->
  GS.forward_simulation cc L2 (kproduct_asm base designs (Asm.semantics asm2)) ->
  exists spec, HCompBig.compose L1 L2 = Some spec.
Proof.
  intros LK [[]] [[]]. unfold HCompBig.compose.
  match goal with E1: skel L1 = _, E2: skel L2 = _ |- _ => rewrite E1, E2 end.
  cbn [skel kproduct_asm Asm.semantics]. rewrite (link_erase_program _ _ _ LK). cbn. eauto.
Qed.

End PRODUCT.

(** ** The theorems *)

Definition unit_names (designs: list (kdesign * RTL.function)) : list ident :=
  List.map (fun d => kd_name (fst d)) designs.

Theorem ursa_correct_linked {AD: Adapter} p1 p2 asm1 asm2 asm designs1 designs2:
  transf_c_program_hw p1 = OK (asm1, designs1) ->
  transf_c_program_hw p2 = OK (asm2, designs2) ->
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
  intros T1 T2 LK D EX M1 M2.
  assert (H: hosts designs_ok designs1 (designs1 ++ designs2) /\ hosts designs_ok designs2 (designs1 ++ designs2)).
  { assert (X: forall p asm0 ds, transf_c_program_hw p = OK (asm0, ds) -> designs_ok ds /\ designs_wf ds).
    { intros p asm0 ds T.
      destruct (transf_c_program_hw_inv _ _ _ T)
        as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & X).
      decompose [and ex] X.
      match goal with S0: ursa_split _ = OK (_, ds) |- _ =>
        exact (conj (ursa_split_designs_ok _ _ _ S0) (ursa_split_designs_wf _ _ _ S0)) end. }
    destruct (X _ _ _ T1), (X _ _ _ T2).
    apply (hosts_app (fun kd f => kd = RTLtoKIR.transl_function (kd_name kd) f /\ stub_bounds_ok f = true)); auto. }
  destruct H as [H1 H2].
  destruct (UrsaEnd.ursa_correct_in _ _ _ T1) as (c1 & C1 & F1). destruct (UrsaEnd.ursa_correct_in _ _ _ T2) as (c2 & C2 & F2).
  specialize (F1 _ H1 M1). specialize (F2 _ H2 M2).
  destruct (linked_spec_exists (fun _ => 0) _ _ _ _ _ _ _ LK (F1 _) (F2 _)) as (spec & SP).
  exists c1, c2, spec. split; [exact C1|]. split; [exact C2|]. split; [exact SP|].
  intros base. eapply linked_fsim; eauto.
Qed.

Theorem ursa_fast_correct_linked {AD: Adapter} opts p1 p2 asm1 asm2 asm designs1 designs2:
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p1 = OK (asm1, designs1) ->
  transf_c_program_hw_fast opts p2 = OK (asm2, designs2) ->
  link asm1 asm2 = Some asm ->
  uids_distinct (unit_names (designs1 ++ designs2)) = true ->
  mmio_external asm -> mmio_sigs_ok designs1 asm1 -> mmio_sigs_ok designs2 asm2 ->
  exists c1 c2 spec,
    SimplExpr.transl_program p1 = OK c1 /\ SimplExpr.transl_program p2 = OK c2 /\
    HCompBig.compose (reserve_mmio (Clight.semantics1 c1)) (reserve_mmio (Clight.semantics1 c2)) = Some spec /\
    forall base, (forall m, realizes base m -> adapter_ok base m (adapter base m)) ->
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base (designs1 ++ designs2))
      spec (kproduct_asm base (designs1 ++ designs2) (Asm.semantics asm)).
Proof.
  intros NOMEM NOFPU T1 T2 LK D EX M1 M2.
  assert (H: hosts (designs_ok_fast opts) designs1 (designs1 ++ designs2) /\
             hosts (designs_ok_fast opts) designs2 (designs1 ++ designs2)).
  { assert (X: forall p asm0 ds, transf_c_program_hw_fast opts p = OK (asm0, ds) ->
               designs_ok_fast opts ds /\ designs_wf ds).
    { intros p asm0 ds T.
      destruct (UrsaFastEnd.transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
        as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & X).
      decompose [and ex] X.
      match goal with S0: ursa_split_fast _ _ = OK (_, ds) |- _ => exact (ursa_split_fast_designs _ _ _ _ S0) end. }
    destruct (X _ _ _ T1), (X _ _ _ T2).
    apply (hosts_app (fun kd f => kd = HWFast.transl_function opts (kd_name kd) f /\ stub_bounds_ok f = true /\ fast_check opts f = true)); auto. }
  destruct H as [H1 H2].
  destruct (UrsaFastEnd.ursa_fast_correct_in opts NOMEM NOFPU _ _ _ T1) as (c1 & C1 & F1).
  destruct (UrsaFastEnd.ursa_fast_correct_in opts NOMEM NOFPU _ _ _ T2) as (c2 & C2 & F2).
  specialize (F1 _ H1 M1). specialize (F2 _ H2 M2).
  (* that the sources compose does not depend on the adapter: take the reference one *)
  assert (SPEC: exists spec, HCompBig.compose (reserve_mmio (Clight.semantics1 c1)) (reserve_mmio (Clight.semantics1 c2)) = Some spec).
  { destruct (UrsaFastEnd.ursa_fast_correct_in (AD := adapter_ref) opts NOMEM NOFPU _ _ _ T1) as (c1' & C1' & G1).
    destruct (UrsaFastEnd.ursa_fast_correct_in (AD := adapter_ref) opts NOMEM NOFPU _ _ _ T2) as (c2' & C2' & G2).
    rewrite C1 in C1'. inv C1'. rewrite C2 in C2'. inv C2'.
    exact (linked_spec_exists (AD := adapter_ref) (fun _ => 0) _ _ _ _ _ _ _ LK
             (G1 _ H1 M1 _ (fun m => adapter_ref_ok _ m)) (G2 _ H2 M2 _ (fun m => adapter_ref_ok _ m))). }
  destruct SPEC as (spec & SP).
  exists c1, c2, spec. split; [exact C1|]. split; [exact C2|]. split; [exact SP|].
  intros base AOK. eapply linked_fsim; eauto.
Qed.
