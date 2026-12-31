(** * Ursa Major: the compiled program next to the Kôika circuits

    The final system: the assembly program produced by the back end runs
    next to the Kôika circuits generated for the hardware functions.  An
    MMIO call of the assembly program (a call to one of the MMIO
    functions, with its arguments where the calling convention puts
    them) is served by the circuits: [kproduct_asm].  The state of the
    circuits is passed in queries and replies ([li_dev]): it is shared
    with the environment and with re-entrant activations.

    [kasm_fsim]: if the back end is correct as a CompCertO(C) big-step
    simulation under [cc_compcert], then the RTL program next to the
    value-level units is simulated by the assembly program next to the
    circuits.  The units of the source and the circuits of the target
    are related through the injection of the current world; worlds are
    accessible from one external call to the next (CompCertOC), so the
    relation persists across calls, including the outgoing calls of the
    program to its environment.  Pointers cross the bus as concrete
    addresses [base b + ofs] of the {i assembly} program's memory. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnit.
Require Import UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaVRel.
Require Asm.
Require Import PregClass.

Require Import UrsaAdapter.

Local Open Scope Z_scope.

(** ** MMIO calls at the assembly interface *)

(** The arguments of a call with signature [sg], where the calling
    convention places them (as in CompCertOC's [cc_c_asm]). *)
Definition asm_args (sg: signature) (rs: Asm.regset) (m: mem) : list val :=
  List.map (fun p => Locmap.getpair p (make_locset_rs rs m (rs preg_sp))) (loc_arguments sg).

(** The reply: the result in the result register, back to the return
    address.  The function for an access keeps the registers that the calling
    convention says, as every C function: nothing is known of the others. *)
Definition asm_ret (sg: signature) (v: val) (rs: Asm.regset) : Asm.regset :=
  Asm.Pregmap.set Asm.PC (rs preg_ra) (Asm.set_pair (map_rpair Asm.preg_of (loc_result sg)) v (Asm.undef_caller_save_regs rs)).

(** The C view of an assembly MMIO call to the function at [b] with
    signature [sg]. *)
Definition cview (b: block) (sg: signature) (rs: Asm.regset) (m: mem) : c_query :=
  cq (Vptr b Ptrofs.zero) sg (asm_args sg rs m) m.

Inductive mmio_asm (se: Genv.symtbl) : query Asm.li_asm -> Prop :=
  | mmio_asm_read k b rs m:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      mmio_asm se (rs, m)
  | mmio_asm_write k b rs m:
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      mmio_asm se (rs, m).

Section KASM.

Variable base: block -> Z.
Variable designs: list (kdesign * RTL.function).

(** The circuits serve an assembly MMIO call as they serve its C view. *)
Inductive ktick_asm (se: Genv.symtbl) : kdev -> query Asm.li_asm -> kdev -> Prop :=
  | ktick_asm_intro k b rs m k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      ktick base designs se k (cview b (mmio_read_sig kk) rs m) k' ->
      ktick_asm se k (rs, m) k'.

Inductive kanswer_asm (se: Genv.symtbl) : kdev -> query Asm.li_asm -> reply Asm.li_asm -> kdev -> Prop :=
  | kanswer_asm_read k b rs m v m' k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      kanswer base designs se k (cview b (mmio_read_sig kk) rs m) (cr v m') k' ->
      kanswer_asm se k (rs, m) (asm_ret (mmio_read_sig kk) v rs, m') k'
  | kanswer_asm_write k b rs m v m' k' kk:
      Genv.find_symbol se (mmio_write_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      kanswer base designs se k (cview b (mmio_write_sig kk) rs m) (cr v m') k' ->
      kanswer_asm se k (rs, m) (asm_ret (mmio_write_sig kk) v rs, m') k'.

(** ** The product *)

Section PRODUCT.

Context {liB: language_interface} (L: semantics Asm.li_asm liB).

Section WITH_SE.

Context (se: Genv.symtbl).

Definition kstate : Type := (Smallstep.state L * kdev)%type.

Inductive kstep : kstate -> trace -> kstate -> Prop :=
  | kstep_internal s t s' k:
      Step (L se) s t s' ->
      kstep (s, k) t (s', k)
  | kstep_tick s q k k':
      at_external (L se) s q ->
      ktick_asm se k q k' ->
      kstep (s, k) E0 (s, k')
  | kstep_mmio s q r s' k k':
      at_external (L se) s q ->
      kanswer_asm se k q r k' ->
      after_external (L se) s r s' ->
      kstep (s, k) E0 (s', k').

Inductive kinitial : query (li_dev liB kdev) -> kstate -> Prop :=
  | kinitial_intro q s k:
      initial_state (L se) q s ->
      kinitial (q, k) (s, k).

Inductive kat_external : kstate -> query (li_dev Asm.li_asm kdev) -> Prop :=
  | kat_external_intro s k q:
      at_external (L se) s q ->
      ~ mmio_asm se q ->
      kat_external (s, k) (q, k).

Inductive kafter_external : kstate -> reply (li_dev Asm.li_asm kdev) -> kstate -> Prop :=
  | kafter_external_intro s k r k' s':
      after_external (L se) s r s' ->
      kafter_external (s, k) (r, k') (s', k').

Inductive kfinal : kstate -> reply (li_dev liB kdev) -> Prop :=
  | kfinal_intro s k r:
      final_state (L se) s r ->
      kfinal (s, k) (r, k).

End WITH_SE.

Definition kproduct_asm : semantics (li_dev Asm.li_asm kdev) (li_dev liB kdev) :=
  {| skel := skel L;
     state := kstate;
     activate se :=
       {| genvtype := unit;
          step _ := kstep se;
          valid_query (q: query (li_dev liB kdev)) := valid_query (L se) (fst q);
          initial_state := kinitial se;
          at_external := kat_external se;
          after_external := kafter_external se;
          final_state := kfinal se;
          globalenv := tt |} |}.

Lemma kproduct_star se s t s' k:
  Star (L se) s t s' -> Star (kproduct_asm se) (s, k) t (s', k).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht].
  - apply star_refl.
  - apply star_step with (t1 := t1) (s2 := (s2, k)) (t2 := t2); auto.
    cbn. apply kstep_internal; auto.
Qed.

Lemma kproduct_plus se s t s' k:
  Plus (L se) s t s' -> Plus (kproduct_asm se) (s, k) t (s', k).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, k)) (t2 := t2); auto.
  cbn. apply kstep_internal; auto.
  apply kproduct_star; auto.
Qed.

End PRODUCT.

End KASM.
