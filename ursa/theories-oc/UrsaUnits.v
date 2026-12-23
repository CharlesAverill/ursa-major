(** * Ursa Major: a module next to the units of others

    What a separately compiled module needs of the hardware: the units on
    the device ([all]) include its own ([designs]), and each unit number
    leads to its unit. *)

Require Import Coqlib Errors Maps AST Integers Values Globalenvs Smallstep LanguageInterface.
Require RTL Asm.
Require Import CallconvBig.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaKAsmProof UrsaBackOC.

Record hosts (ok: list (kdesign * RTL.function) -> Prop) (designs all: list (kdesign * RTL.function)) : Prop := {
  hosts_ok: ok all;
  hosts_wf: designs_wf all;
  hosts_units: forall kd f, In (kd, f) designs -> units_of all (uid_of (kd_name kd)) = Some f
}.

Definition mmio_ident (id: ident) : Prop := exists kk, id = mmio_read_ident kk \/ id = mmio_write_ident kk.

(** A module without hardware does not mention the MMIO functions.  (The
    compiler checks the declarations of the others.) *)
Definition mmio_sigs_ok (designs: list (kdesign * RTL.function)) (asm: Asm.program) : Prop :=
  designs = nil -> forall id, mmio_ident id -> (prog_defmap asm)!id = None.

Lemma mmio_names_erase {F1 V1 F2 V2: Type} (p1: AST.program F1 V1) (p2: AST.program F2 V2) id:
  erase_program p1 = erase_program p2 -> (prog_defmap p1)!id = None -> (prog_defmap p2)!id = None.
Proof.
  intros E N. destruct ((prog_defmap p2)!id) as [g|] eqn:D; [exfalso|reflexivity].
  destruct (erase_defmap _ _ _ D) as (g' & D'). rewrite <- E in D'. apply in_prog_defmap in D'.
  assert (IN: In id (prog_defs_names p1)).
  { unfold erase_program in D'. cbn in D'. apply list_in_map_inv in D'. destruct D' as ([id0 g0] & E0 & IN0).
    inv E0. unfold prog_defs_names. change id0 with (fst (id0, g0)). apply List.in_map; auto. }
  destruct (prog_defmap_dom _ _ IN) as (g1 & G1). congruence.
Qed.

Lemma rtl_ext_mmio_sig_in (tp: RTL.program) (designs all: list (kdesign * RTL.function)):
  (designs <> nil -> mmio_decls_ok tp = true) ->
  (designs = nil -> forall id, mmio_ident id -> (prog_defmap tp)!id = None) ->
  forall se s q kk b,
  all <> nil -> Genv.valid_for (skel (RTL.semantics tp)) se ->
  at_external (RTL.semantics tp se) s q -> cq_vf q = Vptr b Ptrofs.zero ->
  (Genv.find_symbol se (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
  (Genv.find_symbol se (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk).
Proof.
  intros DECL NIL se s q kk b _ VALID A VFb.
  destruct designs as [|d ds]; [|eapply (rtl_ext_mmio_sig tp (d :: ds)); eauto; discriminate].
  inv A. cbn in VFb. subst vf.
  match goal with F: Genv.find_funct _ _ = Some _ |- _ => rename F into FF end.
  rewrite Genv.find_funct_find_funct_ptr in FF. apply Genv.find_funct_ptr_iff in FF.
  rewrite Genv.find_def_spec in FF.
  split; intros S; exfalso; erewrite Genv.find_invert_symbol in FF by eauto;
    rewrite (NIL eq_refl) in FF by (exists kk; auto); discriminate.
Qed.

Lemma hosts_self (ok: list (kdesign * RTL.function) -> Prop) designs:
  ok designs -> designs_wf designs ->
  (forall kd f, In (kd, f) designs -> units_of designs (uid_of (kd_name kd)) = Some f) ->
  hosts ok designs designs.
Proof. constructor; auto. Qed.

(** Two modules on one device: their unit numbers must differ. *)
Lemma hosts_app (P: kdesign -> RTL.function -> Prop) l1 l2:
  let ok l := forall kd f, In (kd, f) l -> P kd f in
  ok l1 -> ok l2 -> designs_wf l1 -> designs_wf l2 ->
  uids_distinct (List.map (fun d => kd_name (fst d)) (l1 ++ l2)) = true ->
  hosts ok l1 (l1 ++ l2) /\ hosts ok l2 (l1 ++ l2).
Proof.
  intros ok O1 O2 W1 W2 D.
  assert (O: ok (l1 ++ l2)) by (intros kd f IN; apply in_app_or in IN; destruct IN; auto).
  assert (W: designs_wf (l1 ++ l2)) by (intros kd f IN; apply in_app_or in IN; destruct IN; eauto).
  split; constructor; auto; intros kd f IN; apply units_of_spec; auto; apply in_or_app; auto.
Qed.

Lemma backend_skel tp asm: transf_rtl_backend tp = OK asm -> erase_program asm = erase_program tp.
Proof. intros T. destruct (backend_gs _ _ T) as [[]]. symmetry. assumption. Qed.
