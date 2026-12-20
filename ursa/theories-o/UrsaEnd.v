(** * Ursa Major: end-to-end correctness of [transf_c_program_hw]

    The heterogeneous compiler takes a C program, compiles it to RTL,
    splits off the hardware functions ([ursa_split]) as Kôika designs, and
    compiles the remaining RTL program to assembly.  This file composes the
    proofs of every stage into one open simulation:

    - [UrsaFront.front_fsim]: Clight to RTL ([cc_c_level]), with the MMIO
      functions reserved (calling them directly is undefined behavior);
    - [UrsaSplitproof.ursa_split_correct_typed]: the RTL program is
      simulated by the split program next to a value-level device with
      one unit per hardware function, for well-typed RTL states;
      the typing invariant is discharged by [source_invariant_fsim]
      ([wt_c]);
    - [UrsaBridge.bridge_fsim]: the value-level device is simulated by a
      memory-resident device, laid out by [ursa_layout] in the block of
      [ursa_dev_ident] ([cc_c injp] outgoing, [cc_dev] incoming);
    - [UrsaBack.backend_mfsim]: the CompCertO back end compiles the
      split program, next to the memory-resident device, to assembly
      ([cc_compcert_dom], [cc_compcert_cod]).

    The second conjunct of [ursa_correct] states that the hardware units
    are implemented by the generated Kôika circuits
    ([UrsaLayer3.ursa_split_koika_correct], at the RTL level). *)

Require Import Coqlib.
Require Import Integers.
Require Import Errors.
Require Import AST.
Require Import Values.
Require Import LanguageInterface.
Require Import Invariant.
Require Import CKLR.
Require Import InjectFootprint.
Require Import Smallstep.
Require Import CallconvAlgebra.
Require Import CallConv.
Require Import Compiler.
Require Clight RTL RTLtyping Asm.
Require Import KIR.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaCompiler.
Require Import UrsaMProduct.
Require Import UrsaMDev.
Require UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaBridge UrsaBack UrsaFront UrsaTyping.

Local Open Scope Z_scope.

(** ** The device layout *)

(** The units are laid out one after the other, in the order of the
    designs. *)
Fixpoint ursa_layout_from (base: Z) (ds: list (kdesign * RTL.function)) (u: int) : Z :=
  match ds with
  | nil => base
  | (kd, f) :: ds' =>
      if Int.eq (Int.repr (unit_id_of (kd_name kd))) u then base
      else ursa_layout_from (base + unit_size f) ds' u
  end.

Definition ursa_layout (ds: list (kdesign * RTL.function)) : int -> Z :=
  ursa_layout_from 0 ds.

Lemma unit_size_pos f: 0 < unit_size f.
Proof. unfold unit_size. pose proof (Pos2Z.is_pos (RTL.max_reg_function f)). lia. Qed.

Lemma units_of_cons kd f ds u:
  UrsaSplitproof.units_of ((kd, f) :: ds) u =
  if Int.eq (Int.repr (unit_id_of (kd_name kd))) u then Some f
  else UrsaSplitproof.units_of ds u.
Proof.
  unfold UrsaSplitproof.units_of. cbn.
  destruct (Int.eq (Int.repr (unit_id_of (kd_name kd))) u); auto.
Qed.

Lemma ursa_layout_from_ge base ds u: base <= ursa_layout_from base ds u.
Proof.
  revert base. induction ds as [|[kd f] ds IH]; intros base; cbn [ursa_layout_from]; [lia|].
  destruct (Int.eq _ u); [lia|]. specialize (IH (base + unit_size f)).
  pose proof (unit_size_pos f). lia.
Qed.

Lemma ursa_layout_from_disj base ds u u' f f':
  u <> u' ->
  UrsaSplitproof.units_of ds u = Some f -> UrsaSplitproof.units_of ds u' = Some f' ->
  ursa_layout_from base ds u + unit_size f <= ursa_layout_from base ds u' \/
  ursa_layout_from base ds u' + unit_size f' <= ursa_layout_from base ds u.
Proof.
  intros NE. revert base. induction ds as [|[kd f0] ds IH]; intros base U U'.
  - discriminate.
  - rewrite units_of_cons in U, U'. cbn [ursa_layout_from].
    destruct (Int.eq (Int.repr (unit_id_of (kd_name kd))) u) eqn:E;
    destruct (Int.eq (Int.repr (unit_id_of (kd_name kd))) u') eqn:E'.
    + apply Int.same_if_eq in E. apply Int.same_if_eq in E'. congruence.
    + injection U as <-. left. apply ursa_layout_from_ge.
    + injection U' as <-. right. apply ursa_layout_from_ge.
    + apply IH; auto.
Qed.

Lemma ursa_layout_disj ds u u' f f':
  u <> u' ->
  UrsaSplitproof.units_of ds u = Some f -> UrsaSplitproof.units_of ds u' = Some f' ->
  ursa_layout ds u + unit_size f <= ursa_layout ds u' \/
  ursa_layout ds u' + unit_size f' <= ursa_layout ds u.
Proof. apply ursa_layout_from_disj. Qed.

(** ** The bridge's hypotheses, from the split *)

Lemma ursa_split_bounds p tp designs u f:
  ursa_split p = OK (tp, designs) ->
  UrsaSplitproof.units_of designs u = Some f -> stub_bounds_ok f = true.
Proof.
  intros S U.
  destruct (UrsaLayer2.units_of_dunit _ _ _ U) as (kd & D).
  apply UrsaLayer2.dunit_of_in in D.
  exact (proj2 (UrsaLayer2.ursa_split_designs_ok _ _ _ S kd f D)).
Qed.

Lemma ursa_split_mmio_units p tp designs u f:
  ursa_split p = OK (tp, designs) ->
  UrsaSplitproof.units_of designs u = Some f -> mmio_decls_ok tp = true.
Proof.
  intros S U. eapply UrsaSplitproof.ursa_split_mmio; eauto.
  intros E. subst designs. discriminate.
Qed.

(** ** Layer 1 for a well-typed source *)

Lemma ursa_split_correct_wt p tp designs:
  ursa_split p = OK (tp, designs) ->
  RTLtyping.wt_program p ->
  forward_simulation wt_c wt_c
    (reserve_mmio (RTL.semantics p))
    (vproduct_t (UrsaSplitproof.units_of designs) (RTL.semantics tp)).
Proof.
  intros S WT.
  eapply open_fsim_ccref.
  - apply (proj1 (cc_compose_id_right wt_c)).
  - apply (proj2 (cc_compose_id_right wt_c)).
  - apply source_invariant_fsim with (IS := UrsaTyping.pt_inv p).
    + apply UrsaTyping.pt_reserve_preserves; auto.
    + eapply UrsaSplitproof.ursa_split_correct_typed; eauto.
Qed.

(** ** The end-to-end theorem *)

Definition ursa_units designs := UrsaSplitproof.units_of designs.

Theorem ursa_correct p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1 tp,
    SimplExpr.transl_program p = OK p1 /\
    transf_rtl_backend tp = OK asm /\
    (** The C program is simulated by the compiled program running next
        to the memory-mapped hardware units. *)
    forward_simulation
      (cc_c_level @ wt_c @ cc_c injp @ cc_compcert_dom)
      (cc_c_level @ wt_c @ UrsaBridge.cc_dev (ursa_units designs) (ursa_layout designs)
         @ cc_compcert_cod)
      (reserve_mmio (Clight.semantics1 p1))
      (mproduct (mdev_asm (ursa_units designs) (ursa_layout designs)) (Asm.semantics asm)) /\
    (** The hardware units are implemented by the generated Kôika
        circuits. *)
    (forall base,
      forward_simulation (cc_c_level @ wt_c) (cc_c_level @ wt_c)
        (reserve_mmio (Clight.semantics1 p1))
        (UrsaLayer3.kproduct base designs (RTL.semantics tp))).
Proof.
  intros T.
  destruct (UrsaFront.transf_c_program_hw_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & S & B).
  assert (WT: RTLtyping.wt_program p13).
  { eapply UrsaSplitproof.ursa_split_wt; eauto. eapply UrsaBack.transf_rtl_backend_wt; eauto. }
  exists p1, tp. split; auto. split; auto. split.
  - eapply compose_forward_simulations.
    { apply UrsaFront.reserve_fsim. apply UrsaFront.cc_c_level_mmio_reflect.
      eapply UrsaFront.front_fsim; eauto. }
    eapply compose_forward_simulations.
    { eapply ursa_split_correct_wt; eauto. }
    eapply compose_forward_simulations.
    { apply UrsaBridge.bridge_fsim.
      - intros. eapply ursa_layout_disj; eauto.
      - intros. eapply ursa_split_bounds; eauto.
      - intros. eapply ursa_split_mmio_units; eauto. }
    apply UrsaBack.backend_mfsim; auto.
  - intros base.
    pose proof (UrsaLayer3.ursa_split_koika_correct base p13 tp designs S WT) as L3.
    eapply compose_forward_simulations.
    { apply UrsaFront.reserve_fsim. apply UrsaFront.cc_c_level_mmio_reflect.
      eapply UrsaFront.front_fsim; eauto. }
    eapply open_fsim_ccref; [| | exact L3]; cbn;
      rewrite !cc_compose_id_right; reflexivity.
Qed.
