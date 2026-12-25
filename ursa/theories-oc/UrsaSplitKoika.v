(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  The split on RTL, down to the Kôika circuits, for every CPU.       *)
(*                                                                     *)
(*  The end-to-end theorems put the circuits next to the assembly      *)
(*  program (UrsaKAsmProof.v), so they need a back end that is proved. *)
(*  This one needs none: next to its circuits, the RTL program that    *)
(*  [ursa_split] returns does what the one it was given does.  It is   *)
(*  what is proved of the hardware on RISC-V.                          *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events.
Require Import Op Registers RTL LanguageInterface Smallstep.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnit UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require KoikaUnit.
Require Import Invariant.

Section KOIKA.

Variable base: block -> Z.
Variable designs: list (kdesign * function).

(** A program next to the Kôika circuits of [designs]. *)
Definition kproduct {liB} (L: semantics li_c liB) : semantics (li_dev li_c kdev) (li_dev liB kdev) :=
  product kdev (ktick base designs) (kanswer base designs) L.

(** Queries and replies are unchanged; the circuits' registers hold the bits
    of the value-level units' (UrsaLayer3.v). *)
Program Definition cc_circuits {li: language_interface} : callconv (li_dev li vdev) (li_dev li kdev) :=
  {| ccworld := unit;
     match_senv _ se1 se2 := se1 = se2;
     match_query _ (q1: query (li_dev li vdev)) (q2: query (li_dev li kdev)) :=
       fst q1 = fst q2 /\ kdev_rel base designs (snd q1) (snd q2);
     match_reply _ (r1: reply (li_dev li vdev)) (r2: reply (li_dev li kdev)) :=
       fst r1 = fst r2 /\ kdev_rel base designs (snd r1) (snd r2) |}.

Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.

(** [UrsaLayer3.answer_sim], for the reads that return a value of the read
    function's result type. *)
Lemma answer_t_sim se d q r d' k:
  vanswer_t (units_of designs) se d q r d' -> kdev_rel base designs d k ->
  exists k', kanswer base designs se k q r k' /\ kdev_rel base designs d' k'.
Proof.
  intros A R. inv A.
  - destruct (answer_sim base designs OK se d' (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                (cr (typed_as sg (vread (d' u) (Int.unsigned i))) m) d' k) as (k' & A & R').
    + eapply vanswer_read; eauto.
    + auto.
    + destruct (units_of_dunit _ _ _ H0) as (kd & D).
      destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
      destruct (R u kd f D) as (e & st & KU & E & REL).
      exists k. split; auto. eapply kanswer_read; eauto.
      * intros I. inv A; [auto|].
        exfalso. unfold kposted in *. rewrite KU in *. cbn [projT1] in *.
        replace (kd_stores kd) with (@nil (positive * (memory_chunk * positive * positive))) in * by (rewrite KD; reflexivity).
        cbn [List.find] in *. destruct (kgetu _ _); try discriminate. destruct (kgetu _ _); try discriminate.
        destruct (Z.eqb _ _); discriminate.
      * intros z G. rewrite KU in G. unfold kgetu in G. cbn [projT1 projT2] in G.
        rewrite (KoikaUnit.krel_get kd st e _ z REL G). eapply kread_correct; eauto.
  - eapply answer_sim; eauto. eapply vanswer_write; eauto.
Qed.

Theorem koika_fsim {liB} (L: semantics li_c liB):
  forward_simulation cc_circuits cc_circuits (vproduct_t (units_of designs) L) (kproduct L).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := fun (_ _: unit) => False)
    (fsim_match_states := fun _ _ _ (_: unit) (s1: pstate vdev L) (s2: pstate kdev L) =>
       fst s1 = fst s2 /\ kdev_rel base designs (snd s1) (snd s2)).
  - reflexivity.
  - intros se1 se2 w Hse _. cbn in Hse. subst se2. constructor.
    + intros [q1 d] [q2 k] [Hq _]. cbn in Hq |- *. subst. reflexivity.
    + intros [q1 d] [q2 k] s1 [Hq R] INIT. cbn in Hq, R. subst q2. inv INIT.
      exists tt, (s, k). split; [constructor; auto | split; auto].
    + intros i [s1 d] [s2 k] r [E R] F. cbn in E, R; subst s2. inv F.
      eexists (_, k). split; [constructor; eauto | split; auto].
    + intros i [s1 d] [s2 k] q [E R] X. cbn in E, R; subst s2. inv X.
      exists tt, (q0, k). split; [constructor; auto|]. split; [split; auto|]. split; [reflexivity|].
      intros [r1 d1] [r2 k1] s1' [Hr R'] AFT. cbn in Hr, R'; subst r2. inv AFT.
      exists tt, (s', k1). split; [constructor; auto|]. split; auto.
    + intros [s1 d] t [s1' d'] STEP i [s2 k] [E R]. cbn in E, R; subst s2.
      inv STEP.
      * exists tt, (s1', k). split; [left; apply plus_one; apply pstep_internal; auto | split; auto].
      * match goal with HT: vtick_q _ _ _ _ _ |- _ => destruct (tick_sim base designs OK WF _ _ _ _ _ HT R) as (k' & T & R') end.
        eexists tt, (_, k'). split; [left; apply plus_one; eapply pstep_tick; eauto | split; auto].
      * match goal with HA: vanswer_t _ _ _ _ _ _ |- _ => destruct (answer_t_sim _ _ _ _ _ _ HA R) as (k' & A & R') end.
        exists tt, (s1', k'). split; [left; apply plus_one; eapply pstep_mmio; eauto | split; auto].
  - constructor. intros []; constructor; intros [] [].
Qed.

End KOIKA.

(** The source program (with the MMIO functions reserved) is simulated by
    the split program running next to the Kôika circuits obtained from its
    hardware functions. *)
Theorem ursa_split_koika_correct base p tp designs:
  ursa_split p = OK (tp, designs) ->
  RTLtyping.wt_program p ->
  forward_simulation ((wt_c @ cc_ready) @ cc_circuits base designs) ((wt_c @ cc_ready) @ cc_circuits base designs)
    (reserve_mmio (RTL.semantics p))
    (kproduct base designs (RTL.semantics tp)).
Proof.
  intros S WT.
  eapply compose_forward_simulations.
  - eapply ursa_split_correct; eauto.
  - apply koika_fsim.
    + eapply ursa_split_designs_ok; eauto.
    + eapply ursa_split_designs_wf; eauto.
Qed.
