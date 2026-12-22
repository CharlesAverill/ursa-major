(** * Ursa Major: whole programs

    The theorems of [UrsaBackward] are about open components.  Here the
    source program and the compiled system run as whole programs, from
    [main] in the initial memory, with library functions performed by an
    environment that records their events ([UrsaClose], [UrsaCloseCC]).

    [ursa_correct_whole] and [ursa_fast_correct_whole]: every behavior of
    the compiled program next to its units is a behavior of the source
    program, or improves on one that goes wrong.  This is the statement of
    CompCert's theorem [transf_c_program_correct].

    [lib] says which symbols are library functions, and with which name
    and signature.  The theorems hold for any [lib]; the intended one is
    [lib_of p], the functions that [p] declares and does not define. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require Import Maps CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import Compopts CallConv Compiler RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra.
Require Clight RTL Asm RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require Import HWFast UrsaFastLift UrsaSplitFastproof.
Require Import Maps Op Registers RTL Locations Conventions Events CKLR Inject InjectFootprint Extends Injp Ext CAnew CA.
Require Import ValueAnalysis.
Require Import KIRwf RTLtoKIR UrsaCircuit UrsaUnit UrsaVRel UrsaKAsmStore HWFast HWFast0 HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaValues UrsaValuesDev UrsaFastEnd.
Require HWAddrproof.
Require Import Linking.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit.

(** ** The environment is receptive and deterministic *)

Section ENV.

Variable lib: ident -> option (String.string * signature).

Lemma env_c_receptive se q t1 r1 t2:
  env_c lib se q t1 r1 -> match_traces se t1 t2 -> exists r2, env_c lib se q t2 r2.
Proof.
  intros X M. inv X.
  match goal with H: external_call _ _ _ _ _ _ _ |- _ =>
    edestruct external_call_receptive as (v2 & m2 & E2); [exact H | exact M |] end.
  eexists. econstructor; eassumption.
Qed.

Lemma env_c_length se q t r: env_c lib se q t r -> (length t <= 1)%nat.
Proof. intros X. inv X. eapply external_call_trace_length; eassumption. Qed.

Lemma env_asm_length se q t r: env_dev (env_asm lib) vdev se q t r -> (length t <= 1)%nat.
Proof.
  intros X. inv X. match goal with H: env_asm _ _ _ _ _ |- _ => inv H end.
  eapply external_call_trace_length; eassumption.
Qed.

Lemma env_asm_determ se q t1 r1 t2 r2:
  env_dev (env_asm lib) vdev se q t1 r1 -> env_dev (env_asm lib) vdev se q t2 r2 ->
  match_traces se t1 t2 /\ (t1 = t2 -> r1 = r2).
Proof.
  intros X Y. inversion X as [q1 d1 tt1 rr1 EX Q1 T1 R1]. subst. inversion Y as [q2 d2 tt2 rr2 EY Q2 T2 R2]. subst.
  inversion EX as [b id n sg rs m t res m' F L P E]. subst.
  inversion EY as [b' id' n' sg' rs' m0 t' res' m0' F' L' P' E']. subst.
  rewrite P in P'. inv P'.
  assert (id' = id) by (eapply Genv.find_symbol_injective; eassumption). subst id'.
  rewrite L in L'. inv L'.
  edestruct external_call_determ as [M D]; [exact E | exact E' |].
  split; [exact M|]. intros EQ. destruct (D EQ) as [-> ->]. reflexivity.
Qed.

End ENV.

(** ** Whole programs *)

Definition erased (p: Clight.program) : AST.program unit unit := skel (Clight.semantics1 p).

Definition source_whole lib (p: Clight.program) : Closed.semantics :=
  closed (reserve_mmio (Clight.semantics1 p)) (env_c lib)
         (start_c (erased p)) finish_c (Genv.symboltbl (erased p)).

Definition compiled_whole lib (p: Clight.program) (L: Smallstep.semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev)) : Closed.semantics :=
  closed L (env_dev (env_asm lib) vdev)
         (start_dev (start_asm (erased p))) (finish_dev finish_asm) (Genv.symboltbl (erased p)).

(** The functions that a program declares and does not define. *)
Definition lib_of (p: Clight.program) (id: ident) : option (String.string * signature) :=
  match (prog_defmap (Ctypes.program_of_program p)) ! id with
  | Some (Gfun (Ctypes.External (EF_external n sg) _ _ _)) => Some (n, sg)
  | _ => None
  end.

Lemma source_whole_receptive lib p: Closed.receptive (source_whole lib p).
Proof.
  apply closed_receptive.
  - intros q t1 r1 t2. apply env_c_receptive.
  - intros q t r. apply env_c_length.
  - apply reserve_receptive. apply Clight.semantics_receptive.
  - intros s q [v m] [AT _]. inv AT. eexists. constructor.
Qed.

Lemma compiled_whole_determinate lib p L: determinate L -> Closed.determinate (compiled_whole lib p L).
Proof.
  intros D. apply closed_determinate.
  - intros q t r. apply env_asm_length.
  - intros q t1 r1 t2 r2. apply env_asm_determ.
  - intros [q1 d1] [q2 d2] [A1 B1] [A2 B2]. cbn [fst snd] in *. subst. inv A1. inv A2.
    repeat match goal with
    | A: ?x = Some _, B: ?x = Some _ |- _ => rewrite A in B; inv B
    end.
    match goal with A: Mem.alloc _ _ _ = _, B: Mem.alloc _ _ _ = _ |- _ => rewrite A in B; inv B end.
    reflexivity.
  - intros r i1 i2 [_ F1] [_ F2]. congruence.
  - apply D.
Qed.

Lemma valid_self sk: Genv.valid_for sk (Genv.symboltbl sk).
Proof.
  intros id g D. apply Genv.find_info_symbol in D. destruct D as (b & F & I).
  exists b, g. split; [exact F|]. split; [exact I | apply linkorder_refl].
Qed.

Section WHOLE.

Variable lib: ident -> option (String.string * signature).
Variables (p1: Clight.program) (L: Smallstep.semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev)).
Hypothesis FS: GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
                 (reserve_mmio (Clight.semantics1 p1)) L.
Hypothesis DET: determinate L.

Lemma whole_backward: Closed.backward_simulation (source_whole lib p1) (compiled_whole lib p1 L).
Proof.
  apply Closed.forward_to_backward_simulation.
  - unfold source_whole, compiled_whole. eapply close_forward.
    + exact FS.
    + apply valid_self.
    + apply ecompat_chain.
    + apply icompat_chain.
  - apply source_whole_receptive.
  - apply compiled_whole_determinate. exact DET.
Qed.

Lemma whole_improves beh:
  program_behaves (compiled_whole lib p1 L) beh ->
  exists beh1, program_behaves (source_whole lib p1) beh1 /\ behavior_improves beh1 beh.
Proof. apply backward_simulation_behavior_improves. apply whole_backward. Qed.

(** If the source program never goes wrong, nothing else can happen. *)
Lemma whole_same beh:
  (forall b, program_behaves (source_whole lib p1) b -> not_wrong b) ->
  program_behaves (compiled_whole lib p1 L) beh -> program_behaves (source_whole lib p1) beh.
Proof.
  intros NW B. destruct (whole_improves beh B) as (b1 & B1 & [E | (t & E & _)]).
  - subst. exact B1.
  - subst. destruct (NW _ B1).
Qed.

End WHOLE.

(** ** The theorems *)

Theorem ursa_correct_whole p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    let target := vproduct_asm (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm) in
    forall lib,
      (forall beh, program_behaves (compiled_whole lib p1 target) beh ->
         exists beh1, program_behaves (source_whole lib p1) beh1 /\ behavior_improves beh1 beh) /\
      ((forall b, program_behaves (source_whole lib p1) b -> not_wrong b) ->
         forall beh, program_behaves (compiled_whole lib p1 target) beh -> program_behaves (source_whole lib p1) beh).
Proof.
  intros T. destruct (ursa_forward_values p asm designs T) as (p1 & P1 & F).
  pose proof (vasm_determinate p asm designs T) as D.
  exists p1. split; [exact P1|]. intros target lib. split.
  - intros beh. apply whole_improves; assumption.
  - intros NW beh. apply whole_same; assumption.
Qed.

Section FAST.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

Theorem ursa_fast_correct_whole p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    let target := vproduct_asm (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm) in
    forall lib,
      (forall beh, program_behaves (compiled_whole lib p1 target) beh ->
         exists beh1, program_behaves (source_whole lib p1) beh1 /\ behavior_improves beh1 beh) /\
      ((forall b, program_behaves (source_whole lib p1) b -> not_wrong b) ->
         forall beh, program_behaves (compiled_whole lib p1 target) beh -> program_behaves (source_whole lib p1) beh).
Proof.
  intros T. destruct (ursa_fast_forward_values opts NOMEM NOFPU p asm designs T) as (p1 & P1 & F).
  pose proof (vasm_determinate_fast opts NOMEM p asm designs T) as D.
  exists p1. split; [exact P1|]. intros target lib. split.
  - intros beh. apply whole_improves; assumption.
  - intros NW beh. apply whole_same; assumption.
Qed.

End FAST.
