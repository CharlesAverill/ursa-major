(** * Ursa Major: whole programs next to their circuits

    [UrsaClosed.ursa_correct_whole] is about the compiled program next to
    the value-level units.  Here it runs next to the Koika circuits: every
    behavior of the assembly program and the circuits is a behavior of the
    source program, or improves on one that goes wrong.

    The system ([gproduct_asm]):
    - In a clock cycle, the circuit's new state is the one that its Koika
      rule computes, whatever the memory ([ktick_x]).
    - A circuit's registers hold bits, and the assembly semantics works on
      values: an integer, or an offset in a block.  The system records the
      value that each register's bits stand for.  It never affects the
      circuits ([gstep_circuits]); it only says, when the CPU reads a
      register, which of the values that its bits encode is the one it
      gets.
    - The bits always encode the recorded value ([greach_rel]).

    What was in the semantics of [kproduct_asm] is a hypothesis about the
    run here ([fits_run]): at each access to a unit, the memory is
    realized by the addresses [base] and, for [-fhw-fast], the adapter
    answers correctly about it.  [ursa_circuits_whole_placed] derives the
    first from the placement of the memory blocks. *)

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
Require Import UrsaClosed.
Require Import UrsaLayout UrsaAdapterRef.
Require KoikaUnit.

Local Open Scope Z_scope.

Definition gdev : Type := (vdev * kdev)%type.

(** ** The circuits' clock cycle, without assumptions *)

Section SYSTEM.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).

Inductive ktick_x (se: Genv.symtbl) : kdev -> c_query -> kdev -> Prop :=
  | ktick_x_intro k kk b sg u i m kd f:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ kready (k u) ->
      ktick_x se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
              (kupd k u (kcycu (adapter base m) (k u))).

Lemma ktick_x_ktick se k q k': ktick_x se k q k' -> ktick base designs se k q k'.
Proof. intros T. inv T. econstructor; eauto. Qed.

Lemma ktick_x_det se k q k1 k2: ktick_x se k q k1 -> ktick_x se k q k2 -> k1 = k2.
Proof. intros A B. inv A. inv B. reflexivity. Qed.

(** ** The system *)

Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.

Inductive gtick_asm (se: Genv.symtbl) : gdev -> query Asm.li_asm -> gdev -> Prop :=
  | gtick_asm_intro d k b rs m d' k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      ktick_x se k (cview b (mmio_read_sig kk) rs m) k' ->
      tick2 se d (cview b (mmio_read_sig kk) rs m) d' ->
      gtick_asm se (d, k) (rs, m) (d', k').

Inductive gans_asm (se: Genv.symtbl) : gdev -> query Asm.li_asm -> reply Asm.li_asm -> gdev -> Prop :=
  | gans_asm_read d k b rs m v m' d' k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      kanswer base designs se k (cview b (mmio_read_sig kk) rs m) (cr v m') k' ->
      ans2 se d (cview b (mmio_read_sig kk) rs m) (cr v m') d' ->
      gans_asm se (d, k) (rs, m) (asm_ret (mmio_read_sig kk) v rs, m') (d', k')
  | gans_asm_write d k b rs m v m' d' k' kk:
      Genv.find_symbol se (mmio_write_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      kanswer base designs se k (cview b (mmio_write_sig kk) rs m) (cr v m') k' ->
      ans2 se d (cview b (mmio_write_sig kk) rs m) (cr v m') d' ->
      gans_asm se (d, k) (rs, m) (asm_ret (mmio_write_sig kk) v rs, m') (d', k').

Section PRODUCT.

Variable L: Smallstep.semantics Asm.li_asm Asm.li_asm.

Definition gstate : Type := (Smallstep.state L * gdev)%type.

Section WITH_SE.

Variable se: Genv.symtbl.

Inductive gstep : gstate -> trace -> gstate -> Prop :=
  | gstep_internal s t s' g:
      Smallstep.step (L se) (Smallstep.globalenv (L se)) s t s' -> gstep (s, g) t (s', g)
  | gstep_tick s q g g':
      Smallstep.at_external (L se) s q -> gtick_asm se g q g' -> gstep (s, g) E0 (s, g')
  | gstep_mmio s q r s' g g':
      Smallstep.at_external (L se) s q -> gans_asm se g q r g' -> Smallstep.after_external (L se) s r s' ->
      gstep (s, g) E0 (s', g').

Inductive ginitial : query (li_dev Asm.li_asm gdev) -> gstate -> Prop :=
  | ginitial_intro q s g: Smallstep.initial_state (L se) q s -> ginitial (q, g) (s, g).
Inductive gat_external : gstate -> query (li_dev Asm.li_asm gdev) -> Prop :=
  | gat_external_intro s g q:
      Smallstep.at_external (L se) s q -> ~ mmio_asm se q -> gat_external (s, g) (q, g).
Inductive gafter_external : gstate -> reply (li_dev Asm.li_asm gdev) -> gstate -> Prop :=
  | gafter_external_intro s g r g' s':
      Smallstep.after_external (L se) s r s' -> gafter_external (s, g) (r, g') (s', g').
Inductive gfinal : gstate -> reply (li_dev Asm.li_asm gdev) -> Prop :=
  | gfinal_intro s g r: Smallstep.final_state (L se) s r -> gfinal (s, g) (r, g).

End WITH_SE.

Definition gproduct_asm : Smallstep.semantics (li_dev Asm.li_asm gdev) (li_dev Asm.li_asm gdev) :=
  {| skel := skel L;
     Smallstep.state := gstate;
     activate se :=
       {| Smallstep.genvtype := unit;
          Smallstep.step _ := gstep se;
          Smallstep.valid_query (q: query (li_dev Asm.li_asm gdev)) := Smallstep.valid_query (L se) (fst q);
          Smallstep.initial_state := ginitial se;
          Smallstep.at_external := gat_external se;
          Smallstep.after_external := gafter_external se;
          Smallstep.final_state := gfinal se;
          Smallstep.globalenv := tt |} |}.

(** The recorded values do not affect the circuits: a step of the system
    is a step of the program next to the circuits alone. *)
Theorem gstep_circuits se s d k t s' d' k':
  gstep se (s, (d, k)) t (s', (d', k')) ->
  Smallstep.step (kproduct_asm base designs L se) tt (s, k) t (s', k').
Proof.
  intros ST. inv ST.
  - apply kstep_internal; auto.
  - match goal with T: gtick_asm _ _ _ _ |- _ => inv T end.
    eapply kstep_tick; eauto. econstructor; eauto. apply ktick_x_ktick; auto.
  - match goal with T: gans_asm _ _ _ _ _ |- _ => inv T end;
      eapply kstep_mmio; eauto; [eapply kanswer_asm_read | eapply kanswer_asm_write]; eauto.
Qed.

(** Without the circuits, it is a step next to the value-level units. *)
Lemma gstep_values se s d k t s' d' k':
  gstep se (s, (d, k)) t (s', (d', k')) ->
  Smallstep.step (vproduct_asm tick2 ans2 L se) tt (s, d) t (s', d').
Proof.
  intros ST. inv ST.
  - apply vstep_internal; auto.
  - match goal with T: gtick_asm _ _ _ _ |- _ => inv T end.
    eapply vstep_tick; eauto. econstructor; eauto.
  - match goal with T: gans_asm _ _ _ _ _ |- _ => inv T end;
      eapply vstep_mmio; eauto; [eapply vans_asm_read | eapply vans_asm_write]; eauto.
Qed.

End PRODUCT.

(** ** Whole programs *)

Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.

Let V := compiled_whole lib p1 (vproduct_asm tick2 ans2 (Asm.semantics asm)).
Let se := Genv.symboltbl (erased p1).

(** The run starts with every circuit in its reset state. *)
Definition gstart (q: query (li_dev Asm.li_asm gdev)) : Prop :=
  start_asm (erased p1) (fst q) /\ fst (snd q) = (fun _ => vreset) /\ UrsaLayer3.kinit designs (snd (snd q)).
Definition gfinish (r: reply (li_dev Asm.li_asm gdev)) (i: int) : Prop := finish_asm (fst r) i.

Definition circuits_whole : Closed.semantics :=
  closed (gproduct_asm (Asm.semantics asm)) (env_dev (env_asm lib) gdev) gstart gfinish se.

Notation G := circuits_whole.

Definition reachable (s: Closed.state G) : Prop :=
  exists s0 t, Closed.initial_state G s0 /\ star (Closed.step G) (Closed.globalenv G) s0 t s.

(** [fits] is what the units' correctness needs of the memory [m] in
    which they run.  It is asked for where the program accesses a unit. *)
Variable fits: mem -> Prop.

Definition fits_run : Prop :=
  forall s g rs m, reachable (s, g) ->
  Smallstep.at_external (Asm.semantics asm se) s (rs, m) -> mmio_asm se (rs, m) -> fits m.

(** *** The units implement their value-level specification *)

Notation R := (kdev_rel base designs).

Hypothesis tick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> fits (cq_mem q) -> exists k', ktick_x se k q k' /\ R d' k'.
Hypothesis ans_ok: forall d q r d' k,
  ans2 se d q r d' -> R d k -> exists k', kanswer base designs se k q r k' /\ R d' k'.
Hypothesis ans_keeps: forall d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Hypothesis init_ok: forall k, UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.

Hypothesis FITS: fits_run.

Lemma reachable_step s t s': reachable s -> Closed.step G (Closed.globalenv G) s t s' -> reachable s'.
Proof.
  intros (s0 & t0 & I & ST) S. exists s0, (t0 ** t). split; auto.
  eapply star_right; eauto.
Qed.

Lemma gstep_rel s d k t s' d' k':
  reachable (s, (d, k)) -> R d k ->
  Closed.step G (Closed.globalenv G) (s, (d, k)) t (s', (d', k')) -> R d' k'.
Proof.
  intros RE REL ST. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inv ST1; auto.
    + match goal with T: gtick_asm _ _ _ _ |- _ => inv T end.
      match goal with T: tick2 _ _ _ _, X: ktick_x _ _ _ _ |- _ =>
        destruct (tick_ok _ _ _ k T REL) as (k2 & X2 & R2);
          [ cbn [cview cq_mem]; eapply FITS; [exact RE | eassumption | econstructor; eassumption]
          | rewrite (ktick_x_det _ _ _ _ _ X X2); exact R2 ] end.
    + match goal with T: gans_asm _ _ _ _ _ |- _ => inv T end; eapply ans_keeps; eauto.
  - inv AT. inv AF. inv EN. exact REL.
Qed.

(** The bits of the circuits' registers always encode the recorded
    values. *)
Theorem greach_rel s d k: reachable (s, (d, k)) -> R d k.
Proof.
  intros (s0 & t & I & ST).
  assert (X: forall s1 t s2, star (Closed.step G) (Closed.globalenv G) s1 t s2 ->
               reachable s1 -> R (fst (snd s1)) (snd (snd s1)) -> R (fst (snd s2)) (snd (snd s2))).
  { clear s0 t s d k I ST. induction 1 as [|s1 t1 s2 t2 s3 t ST1 _ IH]; intros RE REL; auto.
    apply IH. eapply reachable_step; eauto.
    destruct s1 as [s1 [d1 k1]], s2 as [s2 [d2 k2]]. eapply gstep_rel; eauto. }
  apply (X _ _ _ ST).
  - exists s0, E0. split; auto. apply star_refl.
  - destruct I as (q & (_ & D & K) & I). inv I. cbn [fst snd] in *. rewrite D. auto.
Qed.

(** *** Every behavior next to the circuits is one next to the units *)

Definition kdev0 : kdev := fun u =>
  match dunit_of designs u with
  | Some (kd, _) => kresetu kd
  | None => kresetu (RTLtoKIR.transl_function 1%positive
              (RTL.mkfunction (mksignature nil Xvoid cc_default) nil 0 (PTree.empty _) 1%positive))
  end.

Lemma kdev0_init: UrsaLayer3.kinit designs kdev0.
Proof. intros u kd f D. unfold kdev0. rewrite D. reflexivity. Qed.

Definition gmatch (_: unit) (s1: Closed.state V) (s2: Closed.state G) : Prop :=
  fst s1 = fst s2 /\ snd s1 = fst (snd s2) /\ reachable s2.

Lemma circuits_backward: Closed.backward_simulation V G.
Proof.
  apply (@Closed.Backward_simulation V G unit (fun _ _ => False) gmatch). constructor.
  - intros x. constructor. intros y H; contradiction.
  - intros s1 (q & (Q & D) & I). inv I. cbn [fst snd] in *. subst.
    exists (s, ((fun _ => vreset), kdev0)). exists (q0, ((fun _ => vreset), kdev0)).
    split; [split; [exact Q | split; [reflexivity | apply kdev0_init]]|]. constructor; auto.
  - intros s1 s2 _ I2. assert (I2' := I2). destruct I2 as (q & (Q & D & K) & I). inv I. cbn [fst snd] in *.
    exists tt, (s, fst g). split.
    + exists (q0, fst g). split; [split; [exact Q | exact D]|]. constructor; auto.
    + split; [reflexivity|]. split; [reflexivity|].
      eexists; exists E0. split; [exact I2'|]. apply star_refl.
  - intros _ [s d] [s2 [d2 k2]] r (E1 & E2 & RE) _ (rr & F & FS). cbn [fst snd] in *. subst. inv FS.
    exists (s2, d2). split; [apply star_refl|]. exists (r0, d2). split; [exact F|]. constructor; auto.
  - intros _ [s d] [s2 [d2 k2]] (E1 & E2 & RE) SAFE. cbn [fst snd] in *. subst.
    pose proof (greach_rel _ _ _ RE) as REL.
    destruct (SAFE _ (star_refl _ _ _)) as [(r & rr & F & FS) | (t & s' & ST)].
    + left. inv FS. exists r, (r0, (d2, k2)). split; [exact F|]. constructor; auto.
    + right. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
      * cbn in ST1. inv ST1.
        -- eexists _, _. apply cstep_prog. cbn. eapply gstep_internal; eauto.
        -- match goal with T: vtick_asm _ _ _ _ _ |- _ => inv T end.
           match goal with T: tick2 _ _ _ _ |- _ => destruct (tick_ok _ _ _ k2 T REL) as (k3 & X3 & _) end.
           { cbn [cview cq_mem]. eapply FITS; [exact RE | eassumption | econstructor; eassumption]. }
           eexists _, _. apply cstep_prog. cbn. eapply gstep_tick; eauto. econstructor; eauto.
        -- match goal with T: vans_asm _ _ _ _ _ _ |- _ => inv T end;
           match goal with T: ans2 _ _ _ _ _ |- _ => destruct (ans_ok _ _ _ _ k2 T REL) as (k3 & X3 & _) end;
           eexists _, _; apply cstep_prog; cbn; eapply gstep_mmio; eauto;
             [eapply gans_asm_read | eapply gans_asm_write]; eauto.
      * inv AT. inv AF. inv EN.
        eexists _, _. eapply cstep_env.
        -- constructor; eauto.
        -- constructor; eauto.
        -- constructor; eauto.
  - intros [s2 [d2 k2]] t [s3 [d3 k3]] ST _ [s d] (E1 & E2 & RE) _. cbn [fst snd] in *. subst.
    exists tt, (s3, d3). split.
    + left. apply plus_one. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
      * apply cstep_prog. eapply gstep_values. exact ST1.
      * inv AT. inv AF. inv EN. eapply cstep_env; constructor; eauto.
    + split; [reflexivity|]. split; [reflexivity|]. eapply reachable_step; eauto.
  - reflexivity.
Qed.

Lemma circuits_improve beh:
  program_behaves G beh -> exists beh1, program_behaves V beh1 /\ behavior_improves beh1 beh.
Proof. apply backward_simulation_behavior_improves. apply circuits_backward. Qed.

End SYSTEM.

(** ** The units of the two pipelines *)

Lemma unit_init base kd (f: RTL.function):
  (1 <= kd_pc_width kd)%nat ->
  exists e st, kresetu kd = existT _ kd e /\ unit_enc base f vreset st /\ KoikaUnit.krel kd st e.
Proof.
  intros P. eexists _, UrsaUnit.kinit. split; [reflexivity|]. split; [apply kinit_enc|].
  apply KoikaUnit.krel_reset. exact P.
Qed.

(** The write is right whichever bits stand for the value written. *)
Section DEFAULT.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.

Notation R := (kdev_rel base designs).

Lemma tick_ok_d se d q d' k:
  vtick_q (units_of designs) se d q d' -> R d k -> realizes base (cq_mem q) ->
  exists k', ktick_x base designs se k q k' /\ R d' k'.
Proof.
  intros T REL REAL. inv T. cbn [cq_mem] in REAL.
  match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd & D) end.
  destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
  assert (W := WF kd f (dunit_of_in _ _ _ _ D)).
  destruct (REL u kd f D) as (e & st & KU & E & KR).
  match goal with V: vtick _ _ _ _, N: ~ vready _ |- _ =>
    destruct (unit_tick base (kd_name kd) f B m (d u) x' _ REAL V (unit_enc_ext base f (adapter base m) (d u) st E)) as (s & K & E2);
    exists (kupd k u (kcycu (adapter base m) (k u))); split;
      [ econstructor; eauto; rewrite KU, <- (kready_iff _ _ _ _ _ _ E KR); exact N |] end.
  rewrite KU. unfold kcycu. cbn [projT1 projT2]. eapply kdev_rel_upd; eauto.
  eapply KoikaUnit.krel_cycle; [exact W | rewrite KD; exact K | reflexivity | apply krel_ext; exact KR].
Qed.

Lemma ans_keeps_d se d q r d' k k':
  vanswer (units_of designs) se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Proof.
  intros A K REL. inv A; inv K; auto.
  - exfalso.
    match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd1 & D1) end.
    match goal with D: dunit_of _ _ = Some (?kd, _), P: kposted _ = Some _ |- _ =>
      destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as (KD & _); destruct (REL _ _ _ D) as (e & st & KU & _);
      rewrite KU in P; unfold kposted in P; cbn [projT1] in P;
      replace (kd_stores kd) with (@nil (positive * (memory_chunk * positive * positive))) in P by (rewrite KD; reflexivity) end.
    cbn [List.find] in *.
    repeat match goal with P: match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end.
  - match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd1 & D1) end.
    match goal with D: dunit_of _ ?u = Some _, D1: dunit_of _ ?u = Some _ |- _ => rewrite D in D1; inv D1 end.
    match goal with D: dunit_of _ _ = Some _ |- _ =>
      destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as (KD & B); destruct (REL _ _ _ D) as (e & st & KU & E & KR) end.
    rewrite KU. unfold kputu. cbn [projT1 projT2].
    eapply kdev_rel_upd; eauto; [|apply KoikaUnit.krel_put; exact KR].
    rewrite KD. eapply kwrite_correct; eauto.
Qed.

Lemma init_ok_d k: UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.
Proof.
  intros I u kd f D. destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & _).
  rewrite (I u kd f D). apply unit_init. rewrite KD. apply pc_width_pos.
Qed.

End DEFAULT.

Section FASTUNITS.

Variable base: Values.block -> Z.
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable designs: list (kdesign * RTL.function).
Hypothesis OKF: designs_ok_fast opts designs.
Hypothesis WF: designs_wf designs.

Notation R := (kdev_rel base designs).

Lemma tick_ok_f se d q d' k:
  vtick_qf opts (units_of designs) se d q d' -> R d k ->
  realizes base (cq_mem q) /\ adapter_ok base (cq_mem q) (adapter base (cq_mem q)) ->
  exists k', ktick_x base designs se k q k' /\ R d' k'.
Proof.
  intros T REL [REAL AOK]. destruct (tick_sim_f base opts NOMEM NOFPU designs OKF WF _ _ _ _ _ T REL) as (k' & K & R').
  exists k'. split; auto. inv K. cbn [cq_mem] in *.
  match goal with E: realizes _ _ -> _ |- _ => rewrite (E REAL AOK) end. econstructor; eauto.
Qed.

Lemma ans_keeps_f se d q r d' k k':
  vanswer_f opts (units_of designs) false se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Proof.
  intros A K REL.
  inv A; inv K; auto;
  match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd1 & D1) end.
  all: match goal with D: dunit_of _ ?u = Some (?kd, _), D1: dunit_of _ ?u = Some (?kd1, _) |- _ =>
    tryif constr_eq kd kd1 then fail else (rewrite D in D1; inv D1) end.
  all: match goal with D: dunit_of _ ?u = Some (?kd, ?f) |- _ =>
    destruct (OKF _ _ (dunit_of_in _ _ _ _ D)) as (KD & B & _); destruct (REL _ _ _ D) as (e & st & KU & E & KR);
    pose proof (eq_trans (f_equal kposted KU) (kposted_iff base opts kd f _ st e KD E KR)) as PI end.
  - exfalso.
    match goal with R0: _ = _ -> vready _ /\ _, I: Int.unsigned _ = _ |- _ => destruct (R0 I) as (_ & XP) end.
    congruence.
  - exfalso.
    match goal with R0: _ = _ -> kready _ /\ _, I: Int.unsigned _ = _ |- _ => destruct (R0 I) as (_ & XP) end.
    congruence.
  - match goal with X: xposted _ _ _ = Some _ |- _ => rename X into XP end.
    match goal with X: kposted _ = Some _ |- _ => rewrite PI, XP in X; inv X end.
    assert (SX: vu_status (d u) = st_idle /\ Ple s0 (max_pc_function f)).
    { revert XP. unfold xposted. destruct (zeq (vu_status (d u)) st_idle) as [Z0|]; [|discriminate].
      destruct (f.(fn_code)!(vu_pc (d u))) as [i0|] eqn:C; [|discriminate].
      unfold xinfo. destruct (xstore opts i0) as [[[[[[ch1 a] args] src1] s1] ea]|] eqn:X; [|discriminate].
      intros E1; inv E1. split; auto. destruct (xstore_inv _ _ _ _ _ _ _ _ X) as (-> & _).
      eapply bounds_succ; eauto. cbn; auto. }
    destruct SX as [SX SM].
    destruct (resume_store base opts NOMEM NOFPU _ f (d u) st e s0 KD B E KR SM) as (st' & E' & KR').
    rewrite KU. unfold kputu. cbn [projT1 projT2]. rewrite SX in E'. eapply kdev_rel_upd; eauto.
  - rewrite KU. unfold kputu. cbn [projT1 projT2].
    eapply kdev_rel_upd; eauto; [|apply KoikaUnit.krel_put; exact KR].
    rewrite KD, kwrite_fast by assumption. eapply kwrite_correct; eauto.
Qed.

Lemma init_ok_f k: UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.
Proof.
  intros I u kd f D. destruct (OKF kd f (dunit_of_in _ _ _ _ D)) as (KD & B & _).
  rewrite (I u kd f D). apply unit_init. rewrite KD.
  change (1 <= fast_pcw opts f)%nat. unfold fast_pcw, memo2. pose proof (pc_width_pos f). lia.
Qed.

End FASTUNITS.

(** ** Placement of the memory blocks

    [fits_run] asks that the memory is realized at every access to a
    unit.  That follows from what an allocator does, as in [UrsaLayout]:
    the initial blocks are apart, and each new block is placed apart from
    the live ones. *)

Section PLACED.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.

Notation G := (circuits_whole base designs tick2 ans2 asm lib p1).

(** The memory of a state. *)
Definition circuits_mem (s: Closed.state G) : mem := asm_mem (snd (fst s)).

Definition placed_circuits : Prop :=
  (forall s, Closed.initial_state G s -> layout base (circuits_mem s)) /\
  (forall s t s', reachable base designs tick2 ans2 asm lib p1 s ->
     Closed.step G (Closed.globalenv G) s t s' -> placed base (circuits_mem s) (circuits_mem s')).

Lemma circuits_step_shrinks s t s':
  Closed.step G (Closed.globalenv G) s t s' -> shrinks (circuits_mem s) (circuits_mem s').
Proof.
  destruct s as [s [d k]], s' as [s' [d' k']]. intros ST.
  apply (whole_step_shrinks tick2 ans2 ans_shrinks asm lib p1 (s, d) t (s', d')).
  inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - apply cstep_prog. eapply gstep_values. exact ST1.
  - inv AT. inv AF. inv EN. eapply cstep_env; constructor; eauto.
Qed.

Lemma placed_layout s:
  placed_circuits -> reachable base designs tick2 ans2 asm lib p1 s -> layout base (circuits_mem s).
Proof.
  intros [INIT PL] (s0 & t & I & ST).
  assert (X: forall s1 t s2, star (Closed.step G) (Closed.globalenv G) s1 t s2 ->
               reachable base designs tick2 ans2 asm lib p1 s1 ->
               layout base (circuits_mem s1) -> layout base (circuits_mem s2)).
  { clear s t s0 I ST. induction 1 as [|s1 t1 s2 t2 s3 t ST1 _ IH]; intros RE LAY; auto.
    apply IH. eapply reachable_step; eauto.
    eapply layout_step; eauto. eapply circuits_step_shrinks; eauto. }
  apply (X _ _ _ ST); auto. exists s0, E0. split; auto. apply star_refl.
Qed.

Lemma placed_fits: placed_circuits -> fits_run base designs tick2 ans2 asm lib p1 (realizes base).
Proof.
  intros PL s g rs m RE AT _. apply layout_realizes.
  pose proof (placed_layout _ PL RE) as LAY. unfold circuits_mem in LAY. cbn [fst] in LAY.
  rewrite (at_mem asm _ _ _ AT) in LAY. exact LAY.
Qed.

End PLACED.

(** ** The theorems *)

(** What the theorems say of the program and the circuits [G]. *)
Definition only_source_behaviors (src G: Closed.semantics) : Prop :=
  (forall beh, program_behaves G beh -> exists beh1, program_behaves src beh1 /\ behavior_improves beh1 beh) /\
  ((forall b, program_behaves src b -> not_wrong b) -> forall beh, program_behaves G beh -> program_behaves src beh).

Lemma only_source_trans src V G:
  only_source_behaviors src V ->
  (forall beh, program_behaves G beh -> exists beh1, program_behaves V beh1 /\ behavior_improves beh1 beh) ->
  only_source_behaviors src G.
Proof.
  intros [A _] C.
  assert (I: forall beh, program_behaves G beh -> exists beh1, program_behaves src beh1 /\ behavior_improves beh1 beh).
  { intros beh B. destruct (C beh B) as (b1 & B1 & I1). destruct (A b1 B1) as (b2 & B2 & I2).
    exists b2. split; auto. eapply behavior_improves_trans; eauto. }
  split; auto. intros NW beh B. destruct (I beh B) as (b1 & B1 & [E | (t & E & _)]).
  - subst. exact B1.
  - subst. destruct (NW _ B1).
Qed.

(** The default compiler. *)
Theorem ursa_circuits_whole p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib,
      let H := units_of designs in
      fits_run base designs (vtick_q H) (vanswer H) asm lib p1 (realizes base) ->
      only_source_behaviors (source_whole lib p1) (circuits_whole base designs (vtick_q H) (vanswer H) asm lib p1).
Proof.
  intros T. destruct (ursa_correct_whole p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib H FITS.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  eapply only_source_trans; [exact (X lib)|].
  apply circuits_improve with (fits := realizes base); auto.
  - intros. eapply tick_ok_d; eauto.
  - intros. eapply answer_sim; eauto.
  - intros. eapply ans_keeps_d; eauto.
  - intros. eapply init_ok_d; eauto.
Qed.

(** The same, with the memory assumption reduced to where blocks are
    placed. *)
Theorem ursa_circuits_whole_placed p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib,
      let H := units_of designs in
      placed_circuits base designs (vtick_q H) (vanswer H) asm lib p1 ->
      only_source_behaviors (source_whole lib p1) (circuits_whole base designs (vtick_q H) (vanswer H) asm lib p1).
Proof.
  intros T. destruct (ursa_circuits_whole p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib H PL. apply X.
  apply placed_fits; auto. intros. eapply vanswer_shrinks; eauto.
Qed.

(** [-fhw-fast]: the adapter also has to answer correctly. *)
Section FAST.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

Theorem ursa_fast_circuits_whole p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib,
      let H := units_of designs in
      fits_run base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1
               (fun m => realizes base m /\ adapter_ok base m (adapter base m)) ->
      only_source_behaviors (source_whole lib p1)
        (circuits_whole base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1).
Proof.
  intros T. destruct (ursa_fast_correct_whole opts NOMEM NOFPU p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib H FITS.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
  eapply only_source_trans; [exact (X lib)|].
  apply circuits_improve with (fits := fun m => realizes base m /\ adapter_ok base m (adapter base m)); auto.
  - intros. eapply tick_ok_f; eauto.
  - intros. eapply answer_sim_f; eauto.
  - intros. eapply ans_keeps_f; eauto.
  - intros. eapply init_ok_f; eauto.
Qed.

(** With placed blocks, only the adapter is left to assume. *)
Theorem ursa_fast_circuits_whole_placed p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib,
      let H := units_of designs in
      placed_circuits base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 ->
      fits_run base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1
               (fun m => adapter_ok base m (adapter base m)) ->
      only_source_behaviors (source_whole lib p1)
        (circuits_whole base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1).
Proof.
  intros T. destruct (ursa_fast_circuits_whole p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib H PL AD. apply X.
  intros s g rs m RE AT MM. split; [|exact (AD s g rs m RE AT MM)].
  revert s g rs m RE AT MM. change (fits_run base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 (realizes base)).
  apply placed_fits; auto. intros. eapply vanswer_f_shrinks; eauto.
Qed.

(** With an adapter that answers as [UrsaAdapterRef.adapter_ref] does (the
    bytes at the address; CompCert's floating-point operations), the
    placement of the blocks is the only assumption. *)
Theorem ursa_fast_circuits_whole_ref p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib,
      let H := units_of designs in
      placed_circuits base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 ->
      (forall m, adapter base m = adapter_ref base m) ->
      only_source_behaviors (source_whole lib p1)
        (circuits_whole base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1).
Proof.
  intros T. destruct (ursa_fast_circuits_whole p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib H PL AD. apply X.
  assert (F: fits_run base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 (realizes base)).
  { apply placed_fits; auto. intros. eapply vanswer_f_shrinks; eauto. }
  intros s g rs m RE AT MM. pose proof (F s g rs m RE AT MM) as REAL.
  split; [exact REAL|]. rewrite AD. apply adapter_ref_ok. exact REAL.
Qed.

End FAST.
