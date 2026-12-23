(** * Ursa Major: whole programs next to their circuits

    [UrsaFromC.ursa_correct_whole] is about the compiled program next to
    the value-level units.  Here it runs next to the Koika circuits: every
    behavior of the assembly program and the circuits is a behavior of the
    source program, or improves on one that goes wrong.  The bus is that
    of [UrsaBus]: a read of the status of a unit that is not ready gets
    BUSY, and the stub reads it again.  The theorems hold for every timing
    [o] of the units.

    The system ([gproduct_asm]):
    - In a clock cycle, the circuit's new state is the one that the gates
      of its netlist compute, whatever the memory ([ktick_x]).  The netlist
      is the output of Koika's verified compiler ([UrsaNetlist]).
    - A circuit's registers hold bits, and the assembly semantics works on
      values: an integer, or an offset in a block.  The system records the
      value that each register's bits stand for.  It never affects the
      circuits ([gstep_circuits]); it only says, when the CPU reads a
      register, which of the values that its bits encode is the one it
      gets.
    - The bits always encode the recorded value ([greach_rel]).

    The circuits compute on addresses, so the memory blocks of a run have
    addresses ([base]), and new blocks go where there is room
    ([circuits_placed]).  A run can stop for lack of room ([no_room]);
    otherwise it does what the source does.  For [-fhw-fast], the adapter
    is assumed to answer correctly. *)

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
Require Import UrsaClosed UrsaFromC.
Require Import UrsaLayout UrsaAdapterRef UrsaFlat UrsaPoll UrsaBus UrsaBusAsm UrsaBusWhole.
Require KoikaUnit UrsaNetlist.
From Stdlib Require Import Classical.

Local Open Scope Z_scope.

Definition gdev : Type := (vdev * kdev)%type.

(** ** The circuits' clock cycle, without assumptions *)

Section SYSTEM.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).

(** The registers after a clock cycle: what the gates of the unit's
    netlist compute ([UrsaNetlist.ncyc]). *)
Definition ncycu (xt: Z -> Z -> Z -> Z) (ku: kunit) : kunit :=
  existT _ (projT1 ku) (UrsaNetlist.ncyc (projT1 ku) xt (projT2 ku)).

Lemma ncycu_kcycu xt ku: ncycu xt ku = kcycu xt ku.
Proof. unfold ncycu, kcycu. rewrite UrsaNetlist.kcyc_ncyc. reflexivity. Qed.

Inductive ktick_x (se: Genv.symtbl) : kdev -> c_query -> kdev -> Prop :=
  | ktick_x_intro k kk b sg u i m kd f:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ kready (k u) ->
      ktick_x se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
              (kupd k u (ncycu (adapter base m) (k u))).

Lemma ktick_x_ktick se k q k': ktick_x se k q k' -> ktick base designs se k q k'.
Proof. intros T. inv T. rewrite ncycu_kcycu. econstructor; eauto. Qed.

Lemma ktick_x_koika se k kk b sg u i m kd f:
  Genv.find_symbol se (mmio_read_ident kk) = Some b -> dunit_of designs u = Some (kd, f) ->
  Int.unsigned i = kreg_index KRstatus -> ~ kready (k u) ->
  ktick_x se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (kupd k u (kcycu (adapter base m) (k u))).
Proof. intros. rewrite <- ncycu_kcycu. econstructor; eauto. Qed.

Lemma ktick_x_det se k q k1 k2: ktick_x se k q k1 -> ktick_x se k q k2 -> k1 = k2.
Proof. intros A B. inv A. inv B. reflexivity. Qed.

(** The bus answers BUSY while the unit is not ready. *)
Inductive kbusy (se: Genv.symtbl) : kdev -> c_query -> c_reply -> Prop :=
  | kbusy_intro k b sg u i m kd f:
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ kready (k u) ->
      kbusy se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (cr busy_reply m).

(** ** The system *)

Notation H := (units_of designs).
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

Inductive gbusy_asm (se: Genv.symtbl) : gdev -> query Asm.li_asm -> reply Asm.li_asm -> Prop :=
  | gbusy_asm_intro d k b rs m v m':
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      kbusy se k (cview b (mmio_read_sig MK_i64) rs m) (cr v m') ->
      vbusy H se d (cview b (mmio_read_sig MK_i64) rs m) (cr v m') ->
      gbusy_asm se (d, k) (rs, m) (asm_ret (mmio_read_sig MK_i64) v rs, m').

Section PRODUCT.

Variable L: Smallstep.semantics Asm.li_asm Asm.li_asm.

Definition gstate : Type := (Smallstep.state L * gdev * timing)%type.

Section WITH_SE.

Variable se: Genv.symtbl.

Inductive gstep : gstate -> trace -> gstate -> Prop :=
  | gstep_internal s t s' g o:
      Smallstep.step (L se) (Smallstep.globalenv (L se)) s t s' -> gstep (s, g, o) t (s', g, o)
  | gstep_tick s q g g' o:
      Smallstep.at_external (L se) s q -> o O = O -> gtick_asm se g q g' -> gstep (s, g, o) E0 (s, g', tnext o)
  | gstep_busy s q r s' g (o: timing) n:
      Smallstep.at_external (L se) s q -> o O = Datatypes.S n -> gbusy_asm se g q r ->
      Smallstep.after_external (L se) s r s' -> gstep (s, g, o) E0 (s', g, tless o)
  | gstep_mmio s q r s' g g' o:
      Smallstep.at_external (L se) s q -> gans_asm se g q r g' -> Smallstep.after_external (L se) s r s' ->
      gstep (s, g, o) E0 (s', g', o).

End WITH_SE.

Variable o0: timing.

Definition gproduct_asm : Smallstep.semantics (li_dev Asm.li_asm gdev) (li_dev Asm.li_asm gdev) :=
  {| skel := skel L;
     Smallstep.state := gstate;
     activate se :=
       {| Smallstep.genvtype := unit;
          Smallstep.step _ := gstep se;
          Smallstep.valid_query (q: query (li_dev Asm.li_asm gdev)) := Smallstep.valid_query (L se) (fst q);
          Smallstep.initial_state (q: query (li_dev Asm.li_asm gdev)) (s: gstate) :=
            Smallstep.initial_state (L se) (fst q) (fst (fst s)) /\ snd (fst s) = snd q /\ snd s = o0;
          Smallstep.at_external (s: gstate) (q: query (li_dev Asm.li_asm gdev)) :=
            Smallstep.at_external (L se) (fst (fst s)) (fst q) /\ ~ mmio_asm se (fst q) /\ snd q = snd (fst s);
          Smallstep.after_external (s: gstate) (r: reply (li_dev Asm.li_asm gdev)) (s': gstate) :=
            Smallstep.after_external (L se) (fst (fst s)) (fst r) (fst (fst s')) /\ snd (fst s') = snd r /\ snd s' = snd s;
          Smallstep.final_state (s: gstate) (r: reply (li_dev Asm.li_asm gdev)) :=
            Smallstep.final_state (L se) (fst (fst s)) (fst r) /\ snd r = snd (fst s);
          Smallstep.globalenv := tt |} |}.

(** The recorded values do not affect the circuits: a step leaves them
    alone, runs one clock cycle, or answers a request as their registers
    say. *)
Theorem gstep_circuits se s d k o t s' d' k' o':
  gstep se (s, (d, k), o) t (s', (d', k'), o') ->
  k' = k \/ (exists q, ktick_x se k q k') \/ (exists q r, kanswer base designs se k q r k').
Proof.
  intros ST. inv ST; auto.
  - match goal with T: gtick_asm _ _ _ _ |- _ => inv T end. eauto.
  - match goal with T: gans_asm _ _ _ _ _ |- _ => inv T end; eauto.
Qed.

(** Without the circuits, it is a step next to the value-level units. *)
Lemma gstep_values se s d k o t s' d' k' o':
  gstep se (s, (d, k), o) t (s', (d', k'), o') ->
  Smallstep.step (nbproduct_asm H tick2 ans2 L o0 se) tt (s, d, o) t (s', d', o').
Proof.
  intros ST. inv ST.
  - apply nbstep_asm_internal; auto.
  - match goal with T: gtick_asm _ _ _ _ |- _ => inv T end.
    eapply nbstep_asm_tick; eauto. econstructor; eauto.
  - match goal with T: gbusy_asm _ _ _ _ |- _ => inv T end.
    eapply nbstep_asm_busy; eauto. econstructor; eauto.
  - match goal with T: gans_asm _ _ _ _ _ |- _ => inv T end;
      eapply nbstep_asm_mmio; eauto; [eapply vans_asm_read | eapply vans_asm_write]; eauto.
Qed.

End PRODUCT.

(** ** Whole programs *)

Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable o0: timing.

Let V := compiled_whole lib p1 (nbproduct_asm H tick2 ans2 (Asm.semantics asm) o0).
Let se := Genv.symboltbl (erased p1).

(** The run starts with every circuit in its reset state. *)
Definition gstart (q: query (li_dev Asm.li_asm gdev)) : Prop :=
  start_asm (erased p1) (fst q) /\ fst (snd q) = (fun _ => vreset) /\ UrsaLayer3.kinit designs (snd (snd q)).
Definition gfinish (r: reply (li_dev Asm.li_asm gdev)) (i: int) : Prop := finish_asm (fst r) i.

Definition circuits_whole : Closed.semantics :=
  closed (gproduct_asm (Asm.semantics asm) o0) (env_dev (env_asm lib) gdev) gstart gfinish se.

Notation G := circuits_whole.

(** *** The memory blocks have addresses

    A run has a map [base] from blocks to addresses.  The initial blocks
    are apart, and each step that adds blocks puts them where no live
    block is.  The map belongs to the run: the theorems hold for every
    [base], and another run can have another one.  A run gets stuck if
    there is no room at the addresses that [base] gives ([no_room]);
    [circuits_have_room] says that a run that fits in memory has a [base]
    for which this does not happen. *)

Definition circuits_mem (s: Closed.state G) : mem := asm_mem (snd (fst (fst s))).

Definition circuits_placed : Closed.semantics :=
  {| Closed.state := Closed.state G;
     Closed.genvtype := Closed.genvtype G;
     Closed.step ge s t s' := Closed.step G ge s t s' /\ placed base (circuits_mem s) (circuits_mem s');
     Closed.initial_state s := Closed.initial_state G s /\ layout base (circuits_mem s);
     Closed.final_state := Closed.final_state G;
     Closed.globalenv := Closed.globalenv G;
     Closed.symbolenv := Closed.symbolenv G |}.

Notation P := circuits_placed.

(** The program could go on, but there is no room for its new blocks. *)
Definition no_room (t: trace) : Prop :=
  (t = E0 /\ exists s, Closed.initial_state G s /\ ~ layout base (circuits_mem s)) \/
  (exists s0 s, Closed.initial_state P s0 /\ star (Closed.step P) (Closed.globalenv P) s0 t s /\
     (exists t' s', Closed.step G (Closed.globalenv G) s t' s') /\
     (forall t' s', Closed.step G (Closed.globalenv G) s t' s' -> ~ placed base (circuits_mem s) (circuits_mem s'))).

Definition reachable (s: Closed.state G) : Prop :=
  exists s0 t, Closed.initial_state P s0 /\ star (Closed.step P) (Closed.globalenv P) s0 t s.

(** What the units' correctness needs of the memory in which they run. *)
Variable fits: mem -> Prop.
Hypothesis fits_ok: forall m, realizes base m -> fits m.
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).

(** *** The units implement their value-level specification *)

Notation R := (kdev_rel base designs).

Hypothesis tick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> fits (cq_mem q) -> exists k', ktick_x se k q k' /\ R d' k'.
Hypothesis ans_ok: forall d q r d' k,
  ans2 se d q r d' -> R d k -> exists k', kanswer base designs se k q r k' /\ R d' k'.
Hypothesis ans_keeps: forall d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Hypothesis init_ok: forall k, UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.

Lemma circuits_step_shrinks s t s':
  Closed.step G (Closed.globalenv G) s t s' -> shrinks (circuits_mem s) (circuits_mem s').
Proof.
  destruct s as [[s g] o], s' as [[s' g'] o']. unfold circuits_mem. cbn [fst].
  intros ST. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inversion ST1; subst.
    + match goal with X: Smallstep.step _ _ _ _ _ |- _ => destruct s as [n a], s' as [n' a']; destruct X as [X _];
        cbn [snd]; eapply asm_step_shrinks; exact X end.
    + apply shrinks_refl.
    + match goal with A: Smallstep.at_external _ _ _, B: Smallstep.after_external _ _ _ _, C: gbusy_asm _ _ _ _ |- _ =>
        rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B); inversion C; subst; cbn [snd];
        match goal with D: vbusy _ _ _ _ _ |- _ => inversion D; subst; apply shrinks_refl end end.
    + match goal with A: Smallstep.at_external _ _ _, B: Smallstep.after_external _ _ _ _, C: gans_asm _ _ _ _ _ |- _ =>
        rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B); inversion C; subst; cbn [snd];
        match goal with D: ans2 _ _ _ _ _ |- _ => exact (ans_shrinks _ _ _ _ _ D) end end.
  - destruct AT as (A1 & _). destruct AF as (B1 & _). cbn [fst] in *.
    rewrite (at_mem asm _ _ _ A1), (after_mem asm _ _ _ _ B1).
    inversion EN as [q1 d3 t1 r1 E1]; subst. inversion E1; subst. cbn [snd fst]. eapply shrinks_external; eauto.
Qed.

Lemma layout_fits s g o rs m:
  layout base (circuits_mem (s, g, o)) -> Smallstep.at_external (Asm.semantics asm se) s (rs, m) -> fits m.
Proof.
  intros LAY AT. apply fits_ok, layout_realizes. unfold circuits_mem in LAY. cbn [fst] in LAY.
  rewrite (at_mem asm _ _ _ AT) in LAY. exact LAY.
Qed.

Lemma busy_ok d q r k: vbusy H se d q r -> R d k -> kbusy se k q r.
Proof.
  intros B REL. inv B.
  match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd & D) end.
  destruct (REL _ _ _ D) as (e & st & KU & E & KR).
  econstructor; eauto. rewrite KU, <- (kready_iff _ _ _ _ _ _ E KR). auto.
Qed.

Lemma gstep_rel s d k o t s' d' k' o':
  layout base (circuits_mem (s, (d, k), o)) -> R d k ->
  Closed.step G (Closed.globalenv G) (s, (d, k), o) t (s', (d', k'), o') -> R d' k'.
Proof.
  intros RE REL ST. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inv ST1; auto.
    + match goal with T: gtick_asm _ _ _ _ |- _ => inv T end.
      match goal with T: tick2 _ _ _ _, X: ktick_x _ _ _ _ |- _ =>
        destruct (tick_ok _ _ _ k T REL) as (k2 & X2 & R2);
          [ cbn [cview cq_mem]; eapply layout_fits; [exact RE | eassumption]
          | rewrite (ktick_x_det _ _ _ _ _ X X2); exact R2 ] end.
    + match goal with T: gans_asm _ _ _ _ _ |- _ => inv T end; eapply ans_keeps; eauto.
  - destruct AT as (_ & _ & A3). destruct AF as (_ & B2 & _). cbn [fst snd] in *.
    inv EN. cbn [snd] in *. subst. inv B2. exact REL.
Qed.

(** The live blocks are apart, and the bits of the circuits' registers
    always encode the recorded values. *)
Definition ginv (s: Closed.state G) : Prop :=
  layout base (circuits_mem s) /\ R (fst (snd (fst s))) (snd (snd (fst s))).

Lemma ginv_step s t s': ginv s -> Closed.step P (Closed.globalenv P) s t s' -> ginv s'.
Proof.
  intros [LAY REL] [ST PL]. split.
  - eapply layout_step; eauto. eapply circuits_step_shrinks; eauto.
  - destruct s as [[s [d k]] o], s' as [[s' [d' k']] o']. eapply gstep_rel; eauto.
Qed.

Lemma ginv_star s t s': star (Closed.step P) (Closed.globalenv P) s t s' -> ginv s -> ginv s'.
Proof. induction 1; auto. intros I. apply IHstar. eapply ginv_step; eauto. Qed.

Lemma ginv_init s: Closed.initial_state P s -> ginv s.
Proof.
  intros [(q & (_ & D & K) & (_ & E & _)) LAY]. split; auto. rewrite E, D. auto.
Qed.

Theorem greach_rel s d k o: reachable (s, (d, k), o) -> R d k.
Proof. intros (s0 & t & I & ST). exact (proj2 (ginv_star _ _ _ ST (ginv_init _ I))). Qed.

(** *** Every behavior next to the circuits is one next to the units *)

Definition kdev0 : kdev := fun u =>
  match dunit_of designs u with
  | Some (kd, _) => kresetu kd
  | None => kresetu (RTLtoKIR.transl_function 1%positive
              (RTL.mkfunction (mksignature nil Xvoid cc_default) nil 0 (PTree.empty _) 1%positive))
  end.

Lemma kdev0_init: UrsaLayer3.kinit designs kdev0.
Proof. intros u kd f D. unfold kdev0. rewrite D. reflexivity. Qed.

Definition erase (s: Closed.state G) : Closed.state V := (fst (fst s), fst (snd (fst s)), snd s).

(** A step next to the circuits is a step next to the value-level units. *)
Lemma step_erase s t s':
  Closed.step G (Closed.globalenv G) s t s' -> Closed.step V (Closed.globalenv V) (erase s) t (erase s').
Proof.
  destruct s as [[s2 [d2 k2]] o2], s' as [[s3 [d3 k3]] o3]. unfold erase. cbn [fst snd]. intros ST.
  inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - apply cstep_prog. eapply gstep_values. exact ST1.
  - destruct AT as (A1 & A2 & A3). destruct AF as (B1 & B2 & B3). destruct q as [q gq], r as [r gr].
    inversion EN as [q1 g1 t1 r1 E1]; subst. cbn [fst snd] in *. subst. inversion B2; subst.
    eapply (@cstep_env (li_dev Asm.li_asm vdev) _ _ _ _ _ (q, d2) t (r, d2)).
    + constructor; auto.
    + constructor; auto.
    + split; [constructor; auto | reflexivity].
Qed.

(** The circuits can do what the units do. *)
Lemma step_follow s t v':
  ginv s -> Closed.step V (Closed.globalenv V) (erase s) t v' ->
  exists s', Closed.step G (Closed.globalenv G) s t s' /\ erase s' = v'.
Proof.
  destruct s as [[s2 [d2 k2]] o2]. unfold erase. cbn [fst snd]. intros [LAY REL] ST. cbn [fst snd] in REL.
  inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inv ST1.
    + eexists (_, (_, _), _). split; [apply cstep_prog; cbn; eapply gstep_internal; eauto | reflexivity].
    + match goal with T: vtick_asm _ _ _ _ _ |- _ => inv T end.
      match goal with T: tick2 _ _ _ _ |- _ => destruct (tick_ok _ _ _ k2 T REL) as (k3 & X3 & _) end.
      { cbn [cview cq_mem]. eapply layout_fits; [exact LAY | eassumption]. }
      eexists (_, (_, _), _). split; [apply cstep_prog; cbn; eapply gstep_tick; eauto; econstructor; eauto | reflexivity].
    + match goal with T: vbusy_asm _ _ _ _ _ |- _ => inv T end.
      match goal with T: vbusy _ _ _ _ _ |- _ => pose proof (busy_ok _ _ _ k2 T REL) as KB end.
      eexists (_, (_, _), _). split; [apply cstep_prog; cbn; eapply gstep_busy; eauto; econstructor; eauto | reflexivity].
    + match goal with T: vans_asm _ _ _ _ _ _ |- _ => inv T end;
      match goal with T: ans2 _ _ _ _ _ |- _ => destruct (ans_ok _ _ _ _ k2 T REL) as (k3 & X3 & _) end;
      eexists (_, (_, _), _); (split; [apply cstep_prog; cbn; eapply gstep_mmio; eauto;
        first [eapply gans_asm_read; eauto; fail | eapply gans_asm_write; eauto; fail] | reflexivity]).
  - cbn in AT, AF. inv AT. destruct AF as [AF AO]. cbn [fst snd] in AF, AO. destruct v' as [[sz dz] oz].
    cbn [fst snd] in AF, AO. subst oz. inv AF. inv EN.
    exists (sz, (dz, k2), o2). split; [|reflexivity].
    eapply (@cstep_env (li_dev Asm.li_asm gdev) _ _ _ _ _ (q0, (dz, k2)) t (r0, (dz, k2))).
    + repeat split; auto.
    + constructor; eauto.
    + repeat split; auto.
Qed.

Lemma init_erase s: Closed.initial_state G s -> Closed.initial_state V (erase s).
Proof.
  destruct s as [[s g] o]. intros ([q g0] & (Q & D & K) & (I & E & EO)). cbn [fst snd] in *. subst g0 o.
  exists (q, fst g). split; [split; [exact Q | exact D]|]. split; [constructor; auto | reflexivity].
Qed.

Lemma init_follow v: Closed.initial_state V v -> exists s, Closed.initial_state G s /\ erase s = v.
Proof.
  destruct v as [[s d] o]. intros (q & (Q & D) & (I & EO)). cbn [fst snd] in *. inv I. cbn [fst snd] in *. subst.
  exists (s, ((fun _ => vreset), kdev0), o0). split; [|reflexivity]. exists (q0, ((fun _ => vreset), kdev0)).
  split; [split; [exact Q | split; [reflexivity | apply kdev0_init]]|]. split; auto.
Qed.

Lemma final_erase s r: Closed.final_state G s r <-> Closed.final_state V (erase s) r.
Proof.
  destruct s as [[s [d k]] o]. split.
  - intros (rr & F & (FS & _)). cbn [fst snd] in *. exists (fst rr, d). split; [exact F|]. constructor; auto.
  - intros (rr & F & FS). cbn in FS. inv FS. exists (r0, (d, k)). split; [exact F|]. split; auto.
Qed.

Lemma star_erase s t s': star (Closed.step P) (Closed.globalenv P) s t s' ->
  star (Closed.step V) (Closed.globalenv V) (erase s) t (erase s').
Proof.
  induction 1 as [|s1 t1 s2 t2 s3 t [ST _] _ IH E]; [apply star_refl|].
  eapply star_step; [apply step_erase; exact ST | exact IH | exact E].
Qed.

Lemma silent_erase: forall s, forever_silent (Closed.step P) (Closed.globalenv P) s ->
  forever_silent (Closed.step V) (Closed.globalenv V) (erase s).
Proof.
  cofix CIH. intros s F. inversion F as [s1 s2 [ST _] F2]; subst.
  eapply forever_silent_intro; [apply step_erase; exact ST | apply CIH; exact F2].
Qed.

Lemma reactive_erase: forall s T, forever_reactive (Closed.step P) (Closed.globalenv P) s T ->
  forever_reactive (Closed.step V) (Closed.globalenv V) (erase s) T.
Proof.
  cofix CIH. intros s T F. inversion F as [s1 s2 t T2 ST NE F2]; subst.
  eapply forever_reactive_intro; [apply star_erase; exact ST | exact NE | apply CIH; exact F2].
Qed.

(** A behavior next to the circuits is one next to the units, or the run
    ends for lack of room. *)
Theorem circuits_behave beh:
  program_behaves P beh ->
  program_behaves V beh \/
  exists t, beh = Goes_wrong t /\ no_room t /\ exists b, program_behaves V b /\ behavior_prefix t b.
Proof.
  intros B. inversion B as [s beh' I SB | NI]; subst.
  - pose proof (ginv_init _ I) as INV. pose proof (init_erase _ (proj1 I)) as IV.
    inversion SB as [t s' r ST F | t s' ST F | T F | t s' ST NS NF]; subst.
    + left. eapply program_runs; [exact IV|]. eapply state_terminates; [apply star_erase; exact ST | apply final_erase; exact F].
    + left. eapply program_runs; [exact IV|]. eapply state_diverges; [apply star_erase; exact ST | apply silent_erase; exact F].
    + left. eapply program_runs; [exact IV|]. eapply state_reacts. apply reactive_erase; exact F.
    + destruct (classic (exists t' s2, Closed.step G (Closed.globalenv G) s' t' s2)) as [CAN|CANT].
      * right. exists t. split; [reflexivity|]. split.
        { right. exists s, s'. split; [exact I|]. split; [exact ST|]. split; [exact CAN|].
          intros t' s2 ST2 PL. exact (NS t' s2 (conj ST2 PL)). }
        destruct (state_behaves_exists V (erase s')) as (b & SBV).
        exists (behavior_app t b). split; [|exists b; reflexivity].
        eapply program_runs; [exact IV|]. eapply state_behaves_app; [apply star_erase; exact ST | exact SBV].
      * left. eapply program_runs; [exact IV|]. eapply state_goes_wrong; [apply star_erase; exact ST | |].
        { intros t' v' ST2. destruct (step_follow _ _ _ (ginv_star _ _ _ ST INV) ST2) as (s2 & ST3 & _). apply CANT. eauto. }
        { intros r F. apply (NF r). apply final_erase. exact F. }
  - destruct (classic (exists s, Closed.initial_state G s)) as [(s & I) | NONE].
    + right. exists E0. split; [reflexivity|]. split.
      { left. split; [reflexivity|]. exists s. split; [exact I|]. intros LAY. exact (NI s (conj I LAY)). }
      destruct (program_behaves_exists V) as (b & BV). exists b. split; [exact BV|]. exists b. symmetry. apply behavior_app_E0.
    + left. apply program_goes_initially_wrong. intros v IV. destruct (init_follow v IV) as (s & I & _). apply NONE. eauto.
Qed.

(** ** Runs that fit in memory *)

(** A run next to the units, all of whose memories satisfy [Q]. *)
Inductive run_in (Q: mem -> Prop) : Closed.state V -> trace -> Closed.state V -> Prop :=
  | run_in_nil v: Q (asm_mem (snd (fst (fst v)))) -> run_in Q v E0 v
  | run_in_cons v1 t1 v2 t2 v3:
      Q (asm_mem (snd (fst (fst v1)))) -> Closed.step V (Closed.globalenv V) v1 t1 v2 -> run_in Q v2 t2 v3 ->
      run_in Q v1 (t1 ** t2) v3.

Lemma layout_placed m m': layout base m' -> placed base m m'.
Proof. intros [A B]. constructor; intros; eauto. Qed.

Lemma run_follow Q v t v':
  (forall m, Q m -> layout base m) -> run_in Q v t v' ->
  forall s, erase s = v -> ginv s -> exists s', star (Closed.step P) (Closed.globalenv P) s t s' /\ erase s' = v'.
Proof.
  intros QL R. induction R as [v Q1 | v1 t1 v2 t2 v3 Q1 ST R IH]; intros s E INV.
  - exists s. split; auto. apply star_refl.
  - subst v1. destruct (step_follow _ _ _ INV ST) as (s2 & ST2 & E2).
    assert (LAY: layout base (circuits_mem s2)).
    { assert (Q2: Q (asm_mem (snd (fst (fst v2))))) by (inversion R; subst; auto).
      apply QL in Q2. subst v2. exact Q2. }
    assert (ST3: Closed.step P (Closed.globalenv P) s t1 s2) by (split; [exact ST2 | apply layout_placed; exact LAY]).
    destruct (IH s2 E2 (ginv_step _ _ _ INV ST3)) as (s3 & ST4 & E3).
    exists s3. split; auto. eapply star_step; eauto.
Qed.

Lemma run_from_start Q v t v':
  (forall m, Q m -> layout base m) -> Closed.initial_state V v -> run_in Q v t v' ->
  exists s s', Closed.initial_state P s /\ star (Closed.step P) (Closed.globalenv P) s t s' /\ erase s' = v'.
Proof.
  intros QL IV R. destruct (init_follow v IV) as (s & I & E).
  assert (LAY: layout base (circuits_mem s)).
  { assert (Q1: Q (asm_mem (snd (fst (fst v))))) by (inversion R; subst; auto). apply QL in Q1. subst v. exact Q1. }
  destruct (run_follow Q v t v' QL R s E (ginv_init s (conj I LAY))) as (s' & ST & E').
  exists s, s'. split; [split; auto|]. auto.
Qed.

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

Context {AD: Adapter}.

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
      [ eapply ktick_x_koika; eauto; rewrite KU, <- (kready_iff _ _ _ _ _ _ E KR); exact N |] end.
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

Context {AD: Adapter}.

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
  intros T REL [REAL AOK]. destruct (tick_sim_f base opts NOMEM NOFPU designs OKF WF _ _ _ _ _ (fun _ => AOK) T REL) as (k' & K & R').
  exists k'. split; auto. inv K. cbn [cq_mem] in *.
  match goal with E: realizes _ _ -> _ |- _ => rewrite (E REAL) end. eapply ktick_x_koika; eauto.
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

(** ** The theorems *)

(** [G] does only what the source program [src] does, or improves on a
    source that goes wrong, or stops where [stops] says, after a part of
    what the source does. *)
Definition only_source_unless (stops: trace -> Prop) (src G: Closed.semantics) : Prop :=
  forall beh, program_behaves G beh ->
    (exists beh1, program_behaves src beh1 /\ behavior_improves beh1 beh) \/
    (exists t, beh = Goes_wrong t /\ stops t /\
       exists beh1 beh2, program_behaves src beh1 /\ behavior_improves beh1 beh2 /\ behavior_prefix t beh2).

Lemma only_source_stops stops src V G:
  only_source_behaviors src V ->
  (forall beh, program_behaves G beh -> program_behaves V beh \/
     exists t, beh = Goes_wrong t /\ stops t /\ exists b, program_behaves V b /\ behavior_prefix t b) ->
  only_source_unless stops src G.
Proof.
  intros [A _] C beh B. destruct (C beh B) as [BV | (t & E & N & b & BV & PR)].
  - left. exact (A beh BV).
  - right. exists t. split; [exact E|]. split; [exact N|]. destruct (A b BV) as (b1 & B1 & I). eauto.
Qed.

(** If the source never goes wrong: *)
Lemma only_source_safe stops src G:
  only_source_unless stops src G -> (forall b, program_behaves src b -> not_wrong b) ->
  forall beh, program_behaves G beh ->
    program_behaves src beh \/ exists t, beh = Goes_wrong t /\ stops t /\ exists b, program_behaves src b /\ behavior_prefix t b.
Proof.
  intros U NW beh B. destruct (U beh B) as [(b1 & B1 & I) | (t & E & N & b1 & b2 & B1 & I & PR)].
  - left. destruct I as [-> | (t & -> & _)]; [exact B1 | destruct (NW _ B1)].
  - right. exists t. split; [exact E|]. split; [exact N|].
    destruct I as [-> | (t' & -> & _)]; [eauto | destruct (NW _ B1)].
Qed.

(** The default compiler: for any addresses [base] and timing [o]. *)
Theorem ursa_circuits_whole {ADP: Adapter} p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      only_source_unless (no_room base designs (vtick_q H) (vanswer H) asm lib p1 o)
        (source_c lib p) (circuits_placed base designs (vtick_q H) (vanswer H) asm lib p1 o).
Proof.
  intros T. destruct (ursa_bus_whole p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib o H.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  eapply only_source_stops; [exact (X lib o)|].
  apply circuits_behave with (fits := realizes base); auto.
  - intros. eapply vanswer_shrinks; eauto.
  - intros. eapply tick_ok_d; eauto.
  - intros. eapply answer_sim; eauto.
  - intros. eapply ans_keeps_d; eauto.
  - intros. eapply init_ok_d; eauto.
Qed.

(** A finite run of the program that fits in memory ([bs] are its blocks,
    with their bounds) is also a run next to the circuits, for some
    addresses: there is room for it. *)
Theorem circuits_have_room {ADP: Adapter} p asm designs p1 lib o v t v' (lo hi: Values.block -> Z) bs:
  transf_c_program_hw p = OK (asm, designs) ->
  let H := units_of designs in
  let V := compiled_whole lib p1 (nbproduct_asm H (vtick_q H) (vanswer H) (Asm.semantics asm) o) in
  total lo hi bs + 1 < M64 ->
  Closed.initial_state V v ->
  run_in designs (vtick_q H) (vanswer H) asm lib p1 o (fun m => forall b x, live m b x -> In b bs /\ lo b <= x < hi b) v t v' ->
  exists base s s',
    let G := circuits_placed base designs (vtick_q H) (vanswer H) asm lib p1 o in
    Closed.initial_state G s /\ star (Closed.step G) (Closed.globalenv G) s t s'.
Proof.
  intros T H V TOT IV R.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  destruct (enough_addresses lo hi bs TOT) as (base & EN).
  edestruct (run_from_start base designs (vtick_q H) (vanswer H) asm lib p1 o (realizes base)) as (s & s' & I & ST & _);
    [| | | | | | | exact IV | exact R | exists base, s, s'; split; [exact I | exact ST]].
  - auto.
  - intros. eapply vanswer_shrinks; eauto.
  - intros. eapply tick_ok_d; eauto.
  - intros. eapply answer_sim; eauto.
  - intros. eapply ans_keeps_d; eauto.
  - intros. eapply init_ok_d; eauto.
  - intros m Q. exact (proj1 (EN m Q)).
Qed.

(** [-fhw-fast]: the adapter has to answer correctly in realized
    memories, as [UrsaAdapterRef.adapter_ref] does. *)
Theorem ursa_fast_circuits_whole {ADP: Adapter} opts p asm designs:
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      (forall m, realizes base m -> adapter_ok base m (adapter base m)) ->
      only_source_unless (no_room base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o)
        (source_c lib p) (circuits_placed base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o).
Proof.
  intros NOMEM NOFPU T. destruct (ursa_fast_bus_whole opts p asm designs NOMEM NOFPU T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib o H AD.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
  eapply only_source_stops; [exact (X lib o)|].
  apply circuits_behave with (fits := fun m => realizes base m /\ adapter_ok base m (adapter base m)); auto.
  - intros. eapply vanswer_f_shrinks; eauto.
  - intros. eapply tick_ok_f; eauto.
  - intros. eapply answer_sim_f; eauto.
  - intros. eapply ans_keeps_f; eauto.
  - intros. eapply init_ok_f; eauto.
Qed.

(** With the adapter [adapter_ref], nothing is left to assume. *)
Theorem ursa_fast_circuits_whole_ref {ADP: Adapter} opts p asm designs:
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      (forall m, adapter base m = adapter_ref base m) ->
      only_source_unless (no_room base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o)
        (source_c lib p) (circuits_placed base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o).
Proof.
  intros NOMEM NOFPU T. destruct (ursa_fast_circuits_whole opts p asm designs NOMEM NOFPU T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib o H AD. apply X.
  intros m REAL. rewrite AD. apply adapter_ref_ok. exact REAL.
Qed.

(** The same for [-fhw-fast]. *)
Theorem circuits_have_room_fast {ADP: Adapter} opts p asm designs p1 lib o v t v' (lo hi: Values.block -> Z) bs:
  o_memport opts = false -> o_fports opts = O ->
  (forall base m, realizes base m -> adapter_ok base m (adapter base m)) ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  let H := units_of designs in
  let V := compiled_whole lib p1 (nbproduct_asm H (vtick_qf opts H) (vanswer_f opts H false) (Asm.semantics asm) o) in
  total lo hi bs + 1 < M64 ->
  Closed.initial_state V v ->
  run_in designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o (fun m => forall b x, live m b x -> In b bs /\ lo b <= x < hi b) v t v' ->
  exists base s s',
    let G := circuits_placed base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o in
    Closed.initial_state G s /\ star (Closed.step G) (Closed.globalenv G) s t s'.
Proof.
  intros NOMEM NOFPU AD T H V TOT IV R.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
  destruct (enough_addresses lo hi bs TOT) as (base & EN).
  edestruct (run_from_start base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o (fun m => realizes base m /\ adapter_ok base m (adapter base m))) as (s & s' & I & ST & _);
    [| | | | | | | exact IV | exact R | exists base, s, s'; split; [exact I | exact ST]].
  - auto.
  - intros. eapply vanswer_f_shrinks; eauto.
  - intros. eapply tick_ok_f; eauto.
  - intros. eapply answer_sim_f; eauto.
  - intros. eapply ans_keeps_f; eauto.
  - intros. eapply init_ok_f; eauto.
  - intros m Q. exact (proj1 (EN m Q)).
Qed.

(** The hardware reads a flat memory [pm] that holds the CPU's: at each
    clock cycle, the bytes at the addresses of the blocks are those that
    the program has written ([UrsaFlat.image]).  This is what has to be
    true of a board's memory system. *)
Theorem ursa_fast_circuits_whole_flat {ADP: Adapter} opts p asm designs:
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      (forall m, realizes base m ->
         exists pm, image base m pm /\ forall code a b, adapter base m code a b = flat_adapter base pm code a b) ->
      only_source_unless (no_room base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o)
        (source_c lib p) (circuits_placed base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o).
Proof.
  intros NOMEM NOFPU T. destruct (ursa_fast_circuits_whole opts p asm designs NOMEM NOFPU T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib o H AD. apply X.
  intros m REAL. destruct (AD m REAL) as (pm & IM & EQ). destruct (flat_adapter_ok base m pm REAL IM) as [A B].
  constructor.
  - intros. rewrite EQ. eapply A; eauto.
  - intros. rewrite EQ. eapply B; eauto.
Qed.
