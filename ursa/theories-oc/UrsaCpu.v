(** * Ursa Major: the CPU as a parameter

    What do the theorems need of the CPU?  [cpu]
    is the answer, for programs next to their circuits: a back end from
    RTL, an assembly language with an open semantics, and a few facts about
    calls.  [ursa_open_cpu] is [UrsaOpen.ursa_open_backward] for any
    [cpu]: every behavior of the assembly program next to the circuits is
    the source's, in an environment that can call back.  [configured] is the
    CPU that CompCert is configured for: an instance, whichever it is
    (UrsaCpuName.v names it).

    What stays tied to CompCert's configuration, and not to [cpu]: the
    operations of RTL ([Op]), which the split and the circuits translate,
    and the size of a pointer ([Archi]).  They are chosen when CompCert is
    configured, as in CompCert itself. *)

Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require Import Compopts CallConv Compiler RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWAddr HWAddrproof HWCoalesce HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra Clight RTL RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaCircuit UrsaUnits.
Require Import UrsaFrontOC HWFast UrsaAdapter UrsaFastLift UrsaSplitFastproof UrsaVRel UrsaValuesDev UrsaBus UrsaBusWhole UrsaBackward UrsaFastEnd.
Require Import UrsaCircuitsWhole UrsaLayout UrsaBusAsm UrsaValues UrsaKAsm UrsaKAsmProof UrsaKAsmStore UrsaBackOC UrsaTheorem UrsaOpen UrsaCpuFront.
From Stdlib Require Import Classical.
Require Asm.
Require Import Op Registers RTL KIRwf RTLtoKIR RTLtoKIRproof UrsaUnit HWFast0 HWFast0proof HWFastproof HWNarrowproof UrsaXtick.
Import Injp Ext LanguageInterface Smallstep CallconvBig.

Local Open Scope Z_scope.

(** ** The interface *)

Record cpu : Type := {
  (* the assembly language and its semantics, with open calls *)
  cpu_li: language_interface;
  cpu_program: Type;
  cpu_sem: cpu_program -> semantics cpu_li cpu_li;

  (* a call from assembly: its target, its memory, where its arguments
     are, and the state in which the callee returns [v] *)
  cpu_calls: Values.block -> query cpu_li -> Prop;
  cpu_qmem: query cpu_li -> mem;
  cpu_args: signature -> query cpu_li -> list val;
  cpu_ret: signature -> val -> mem -> query cpu_li -> reply cpu_li;
  cpu_calls_inj: forall b1 b2 q, cpu_calls b1 q -> cpu_calls b2 q -> b1 = b2;

  (* the back end is correct, for a convention [cpu_cc] *)
  cpu_back: RTL.program -> res cpu_program;
  cpu_cc: GS.callconv li_c cpu_li;
  cpu_correct: forall tp p, cpu_back tp = OK p -> GS.forward_simulation cpu_cc (RTL.semantics tp) (cpu_sem p);
  cpu_typed: forall tp p, cpu_back tp = OK p -> RTLtyping.wt_program tp;

  (* an instruction has one result *)
  cpu_det: forall p, determinate (cpu_sem p);

  (* the convention relates values by an injection, which grows *)
  cpu_inj: GS.gworld cpu_cc -> meminj;
  cpu_acci_incr: forall w w': GS.gworld cpu_cc, w *-> w' -> inject_incr (cpu_inj w) (cpu_inj w');
  cpu_acce_refl: forall w: GS.gworld cpu_cc, w o-> w;

  (* a call of a symbol in C is one in assembly, with these arguments, and
     a return without a change to the memory is a return *)
  cpu_call: forall wa se1 se2 q1 q2 id b1,
    GS.match_senv cpu_cc wa se1 se2 -> GS.match_query cpu_cc wa q1 q2 ->
    cq_vf q1 = Vptr b1 Ptrofs.zero -> Genv.find_symbol se1 id = Some b1 ->
    exists b2, cpu_calls b2 q2 /\ Genv.find_symbol se2 id = Some b2 /\
      Val.inject_list (cpu_inj (get wa)) (cq_args q1) (cpu_args (cq_sg q1) q2) /\
      Mem.inject (cpu_inj (get wa)) (cq_mem q1) (cpu_qmem q2) /\
      (forall v1 v2, Val.inject (cpu_inj (get wa)) v1 v2 -> Val.has_type v1 (proj_sig_res (cq_sg q1)) ->
         GS.match_reply cpu_cc wa (cr v1 (cq_mem q1)) (cpu_ret (cq_sg q1) v2 (cpu_qmem q2) q2));
  (* a call of an MMIO function in assembly is one in C *)
  cpu_reflect: forall wa se1 se2 q1 q2 id b2,
    GS.match_senv cpu_cc wa se1 se2 -> GS.match_query cpu_cc wa q1 q2 -> mmio_ident id ->
    Genv.find_symbol se2 id = Some b2 -> cpu_calls b2 q2 -> mmio_query se1 q1;
  (* the callee may store, on both sides *)
  cpu_store: forall wa se1 se2 q1 q2 id b1 ch a1 a2 v1 v2 m1',
    GS.match_senv cpu_cc wa se1 se2 -> GS.match_query cpu_cc wa q1 q2 ->
    cq_vf q1 = Vptr b1 Ptrofs.zero -> Genv.find_symbol se1 id = Some b1 ->
    Mem.storev ch (cq_mem q1) a1 v1 = Some m1' ->
    Val.inject (cpu_inj (get wa)) a1 a2 -> Val.inject (cpu_inj (get wa)) v1 v2 ->
    exists m2' gw', Mem.storev ch (cpu_qmem q2) a2 v2 = Some m2' /\
      get wa o-> gw' /\ get wa *-> gw' /\ cpu_inj gw' = cpu_inj (get wa) /\
      (forall r1 r2, Val.inject (cpu_inj (get wa)) r1 r2 -> Val.has_type r1 (proj_sig_res (cq_sg q1)) ->
         GS.match_reply cpu_cc (set wa gw') (cr r1 m1') (cpu_ret (cq_sg q1) r2 m2' q2));

  (* the memory of a state; existing blocks only shrink (for the
     addresses of blocks: [open_layout]) *)
  cpu_smem: forall p, Smallstep.state (cpu_sem p) -> mem;
  cpu_rmem: reply cpu_li -> mem;
  cpu_ret_mem: forall sg v m q, cpu_rmem (cpu_ret sg v m q) = m;
  cpu_at_mem: forall p se s q, at_external (cpu_sem p se) s q -> cpu_smem p s = cpu_qmem q;
  cpu_after_mem: forall p se s r s', after_external (cpu_sem p se) s r s' -> cpu_smem p s' = cpu_rmem r;
  cpu_shrinks: forall p se s t s', Step (cpu_sem p se) s t s' -> shrinks (cpu_smem p s) (cpu_smem p s')
}.

(** The C view of an assembly call. *)
Definition ccview (C: cpu) (b: Values.block) (sg: signature) (q: query (cpu_li C)) : c_query :=
  cq (Vptr b Ptrofs.zero) sg (cpu_args C sg q) (cpu_qmem C q).

Section CPU.

Variable C: cpu.

Definition cwj (wa: GS.ccworld (cpu_cc C)) : meminj := cpu_inj C (get wa).

Lemma cwj_set (w: GS.ccworld (cpu_cc C)) gw: cwj (set w gw) = cpu_inj C gw.
Proof. unfold cwj. rewrite get_set. reflexivity. Qed.

(** ** The assembly program next to the units on values *)

Inductive mmio_cpu (se: Genv.symtbl) : query (cpu_li C) -> Prop :=
  | mmio_cpu_intro id b q: mmio_ident id -> Genv.find_symbol se id = Some b -> cpu_calls C b q -> mmio_cpu se q.

Lemma mmio_cpu_read se kk b q: Genv.find_symbol se (mmio_read_ident kk) = Some b -> cpu_calls C b q -> mmio_cpu se q.
Proof. intros. econstructor; eauto. exists kk. auto. Qed.

Lemma mmio_cpu_write se kk b q: Genv.find_symbol se (mmio_write_ident kk) = Some b -> cpu_calls C b q -> mmio_cpu se q.
Proof. intros. econstructor; eauto. exists kk. auto. Qed.

Lemma cpu_mmio wa se1 se2 q1 q2:
  GS.match_senv (cpu_cc C) wa se1 se2 -> GS.match_query (cpu_cc C) wa q1 q2 -> mmio_cpu se2 q2 -> mmio_query se1 q1.
Proof. intros S Q M. inv M. eapply cpu_reflect; eauto. Qed.

Section NB.

Variable H: int -> option RTL.function.
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.

Inductive vtick_c (se: Genv.symtbl) : vdev -> query (cpu_li C) -> vdev -> Prop :=
  | vtick_c_intro d b q d' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> cpu_calls C b q ->
      tick2 se d (ccview C b (mmio_read_sig kk) q) d' ->
      vtick_c se d q d'.

Inductive vans_c (se: Genv.symtbl) : vdev -> query (cpu_li C) -> reply (cpu_li C) -> vdev -> Prop :=
  | vans_c_read d b q v m' d' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> cpu_calls C b q ->
      ans2 se d (ccview C b (mmio_read_sig kk) q) (cr v m') d' ->
      vans_c se d q (cpu_ret C (mmio_read_sig kk) v m' q) d'
  | vans_c_write d b q v m' d' kk:
      Genv.find_symbol se (mmio_write_ident kk) = Some b -> cpu_calls C b q ->
      ans2 se d (ccview C b (mmio_write_sig kk) q) (cr v m') d' ->
      vans_c se d q (cpu_ret C (mmio_write_sig kk) v m' q) d'.

Inductive vbusy_c (se: Genv.symtbl) : vdev -> query (cpu_li C) -> reply (cpu_li C) -> Prop :=
  | vbusy_c_intro d b q v m':
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b -> cpu_calls C b q ->
      vbusy H se d (ccview C b (mmio_read_sig MK_i64) q) (cr v m') ->
      vbusy_c se d q (cpu_ret C (mmio_read_sig MK_i64) v m' q).

Section PRODUCT.

Variable L: semantics (cpu_li C) (cpu_li C).

Definition nbstate_c : Type := (Smallstep.state L * vdev * timing)%type.

Inductive nbstep_c (se: Genv.symtbl) : nbstate_c -> trace -> nbstate_c -> Prop :=
  | nbstep_c_internal s t s' d o:
      Step (L se) s t s' -> nbstep_c se (s, d, o) t (s', d, o)
  | nbstep_c_tick s q d d' o:
      at_external (L se) s q -> o O = O -> vtick_c se d q d' ->
      nbstep_c se (s, d, o) E0 (s, d', tnext o)
  | nbstep_c_busy s q r s' d (o: timing) n:
      at_external (L se) s q -> o O = Datatypes.S n -> vbusy_c se d q r -> after_external (L se) s r s' ->
      nbstep_c se (s, d, o) E0 (s', d, tless o)
  | nbstep_c_mmio s q r s' d d' o:
      at_external (L se) s q -> vans_c se d q r d' -> after_external (L se) s r s' ->
      nbstep_c se (s, d, o) E0 (s', d', o).

Inductive vinitial_c se : query (li_dev (cpu_li C) vdev) -> Smallstep.state L * vdev -> Prop :=
  | vinitial_c_intro q s d: initial_state (L se) q s -> vinitial_c se (q, d) (s, d).
Inductive vat_external_c se : Smallstep.state L * vdev -> query (li_dev (cpu_li C) vdev) -> Prop :=
  | vat_external_c_intro s d q: at_external (L se) s q -> ~ mmio_cpu se q -> vat_external_c se (s, d) (q, d).
Inductive vafter_external_c se : Smallstep.state L * vdev -> reply (li_dev (cpu_li C) vdev) -> Smallstep.state L * vdev -> Prop :=
  | vafter_external_c_intro s d r d' s': after_external (L se) s r s' -> vafter_external_c se (s, d) (r, d') (s', d').
Inductive vfinal_c se : Smallstep.state L * vdev -> reply (li_dev (cpu_li C) vdev) -> Prop :=
  | vfinal_c_intro s d r: final_state (L se) s r -> vfinal_c se (s, d) (r, d).

Variable o: timing.

Definition nbproduct_c : semantics (li_dev (cpu_li C) vdev) (li_dev (cpu_li C) vdev) :=
  {| skel := skel L;
     state := nbstate_c;
     activate se :=
       {| genvtype := unit;
          step _ := nbstep_c se;
          valid_query (q: query (li_dev (cpu_li C) vdev)) := valid_query (L se) (fst q);
          initial_state q (s: nbstate_c) := vinitial_c se q (fst s) /\ snd s = o;
          at_external (s: nbstate_c) q := vat_external_c se (fst s) q;
          after_external (s: nbstate_c) r (s': nbstate_c) := vafter_external_c se (fst s) r (fst s') /\ snd s' = snd s;
          final_state (s: nbstate_c) r := vfinal_c se (fst s) r;
          globalenv := tt |} |}.

Lemma nbc_star se s t s' d o1: Star (L se) s t s' -> Star (nbproduct_c se) (s, d, o1) t (s', d, o1).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht]; [apply star_refl|].
  apply star_step with (t1 := t1) (s2 := (s2, d, o1)) (t2 := t2); auto. cbn. apply nbstep_c_internal; auto.
Qed.

Lemma nbc_plus se s t s' d o1: Plus (L se) s t s' -> Plus (nbproduct_c se) (s, d, o1) t (s', d, o1).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, d, o1)) (t2 := t2); auto.
  cbn. apply nbstep_c_internal; auto. apply nbc_star; auto.
Qed.

(** *** It is deterministic *)


Hypothesis LDET: determinate L.
Variable used: Prop.   (* there are units *)
Hypothesis tick_used: forall se d q d', tick2 se d q d' -> used.
Hypothesis ans_used: forall se d q r d', ans2 se d q r d' -> used.
Hypothesis read_inj: used -> forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2.
Hypothesis write_inj: used -> forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2.
Hypothesis read_write: used -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Hypothesis tick_det: forall se d q d1 d2, tick2 se d q d1 -> tick2 se d q d2 -> d1 = d2.
Hypothesis ans_det: forall se d q r1 r2 d1 d2,
  ans2 se d q r1 d1 -> ans2 se d q r2 d2 -> r1 = r2 /\ d1 = d2.
Hypothesis tick_ans: forall se d q r d1 d2, tick2 se d q d1 -> ans2 se d q r d2 -> False.

Hypothesis busy_used: forall se d q r, vbusy H se d q r -> used.
Hypothesis busy_ans: forall se d q r r' d', vbusy H se d q r -> ans2 se d q r' d' -> False.

Lemma same_ident_c (se: Genv.symtbl) id1 id2 b1 b2 q:
  Genv.find_symbol se id1 = Some b1 -> Genv.find_symbol se id2 = Some b2 ->
  cpu_calls C b1 q -> cpu_calls C b2 q -> id1 = id2 /\ b1 = b2.
Proof.
  intros F1 F2 P1 P2. assert (b1 = b2) by (eapply cpu_calls_inj; eauto). subst b2. split; auto.
  eapply Genv.find_symbol_injective; eauto.
Qed.

Lemma vtick_c_det se d q d1 d2: vtick_c se d q d1 -> vtick_c se d q d2 -> d1 = d2.
Proof.
  intros T1 T2. inv T1. inv T2.
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: cpu_calls _ ?b1 _, X1: tick2 _ _ (ccview _ ?b1 _ _) d1,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: cpu_calls _ ?b2 _, X2: tick2 _ _ (ccview _ ?b2 _ _) d2 |- _ =>
      destruct (same_ident_c _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      apply (read_inj (tick_used _ _ _ _ X1)) in E; subst; exact (tick_det _ _ _ _ _ X1 X2)
  end.
Qed.

Lemma vans_c_det se d q r1 r2 d1 d2:
  vans_c se d q r1 d1 -> vans_c se d q r2 d2 -> r1 = r2 /\ d1 = d2.
Proof.
  intros A1 A2. inv A1; inv A2;
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: cpu_calls _ ?b1 _, X1: ans2 _ _ (ccview _ ?b1 _ _) _ d1,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: cpu_calls _ ?b2 _, X2: ans2 _ _ (ccview _ ?b2 _ _) _ d2 |- _ =>
      destruct (same_ident_c _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      pose proof (ans_used _ _ _ _ _ X1) as US;
      first [ apply (read_inj US) in E | apply (write_inj US) in E
            | exfalso; exact (read_write US _ _ E) | exfalso; exact (read_write US _ _ (eq_sym E)) ];
      subst; destruct (ans_det _ _ _ _ _ _ _ X1 X2) as [R1 R2]; inv R1; auto
  end.
Qed.

Lemma vtick_vans_c se d q r d1 d2: vtick_c se d q d1 -> vans_c se d q r d2 -> False.
Proof.
  intros T A. inv T. inv A;
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: cpu_calls _ ?b1 _, X1: tick2 _ _ (ccview _ ?b1 _ _) d1,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: cpu_calls _ ?b2 _, X2: ans2 _ _ (ccview _ ?b2 _ _) _ d2 |- _ =>
      destruct (same_ident_c _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      pose proof (tick_used _ _ _ _ X1) as US;
      first [ apply (read_inj US) in E; subst; exact (tick_ans _ _ _ _ _ _ X1 X2)
            | exact (read_write US _ _ E) ]
  end.
Qed.


Lemma vtick_c_mmio se d q d': vtick_c se d q d' -> mmio_cpu se q.
Proof. intros T; inv T. eapply mmio_cpu_read; eauto. Qed.

Lemma vans_c_mmio se d q r d': vans_c se d q r d' -> mmio_cpu se q.
Proof. intros T; inv T; [eapply mmio_cpu_read | eapply mmio_cpu_write]; eauto. Qed.

Lemma vbusy_c_det se d q r1 r2: vbusy_c se d q r1 -> vbusy_c se d q r2 -> r1 = r2.
Proof.
  intros A1 A2. inv A1. inv A2.
  match goal with P1: cpu_calls _ ?b1 _, P2: cpu_calls _ ?b2 _, B1: vbusy _ _ _ (ccview _ ?b1 _ _) _, B2: vbusy _ _ _ (ccview _ ?b2 _ _) _ |- _ =>
    assert (b1 = b2) by (exact (cpu_calls_inj C _ _ _ P1 P2)); subst; inversion B1; inversion B2; subst end.
  congruence.
Qed.

Lemma vbusy_vans_c se d q r r' d': vbusy_c se d q r -> vans_c se d q r' d' -> False.
Proof.
  intros B A. inv B. inv A;
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: cpu_calls _ ?b1 _, X1: vbusy _ _ _ (ccview _ ?b1 _ _) _,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: cpu_calls _ ?b2 _, X2: ans2 _ _ (ccview _ ?b2 _ _) _ _ |- _ =>
      destruct (same_ident_c _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      pose proof (busy_used _ _ _ _ X1) as US;
      first [ apply (read_inj US) in E; subst; exact (busy_ans _ _ _ _ _ _ X1 X2)
            | exact (read_write US _ _ E) ]
  end.
Qed.

Lemma vbusy_c_mmio se d q r: vbusy_c se d q r -> mmio_cpu se q.
Proof. intros T; inv T. eapply mmio_cpu_read; eauto. Qed.

Theorem nbproduct_c_determinate: determinate nbproduct_c.
Proof.
  pose proof vtick_c_det as TD.
  pose proof vans_c_det as AD.
  pose proof vtick_vans_c as TA.
  intros se. specialize (LDET se). destruct LDET as [D1 D2 D3 D4 D5 D6 D7 D8 D9].
  assert (NS: forall s q t s', at_external (L se) s q -> Step (L se) s t s' -> False).
  { intros s q t s' A B. eapply D4; eauto. }
  constructor; cbn.
  - intros s t1 s1 t2 s2 S1 S2. inv S1; inv S2; try (exfalso; eauto; fail);
    try (match goal with A: at_external _ ?s ?q, B: at_external _ ?s ?q' |- _ =>
           tryif constr_eq A B then fail else (assert (q' = q) by eauto; subst q') end);
    try (exfalso; congruence); try (exfalso; eauto using vbusy_vans_c; fail).
    + match goal with A: Step _ _ _ _, B: Step _ _ _ _ |- _ =>
        tryif constr_eq A B then fail else destruct (D1 _ _ _ _ _ A B) as [M E] end.
      split; auto. intros EQ. rewrite (E EQ). auto.
    + split; [constructor|]. intros _. f_equal. f_equal. eapply TD; eauto.
    + split; [constructor|]. intros _.
      match goal with A: vbusy_c _ _ _ ?r1, B: vbusy_c _ _ _ ?r2 |- _ =>
        tryif constr_eq A B then fail else (assert (r2 = r1) by (eapply vbusy_c_det; eauto); subst r2) end.
      f_equal. f_equal. eauto.
    + split; [constructor|]. intros _.
      match goal with X1: vans_c _ _ _ ?r1 _, X2: vans_c _ _ _ ?r2 _ |- _ =>
        tryif constr_eq X1 X2 then fail else destruct (AD _ _ _ _ _ _ _ X1 X2) as [-> ->] end.
      f_equal. f_equal. eauto.
  - intros s t s' S1. inv S1; cbn; auto. eapply D2; eauto.
  - intros q [[s1 d1] o1] [[s2 d2] o2] [I1 E1] [I2 E2]. cbn [fst snd] in *. subst. inv I1. inv I2. f_equal. f_equal. eauto.
  - intros [[s d] o1] q A t s' S1. cbn [fst] in A. inv A. inv S1; eauto.
    + match goal with N: ~ mmio_cpu _ ?q, B: at_external _ s ?q' |- _ => assert (q' = q) by eauto; subst q'; apply N end.
      eauto using vtick_c_mmio.
    + match goal with N: ~ mmio_cpu _ ?q, B: vbusy_c _ _ ?q' _ |- _ => assert (q' = q) by eauto; subst q'; apply N end.
      eauto using vbusy_c_mmio.
    + match goal with N: ~ mmio_cpu _ ?q, B: vans_c _ _ ?q' _ _ |- _ => assert (q' = q) by eauto; subst q'; apply N end.
      eauto using vans_c_mmio.
  - intros [[s d] o1] q1 q2 A1 A2. cbn [fst] in *. inv A1. inv A2. f_equal. eauto.
  - intros [[s d] o1] r [[s1 d1] o2] [[s2 d2] o3] [A1 E1] [A2 E2]. cbn [fst snd] in *. subst. inv A1. inv A2. f_equal. f_equal. eauto.
  - intros [[s d] o1] r F t s' S1. cbn [fst] in F. inv F. inv S1; eauto. eapply D7; eauto.
  - intros [[s d] o1] r q F A. cbn [fst] in *. inv F. inv A. eauto.
  - intros [[s d] o1] r1 r2 F1 F2. cbn [fst] in *. inv F1. inv F2. f_equal. eauto.
Qed.

End PRODUCT.
End NB.

(** ** The units, through the back end *)

Definition cpu_conv : GS.callconv (li_dev li_c vdev) (li_dev (cpu_li C) vdev) :=
  @GS.mk_callconv (li_dev li_c vdev) (li_dev (cpu_li C) vdev)
    (GS.ccworld (cpu_cc C)) (GS.ccworld_world (cpu_cc C)) (GS.match_senv (cpu_cc C))
    (fun w (q1: query (li_dev li_c vdev)) (q2: query (li_dev (cpu_li C) vdev)) =>
       GS.match_query (cpu_cc C) w (fst q1) (fst q2) /\ drelv (cwj w) (snd q1) (snd q2))
    (fun w (r1: reply (li_dev li_c vdev)) (r2: reply (li_dev (cpu_li C) vdev)) =>
       GS.match_reply (cpu_cc C) w (fst r1) (fst r2) /\ drelv (cwj w) (snd r1) (snd r2))
    (GS.match_senv_public_preserved (cpu_cc C)) (GS.match_senv_valid_for (cpu_cc C)).

Section DEFAULT.

Variable designs: list (kdesign * RTL.function).
Let Hu := units_of designs.

Lemma dev_tick_dv_c wa se1 se2 q1 q2 d d' d2:
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vtick_q Hu se1 d q1 d' -> drelv (cwj wa) d d2 ->
  exists d2', vtick_c (vtick_q Hu) se2 d2 q2 d2' /\ drelv (cwj wa) d' d2'.
Proof.
  intros SE Q SIG T DI. inv T.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1; rename kk into k0 end.
  edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI.
  assert (ESG: sg = mmio_read_sig k0) by (exact (SIG k0 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  edestruct (vtick_inject injp (injpw (cwj wa) _ _ MI) f) as (x2' & VT2 & X');
    [constructor | exact (DI u) | eassumption |].
  exists (vupd d2 u x2'). split.
  - econstructor; eauto. unfold ccview. rewrite ARGS.
    econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
  - intros uu; apply vunit_inject_upd; auto.
Qed.

Lemma dev_answer_dv_c wa se1 se2 q1 q2 r1 d d' d2:
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  vanswer_t Hu se1 d q1 r1 d' -> drelv (cwj wa) d d2 ->
  exists r2 d2' gw', vans_c (vanswer Hu) se2 d2 q2 r2 d2' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv ((cpu_inj C) gw') d' d2' /\ GS.match_reply (cpu_cc C) (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A DI. inv A.
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    exists (cpu_ret C (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) (cpu_qmem C q2) q2), d2, (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_c_read; eauto. unfold ccview. rewrite ARGS.
      econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
    + apply (cpu_acce_refl C).
    + reflexivity.
    + exact DI.
    + rewrite set_get. apply REP; auto. apply typed_as_inject; [exact (vread_inject injp (injpw (cwj wa) _ _ MI) _ _ _ (DI u)) |].
      first [assumption | match goal with X: true = true -> _ |- _ => exact (X eq_refl) end].
  - match goal with S: Genv.find_symbol se1 (mmio_write_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_write_sig k0) by (exact (proj2 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints3 in ARGS. destruct ARGS as (v2 & ARGS & V).
    edestruct (vwrite_inject injp (injpw (cwj wa) _ _ MI) f) as (x2' & VW2 & X');
      [exact (DI u) | exact V | eassumption |].
    exists (cpu_ret C (mmio_write_sig k0) Vundef (cpu_qmem C q2) q2), (vupd d2 u x2'), (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_c_write; eauto. unfold ccview. rewrite ARGS. econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
    + apply (cpu_acce_refl C).
    + reflexivity.
    + intros uu; apply vunit_inject_upd; auto.
    + rewrite set_get. apply REP; constructor.
Qed.


End DEFAULT.

Section FASTDEV.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Variable designs: list (kdesign * RTL.function).
Let Hu := units_of designs.


Lemma dev_tick_fv_c wa se1 se2 q1 q2 d d' d2:
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vtick_qf opts Hu se1 d q1 d' -> drelv (cwj wa) d d2 ->
  exists d2', vtick_c (vtick_qf opts Hu) se2 d2 q2 d2' /\ drelv (cwj wa) d' d2'.
Proof.
  intros SE Q SIG T DI. inv T.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1; rename kk into k0 end.
  edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI.
  assert (ESG: sg = mmio_read_sig k0) by (exact (SIG k0 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  edestruct (vfast_inject injp (injpw (cwj wa) _ _ MI) opts f) as (x2' & VT2 & X');
    [constructor | exact (DI u) | eassumption |].
  exists (vupd d2 u x2'). split.
  - econstructor; eauto. unfold ccview. rewrite ARGS.
    econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
  - intros uu; apply vunit_inject_upd; auto.
Qed.

Lemma dev_answer_fv_c wa se1 se2 q1 q2 r1 d d' d2:
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  vanswer_f opts Hu true se1 d q1 r1 d' -> drelv (cwj wa) d d2 ->
  exists r2 d2' gw', vans_c (vanswer_f opts Hu false) se2 d2 q2 r2 d2' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv ((cpu_inj C) gw') d' d2' /\ GS.match_reply (cpu_cc C) (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A DI. inv A.
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    exists (cpu_ret C (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) (cpu_qmem C q2) q2), d2, (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_c_read; eauto. unfold ccview. rewrite ARGS.
      eapply vanswer_f_read; eauto; [|discriminate | rewrite <- (vready_inject _ _ _ (DI u)); assumption].
      intros I. match goal with R0: _ = _ -> vready _ /\ _ |- _ => destruct (R0 I) as (RD & XP) end.
      split; [rewrite <- (vready_inject _ _ _ (DI u)); auto|].
      rewrite <- (xposted_inject _ _ _ _ _ (DI u)). auto.
    + apply (cpu_acce_refl C).
    + reflexivity.
    + exact DI.
    + rewrite set_get. apply REP; auto. apply typed_as_inject; [exact (vread_inject injp (injpw (cwj wa) _ _ MI) _ _ _ (DI u)) |].
      first [assumption | match goal with X: true = true -> _ |- _ => exact (X eq_refl) end].
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    match goal with X: Mem.storev _ _ _ _ = Some _ |- _ => rename X into ST end.
    match goal with X: xposted _ _ _ = Some _ |- _ => rename X into XP end.
    pose proof Q as Q'.
    edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
    edestruct ((cpu_store C) wa se1 se2 _ q2 _ _ ch (vu_ret (d u)) (vu_ret (d2 u))
                 (vu_regs (d u))#src (vu_regs (d2 u))#src m' SE Q' eq_refl S1 ST
                 (vi_ret _ _ _ (DI u)) (vi_regs _ _ _ (DI u) src))
      as (m2' & gw' & ST2 & AE & AI & WJ & REP).
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    exists (cpu_ret C (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) m2' q2),
           (vupd d2 u (mkvunit st_idle cmd_resume s (vu_ret (d2 u)) (vu_regs (d2 u)))), gw'.
    split; [|split; [|split; [|split]]]; auto.
    + eapply vans_c_read; eauto. unfold ccview. rewrite ARGS.
      eapply vanswer_f_store with (ch := ch) (src := src); eauto; [|discriminate|].
      * rewrite <- (vready_inject _ _ _ (DI u)). auto.
      * rewrite <- (xposted_inject _ _ _ _ _ (DI u)). auto.
    + rewrite WJ. intros uu; apply vunit_inject_upd; auto. destruct (DI u). constructor; cbn; auto.
    + apply REP; auto. apply typed_as_inject; [exact (vread_inject injp (injpw (cwj wa) _ _ MI) _ _ _ (DI u)) |].
      first [assumption | match goal with X: true = true -> _ |- _ => exact (X eq_refl) end].
  - match goal with S: Genv.find_symbol se1 (mmio_write_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_write_sig k0) by (exact (proj2 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints3 in ARGS. destruct ARGS as (v2 & ARGS & V).
    edestruct (vwrite_inject injp (injpw (cwj wa) _ _ MI) f) as (x2' & VW2 & X');
      [exact (DI u) | exact V | eassumption |].
    exists (cpu_ret C (mmio_write_sig k0) Vundef (cpu_qmem C q2) q2), (vupd d2 u x2'), (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_c_write; eauto. unfold ccview. rewrite ARGS. eapply vanswer_f_write; eauto. rewrite <- (vready_inject _ _ _ (DI u)); assumption.
    + apply (cpu_acce_refl C).
    + reflexivity.
    + intros uu; apply vunit_inject_upd; auto.
    + rewrite set_get. apply REP; constructor.
Qed.

End FASTDEV.

(** ** The simulation *)

Lemma vbusy_lift H wa se1 se2 q1 q2 r1 d d2:
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vbusy H se1 d q1 r1 -> drelv (cwj wa) d d2 ->
  exists r2 gw', vbusy_c H se2 d2 q2 r2 /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv ((cpu_inj C) gw') d d2 /\ GS.match_reply (cpu_cc C) (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A DI. inv A.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1 end.
  edestruct (cpu_call C) as (b2 & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
  assert (ESG: sg = mmio_read_sig MK_i64) by (exact (SIG MK_i64 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  exists (cpu_ret C (mmio_read_sig MK_i64) busy_reply (cpu_qmem C q2) q2), (get wa).
  split; [|split; [|split; [|split]]].
  - eapply vbusy_c_intro; eauto. unfold ccview. rewrite ARGS.
    econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
  - apply (cpu_acce_refl C).
  - reflexivity.
  - exact DI.
  - rewrite set_get. apply REP; [constructor | exact I].
Qed.

Section LIFT.

Variables tick1 tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variables ans1 ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable H: int -> option function.
Variable used: Prop.
Hypothesis tick1_used: forall se d q d', tick1 se d q d' -> used.
Hypothesis ans1_used: forall se d q r d', ans1 se d q r d' -> used.

Hypothesis dev_tick: forall wa se1 se2 q1 q2 d d' k,
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  tick1 se1 d q1 d' -> drelv (cwj wa) d k ->
  exists k', vtick_c tick2 se2 k q2 k' /\ drelv (cwj wa) d' k'.
Hypothesis dev_answer: forall wa se1 se2 q1 q2 r1 d d' k,
  GS.match_senv (cpu_cc C) wa se1 se2 ->
  GS.match_query (cpu_cc C) wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  ans1 se1 d q1 r1 d' -> drelv (cwj wa) d k ->
  exists r2 k' gw', vans_c ans2 se2 k q2 r2 k' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv ((cpu_inj C) gw') d' k' /\ GS.match_reply (cpu_cc C) (set wa gw') r1 r2.

Hypothesis busy_used: forall se d q r, vbusy H se d q r -> used.

Variable L1: semantics li_c li_c.
Variable L2: semantics (cpu_li C) (cpu_li C).

Hypothesis ext_nostep: forall se s q t s',
  at_external (L1 se) s q -> Step (L1 se) s t s' -> False.
Hypothesis ext_det: forall se s q q',
  at_external (L1 se) s q -> at_external (L1 se) s q' -> q = q'.
Hypothesis ext_nofinal: forall se s q r,
  at_external (L1 se) s q -> final_state (L1 se) s r -> False.
Hypothesis ext_mmio_sig: forall se s q kk b,
  used -> Genv.valid_for (skel L1) se ->
  at_external (L1 se) s q -> cq_vf q = Vptr b Ptrofs.zero ->
  (Genv.find_symbol se (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
  (Genv.find_symbol se (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk).

Theorem nbc_fsim o0:
  GS.forward_simulation (cpu_cc C) L1 L2 ->
  GS.forward_simulation cpu_conv (nbproduct H tick1 ans1 L1 o0) (nbproduct_c H tick2 ans2 L2 o0).
Proof.
  intros [FS]. destruct FS as [ind ord ms SK LTS WFo]. constructor.
  set (PM := fun se1 se2 wb gw (i: ind) (p1: nbstate L1) (p2: nbstate_c L2) =>
    let '(s1, d, o1) := p1 in let '(s2, k, o2) := p2 in o1 = o2 /\
    ((exists gw', gw *-> gw' /\ ms se1 se2 wb gw' i s1 s2 /\ drelv ((cpu_inj C) gw') d k)
    \/ (exists wa q1 q2, gw *-> get wa /\ at_external (L1 se1) s1 q1 /\ mmio_query se1 q1 /\
          at_external (L2 se2) s2 q2 /\ GS.match_query (cpu_cc C) wa q1 q2 /\
          GS.match_senv (cpu_cc C) wa se1 se2 /\ drelv (cwj wa) d k /\
          forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply (cpu_cc C) (set wa gw2) r1 r2 ->
          after_external (L1 se1) s1 r1 s1' ->
          exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2'))).
  apply GS.Forward_simulation with (fsim_order := ord) (fsim_match_states := PM); auto.
  intros se1 se2 wb Hse VF. specialize (LTS se1 se2 wb Hse VF) as FP.
  (* the external calls of the source, as seen through the back end *)
  assert (EXT: forall gw i s1 s2 q1, ms se1 se2 wb gw i s1 s2 -> at_external (L1 se1) s1 q1 ->
            exists wa q2, at_external (L2 se2) s2 q2 /\ gw *-> get wa /\
            GS.match_query (cpu_cc C) wa q1 q2 /\ GS.match_senv (cpu_cc C) wa se1 se2 /\
            forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply (cpu_cc C) (set wa gw2) r1 r2 ->
            after_external (L1 se1) s1 r1 s1' ->
            exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2').
  { intros gw i s1 s2 q1 M AT.
    destruct (GS.fsim_match_external FP gw i s1 s2 q1 M AT)
      as (wa & q2 & AT2 & ACC & MQ & MS & CONT).
    exists wa, q2. repeat (split; auto).
    intros gw2 r1 r2 s1' ACE MR AFT. eapply CONT; eauto. }
  constructor.
  - (* valid queries *)
    intros [q1 d] [q2 k] [Hq _]. cbn. eapply GS.fsim_match_valid_query; eauto.
  - (* initial states *)
    intros [q1 d] [q2 k] [[s1 d'] o] [Hq R] [INIT EO] Hse'. cbn [fst snd] in *. subst o. inv INIT.
    edestruct (GS.fsim_match_initial_states FP) as (i & s2 & INIT2 & M); eauto.
    exists i, (s2, k, o0). split.
    + split; [constructor; auto | reflexivity].
    + split; [reflexivity|]. left. exists (get wb). split; [reflexivity|]. split; auto.
  - (* final states *)
    intros gw i [[s1 d] o1] [[s2 k] o2] r1 [EO M] F. subst o2. cbn [fst snd] in *. inv F.
    destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
    + edestruct (GS.fsim_match_final_states FP) as (r2 & gw'' & F2 & A1 & A2 & MR); eauto.
      exists (r2, k), gw''. split; [constructor; auto|]. split; auto. split; [etransitivity; eauto|].
      split; [exact MR|]. cbn [snd]. rewrite cwj_set.
      eapply drelv_incr; [eapply (cpu_acci_incr C); eauto | exact R].
    + exfalso. eauto.
  - (* external calls *)
    intros gw i [[s1 d] o1] [[s2 k] o2] qd [EO M] X. subst o2. cbn [fst snd] in *. inv X.
    destruct M as [(gw' & ACC & M & R) | (wa & q1' & q2 & _ & AT & MM & _)].
    + match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        rename A into AT; rename N into NM; rename q into q1 end.
      destruct (GS.fsim_match_external FP gw' i s1 s2 q1 M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
      exists wa, (q2, k). split.
      { constructor; auto. intros MM2. apply NM. eapply cpu_mmio; eauto. }
      split; [etransitivity; eauto|]. split.
      { split; [exact MQ|]. eapply drelv_incr; [eapply (cpu_acci_incr C); eauto | exact R]. }
      split; auto.
      intros [r1 d'] [r2 k'] [[s1' d''] o1'] gw'' ACC' [MR R'] [AFT EO']. cbn [fst snd] in *. subst o1'. inv AFT.
      match goal with A: after_external _ s1 r1 s1' |- _ => rename A into AFT end.
      edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
      exists i', (s2', k', o1). split; [split; [constructor; auto | reflexivity]|].
      split; [reflexivity|]. left. exists gw''. split; [reflexivity|]. split; auto.
      cbn [snd] in R'. rewrite cwj_set in R'. exact R'.
    + exfalso. match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        assert (q = q1') by eauto; subst; auto end.
  - (* steps *)
    intros [[s1 d] o1] t [[s1' d'] o1'] STEP gw i [[s2 k] o2] [EO M]. subst o2. inv STEP.
    + (* a step of the program *)
      match goal with A: Step _ s1 t s1' |- _ => rename A into ST end.
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
      * edestruct (GS.fsim_simulation FP) as (i' & s2' & STEPS & M'); eauto.
        exists i', (s2', k, o1'). split.
        { destruct STEPS as [P | [S O]].
          - left. apply nbc_plus; auto.
          - right. split; auto. apply nbc_star; auto. }
        split; [reflexivity|]. left. exists gw'. auto.
      * exfalso. eauto.
    + (* a clock cycle of a unit *)
      match goal with A: at_external _ s1' ?q, T: tick1 _ _ ?q _ |- _ =>
        rename A into AT; rename T into TK; rename q into q end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk).
      { intros kk b E S. exact (proj1 (ext_mmio_sig se1 s1' _ kk b (tick1_used _ _ _ _ TK) VF AT E) S). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1' s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (dev_tick wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        { eapply drelv_incr; [eapply (cpu_acci_incr C); eauto | exact R]. }
        exists i, (s2, k', tnext o1). split.
        { left. apply plus_one. cbn. eapply nbstep_c_tick; eauto. }
        split; [reflexivity|]. right. exists wa, q, q2. split; [etransitivity; eauto|]. auto 10.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_tick wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        exists i, (s2, k', tnext o1). split.
        { left. apply plus_one. cbn. eapply nbstep_c_tick; eauto. }
        split; [reflexivity|]. right. exists wa, q, q2. auto 10.
    + (* a read of the status of a busy unit *)
      match goal with A: at_external _ s1 ?q, T: vbusy _ _ _ ?q ?r,
                      F: after_external _ s1 ?r s1' |- _ =>
        rename A into AT; rename T into BS; rename F into AFT; rename q into q; rename r into r1 end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk).
      { intros kk b E S. exact (proj1 (ext_mmio_sig se1 s1 q kk b (busy_used _ _ _ _ BS) VF AT E) S). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1 s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (vbusy_lift H wa se1 se2 q q2 r1 d' k) as (r2 & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        { eapply drelv_incr; [eapply (cpu_acci_incr C); eauto | exact R]. }
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k, tless o1). split.
        { left. apply plus_one. cbn. eapply nbstep_c_busy; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|]; etransitivity; [exact ACC2|exact AI2]|]. split; auto.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (vbusy_lift H wa se1 se2 q q2 r1 d' k) as (r2 & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k, tless o1). split.
        { left. apply plus_one. cbn. eapply nbstep_c_busy; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|exact AI2]|]. auto.
    + (* an access to a unit's registers *)
      match goal with A: at_external _ s1 ?q, T: ans1 _ _ ?q ?r _,
                      F: after_external _ s1 ?r s1' |- _ =>
        rename A into AT; rename T into AN; rename F into AFT; rename q into q; rename r into r1 end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
                (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk)).
      { intros kk b E. exact (ext_mmio_sig se1 s1 q kk b (ans1_used _ _ _ _ _ AN) VF AT E). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1 s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (dev_answer wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        { eapply drelv_incr; [eapply (cpu_acci_incr C); eauto | exact R]. }
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k', o1'). split.
        { left. apply plus_one. cbn. eapply nbstep_c_mmio; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|]; etransitivity; [exact ACC2|exact AI2]|]. split; auto.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_answer wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k', o1'). split.
        { left. apply plus_one. cbn. eapply nbstep_c_mmio; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|exact AI2]|]. auto.
Qed.

End LIFT.
(** ** Next to the circuits

    As in [UrsaOpen]. *)

Section OPEN.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Notation H := (units_of designs).
Notation R := (kdev_rel base designs).

(** A clock cycle: in a memory that [base] realizes, that of the netlists. *)
Inductive gtick_c (se: Genv.symtbl) : gdev -> query (cpu_li C) -> gdev -> Prop :=
  | gtick_c_net d k b q d' k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> cpu_calls C b q ->
      realizes base (cpu_qmem C q) ->
      ktick_x base designs se k (ccview C b (mmio_read_sig kk) q) k' ->
      tick2 se d (ccview C b (mmio_read_sig kk) q) d' ->
      gtick_c se (d, k) q (d', k')
  | gtick_c_unplaced d k b q d' k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> cpu_calls C b q ->
      ~ realizes base (cpu_qmem C q) ->
      ktick base designs se k (ccview C b (mmio_read_sig kk) q) k' ->
      tick2 se d (ccview C b (mmio_read_sig kk) q) d' -> R d' k' ->
      gtick_c se (d, k) q (d', k').

Inductive gans_c (se: Genv.symtbl) : gdev -> query (cpu_li C) -> reply (cpu_li C) -> gdev -> Prop :=
  | gans_c_read d k b q v m' d' k' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> cpu_calls C b q ->
      kanswer base designs se k (ccview C b (mmio_read_sig kk) q) (cr v m') k' ->
      ans2 se d (ccview C b (mmio_read_sig kk) q) (cr v m') d' ->
      gans_c se (d, k) q (cpu_ret C (mmio_read_sig kk) v m' q) (d', k')
  | gans_c_write d k b q v m' d' k' kk:
      Genv.find_symbol se (mmio_write_ident kk) = Some b -> cpu_calls C b q ->
      kanswer base designs se k (ccview C b (mmio_write_sig kk) q) (cr v m') k' ->
      ans2 se d (ccview C b (mmio_write_sig kk) q) (cr v m') d' ->
      gans_c se (d, k) q (cpu_ret C (mmio_write_sig kk) v m' q) (d', k').

Inductive gbusy_c (se: Genv.symtbl) : gdev -> query (cpu_li C) -> reply (cpu_li C) -> Prop :=
  | gbusy_c_intro d k b q v m':
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b -> cpu_calls C b q ->
      kbusy designs se k (ccview C b (mmio_read_sig MK_i64) q) (cr v m') ->
      vbusy H se d (ccview C b (mmio_read_sig MK_i64) q) (cr v m') ->
      gbusy_c se (d, k) q (cpu_ret C (mmio_read_sig MK_i64) v m' q).

Variable p: cpu_program C.
Notation L := (cpu_sem C p).

Definition gst_c : Type := (Smallstep.state L * gdev * timing)%type.

Inductive ostep_c (se: Genv.symtbl) : gst_c -> trace -> gst_c -> Prop :=
  | ostep_c_internal s t s' g o: Step (L se) s t s' -> ostep_c se (s, g, o) t (s', g, o)
  | ostep_c_tick s q g g' o:
      at_external (L se) s q -> o O = O -> gtick_c se g q g' -> ostep_c se (s, g, o) E0 (s, g', tnext o)
  | ostep_c_busy s q r s' g (o: timing) n:
      at_external (L se) s q -> o O = Datatypes.S n -> gbusy_c se g q r ->
      after_external (L se) s r s' -> ostep_c se (s, g, o) E0 (s', g, tless o)
  | ostep_c_mmio s q r s' g g' o:
      at_external (L se) s q -> gans_c se g q r g' -> after_external (L se) s r s' ->
      ostep_c se (s, g, o) E0 (s', g', o).

Variable o0: timing.

Definition gopen_c : semantics (li_dev (cpu_li C) gdev) (li_dev (cpu_li C) gdev) :=
  {| skel := skel L;
     state := gst_c;
     activate se :=
       {| genvtype := unit;
          step _ := ostep_c se;
          valid_query (q: query (li_dev (cpu_li C) gdev)) := valid_query (L se) (fst q);
          initial_state (q: query (li_dev (cpu_li C) gdev)) (s: gst_c) :=
            initial_state (L se) (fst q) (fst (fst s)) /\ snd (fst s) = snd q /\ snd s = o0;
          at_external (s: gst_c) (q: query (li_dev (cpu_li C) gdev)) :=
            at_external (L se) (fst (fst s)) (fst q) /\ ~ mmio_cpu se (fst q) /\ snd q = snd (fst s);
          after_external (s: gst_c) (r: reply (li_dev (cpu_li C) gdev)) (s': gst_c) :=
            after_external (L se) (fst (fst s)) (fst r) (fst (fst s')) /\ snd (fst s') = snd r /\ snd s' = snd s;
          final_state (s: gst_c) (r: reply (li_dev (cpu_li C) gdev)) :=
            final_state (L se) (fst (fst s)) (fst r) /\ snd r = snd (fst s);
          globalenv := tt |} |}.

Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).

(** If the program is called, and returned to, in memories whose live
    blocks are apart, and allocates where there is room, then every memory
    is realized, and every cycle is that of the netlists. *)
Theorem open_layout se s t s':
  layout base (cpu_smem C p (fst (fst s))) -> ostep_c se s t s' ->
  placed base (cpu_smem C p (fst (fst s))) (cpu_smem C p (fst (fst s'))) ->
  realizes base (cpu_smem C p (fst (fst s))) /\ layout base (cpu_smem C p (fst (fst s'))).
Proof.
  intros LAY ST PL. split; [apply layout_realizes; exact LAY|]. eapply layout_step; [exact LAY | | exact PL].
  inv ST; cbn [fst].
  - eapply cpu_shrinks; eauto.
  - apply shrinks_refl.
  - match goal with A: at_external _ _ _, B: after_external _ _ _ _, G: gbusy_c _ _ _ _ |- _ =>
      rewrite (cpu_at_mem C _ _ _ _ A), (cpu_after_mem C _ _ _ _ _ B); inversion G; subst; rewrite cpu_ret_mem;
      match goal with D: vbusy _ _ _ _ _ |- _ => inversion D; subst; apply shrinks_refl end end.
  - match goal with A: at_external _ _ _, B: after_external _ _ _ _, G: gans_c _ _ _ _ _ |- _ =>
      rewrite (cpu_at_mem C _ _ _ _ A), (cpu_after_mem C _ _ _ _ _ B); inversion G; subst; rewrite cpu_ret_mem;
      match goal with D: ans2 _ _ _ _ _ |- _ => exact (ans_shrinks _ _ _ _ _ D) end end.
Qed.

Definition cpu_conv_g : GS.callconv (li_dev li_c vdev) (li_dev (cpu_li C) gdev) :=
  @GS.mk_callconv (li_dev li_c vdev) (li_dev (cpu_li C) gdev)
    (GS.ccworld (cpu_cc C)) (GS.ccworld_world (cpu_cc C)) (GS.match_senv (cpu_cc C))
    (fun w (q1: query (li_dev li_c vdev)) (q2: query (li_dev (cpu_li C) gdev)) =>
       GS.match_query (cpu_cc C) w (fst q1) (fst q2) /\ drelv (cwj w) (snd q1) (fst (snd q2)) /\ R (fst (snd q2)) (snd (snd q2)))
    (fun w (r1: reply (li_dev li_c vdev)) (r2: reply (li_dev (cpu_li C) gdev)) =>
       GS.match_reply (cpu_cc C) w (fst r1) (fst r2) /\ drelv (cwj w) (snd r1) (fst (snd r2)) /\ R (fst (snd r2)) (snd (snd r2)))
    (GS.match_senv_public_preserved (cpu_cc C)) (GS.match_senv_valid_for (cpu_cc C)).

Hypothesis tick_ok: forall se d q d' k,
  tick2 se d q d' -> R d k -> realizes base (cq_mem q) ->
  (exists k', ktick_x base designs se k q k') /\ (forall k', ktick_x base designs se k q k' -> R d' k').
Hypothesis tick_any: forall se d q d' k,
  tick2 se d q d' -> R d k -> exists k', ktick base designs se k q k' /\ R d' k'.
Hypothesis ans_ok: forall se d q r d' k,
  ans2 se d q r d' -> R d k -> exists k', kanswer base designs se k q r k' /\ R d' k'.
Hypothesis ans_keeps: forall se d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.

Notation V := (nbproduct_c H tick2 ans2 L o0).

Definition erase_c (s: gst_c) : state V := (fst (fst s), fst (snd (fst s)), snd s).
Definition inv_c (s: gst_c) : Prop := R (fst (snd (fst s))) (snd (snd (fst s))).
Definition eraseq_c (q: query (li_dev (cpu_li C) gdev)) : query (li_dev (cpu_li C) vdev) := (fst q, fst (snd q)).
Definition eraser_c (r: reply (li_dev (cpu_li C) gdev)) : reply (li_dev (cpu_li C) vdev) := (fst r, fst (snd r)).

Lemma ostep_c_values se s t s':
  inv_c s -> ostep_c se s t s' -> nbstep_c H tick2 ans2 L se (erase_c s) t (erase_c s') /\ inv_c s'.
Proof.
  unfold inv_c, erase_c. intros I ST. inv ST; cbn [fst snd] in *.
  - split; [apply nbstep_c_internal; auto | exact I].
  - match goal with T: gtick_c _ _ _ _ |- _ => inv T end; cbn [fst snd] in *;
      (split; [eapply nbstep_c_tick; eauto; econstructor; eauto|]); [|assumption].
    match goal with T: tick2 _ _ _ _, X: ktick_x _ _ _ _ _ _ |- _ => exact (proj2 (tick_ok _ _ _ _ _ T I ltac:(assumption)) _ X) end.
  - match goal with T: gbusy_c _ _ _ _ |- _ => inv T end. cbn [fst snd] in *.
    split; [eapply nbstep_c_busy; eauto; econstructor; eauto | exact I].
  - match goal with T: gans_c _ _ _ _ _ |- _ => inv T end; cbn [fst snd] in *;
      (split; [eapply nbstep_c_mmio; eauto; first [eapply vans_c_read; eauto; fail | eapply vans_c_write; eauto; fail]
              | eapply ans_keeps; eauto]).
Qed.

Lemma ostep_c_follow se s t v: inv_c s -> nbstep_c H tick2 ans2 L se (erase_c s) t v -> exists s', ostep_c se s t s'.
Proof.
  destruct s as [[s [d k]] o]. unfold inv_c, erase_c. cbn [fst snd]. intros I ST. inv ST.
  - eexists. apply ostep_c_internal; eauto.
  - match goal with T: vtick_c _ _ _ _ _ |- _ => inv T end.
    match goal with T: tick2 _ _ (ccview _ _ _ ?q0) _ |- _ => rename T into T0; destruct (classic (realizes base (cpu_qmem C q0))) as [RE|NR] end.
    + destruct (tick_ok _ _ _ _ k T0 I RE) as ((k' & X) & _).
      eexists. eapply ostep_c_tick; eauto. eapply gtick_c_net; eauto.
    + destruct (tick_any _ _ _ _ k T0 I) as (k' & X & I').
      eexists. eapply ostep_c_tick; eauto. eapply gtick_c_unplaced; eauto.
  - match goal with T: vbusy_c _ _ _ _ _ |- _ => inv T end.
    match goal with T: vbusy _ _ _ _ _ |- _ => pose proof (busy_circuits base designs _ _ _ _ _ T I) as KB end.
    eexists. eapply ostep_c_busy; eauto. econstructor; eauto.
  - match goal with T: vans_c _ _ _ _ _ _ |- _ => inv T end;
    match goal with T: ans2 _ _ _ _ _ |- _ => destruct (ans_ok _ _ _ _ _ k T I) as (k' & X & _) end;
    eexists; eapply ostep_c_mmio; eauto; first [eapply gans_c_read; eauto; fail | eapply gans_c_write; eauto; fail].
Qed.

Lemma open_refines_c se:
  refines eraseq_c eraser_c (fun q => R (fst (snd q)) (snd (snd q))) (fun r => R (fst (snd r)) (snd (snd r))) V gopen_c erase_c inv_c se.
Proof.
  constructor.
  - reflexivity.
  - intros [q g] [[s g'] o] I (A & B & X). cbn in *. subst. split; [split; [constructor; auto | reflexivity] | exact I].
  - intros [[s g] o] [r g'] I (A & B). cbn in *. subst. split; [constructor; auto | exact I].
  - intros [[s g] o] [q g'] I (A & N & B). cbn in *. subst. split; [constructor; auto | exact I].
  - intros [[s g] o] [r gr] [[s' g'] o'] I I' (A & B & X). cbn in *. subst. split; [split; [constructor; auto | reflexivity] | exact I'].
  - intros s t s' I ST. exact (ostep_c_values se s t s' I ST).
  - intros [q g] [[s d] o] I [A B]. inv A. exists (s, g, o0). cbn. auto.
  - intros [[s g] o] r I F. inv F. eexists (_, g). cbn. eauto.
  - intros [[s g] o] q I F. inv F. eexists (_, g). cbn. eauto.
  - intros [[s g] o] [r gr] s2 I I' [F _]. inv F. eexists (_, gr, o). cbn. eauto.
  - intros s t s2 I ST. destruct (ostep_c_follow se s t s2 I ST) as (s' & X). exists t, s'. exact X.
Qed.

Lemma open_backward_c {li li'} (c1: GS.callconv li li') (c2: GS.callconv li' (li_dev li_c vdev)) S:
  GS.backward_simulation (c1 @ c2 @ cpu_conv) S V ->
  GS.backward_simulation (c1 @ c2 @ cpu_conv_g) S gopen_c.
Proof.
  refine (refine_backward (c1 @ c2 @ cpu_conv) eraseq_c eraser_c _ _
    (GS.match_query (c1 @ c2 @ cpu_conv_g)) (GS.match_reply (c1 @ c2 @ cpu_conv_g)) _ _
    S V gopen_c erase_c inv_c eq_refl open_refines_c _ _).
  - intros [se [w1 [se' [w2 w3]]]] q1 q3. split.
    + intros (a & A & b & B & X & D & E). exact (conj (ex_intro _ a (conj A (ex_intro _ b (conj B (conj X D))))) E).
    + intros ((a & A & b & B & X & D) & E). exact (ex_intro _ a (conj A (ex_intro _ b (conj B (conj X (conj D E)))))).
  - intros [se [w1 [se' [w2 w3]]]] q1 q3. split.
    + intros (a & A & b & B & X & D & E). exact (conj (ex_intro _ a (conj A (ex_intro _ b (conj B (conj X D))))) E).
    + intros ((a & A & b & B & X & D) & E). exact (ex_intro _ a (conj A (ex_intro _ b (conj B (conj X (conj D E)))))).
Qed.

End OPEN.

(** ** The theorem, for any CPU *)

Lemma ursa_bus_forward_c p asm designs o:
  transf_c_program_hw_w _ (cpu_back C) p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv)
      (reserve_mmio (Clight.semantics1 p1))
      (nbproduct_c (units_of designs) (vtick_q (units_of designs)) (vanswer (units_of designs)) (cpu_sem C asm) o).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv_w _ (cpu_back C) _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & RA & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_wt; eauto. eapply cpu_typed; eauto. }
  exists p1. split; auto.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM. apply nb_fsim; [exact (tick_busy_d (units_of designs))|].
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split (Layer 1) *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved false); eauto.
         - eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_correct_polling; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  eapply (nbc_fsim _ _ _ _ _ (designs <> nil)); auto.
  - apply tick_used_d.
  - apply ans_used_d.
  - apply dev_tick_dv_c.
  - apply dev_answer_dv_c.
  - intros. eapply busy_used_d; eauto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_mmio; eauto.
  - eapply cpu_correct; eauto.
Qed.

Lemma bus_determinate_c p asm designs o:
  transf_c_program_hw_w _ (cpu_back C) p = OK (asm, designs) ->
  determinate (nbproduct_c (units_of designs) (vtick_q (units_of designs)) (vanswer (units_of designs)) (cpu_sem C asm) o).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv_w _ (cpu_back C) _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & X).
  assert (D: designs <> nil -> mmio_decls_ok tp = true).
  { intros NE. eapply ursa_split_mmio; [|exact NE]. decompose [and ex] X. eassumption. }
  apply nbproduct_c_determinate with (used := designs <> nil).
  + apply cpu_det.
  + apply tick_used_d.
  + apply ans_used_d2.
  + intros U k1 k2. exact (decls_read_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_write_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_read_write tp k1 k2 (D U)).
  + apply tick_det_d.
  + apply ans_det_d.
  + apply tick_ans_d.
  + intros. eapply busy_used_d; eauto.
  + intros. eapply busy_ans_d; eauto.
Qed.

Section FASTEND.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

Lemma ursa_fast_bus_forward_c p asm designs o:
  transf_c_program_hw_fast_w _ (cpu_back C) opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv)
      (reserve_mmio (Clight.semantics1 p1))
      (nbproduct_c (units_of designs) (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (cpu_sem C asm) o).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv_w _ (cpu_back C) opts NOMEM _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M5' & M5u & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & p13r & p13s & RA & RR & RS & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_fast_wt; eauto. eapply cpu_typed; eauto. }
  destruct (ursa_split_fast_designs opts p14 tp designs S) as [OKF WF].
  exists p1. split; auto.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs_hw; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM. apply nb_fsim; [exact (tick_busy_f opts (units_of designs))|].
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split with fast units *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved (o_ext opts)); eauto.
         - eapply compose_forward_simulations.
           eapply HWRenameproof.transf_program_correct_reserved; eauto.
           eapply compose_forward_simulations.
           eapply HWSchedproof.transf_program_correct_reserved; eauto.
           eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_fast_correct_polling; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  eapply (nbc_fsim _ _ _ _ _ (designs <> nil)); auto.
  - apply tick_used_f.
  - apply ans_used_f.
  - apply dev_tick_fv_c.
  - apply dev_answer_fv_c.
  - intros. eapply busy_used_d; eauto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_fast_mmio; eauto.
  - eapply cpu_correct; eauto.
Qed.

Lemma bus_determinate_fast_c p asm designs o:
  transf_c_program_hw_fast_w _ (cpu_back C) opts p = OK (asm, designs) ->
  determinate (nbproduct_c (units_of designs) (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (cpu_sem C asm) o).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv_w _ (cpu_back C) opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & X).
  assert (D: designs <> nil -> mmio_decls_ok tp = true).
  { intros NE. eapply (ursa_split_fast_mmio opts); [|exact NE]. decompose [and ex] X. eassumption. }
  apply nbproduct_c_determinate with (used := designs <> nil).
  + apply cpu_det.
  + apply tick_used_f.
  + apply ans_used_f.
  + intros U k1 k2. exact (decls_read_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_write_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_read_write tp k1 k2 (D U)).
  + apply tick_det_f; auto.
  + apply ans_det_f.
  + apply tick_ans_f.
  + intros. eapply busy_used_d; eauto.
  + intros. eapply busy_ans_f; eauto.
Qed.

End FASTEND.

Theorem ursa_open_cpu fast p asm designs:
  proved fast -> compile_with _ (cpu_back C) fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base o, let H := units_of designs in
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv_g base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (gopen_c base designs (spec_tick fast H) (spec_answer fast H) asm o).
Proof.
  destruct fast as [opts|]; intros P T; cbn [proved compile_with] in P, T; cbn [spec_tick spec_answer].
  - destruct P as [NM NF]. destruct (ursa_fast_bus_forward_c opts NM NF p asm designs (fun _ => O) T) as (p1 & P1 & _).
    exists p1. split; [exact P1|]. intros base o.
    destruct (ursa_fast_bus_forward_c opts NM NF p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-.
    destruct (transf_c_program_hw_fast_inv_w _ (cpu_back C) opts NM _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
    apply open_backward_c.
    + intros. eapply tick_ok_f; eauto.
    + intros. eapply tick_sim_f; eauto.
    + intros. eapply answer_sim_f; eauto.
    + intros. eapply ans_keeps_f; eauto.
    + apply GS.forward_to_backward_simulation; [exact F | | exact (bus_determinate_fast_c opts NM p asm designs o T)].
      apply reserve_receptive. apply Clight.semantics_receptive.
  - destruct (ursa_bus_forward_c p asm designs (fun _ => O) T) as (p1 & P1 & _).
    exists p1. split; [exact P1|]. intros base o.
    destruct (ursa_bus_forward_c p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-.
    destruct (transf_c_program_hw_inv_w _ (cpu_back C) _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
    apply open_backward_c.
    + intros. eapply tick_ok_d; eauto.
    + intros. eapply tick_sim; eauto.
    + intros. eapply answer_sim; eauto.
    + intros. eapply ans_keeps_d; eauto.
    + apply GS.forward_to_backward_simulation; [exact F | | exact (bus_determinate_c p asm designs o T)].
      apply reserve_receptive. apply Clight.semantics_receptive.
Qed.

End CPU.

(** ** The CPU that CompCert is configured for is an instance *)

Definition configured : cpu.
Proof.
  refine {| cpu_li := Asm.li_asm;
            cpu_program := Asm.program;
            cpu_sem := Asm.semantics;
            cpu_calls b (q: query Asm.li_asm) := fst q Asm.PC = Vptr b Ptrofs.zero;
            cpu_qmem (q: query Asm.li_asm) := snd q;
            cpu_args sg (q: query Asm.li_asm) := asm_args sg (fst q) (snd q);
            cpu_ret sg v m (q: query Asm.li_asm) := (asm_ret sg v (fst q), m) : reply Asm.li_asm;
            cpu_back := transf_rtl_backend;
            cpu_cc := cc_compcert;
            cpu_correct := backend_gs;
            cpu_typed := transf_rtl_backend_wt;
            cpu_det := Asm.semantics_determinate;
            cpu_inj := gw_j;
            cpu_acci_incr := gw_acci_incr;
            cpu_acce_refl := gw_acce_refl;
            cpu_smem p (s: state (Asm.semantics p)) := asm_mem (snd s);
            cpu_rmem (r: reply Asm.li_asm) := snd r;
            cpu_at_mem p se := at_mem p se;
            cpu_after_mem p se := after_mem p se |}.
  - intros b1 b2 q A B. congruence.
  - intros wa se1 se2 q1 q2 id b1 S Q V F.
    destruct (cc_compcert_call _ _ _ _ _ _ _ S Q V F) as (b2 & rs2 & m2 & -> & X). exists b2. exact X.
  - intros wa se1 se2 q1 [rs m] id b2 S Q [kk [-> | ->]] F P; eapply cc_compcert_mmio_reflect; eauto;
      [eapply mmio_asm_read | eapply mmio_asm_write]; eauto.
  - intros wa se1 se2 q1 [rs2 m2] id b1 ch a1 a2 v1 v2 m1' S Q V F ST I1 I2.
    exact (cc_compcert_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ S Q V F ST I1 I2).
  - reflexivity.
  - intros p se [n s] t [n' s'] [ST _]. eapply asm_step_shrinks; exact ST.
Defined.

(** The compiler is the one with this back end ([compile_with_compile]),
    so this is [UrsaOpen.ursa_open_backward] again. *)
Corollary ursa_open_configured fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base o, let H := units_of designs in
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv_g configured base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (gopen_c configured base designs (spec_tick fast H) (spec_answer fast H) asm o).
Proof. intros P T. rewrite <- compile_with_compile in T. exact (ursa_open_cpu configured fast p asm designs P T). Qed.
