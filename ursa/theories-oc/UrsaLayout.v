(** * Ursa Major: where the memory blocks are

    The circuits compute on addresses.  Their cycles are specified in the
    memories that the placement [base] of blocks at addresses realizes
    ([UrsaCircuit.realizes]): valid pointers are not null, do not wrap
    around, and are distinct in distinct blocks.  This was assumed of all
    the memories of a run.  Here it follows from what an allocator does:

    - [layout_realizes]: it holds if the live blocks are apart.
    - [whole_run_realizes]: it holds of every memory of a run of the
      compiled whole program, if it holds at the start and every new
      block is placed apart from the live ones ([placed]).  No other step
      matters: stores, frees, clock cycles and answers of the units, and
      library functions only shrink the blocks that exist.
    - [placed_alloc]: a stack frame (or any single allocation) is well
      placed if its bytes are not those of a live block.
    - [enough_addresses]: such a placement exists for every finite run
      whose blocks have fewer than 2^64 bytes in total, even without
      using an address twice. *)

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

Section LAYOUT.

Variable base: Values.block -> Z.

(** ** Live blocks are apart *)

(** [Max] permissions, that no step gives back to a block. *)
Definition live (m: mem) (b: Values.block) (o: Z) : Prop := Mem.perm m b o Max Nonempty.

Record layout (m: mem) : Prop := {
  lay_range: forall b o, live m b o -> 0 < base b + o /\ base b + o + 1 < M64;
  lay_apart: forall b1 o1 b2 o2, b1 <> b2 -> live m b1 o1 -> live m b2 o2 -> base b1 + o1 <> base b2 + o2
}.

Lemma valid_live m b o: Mem.valid_pointer m b o = true -> live m b o.
Proof. intros V. apply Mem.valid_pointer_nonempty_perm in V. red. eapply Mem.perm_cur_max; eauto. Qed.

Theorem layout_realizes m: layout m -> realizes base m.
Proof.
  intros [R A]. constructor.
  - intros b o V. apply orb_true_iff in V. destruct V as [V|V]; apply valid_live, R in V; lia.
  - intros b1 o1 b2 o2 NE V1 V2. apply A; auto using valid_live.
Qed.

(** The blocks of [m'] that are not in [m] are placed apart from what is
    live in [m']. *)
Record placed (m m': mem) : Prop := {
  pl_range: forall b o, ~ Mem.valid_block m b -> live m' b o -> 0 < base b + o /\ base b + o + 1 < M64;
  pl_apart: forall b1 o1 b2 o2, ~ Mem.valid_block m b1 -> b1 <> b2 -> live m' b1 o1 -> live m' b2 o2 ->
    base b1 + o1 <> base b2 + o2
}.

(** ** Existing blocks only shrink *)

Definition shrinks (m m': mem) : Prop :=
  Mem.sup_include (Mem.support m) (Mem.support m') /\
  forall b o, Mem.valid_block m b -> live m' b o -> live m b o.

Lemma layout_step m m': layout m -> shrinks m m' -> placed m m' -> layout m'.
Proof.
  intros [R A] [_ S] [PR PA]. constructor.
  - intros b o LV. destruct (Mem.sup_dec b (Mem.support m)) as [V|V]; [apply R, S; auto | apply PR; auto].
  - intros b1 o1 b2 o2 NE L1 L2.
    destruct (Mem.sup_dec b1 (Mem.support m)) as [V1|V1]; [|apply PA; auto].
    destruct (Mem.sup_dec b2 (Mem.support m)) as [V2|V2]; [apply A; auto|].
    intros E. symmetry in E. revert E. apply PA; auto.
Qed.

Lemma placed_alloc m lo hi m' b:
  Mem.alloc m lo hi = (m', b) -> 0 < base b + lo -> base b + hi < M64 ->
  (forall b2 o2, live m b2 o2 -> ~ (base b + lo <= base b2 + o2 < base b + hi)) ->
  placed m m'.
Proof.
  intros AL LO HI APART.
  assert (NEW: forall b1, ~ Mem.valid_block m b1 -> forall o, live m' b1 o -> b1 = b /\ lo <= o < hi).
  { intros b1 NV o L. generalize (Mem.perm_alloc_inv _ _ _ _ _ AL _ _ _ _ L). destruct (eq_block b1 b); auto.
    intros P. destruct NV. eapply Mem.perm_valid_block; eauto. }
  constructor.
  - intros b1 o NV L. destruct (NEW _ NV _ L) as [-> ?]. lia.
  - intros b1 o1 b2 o2 NV NE L1 L2. destruct (NEW _ NV _ L1) as [-> ?].
    generalize (Mem.perm_alloc_inv _ _ _ _ _ AL _ _ _ _ L2). destruct (eq_block b2 b); [congruence|].
    intros P. specialize (APART _ _ P). lia.
Qed.

End LAYOUT.

Lemma shrinks_refl m: shrinks m m.
Proof. split; auto. Qed.

Lemma shrinks_trans m1 m2 m3: shrinks m1 m2 -> shrinks m2 m3 -> shrinks m1 m3.
Proof. intros [S1 P1] [S2 P2]. split; [eauto|]. intros b o V L. apply P1; auto. apply P2; auto. apply S1. exact V. Qed.

Lemma shrinks_alloc m lo hi m' b: Mem.alloc m lo hi = (m', b) -> shrinks m m'.
Proof.
  intros AL. split.
  - rewrite (Mem.support_alloc _ _ _ _ _ AL). eauto with mem.
  - intros b' o V L. eapply Mem.perm_alloc_4; eauto. intros ->. eapply Mem.fresh_block_alloc; eauto.
Qed.

Lemma shrinks_store ch m b o v m': Mem.store ch m b o v = Some m' -> shrinks m m'.
Proof.
  intros ST. split.
  - rewrite (Mem.support_store _ _ _ _ _ _ ST). auto.
  - intros b' o' _ L. eapply Mem.perm_store_2; eauto.
Qed.

Lemma shrinks_storev ch m a v m': Mem.storev ch m a v = Some m' -> shrinks m m'.
Proof. destruct a; try discriminate. intros ST. apply Mem.storev_store in ST. eapply shrinks_store; eauto. Qed.

Lemma shrinks_free m b lo hi m': Mem.free m b lo hi = Some m' -> shrinks m m'.
Proof.
  intros FR. split.
  - rewrite (Mem.support_free _ _ _ _ _ FR). auto.
  - intros b' o' _ L. eapply Mem.perm_free_3; eauto.
Qed.

Lemma shrinks_external ef se args m t v m': external_call ef se args m t v m' -> shrinks m m'.
Proof.
  intros E. split; [eapply external_call_support; eauto|].
  intros b o V L. eapply external_call_max_perm; eauto.
Qed.

(** ** The steps of the compiled program *)

Lemma exec_instr_shrinks sup0 ge f i rs m rs' m' b:
  Asm.exec_instr sup0 ge f i rs m = Asm.Next' rs' m' b -> shrinks m m'.
Proof.
  assert (L: forall ch a r, Asm.exec_load ge ch m a rs r = Asm.Next' rs' m' b -> shrinks m m').
  { intros ch a r. unfold Asm.exec_load. destruct Mem.loadv; [|discriminate]. intros E; inv E. apply shrinks_refl. }
  assert (S: forall ch a r d, Asm.exec_store ge ch m a rs r d = Asm.Next' rs' m' b -> shrinks m m').
  { intros ch a r d. unfold Asm.exec_store. destruct Mem.storev eqn:ST; [|discriminate]. intros E; inv E.
    eapply shrinks_storev; eauto. }
  assert (G: forall l rs0, Asm.goto_label f l rs0 m = Asm.Next' rs' m' b -> shrinks m m').
  { intros l rs0. unfold Asm.goto_label. destruct Asm.label_pos; [|discriminate]. destruct (rs0 Asm.PC); try discriminate.
    intros E; inv E. apply shrinks_refl. }
  destruct i; cbn [Asm.exec_instr];
    try (first [apply L | apply S | apply G]; fail);
    try (intros E; inv E; apply shrinks_refl; fail);
    try discriminate.
  all: try (repeat match goal with |- match ?x with _ => _ end = _ -> _ => destruct x end;
            first [ apply G | intros E; inv E; apply shrinks_refl | discriminate ]; fail).
  - destruct (Mem.alloc m 0 sz) as [m1 stk] eqn:AL.
    destruct (Mem.storev _ m1 _ _) as [m2|] eqn:S1; [|discriminate].
    destruct (Mem.storev _ m2 _ _) as [m3|] eqn:S2; [|discriminate].
    intros E; inv E. eapply shrinks_trans; [eapply shrinks_alloc; eauto|].
    eapply shrinks_trans; eapply shrinks_storev; eauto.
  - destruct Mem.loadv; [|discriminate]. destruct Mem.loadv; [|discriminate].
    destruct (rs _); try discriminate. destruct Asm.free' eqn:FR; [|discriminate].
    intros E; inv E. unfold Asm.free' in FR. destruct zlt.
    + eapply shrinks_free; eauto.
    + inv FR. apply shrinks_refl.
Qed.

Definition asm_mem (s: Asm.state) : mem := match s with Asm.State _ m _ => m end.

Lemma asm_step_shrinks sup0 ge s t s': Asm.step sup0 ge s t s' -> shrinks (asm_mem s) (asm_mem s').
Proof.
  intros ST. inv ST; cbn [asm_mem].
  - eapply exec_instr_shrinks; eauto.
  - eapply shrinks_external; eauto.
  - eapply shrinks_external; eauto.
Qed.

(** ** Runs of the compiled whole program *)

Section RUN.

Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).

Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.

Let L := vproduct_asm tick2 ans2 (Asm.semantics asm).
Let W := compiled_whole lib p1 L.

(** The memory of a state. *)
Definition whole_mem (s: Closed.state W) : mem := asm_mem (snd (fst s)).

Lemma after_mem se s r s': Smallstep.after_external (Asm.semantics asm se) s r s' -> asm_mem (snd s') = snd r.
Proof. destruct s as [n s], s' as [n' s']. intros [A _]. inv A. reflexivity. Qed.

Lemma at_mem se s q: Smallstep.at_external (Asm.semantics asm se) s q -> asm_mem (snd s) = snd q.
Proof. destruct s as [n s]. intros A. inv A. reflexivity. Qed.

Lemma whole_step_shrinks s t s':
  Closed.step W (Closed.globalenv W) s t s' -> shrinks (whole_mem s) (whole_mem s').
Proof.
  unfold whole_mem. destruct s as [s d], s' as [s' d']. cbn [fst]. intros ST.
  inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inversion ST1; subst.
    + match goal with H: Smallstep.step _ _ _ _ _ |- _ => destruct s as [n a], s' as [n' a']; destruct H as [H _];
        cbn [snd]; eapply asm_step_shrinks; exact H end.
    + apply shrinks_refl.
    + match goal with A: Smallstep.at_external _ _ _, B: Smallstep.after_external _ _ _ _, C: vans_asm _ _ _ _ _ _ |- _ =>
        rewrite (at_mem _ _ _ A), (after_mem _ _ _ _ B); inversion C; subst; cbn [snd];
        match goal with D: ans2 _ _ _ _ _ |- _ => exact (ans_shrinks _ _ _ _ _ D) end end.
  - inversion AT as [s0 d0 q0 A0 NM]; subst. inversion AF as [s0 d1 r0 d2 s1 B0]; subst.
    rewrite (at_mem _ _ _ A0), (after_mem _ _ _ _ B0).
    inversion EN as [q1 d3 t1 r1 E1]; subst. inversion E1; subst. cbn [snd]. eapply shrinks_external; eauto.
Qed.

(** The placement of a run: every step places the blocks that it adds
    apart from the live ones. *)
Variable base: Values.block -> Z.

Inductive placed_run : Closed.state W -> trace -> Closed.state W -> Prop :=
  | placed_nil s: placed_run s E0 s
  | placed_cons s1 t1 s2 t2 s3:
      Closed.step W (Closed.globalenv W) s1 t1 s2 -> placed base (whole_mem s1) (whole_mem s2) ->
      placed_run s2 t2 s3 -> placed_run s1 (t1 ** t2) s3.

Lemma placed_run_layout s t s': placed_run s t s' -> layout base (whole_mem s) -> layout base (whole_mem s').
Proof.
  induction 1 as [|s1 t1 s2 t2 s3 ST PL _ IH]; auto. intros LAY. apply IH.
  eapply layout_step; eauto. eapply whole_step_shrinks; eauto.
Qed.

Theorem whole_run_realizes s t s':
  placed_run s t s' -> layout base (whole_mem s) -> realizes base (whole_mem s').
Proof. intros R LAY. apply layout_realizes. eapply placed_run_layout; eauto. Qed.

End RUN.

(** Both kinds of units. *)
Lemma vanswer_shrinks H se d q r d': vanswer H se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Proof. intros A. inv A; apply shrinks_refl. Qed.

Lemma vanswer_f_shrinks opts H ty se d q r d': vanswer_f opts H ty se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Proof. intros A. inv A; try apply shrinks_refl. eapply shrinks_storev; eauto. Qed.

(** ** There are such placements *)

Section EXISTS.

Variables lo hi: Values.block -> Z.

Definition size (b: Values.block) : Z := Z.max 0 (hi b - lo b).
Fixpoint total (bs: list Values.block) : Z :=
  match bs with nil => 0 | b :: bs => size b + total bs end.

(** Blocks one after the other, from address 1. *)
Fixpoint place (bs: list Values.block) (a: Z) (b: Values.block) : Z :=
  match bs with
  | nil => 0
  | b' :: bs => if eq_block b b' then a - lo b else place bs (a + size b') b
  end.

Lemma total_pos bs: 0 <= total bs.
Proof. induction bs; cbn; unfold size; lia. Qed.

Lemma place_range bs: forall a b o, In b bs -> lo b <= o < hi b -> a <= place bs a b + o < a + total bs.
Proof.
  induction bs as [|b' bs IH]; intros a b o IN R; [contradiction|]. cbn [place total].
  pose proof (total_pos bs). destruct (eq_block b b') as [->|NE].
  - unfold size. lia.
  - destruct IN as [->|IN]; [congruence|]. specialize (IH (a + size b') b o IN R). unfold size in *. lia.
Qed.

Lemma place_apart bs: forall a b1 o1 b2 o2,
  In b1 bs -> In b2 bs -> b1 <> b2 -> lo b1 <= o1 < hi b1 -> lo b2 <= o2 < hi b2 ->
  place bs a b1 + o1 <> place bs a b2 + o2.
Proof.
  induction bs as [|b' bs IH]; intros a b1 o1 b2 o2 I1 I2 NE R1 R2; [contradiction|]. cbn [place].
  destruct (eq_block b1 b') as [E1|N1]; destruct (eq_block b2 b') as [E2|N2]; try congruence.
  - destruct I2 as [->|I2]; [congruence|]. pose proof (place_range bs (a + size b') b2 o2 I2 R2).
    subst b'. unfold size in *. lia.
  - destruct I1 as [->|I1]; [congruence|]. pose proof (place_range bs (a + size b') b1 o1 I1 R1).
    subst b'. unfold size in *. lia.
  - destruct I1 as [->|I1]; [congruence|]. destruct I2 as [->|I2]; [congruence|]. apply IH; auto.
Qed.

(** One placement for all the memories whose live bytes are within the
    bounds of the blocks [bs]: the memories of a finite run. *)
Theorem enough_addresses bs:
  total bs + 1 < M64 ->
  exists base, forall m,
    (forall b o, live m b o -> In b bs /\ lo b <= o < hi b) -> layout base m /\ realizes base m.
Proof.
  intros T. exists (place bs 1). intros m B.
  assert (LAY: layout (place bs 1) m).
  { constructor.
    - intros b o LV. destruct (B _ _ LV) as [I R]. pose proof (place_range bs 1 b o I R). lia.
    - intros b1 o1 b2 o2 NE L1 L2. destruct (B _ _ L1), (B _ _ L2). apply place_apart; auto. }
  split; [exact LAY | apply layout_realizes; exact LAY].
Qed.

End EXISTS.
