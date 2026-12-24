(** * Ursa Major: addresses for the blocks of a run

    [base] gives each memory block of CompCert an address.  CompCert never
    uses a block twice: each call has a new one for its stack frame.  A real
    machine uses the addresses of a frame again when the function has
    returned, and [layout] and [placed] allow that: only blocks that can be
    accessed now have to be apart.  So [base] is what the linker says for the
    global variables, and for a stack frame the stack pointer after it was
    allocated (what [malloc] returned, for a block of the heap): a function of
    the block, as no block gets a second address.

    [room_in_use]: for the memories of a run, finite or infinite, there is
    such a [base] if at any time at most [n] blocks are in use, each of at
    most [K] bytes, and [n * K] is less than 2^64, however many blocks the
    whole run allocates and in whatever order it frees them.  With
    [n = 2^31] and [K = 2^32]: two thousand million blocks of up to 4 GB.
    ([UrsaLayout.enough_addresses] has the sum over the whole run.)

    [circuits_have_room_in_use]: so there is an address map with which the
    circuits can do the whole run.  [board_has_room]: and with which the
    board never stops for want of room, if the run is given: that the memories
    that it goes through are the same for all address maps is assumed there,
    and not proved. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Clight RTL Asm.
Require Import KIR HWStub HWFast UrsaCompiler UrsaDevice UrsaSplitproof UrsaCircuit UrsaLayer2 UrsaLayer3 UrsaKAsm.
Require Import UrsaFrontOC UrsaBackOC UrsaFastEnd UrsaFastLift UrsaValues UrsaSplitFastproof UrsaLayout UrsaBus UrsaBusAsm UrsaBusWhole UrsaClosed UrsaCircuitsWhole UrsaRuns UrsaClock.
Require Import ClosedSmallstep ClosedBehaviors UrsaFromC UrsaTheorem UrsaMain UrsaWords UrsaBoard.
From Stdlib Require Import Classical ClassicalEpsilon.

Local Open Scope Z_scope.

(** ** Slots of the same size *)

Section SLOTS.

Variable n: nat.
Variable K: Z.
(** The first offset of a block (0, but for those of [malloc], which have a
    header before it). *)
Variable lo: Values.block -> Z.

(** At most [n] blocks are in use, each of at most [K] bytes. *)
Definition fits (m: mem) : Prop :=
  exists bs, (length bs <= n)%nat /\ forall b o, live m b o -> In b bs /\ lo b <= o < lo b + K.

Definition used (m: mem) (b: Values.block) : Prop := exists o, live m b o.

(** [s] gives the blocks in use a slot each. *)
Definition slots (m: mem) (s: Values.block -> nat) : Prop :=
  (forall b, used m b -> (s b < n)%nat) /\ forall b1 b2, used m b1 -> used m b2 -> s b1 = s b2 -> b1 = b2.

Definition at_slot (s: Values.block -> nat) (b: Values.block) : Z := 1 + K * Z.of_nat (s b) - lo b.

Lemma slots_layout m s: Z.of_nat n * K + 1 < M64 -> fits m -> slots m s -> layout (at_slot s) m.
Proof.
  intros T (bs & _ & B) [S1 S2]. constructor.
  - intros b o L. pose proof (proj2 (B _ _ L)). pose proof (S1 b (ex_intro _ _ L)). unfold at_slot. nia.
  - intros b1 o1 b2 o2 NE L1 L2 E. pose proof (proj2 (B _ _ L1)). pose proof (proj2 (B _ _ L2)). apply NE, S2; [exists o1; auto | exists o2; auto|].
    unfold at_slot in E. nia.
Qed.

(** There is a free one. *)
Lemma free_slot (l: list nat): (length l < n)%nat -> exists k, (k < n)%nat /\ ~ In k l.
Proof.
  intros L. apply NNPP. intros N.
  assert (I: incl (seq 0 n) l).
  { intros k IN. apply in_seq in IN. apply NNPP. intros X. apply N. exists k. split; [lia | exact X]. }
  pose proof (NoDup_incl_length (seq_NoDup n 0) I) as X. rewrite length_seq in X. lia.
Qed.

Lemma assign (old: list Values.block) s: forall new,
  NoDup (new ++ old) -> (length (new ++ old) <= n)%nat -> (forall b, In b old -> (s b < n)%nat) -> (forall b1 b2, In b1 old -> In b2 old -> s b1 = s b2 -> b1 = b2) ->
  exists s', (forall b, ~ In b new -> s' b = s b) /\ (forall b, In b (new ++ old) -> (s' b < n)%nat) /\
    forall b1 b2, In b1 (new ++ old) -> In b2 (new ++ old) -> s' b1 = s' b2 -> b1 = b2.
Proof.
  induction new as [|b new IH]; intros ND LE S1 S2; [exists s; auto|]. cbn [app length] in *. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct (IH ND ltac:(lia) S1 S2) as (s1 & A & B & C).
  destruct (free_slot (List.map s1 (new ++ old))) as (k & KN & KF); [rewrite length_map; lia|].
  exists (fun x => if eq_block x b then k else s1 x). split; [|split].
  - intros x N. destruct (eq_block x b) as [->|]; [destruct N; left; reflexivity|]. apply A. intros I. apply N. right. exact I.
  - intros x [<-|I]; [rewrite dec_eq_true; exact KN|]. destruct (eq_block x b); auto.
  - assert (NK: forall x, In x (new ++ old) -> s1 x <> k) by (intros x I E; apply KF; rewrite <- E; apply in_map; exact I).
    intros x1 x2 I1 I2 E. destruct (eq_block x1 b) as [->|N1], (eq_block x2 b) as [->|N2]; auto.
    + destruct I2 as [|I2]; [auto|]. destruct (NK x2 I2). auto.
    + destruct I1 as [|I1]; [auto|]. destruct (NK x1 I1). auto.
    + destruct I1 as [|I1]; [congruence|]. destruct I2 as [|I2]; [congruence|]. auto.
Qed.

Lemma split_list {A} (Q: A -> Prop) (l: list A): NoDup l ->
  exists l1 l2, NoDup (l1 ++ l2) /\ (length (l1 ++ l2) <= length l)%nat /\ (forall x, In x (l1 ++ l2) <-> In x l) /\ (forall x, In x l1 -> ~ Q x) /\ (forall x, In x l2 -> Q x).
Proof.
  intros ND0. induction ND0 as [|x l NI ND (l1 & l2 & N & LE & I & Q1 & Q2)].
  { exists (@nil A), (@nil A). split; [exact (NoDup_nil A)|]. cbn. split; [lia | tauto]. }
  destruct (classic (Q x)) as [Y|Y].
  - exists l1, (x :: l2). split; [apply NoDup_Add with (a := x) (l := l1 ++ l2); [apply Add_app | split; [exact N | rewrite I; exact NI]]|].
    split; [rewrite length_app in *; cbn; lia|]. split; [intros z; specialize (I z); rewrite in_app_iff in *; cbn; tauto|]. split; [exact Q1|].
    intros z [<-|Z]; auto.
  - exists (x :: l1), l2. cbn. split; [constructor; [rewrite I; exact NI | exact N]|]. split; [lia|]. split; [intros z; specialize (I z); tauto|].
    split; [|exact Q2]. intros z [<-|Z]; auto.
Qed.

(** The next memory: the blocks that were there, [V], stay where they are. *)
Lemma slots_next m (V: Values.block -> Prop) s: fits m -> (forall b, V b -> used m b -> (s b < n)%nat) ->
  (forall b1 b2, V b1 -> V b2 -> used m b1 -> used m b2 -> s b1 = s b2 -> b1 = b2) ->
  exists s', slots m s' /\ forall b, V b -> s' b = s b.
Proof.
  intros (bs & LE & B) S1 S2.
  destruct (split_list (used m) (nodup eq_block bs) (NoDup_nodup _ _)) as (dead & bs1 & ND1 & LE1 & I1 & NU & U1).
  destruct (split_list V bs1 (NoDup_app_remove_l _ _ ND1)) as (new & old & ND & LE2 & I2 & NV & OV).
  pose proof (NoDup_incl_length (NoDup_nodup eq_block bs) (fun x H => proj1 (nodup_In eq_block bs x) H)) as LN. rewrite length_app in LE1.
  assert (OU: forall b, In b old -> used m b) by (intros b I; apply U1, I2, in_app_iff; auto).
  destruct (assign old s new ND) as (s' & A & C & D); [exact (Nat.le_trans _ _ _ LE2 (Nat.le_trans _ _ _ (Nat.le_trans _ _ _ (Nat.le_add_l _ _) LE1) (Nat.le_trans _ _ _ LN LE))) | auto | auto |].
  assert (IN: forall b, used m b -> In b (new ++ old)).
  { intros b US. apply I2. pose proof US as (o & L). destruct (in_app_or _ _ _ (proj2 (I1 b) (proj2 (nodup_In eq_block bs b) (proj1 (B _ _ L))))) as [X|X]; [destruct (NU b X US) | exact X]. }
  exists s'. split; [split; auto|]. intros b VB. apply A. intros X. exact (NV _ X VB).
Qed.

(** ** The memories of a run *)

Variable ms: nat -> mem.
(** No step makes an old block bigger ([nstep_shrinks]). *)
Hypothesis STEPS: forall i, shrinks (ms i) (ms (S i)).
Hypothesis FITS: forall i, fits (ms i).

Lemma slots_first: exists s, slots (ms O) s.
Proof.
  destruct (slots_next (ms O) (fun _ => False) (fun _ => O) (FITS O)) as (s & X & _); [contradiction | contradiction | eauto].
Qed.

Lemma slots_step i s: slots (ms i) s -> exists s', slots (ms (S i)) s' /\ forall b, Mem.valid_block (ms i) b -> s' b = s b.
Proof.
  intros [S1 S2]. assert (OL: forall b, Mem.valid_block (ms i) b -> used (ms (S i)) b -> used (ms i) b).
  { intros b V (o & L). exists o. exact (proj2 (STEPS i) b o V L). }
  apply slots_next; [apply FITS | auto | auto].
Qed.

Definition slot_seq : forall i, { s | slots (ms i) s } :=
  fix f i := match i with
             | O => constructive_indefinite_description _ slots_first
             | S i => let (s, H) := f i in let (s', H') := constructive_indefinite_description _ (slots_step i s H) in exist _ s' (proj1 H')
             end.

Lemma slot_seq_next i b: Mem.valid_block (ms i) b -> proj1_sig (slot_seq (S i)) b = proj1_sig (slot_seq i) b.
Proof.
  intros V. cbn [slot_seq]. destruct (slot_seq i) as [s H]. destruct (constructive_indefinite_description _ _) as [s' H']. cbn. exact (proj2 H' b V).
Qed.

Lemma slot_seq_later i j b: (i <= j)%nat -> Mem.valid_block (ms i) b -> Mem.valid_block (ms j) b /\ proj1_sig (slot_seq j) b = proj1_sig (slot_seq i) b.
Proof.
  intros LE V. induction LE as [|j LE [V2 E]]; [auto|]. split; [exact (proj1 (STEPS j) _ V2)|]. rewrite (slot_seq_next j b V2). exact E.
Qed.

Definition slot_of (b: Values.block) : nat :=
  match excluded_middle_informative (exists i, Mem.valid_block (ms i) b) with
  | left H => proj1_sig (slot_seq (proj1_sig (constructive_indefinite_description _ H))) b
  | right _ => O
  end.

Lemma slot_of_at i b: Mem.valid_block (ms i) b -> slot_of b = proj1_sig (slot_seq i) b.
Proof.
  intros V. unfold slot_of. destruct (excluded_middle_informative _) as [H|N]; [|destruct N; eauto].
  destruct (constructive_indefinite_description _ H) as [j VJ]. cbn [proj1_sig].
  destruct (Nat.le_ge_cases i j) as [L|L]; [exact (proj2 (slot_seq_later _ _ _ L V)) | symmetry; exact (proj2 (slot_seq_later _ _ _ L VJ))].
Qed.

Lemma used_valid m b: used m b -> Mem.valid_block m b.
Proof. intros (o & L). exact (Mem.perm_valid_block _ _ _ _ _ L). Qed.

Theorem room_in_use: Z.of_nat n * K + 1 < M64 -> exists base, forall i, layout base (ms i) /\ placed base (ms i) (ms (S i)).
Proof.
  intros T. exists (at_slot slot_of).
  assert (LAY: forall i, layout (at_slot slot_of) (ms i)).
  { intros i. apply slots_layout; [exact T | apply FITS|]. destruct (proj2_sig (slot_seq i)) as [S1 S2]. split.
    - intros b U. rewrite (slot_of_at i b (used_valid _ _ U)). auto.
    - intros b1 b2 U1 U2. rewrite (slot_of_at i b1 (used_valid _ _ U1)), (slot_of_at i b2 (used_valid _ _ U2)). auto. }
  intros i. split; [apply LAY | apply layout_placed, LAY].
Qed.

End SLOTS.

(** ** The board *)

(** [ms]: the memories of a run.  Whatever the addresses, what the board has
    in use after any step that the CPU can take next is what one of these has
    in use.  [pi]: the strategy of [ursa_board], for each address map. *)
Definition goes_through designs asm lib p1 hold (pi: (Values.block -> Z) -> bstrategy asm) (ms: nat -> mem) : Prop :=
  forall base h0 t h, let B := board base designs asm lib p1 hold (pi base) in
    Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
    forall a n l t' n', fst n = b_cpu asm (bnow asm h) -> (forall u, l <> Clock u) -> nstep base designs false asm lib p1 a l n t' n' ->
    exists i, forall b o, live (n_mem asm n') b o -> live (ms i) b o.

Theorem board_has_room designs asm lib p1 hold pi n K lo ms:
  Z.of_nat n * K + 1 < M64 -> (forall i, shrinks (ms i) (ms (S i))) -> (forall i, fits n K lo (ms i)) ->
  goes_through designs asm lib p1 hold pi ms ->
  exists base, (forall i, layout base (ms i)) /\
    forall h0 t h, let B := board base designs asm lib p1 hold (pi base) in
      Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
      forall a n', fst n' = b_cpu asm (bnow asm h) -> ~ no_space base designs false asm lib p1 a n'.
Proof.
  intros T ST F GT. destruct (room_in_use n K lo ms ST F T) as (base & BA). exists base. split; [intros i; apply BA|].
  intros h0 t h B I R a n' E [(l & t' & n2 & NC & S1) N]. apply (N l t' n2 NC S1).
  destruct (GT base h0 t h I R a n' l t' n2 E NC S1) as (i & LE). destruct (proj1 (BA i)) as [A1 A2].
  apply layout_placed. constructor; [intros b o L; apply A1, LE, L | intros b1 o1 b2 o2 NE L1 L2; apply A2; auto].
Qed.

(** ** The program next to its circuits *)

Section RUNS.

Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable o: timing.
Notation V := (compiled_whole lib p1 (nbproduct_asm (units_of designs) tick2 ans2 (Asm.semantics asm) o)).
Notation v_mem v := (asm_mem (snd (fst (fst v)))).
Notation run_in := (run_in designs tick2 ans2 asm lib p1 o).

Lemma v_step_shrinks v t v': Closed.step V (Closed.globalenv V) v t v' -> shrinks (v_mem v) (v_mem v').
Proof.
  destruct v as [[s d] k], v' as [[s' d'] k']. cbn [fst]. intros ST. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inversion ST1; subst.
    + match goal with X: Smallstep.step _ _ _ _ _ |- _ => destruct s as [n0 a], s' as [n' a']; destruct X as [X _]; cbn [snd]; eapply asm_step_shrinks; exact X end.
    + apply shrinks_refl.
    + match goal with A: Smallstep.at_external _ _ _, B: Smallstep.after_external _ _ _ _, C: vbusy_asm _ _ _ _ _ |- _ =>
        rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B); inversion C; subst; cbn [snd];
        match goal with D: vbusy _ _ _ _ _ |- _ => inversion D; subst; apply shrinks_refl end end.
    + match goal with A: Smallstep.at_external _ _ _, B: Smallstep.after_external _ _ _ _, C: vans_asm _ _ _ _ _ _ |- _ =>
        rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B); inversion C; subst; cbn [snd];
        match goal with D: ans2 _ _ _ _ _ |- _ => exact (ans_shrinks _ _ _ _ _ D) end end.
  - cbn in AT, AF. inv AT. destruct AF as [AF AO]. cbn [fst snd] in AF, AO. inv AF. inv EN.
    match goal with A: Smallstep.at_external _ _ _, B: Smallstep.after_external _ _ _ _ |- _ => rewrite (at_mem asm _ _ _ A), (after_mem asm _ _ _ _ B) end.
    match goal with X: UrsaCloseCC.env_asm _ _ _ _ _ |- _ => inv X end. cbn [snd]. eapply shrinks_external; eauto.
Qed.

(** The memories of a run. *)
Lemma run_memories Q v t v': run_in Q v t v' ->
  exists ms, ms O = v_mem v /\ (forall i, shrinks (ms i) (ms (S i))) /\ (forall i, Q (ms i)) /\
    forall base, (forall i, layout base (ms i)) -> run_in (layout base) v t v'.
Proof.
  induction 1 as [v Q1 | v1 t1 v2 t2 v3 Q1 ST R (ms & M0 & M1 & M2 & M3)].
  - exists (fun _ => v_mem v). split; [reflexivity|]. split; [intros; apply shrinks_refl|]. split; [auto|]. intros base L. constructor. exact (L O).
  - exists (fun i => match i with O => v_mem v1 | S i => ms i end). split; [reflexivity|]. split; [|split].
    + intros [|i]; [rewrite M0; eapply v_step_shrinks; exact ST | apply M1].
    + intros [|i]; auto.
    + intros base L. econstructor; [exact (L O) | exact ST | apply M3; intros i; exact (L (S i))].
Qed.

End RUNS.

(** [UrsaCircuitsWhole.circuits_have_room_fast], with the memory in use at a
    time in place of what the whole run allocates. *)
Theorem circuits_have_room_in_use opts p asm designs p1 lib o v t v' n K lo:
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  let H := units_of designs in
  let V := compiled_whole lib p1 (nbproduct_asm H (vtick_qf opts H) (vanswer_f opts H false) (Asm.semantics asm) o) in
  Z.of_nat n * K + 1 < M64 ->
  Closed.initial_state V v ->
  run_in designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o (fits n K lo) v t v' ->
  exists base s s',
    let G := circuits_placed base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o in
    Closed.initial_state G s /\ star (Closed.step G) (Closed.globalenv G) s t s'.
Proof.
  intros NOMEM NOFPU T H V TOT IV R.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
  destruct (run_memories _ _ _ ltac:(intros; eapply vanswer_f_shrinks; eauto) _ _ _ _ _ _ _ _ R) as (ms & _ & M1 & M2 & M3).
  destruct (room_in_use n K lo ms M1 M2 TOT) as (base & BA).
  edestruct (run_from_start base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o (realizes base)) as (s & s' & I & ST & _);
    [| | | | | | | exact IV | apply (M3 base); intros i; apply BA | exists base, s, s'; split; [exact I | exact ST]].
  - auto.
  - intros. eapply vanswer_f_shrinks; eauto.
  - intros. eapply tick_ok_f; eauto.
  - intros. eapply answer_sim_f; eauto.
  - intros. eapply ans_keeps_f; eauto.
  - intros. eapply init_ok_f; eauto.
  - auto.
Qed.
