(** * Ursa Major: a step of the CPU, on two readings of the same bits

    [step_same]: two states of CompCert's assembly semantics whose registers
    and memory stand for the same bits, and that can both make a step, make
    the same one: the same trace and the same bits, up to what is undefined.
    Two things it needs:
    - of the placement [base], that no two instructions have the same
      address and none has the address 0 ([code_apart]).  In CompCert's
      memory a function has one byte, so [layout] doesn't say it; and
      without it a word could be read as a place in another function;
    - of the built-in functions that the program uses, that what they do
      depends on the bits of their arguments ([respects]).  It holds of
      those of the compiler ([respects_memcpy] and so on).  CompCert has
      no definition of inline assembly and of library functions: there it
      is an assumption.

    Events show addresses in two ways: as a global with an offset, and as a
    number.  [same_trace]: equal, up to that. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events.
Require Import Builtins0 Builtins1 Builtins Locations Conventions Mach.
Require Import KIR RTLtoKIR UrsaAdapter UrsaLayer2 UrsaCircuit UrsaAdapterRef UrsaFlat UrsaLayout UrsaDecode RTLtoKIRproof UrsaReadings UrsaReadInstr UrsaKAsm UrsaCloseCC.
Require Import CA PregClass.
Require Import Asm.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Section STEP.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).
Notation same := (same base).
Notation regs_same := (regs_same base).
Notation alike := (alike base).

(** ** Events *)

Section EVENTS.

Variable se: Genv.symtbl.

(** The word of an event that is an address or a 64-bit number. *)
Definition ev_word (e: eventval) : option Z :=
  match e with
  | EVlong n => Some (Int64.unsigned n)
  | EVptr_global id o => match Genv.find_symbol se id with Some b => Some ((base b + Ptrofs.unsigned o) mod M64) | None => None end
  | _ => None
  end.

Definition same_ev (e1 e2: eventval) : Prop := e1 = e2 \/ exists z, ev_word e1 = Some z /\ ev_word e2 = Some z.

Inductive same_event: event -> event -> Prop :=
  | se_syscall n a1 a2 r1 r2: list_forall2 same_ev a1 a2 -> same_ev r1 r2 -> same_event (Event_syscall n a1 r1) (Event_syscall n a2 r2)
  | se_vload ch id1 o1 id2 o2 v1 v2: same_ev (EVptr_global id1 o1) (EVptr_global id2 o2) -> same_ev v1 v2 ->
      same_event (Event_vload ch id1 o1 v1) (Event_vload ch id2 o2 v2)
  | se_vstore ch id1 o1 id2 o2 v1 v2: same_ev (EVptr_global id1 o1) (EVptr_global id2 o2) -> same_ev v1 v2 ->
      same_event (Event_vstore ch id1 o1 v1) (Event_vstore ch id2 o2 v2)
  | se_annot s a1 a2: list_forall2 same_ev a1 a2 -> same_event (Event_annot s a1) (Event_annot s a2)
  | se_switch n: same_event (Event_switch n) (Event_switch n).

Definition same_trace : trace -> trace -> Prop := list_forall2 same_event.

Lemma lf2_refl {A} (P: A -> A -> Prop): (forall x, P x x) -> forall l, list_forall2 P l l.
Proof. intros H. induction l; constructor; auto. Qed.
Lemma lf2_sym {A} (P: A -> A -> Prop): (forall x y, P x y -> P y x) -> forall l1 l2, list_forall2 P l1 l2 -> list_forall2 P l2 l1.
Proof. intros H. induction 1; constructor; auto. Qed.
Lemma lf2_trans {A} (P: A -> A -> Prop): (forall x y z, P x y -> P y z -> P x z) -> forall l1 l2, list_forall2 P l1 l2 -> forall l3, list_forall2 P l2 l3 -> list_forall2 P l1 l3.
Proof. intros H. induction 1; intros l3 X; inv X; constructor; eauto. Qed.

Lemma same_ev_refl e: same_ev e e. Proof. left. reflexivity. Qed.
Lemma same_ev_sym e1 e2: same_ev e1 e2 -> same_ev e2 e1.
Proof. intros [E|(z & A & B)]; [left; auto | right; exists z; auto]. Qed.
Lemma same_ev_trans e1 e2 e3: same_ev e1 e2 -> same_ev e2 e3 -> same_ev e1 e3.
Proof. intros [<-|(z & A & B)]; [auto|]. intros [<-|(z' & C & D)]; [right; exists z; auto|]. right. exists z. split; [exact A | congruence]. Qed.

Lemma same_event_refl e: same_event e e.
Proof. destruct e; constructor; auto using same_ev_refl, lf2_refl. Qed.
Lemma same_event_sym e1 e2: same_event e1 e2 -> same_event e2 e1.
Proof. destruct 1; constructor; auto using same_ev_sym, lf2_sym. Qed.
Lemma same_event_trans e1 e2 e3: same_event e1 e2 -> same_event e2 e3 -> same_event e1 e3.
Proof. destruct 1; intros X; inv X; constructor; eauto using same_ev_trans; eapply lf2_trans; eauto using same_ev_trans. Qed.

Lemma same_trace_refl t: same_trace t t. Proof. apply lf2_refl, same_event_refl. Qed.
Lemma same_trace_sym t1 t2: same_trace t1 t2 -> same_trace t2 t1. Proof. apply lf2_sym, same_event_sym. Qed.
Lemma same_trace_trans t1 t2 t3: same_trace t1 t2 -> same_trace t2 t3 -> same_trace t1 t3.
Proof. intros A B. eapply lf2_trans; eauto using same_event_trans. Qed.
Lemma same_trace_app t1 t2 t3 t4: same_trace t1 t2 -> same_trace t3 t4 -> same_trace (t1 ** t3) (t2 ** t4).
Proof. intros A B. apply list_forall2_app; assumption. Qed.

(** Without addresses it is equality. *)
Definition no_addr_ev (e: eventval) : Prop := match e with EVptr_global _ _ => False | _ => True end.
Definition no_addr (e: event) : Prop :=
  match e with
  | Event_syscall _ a r => Forall no_addr_ev a /\ no_addr_ev r
  | Event_vload _ _ _ _ | Event_vstore _ _ _ _ => False
  | Event_annot _ a => Forall no_addr_ev a
  | Event_switch _ => True
  end.

Lemma same_ev_eq e1 e2: no_addr_ev e1 -> no_addr_ev e2 -> same_ev e1 e2 -> e1 = e2.
Proof.
  intros N1 N2 [E|(z & A & B)]; [exact E|]. destruct e1; try discriminate; try contradiction. destruct e2; try discriminate; try contradiction.
  cbn in A, B. f_equal. apply (same_long base). exists z. split; cbn; congruence.
Qed.

Lemma same_evs_eq l1 l2: list_forall2 same_ev l1 l2 -> Forall no_addr_ev l1 -> Forall no_addr_ev l2 -> l1 = l2.
Proof. induction 1; intros A B; [reflexivity|]. inv A. inv B. f_equal; auto using same_ev_eq. Qed.

Theorem same_trace_eq t1 t2: Forall no_addr t1 -> Forall no_addr t2 -> same_trace t1 t2 -> t1 = t2.
Proof.
  intros A B S. induction S as [|e1 l1 e2 l2 E _ IH]; [reflexivity|]. inv A. inv B. f_equal; [|auto].
  destruct E; cbn in *; try contradiction; repeat match goal with H: _ /\ _ |- _ => destruct H end; f_equal; auto using same_ev_eq, same_evs_eq.
Qed.

(** ** Functions that are not in the program *)

(** What the function does depends on the bits: for an outcome of a call
    with one reading of them there is one with the other, and the outcomes
    with the same events have the same bits. *)
Definition respects (ef: external_function) : Prop :=
  forall args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm,
    list_forall2 same args1 args2 -> alike pm m1 m2 ->
    external_call ef se args1 m1 t1 r1 m1' -> external_call ef se args2 m2 t2 r2 m2' -> layout base m2' ->
    (exists t r m', external_call ef se args1 m1 t r m' /\ same_trace t t2) /\
    (same_trace t1 t2 -> same r1 r2 /\ exists pm', alike pm' m1' m2').

Lemma respects_external id sg: respects (EF_external id sg).
Proof. intros ? ? ? ? ? ? ? ? ? ? ? ? ? []. Qed.

Lemma alike_sym pm m1 m2: alike pm m1 m2 -> alike pm m2 m1.
Proof. intros A. pose proof (al_layout2 _ _ _ _ A). destruct A. constructor; auto using shaped_sym. Qed.

Lemma eventval_same e1 e2 ty v1 v2: eventval_match se e1 ty v1 -> eventval_match se e2 ty v2 -> same v1 v2 -> same_ev e1 e2.
Proof.
  intros A B S. inv A; inv B; same_inj; try (left; reflexivity); try discriminate; destruct S as (z & E1 & E2); cbn in E1, E2; unfold penc in *;
    right; exists z; cbn; rewrite ?H0, ?H1, ?H4, ?H5, ?H3, ?H2; auto; split; congruence.
Qed.

Lemma eventvals_same l1 tys vl1: eventval_list_match se l1 tys vl1 -> forall l2 vl2, eventval_list_match se l2 tys vl2 -> list_forall2 same vl1 vl2 -> list_forall2 same_ev l1 l2.
Proof. induction 1; intros l2 vl2 B S; inv B; constructor; inv S; eauto using eventval_same. Qed.

Lemma respects_annot k s tys: respects (EF_annot k s tys).
Proof.
  intros args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 _. pose proof C1 as C. inv C1. inv C2.
  split; [|intros _; split; [apply same_refl | eauto]]. do 3 eexists. split; [exact C|]. constructor; [|constructor]. constructor. eauto using eventvals_same.
Qed.

Lemma respects_annot_val k s ty: respects (EF_annot_val k s ty).
Proof.
  intros args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 _. pose proof C1 as C. inv C1. inv C2. inv AS.
  split; [|intros _; split; [assumption | eauto]]. do 3 eexists. split; [exact C|]. constructor; [|constructor]. constructor. constructor; [eauto using eventval_same | constructor].
Qed.

Lemma respects_debug k s tys: respects (EF_debug k s tys).
Proof.
  intros args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 _. pose proof C1 as C. inv C1. inv C2.
  split; [|intros _; split; [apply same_refl | eauto]]. do 3 eexists. split; [exact C | constructor].
Qed.

Lemma match_moved pm pm' vl: forall a a', (forall k, 0 <= k < Z.of_nat (length vl) -> pm' (a' + k) = pm (a + k)) ->
  bytes_match base vl pm a -> bytes_match base vl pm' a'.
Proof.
  induction vl as [|mv vl IH]; intros a a' E M; [exact I|]. destruct M as [M1 M2]. cbn [length] in E. rewrite Nat2Z.inj_succ in E. split.
  - specialize (E 0 ltac:(lia)). rewrite !Z.add_0_r in E. rewrite E. exact M1.
  - apply (IH (a + 1)); [|exact M2]. intros k K. specialize (E (k + 1) ltac:(lia)). rewrite <- !Z.add_assoc, (Z.add_comm 1 k). exact E.
Qed.

Lemma in_use m b o z k p: layout base m -> penc base b o z -> Mem.perm m b (Ptrofs.unsigned o) k p -> z = base b + Ptrofs.unsigned o.
Proof.
  intros [RG _] E P. assert (L: live m b (Ptrofs.unsigned o)) by (red; apply Mem.perm_max with k; eapply Mem.perm_implies; [exact P | constructor]).
  specialize (RG _ _ L). unfold penc in E. rewrite E. apply Z.mod_small. lia.
Qed.

Lemma storebytes_shaped m b o vl m': Mem.storebytes m b o vl = Some m' -> shaped m m'.
Proof.
  intros ST. split; [symmetry; exact (Mem.support_storebytes _ _ _ _ _ ST)|]. intros. split; [eapply Mem.perm_storebytes_1 | eapply Mem.perm_storebytes_2]; eauto.
Qed.

Lemma respects_memcpy sz al: respects (EF_memcpy sz al).
Proof.
  intros args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 _. pose proof C1 as C. inv C1. inv C2. inv AS.
  match goal with H: list_forall2 same (_ :: nil) _ |- _ => inv H end.
  split; [do 3 eexists; split; [exact C | constructor]|]. intros _. split; [apply same_refl|].
  match goal with X: same (Vptr bdst odst) _, Y: same (Vptr bsrc osrc) _ |- _ => destruct X as (zd & D1 & D2); destruct Y as (zs & S1 & S2) end.
  cbn in D1, D2, S1, S2. exists (fun z => if zle zd z && zlt z (zd + sz) then pm (z - zd + zs) else pm z).
  assert (G: forall m b o bs os vl m', layout base m -> image base m pm -> penc base b o zd -> penc base bs os zs ->
            Mem.loadbytes m bs (Ptrofs.unsigned os) sz = Some vl -> Mem.storebytes m b (Ptrofs.unsigned o) vl = Some m' ->
            image base m' (fun z => if zle zd z && zlt z (zd + sz) then pm (z - zd + zs) else pm z)).
  { intros m b o bs os vl m' LA IM ED ES LB SB.
    assert (LN: Z.of_nat (length vl) = sz) by (rewrite (Mem.loadbytes_length _ _ _ _ _ LB), Z2Nat.id by lia; reflexivity).
    destruct (zeq sz 0) as [Z0|NZ].
    { assert (vl = nil) by (destruct vl; [reflexivity | cbn in LN; lia]). subst vl.
      eapply image_storebytes; [exact (layout_realizes _ _ LA) | exact IM | exact SB | | exact I]. intros z _. destruct (zle zd z); [|reflexivity]. destruct (zlt z (zd + sz)); [lia | reflexivity]. }
    assert (AD: zd = base b + Ptrofs.unsigned o) by (eapply in_use; [exact LA | exact ED | apply (Mem.storebytes_range_perm _ _ _ _ _ SB); lia]).
    assert (AS: zs = base bs + Ptrofs.unsigned os) by (eapply in_use; [exact LA | exact ES | apply (Mem.loadbytes_range_perm _ _ _ _ _ LB); lia]).
    eapply image_storebytes; [exact (layout_realizes _ _ LA) | exact IM | exact SB | |].
    - intros z OUT. rewrite LN, <- AD in OUT. destruct (zle zd z); [|reflexivity]. destruct (zlt z (zd + sz)); [lia | reflexivity].
    - apply (match_moved pm _ vl (base bs + Ptrofs.unsigned os)).
      + intros k K. rewrite <- AD, <- AS. destruct (zle zd (zd + k)); [|lia]. destruct (zlt (zd + k) (zd + sz)); [|lia]. cbn. f_equal. lia.
      + rewrite <- LN in LB. exact (image_bytes _ _ _ _ _ IM _ LB). }
  constructor.
  - eapply shaped_trans; [apply shaped_sym; eapply storebytes_shaped; eauto|]. eapply shaped_trans; [exact (al_shape _ _ _ _ AL) | eapply storebytes_shaped; eauto].
  - eapply shaped_layout; [eapply storebytes_shaped; eauto | exact (al_layout _ _ _ _ AL)].
  - eapply G; [exact (al_layout _ _ _ _ AL) | exact (al_1 _ _ _ _ AL) | exact D1 | exact S1 | eassumption | eassumption].
  - eapply G; [exact (al_layout2 _ _ _ _ AL) | exact (al_2 _ _ _ _ AL) | exact D2 | exact S2 | eassumption | eassumption].
Qed.

Lemma normalize_same v1 v2 ty: same v1 v2 -> same (Val.normalize v1 ty) (Val.normalize v2 ty).
Proof. intros V. destruct v1; try exact (same_undef_l _ _); destruct v2, ty; try exact (same_undef_l _ _); try exact (same_undef_r _ _); try exact V. Qed.

Lemma mull'_same a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.mull' a1 b1) (Val.mull' a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.

Local Ltac num :=
  first [apply mull'_same; assumption |
  repeat match goal with
  | |- same (match ?v with _ => _ end) _ => destruct v; try exact (same_undef_l _ _)
  | |- same _ (match ?v with _ => _ end) => destruct v; try exact (same_undef_r _ _)
  end; same_inj; apply same_refl].

(** The built-in functions that CompCert defines. *)
Lemma known_same bf args1 args2 r1 r2: list_forall2 same args1 args2 ->
  bs_sem _ (builtin_function_sem bf) args1 = Some r1 -> bs_sem _ (builtin_function_sem bf) args2 = Some r2 -> same r1 r2.
Proof.
  intros AS E1 E2. destruct bf as [b|b]; destruct b;
    cbv beta iota delta [builtin_function_sem standard_builtin_sem platform_builtin_sem bs_sem mkbuiltin_n1t mkbuiltin_n2t mkbuiltin_n1p mkbuiltin_v1t mkbuiltin_v1p mkbuiltin_v2t mkbuiltin_v2p proj_num] in E1, E2;
    try discriminate E1;
    repeat match goal with
    | H: list_forall2 _ (_ :: _) _ |- _ => inv H
    | H: list_forall2 _ nil _ |- _ => inv H
    | H: match ?l with nil => _ | _ :: _ => _ end = Some _ |- _ => destruct l; try discriminate
    end;
    try (injection E1 as <-; injection E2 as <-; solve [auto with same | num]);
    try (match type of E1 with ?f ?v ?w = _ => destruct v; try discriminate; destruct w; try discriminate end;
         match type of E2 with ?f ?v ?w = _ => destruct v; try discriminate; destruct w; try discriminate end; same_inj; rewrite E1 in E2; injection E2 as <-; apply same_refl);
    try (match type of E1 with match ?v with _ => _ end = _ => destruct v; try discriminate end; match type of E2 with match ?v with _ => _ end = _ => destruct v; try discriminate end;
         same_inj; rewrite E1 in E2; injection E2 as <-; apply same_refl).
  - (* select *) destruct v0; try discriminate. destruct args1 as [|v1 [|w1 [|]]]; try discriminate.
    repeat match goal with H: list_forall2 _ (_ :: _) _ |- _ => inv H | H: list_forall2 _ nil _ |- _ => inv H end.
    match goal with X: same (Vint _) ?v |- _ => destruct v; try discriminate end. same_inj. cbv beta iota in E1, E2. injection E1 as <-. injection E2 as <-. apply normalize_same. destruct (Int.eq _ _); assumption.
Qed.

Lemma respects_known name sg bf: lookup_builtin_function name sg = Some bf -> respects (EF_builtin name sg) /\ respects (EF_runtime name sg).
Proof.
  intros L. assert (X: forall ef, external_call ef = builtin_or_external_sem name sg -> respects ef).
  { intros ef EF args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 _. rewrite EF in *. unfold builtin_or_external_sem in *. rewrite L in *.
    pose proof C1 as C. inv C1. inv C2. split; [do 3 eexists; split; [exact C | constructor]|]. intros _. split; [eapply known_same; eauto | eauto]. }
  split; apply X; reflexivity.
Qed.

(** A load, wherever it is in its block. *)
Lemma load_at pm m b o ch v: image base m pm -> Mem.load ch m b o = Some v ->
  v = Vundef \/ enc v (load_val ch (mask 64 (flat pm (base b + o) (Z.to_nat (size_chunk ch))))).
Proof.
  intros IM L. destruct (Val.eq v Vundef) as [|NU]; [auto|]. right. pose proof (size_chunk_pos ch).
  destruct (Mem.load_loadbytes _ _ _ _ _ L) as (vl & LB & E).
  assert (LN: Z.of_nat (length vl) = size_chunk ch) by (rewrite (Mem.loadbytes_length _ _ _ _ _ LB), Z2Nat.id by lia; reflexivity).
  rewrite <- LN in LB. pose proof (image_bytes _ _ _ _ _ IM _ LB) as M. replace (Z.to_nat (size_chunk ch)) with (length vl) by lia.
  rewrite (flat_value base pm ch vl _ LN M) by congruence. apply load_val_bits; auto.
Qed.

Lemma respects_malloc: respects EF_malloc.
Proof.
  intros args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 LA. pose proof C1 as C. inv C1. inv C2. inv AS. change Vptrofs with (fun o => Vlong (Ptrofs.to_int64 o)) in *. cbv beta in *. same_inj.
  assert (sz0 = sz) by (rewrite <- (Ptrofs.of_int64_to_int64 eq_refl sz), <- (Ptrofs.of_int64_to_int64 eq_refl sz0); congruence). subst sz0.
  split; [do 3 eexists; split; [exact C | constructor]|]. intros _.
  match goal with A: Mem.alloc m1 _ _ = (?n1, ?b1), B: Mem.alloc m2 _ _ = (?n2, ?b2), S1: Mem.store _ ?n1 _ _ _ = _, S2: Mem.store _ ?n2 _ _ _ = _ |- _ =>
    destruct (shaped_alloc _ _ _ _ _ _ _ _ (al_shape _ _ _ _ AL) A B) as (<- & SH);
    pose proof (shaped_store _ _ _ _ _ _ S1) as X1; pose proof (shaped_store _ _ _ _ _ _ S2) as X2;
    assert (LN: layout base n2) by (eapply shaped_layout; [apply shaped_sym; exact X2 | exact LA]);
    assert (LM: layout base n1) by (eapply shaped_layout; [apply shaped_sym; exact SH | exact LN]);
    split; [apply same_refl|]; exists (flat_write pm (base b1 + - size_chunk Mptr) (size_chunk Mptr) (Int64.unsigned (Ptrofs.to_int64 sz))); constructor;
    [ eapply shaped_trans; [apply shaped_sym; exact X1 | eapply shaped_trans; [exact SH | exact X2]]
    | exact (shaped_layout _ _ _ X1 LM)
    | eapply image_store_enc; [exact (layout_realizes _ _ LM) | eapply image_alloc; [exact (al_1 _ _ _ _ AL) | exact A] | exact S1 | reflexivity | reflexivity]
    | eapply image_store_enc; [exact (layout_realizes _ _ LN) | eapply image_alloc; [exact (al_2 _ _ _ _ AL) | exact B] | exact S2 | reflexivity | reflexivity] ] end.
Qed.

(** The header of a block, whose bytes are in use, says where it is. *)
Lemma header m b sz m': layout base m -> Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m' ->
  live m b (- size_chunk Mptr) /\ 0 < base b < M64.
Proof.
  intros [RG _] F. change (size_chunk Mptr) with 8 in *. pose proof (Ptrofs.unsigned_range sz).
  assert (LV: forall o, -8 <= o < 0 -> live m b o) by (intros o O; red; apply Mem.perm_cur_max; eapply Mem.perm_implies; [apply (Mem.free_range_perm _ _ _ _ _ F); lia | constructor]).
  split; [apply LV; lia|]. pose proof (RG _ _ (LV (-8) ltac:(lia))). pose proof (RG _ _ (LV (-1) ltac:(lia))). lia.
Qed.

Lemma respects_free: respects EF_free.
Proof.
  intros args1 m1 t1 r1 m1' args2 m2 t2 r2 m2' pm AS AL C1 C2 LA. pose proof C1 as C. pose proof (al_layout _ _ _ _ AL) as L1. pose proof (al_layout2 _ _ _ _ AL) as L2.
  split; [inv C1; inv C2; do 3 eexists; (split; [exact C | constructor])|]. intros _.
  assert (NN: forall m b sz m', layout base m -> Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m' -> ~ same (Vptr b Ptrofs.zero) Vnullptr).
  { intros m b sz m' L F (z & E1 & E2). destruct (header _ _ _ _ L F) as (_ & R). cbn in E1, E2. unfold penc in E1.
    change (Int64.unsigned Int64.zero) with 0 in E2. rewrite Ptrofs.unsigned_zero, Z.add_0_r, Z.mod_small in E1 by lia. lia. }
  inv C1; inv C2; inv AS; (split; [apply same_refl|]).
  - match goal with F1: Mem.free m1 ?b1 _ (Ptrofs.unsigned ?z1) = _, F2: Mem.free m2 ?b2 _ (Ptrofs.unsigned ?z2) = _, D1: Mem.load _ m1 _ _ = _, D2: Mem.load _ m2 _ _ = _, S: same (Vptr _ _) (Vptr _ _) |- _ =>
      destruct (header _ _ _ _ L1 F1) as (V1 & R1); destruct (header _ _ _ _ L2 F2) as (V2 & R2);
      assert (b1 = b2) by (destruct (eq_block b1 b2) as [|NE]; [assumption|]; exfalso; destruct S as (z & E1 & E2); cbn in E1, E2; unfold penc in *;
        rewrite Ptrofs.unsigned_zero, Z.add_0_r, Z.mod_small in E1, E2 by lia; apply (lay_apart _ _ L1 _ _ _ _ NE V1 (proj2 (proj2 (al_shape _ _ _ _ AL) _ _ _ _) V2)); lia); subst b2;
      destruct (load_at _ _ _ _ _ _ (al_1 _ _ _ _ AL) D1) as [U|E1]; [discriminate U|]; destruct (load_at _ _ _ _ _ _ (al_2 _ _ _ _ AL) D2) as [U|E2]; [discriminate U|];
      pose proof (ex_intro _ _ (conj E1 E2): same (Vptrofs z1) (Vptrofs z2)) as SZ; change (same (Vlong (Ptrofs.to_int64 z1)) (Vlong (Ptrofs.to_int64 z2))) in SZ; apply same_long in SZ;
      assert (z1 = z2) by (rewrite <- (Ptrofs.of_int64_to_int64 eq_refl z1), <- (Ptrofs.of_int64_to_int64 eq_refl z2); congruence); subst z2;
      exists pm; constructor;
      [ eapply shaped_free; [exact (al_shape _ _ _ _ AL) | exact F1 | exact F2]
      | destruct L1 as [X Y]; constructor; intros; [eapply X | eapply Y; eauto]; eapply Mem.perm_free_3; eauto
      | eapply image_free; [exact (al_1 _ _ _ _ AL) | exact F1]
      | eapply image_free; [exact (al_2 _ _ _ _ AL) | exact F2] ] end.
  - exfalso. match goal with F: Mem.free m1 _ _ _ = _, S: same _ _ |- _ => exact (NN _ _ _ _ L1 F S) end.
  - exfalso. match goal with F: Mem.free m2 _ _ _ = _, S: same _ _ |- _ => exact (NN _ _ _ _ L2 F (same_sym _ _ _ S)) end.
  - exists pm. exact AL.
Qed.

(** The functions that CompCert defines.  What is left out: inline assembly
    and library functions, and volatile accesses.  Those are not checked
    against the size of the variable, so an address past the end of a
    volatile variable is one of it, with an event, and may be an address of
    another one, without. *)
Definition defined_ef (ef: external_function) : bool :=
  match ef with
  | EF_external _ _ | EF_malloc | EF_free | EF_memcpy _ _ | EF_annot _ _ _ | EF_annot_val _ _ _ | EF_debug _ _ _ => true
  | EF_builtin n sg | EF_runtime n sg => match lookup_builtin_function n sg with Some _ => true | None => false end
  | _ => false
  end.

Theorem defined_respects ef: defined_ef ef = true -> respects ef.
Proof.
  destruct ef; cbn; intros D; try discriminate; auto using respects_external, respects_malloc, respects_free, respects_memcpy, respects_annot, respects_annot_val, respects_debug;
    destruct (lookup_builtin_function _ _) eqn:LK; try discriminate; destruct (respects_known _ _ _ LK); assumption.
Qed.

End EVENTS.

(** ** The code *)

Section CODE.

Variable ge: Asm.genv.

(** The place [(b, o)] is an instruction, or an external function. *)
Definition code_at (b: block) (o: Z) : Prop :=
  (exists f, Genv.find_funct_ptr ge b = Some (Internal f) /\ find_instr o (fn_code f) <> None) \/
  (exists ef, Genv.find_funct_ptr ge b = Some (External ef) /\ o = 0).

Definition code_apart : Prop :=
  forall b1 o1 b2 o2 z, code_at b1 (Ptrofs.unsigned o1) -> code_at b2 (Ptrofs.unsigned o2) -> penc base b1 o1 z -> penc base b2 o2 z ->
    z <> 0 /\ b1 = b2 /\ o1 = o2.

(** The external functions that the program calls. *)
Inductive used : external_function -> Prop :=
  | used_builtin b f o ef args res: Genv.find_funct_ptr ge b = Some (Internal f) -> find_instr o (fn_code f) = Some (Pbuiltin ef args res) -> used ef
  | used_external b ef: Genv.find_funct_ptr ge b = Some (External ef) -> used ef.

Hypothesis APART: code_apart.
Hypothesis RESP: forall ef, used ef -> respects ge ef.
Variable nb: sup.

Lemma step_code rs m t s: step nb ge (State rs m true) t s -> exists b o, rs PC = Vptr b o /\ code_at b (Ptrofs.unsigned o).
Proof.
  intros ST. inv ST; match goal with P: rs PC = Vptr ?b ?o |- _ => exists b, o; split; [exact P|] end;
    first [left; eexists; split; [eassumption | congruence] | right; eexists; split; [eassumption | reflexivity]].
Qed.

Lemma external_code rs m q l: at_external ge (State rs m l) q -> l = true /\ exists b o, rs PC = Vptr b o /\ code_at b (Ptrofs.unsigned o).
Proof.
  intros AT. inv AT. split; [reflexivity|].
  match goal with H: Genv.find_funct _ ?v = _ |- _ => destruct v as [| | | | |b o] eqn:E; try discriminate; cbn in H; destruct (Ptrofs.eq_dec o Ptrofs.zero); [subst o|discriminate] end.
  exists b, Ptrofs.zero. split; [reflexivity|]. right. eauto.
Qed.

Lemma same_pc b1 o1 b2 o2: code_at b1 (Ptrofs.unsigned o1) -> code_at b2 (Ptrofs.unsigned o2) -> same (Vptr b1 o1) (Vptr b2 o2) -> Vptr b1 o1 = Vptr b2 o2.
Proof. intros C1 C2 (z & E1 & E2). destruct (APART _ _ _ _ _ C1 C2 E1 E2) as (_ & -> & ->). reflexivity. Qed.

(** *** Arguments *)

Section ARGS.

Variables rs1 rs2: regset.
Variables m1 m2: mem.
Variable pm: Z -> Z.
Hypothesis R: regs_same rs1 rs2.
Hypothesis A: alike pm m1 m2.

Lemma builtin_arg_same (p: preg) a v1: eval_builtin_arg ge rs1 (rs1 p) m1 a v1 -> forall v2, eval_builtin_arg ge rs2 (rs2 p) m2 a v2 -> same v1 v2.
Proof.
  induction 1; intros w2 E; inv E; try apply same_refl.
  - apply R.
  - eapply same_load; [exact A | apply same_offset_ptr; apply (R p) | eassumption | eassumption].
  - apply same_offset_ptr. apply (R p).
  - eapply same_load; [exact A | apply same_refl | eassumption | eassumption].
  - apply same_longofwords; auto.
  - change Archi.ptr64 with true. apply same_addl; auto.
Qed.

Lemma builtin_args_same p al vl1: eval_builtin_args ge rs1 (rs1 p) m1 al vl1 -> forall vl2, eval_builtin_args ge rs2 (rs2 p) m2 al vl2 -> list_forall2 same vl1 vl2.
Proof. induction 1; intros vl2 E; inv E; constructor; eauto using builtin_arg_same. Qed.

Lemma extcall_arg_same l v1 v2: extcall_arg rs1 m1 l v1 -> extcall_arg rs2 m2 l v2 -> same v1 v2.
Proof.
  intros E1 E2. inv E1; inv E2; [apply R|]. eapply same_load; [exact A | apply same_offset_ptr; apply R | eassumption | eassumption].
Qed.

Lemma extcall_args_same sg vl1 vl2: extcall_arguments rs1 m1 sg vl1 -> extcall_arguments rs2 m2 sg vl2 -> list_forall2 same vl1 vl2.
Proof.
  unfold extcall_arguments. generalize (loc_arguments sg). intros l E1. revert vl2. induction E1 as [|p l v1 vl1 P _ IH]; intros vl2 E2; inv E2; constructor; [|auto].
  match goal with X: extcall_arg_pair rs2 m2 _ _ |- _ => inv P; inv X end; [eauto using extcall_arg_same | apply same_longofwords; eauto using extcall_arg_same].
Qed.

Lemma locset_same l: same (make_locset_rs rs1 m1 (rs1 preg_sp) l) (make_locset_rs rs2 m2 (rs2 preg_sp) l).
Proof.
  destruct l as [r|[] ofs ty]; cbn; try apply same_refl; [apply R|]. unfold load_stack.
  destruct (Mem.loadv _ m1 _) eqn:L1; [|exact (same_undef_l _ _)]. destruct (Mem.loadv _ m2 _) eqn:L2; [|exact (same_undef_r _ _)].
  eapply same_load; [exact A | apply same_offset_ptr; apply R | exact L1 | exact L2].
Qed.

Lemma asm_args_same sg: list_forall2 same (asm_args sg rs1 m1) (asm_args sg rs2 m2).
Proof.
  unfold asm_args. induction (loc_arguments sg) as [|p l IH]; cbn [map]; constructor; [|exact IH].
  destruct p; cbn; [apply locset_same | apply same_longofwords; apply locset_same].
Qed.

End ARGS.

(** ** A step *)

Theorem step_same pm rs1 m1 t1 rs1' m1' l1 rs2 m2 t2 rs2' m2' l2:
  regs_same rs1 rs2 -> alike pm m1 m2 -> layout base m2' ->
  step nb ge (State rs1 m1 true) t1 (State rs1' m1' l1) -> step nb ge (State rs2 m2 true) t2 (State rs2' m2' l2) ->
  (exists t rs m l, step nb ge (State rs1 m1 true) t (State rs m l) /\ same_trace ge t t2) /\
  (same_trace ge t1 t2 -> regs_same rs1' rs2' /\ exists pm', alike pm' m1' m2').
Proof.
  intros R A LA S1 S2. destruct (step_code _ _ _ _ S1) as (b1 & o1 & P1 & C1). destruct (step_code _ _ _ _ S2) as (b2 & o2 & P2 & C2).
  assert (E: rs1 PC = rs2 PC) by (rewrite P1, P2; apply same_pc; auto; rewrite <- P1, <- P2; apply R).
  pose proof S1 as S0. inv S1; inv S2;
    match goal with X: rs1 PC = _, Y: rs2 PC = _ |- _ => pose proof (eq_trans (eq_trans (eq_sym X) E) Y) as EQ; injection EQ; intros; subst end;
    repeat match goal with F: Genv.find_funct_ptr ge ?b = _, G: Genv.find_funct_ptr ge ?b = _ |- _ => rewrite F in G; inv G end;
    try discriminate;
    repeat match goal with F: find_instr ?o ?c = _, G: find_instr ?o ?c = _ |- _ => rewrite F in G; inv G end;
    try discriminate; try match goal with X: exec_instr _ _ _ (Pbuiltin _ _ _) _ _ = _ |- _ => discriminate X end.
  - split; [do 4 eexists; split; [exact S0 | apply same_trace_refl]|]. intros _.
    match goal with X: exec_instr _ _ _ _ rs1 _ = _, Y: exec_instr _ _ _ _ rs2 _ = _ |- _ =>
      destruct (exec_same base nb ge _ _ _ _ _ _ _ (fun p => same_sym _ _ _ (R p)) (alike_sym _ _ _ A) (eq_sym E) _ _ _ _ _ _ Y X LA) as (R' & pm' & A') end.
    split; [intros p; apply same_sym; apply R' | exists pm'; apply alike_sym; exact A'].
  - match goal with X: external_call ?ef _ ?a1 m1 _ _ _, Y: external_call ?ef _ ?a2 m2 _ _ _ |- _ =>
      assert (AS: list_forall2 same a1 a2) by (eapply builtin_args_same; eassumption);
      destruct (RESP ef ltac:(eapply used_builtin; eassumption) _ _ _ _ _ _ _ _ _ _ _ AS A X Y LA) as [(t & r & m & CX & ST) RES] end.
    split; [do 4 eexists; split; [eapply exec_step_builtin; eauto | exact ST]|]. intros TT. destruct (RES TT) as (V & X). split; [auto 10 with same | exact X].
  - match goal with X: external_call ?ef _ ?a1 m1 _ _ _, Y: external_call ?ef _ ?a2 m2 _ _ _ |- _ =>
      assert (AS: list_forall2 same a1 a2) by (eapply extcall_args_same; eassumption);
      destruct (RESP ef ltac:(eapply used_external; eassumption) _ _ _ _ _ _ _ _ _ _ _ AS A X Y LA) as [(t & r & m & CX & ST) RES] end.
    split; [do 4 eexists; split; [eapply exec_step_external; eauto | exact ST]|]. intros TT. destruct (RES TT) as (V & X). split; [|exact X].
    apply rs_set; [auto 10 with same | apply R].
Qed.

End CODE.
End STEP.
