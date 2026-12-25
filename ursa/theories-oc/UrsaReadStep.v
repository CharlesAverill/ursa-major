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
Require Import Locations Conventions Mach.
Require Import UrsaCircuit UrsaFlat UrsaLayout UrsaDecode RTLtoKIRproof UrsaReadings UrsaReadInstr UrsaKAsm UrsaCloseCC.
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

End EVENTS.
End STEP.
