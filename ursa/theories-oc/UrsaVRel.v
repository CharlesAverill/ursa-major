(** * Value-level units commute with memory relations (CKLRs). *)
Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import LanguageInterface.
Require Import CKLR.
Require Import RTLrel.
Require Import KIR.
Require Import HWStub.
Require Import UrsaDevice.
Require UrsaCircuit.

Local Open Scope Z_scope.

(** ** Memory operations *)

Section CKLR_OPS.

Context (R: cklr).

Lemma rel_load w m1 m2 b1 b2 ofs v1:
  match_mem R w m1 m2 -> mi R w b1 = Some (b2, 0) ->
  Mem.load Many64 m1 b1 ofs = Some v1 ->
  exists v2, Mem.load Many64 m2 b2 ofs = Some v2 /\ Val.inject (mi R w) v1 v2.
Proof.
  intros M F L.
  assert (P: ptr_inject (mi R w) (b1, ofs) (b2, ofs + 0)) by (constructor; auto).
  rewrite Z.add_0_r in P.
  pose proof (cklr_load R w Many64 m1 m2 M (b1, ofs) (b2, ofs) P) as Q.
  cbn in Q. rewrite L in Q. inv Q. eauto.
Qed.

Lemma rel_store w m1 m2 b1 b2 ofs v1 v2 m1':
  match_mem R w m1 m2 -> mi R w b1 = Some (b2, 0) -> Val.inject (mi R w) v1 v2 ->
  Mem.store Many64 m1 b1 ofs v1 = Some m1' ->
  exists m2' w', Mem.store Many64 m2 b2 ofs v2 = Some m2' /\ wacc R w w' /\ match_mem R w' m1' m2'.
Proof.
  intros M F V S.
  assert (P: ptr_inject (mi R w) (b1, ofs) (b2, ofs + 0)) by (constructor; auto).
  rewrite Z.add_0_r in P.
  pose proof (cklr_store R w Many64 m1 m2 M (b1, ofs) (b2, ofs) P v1 v2 V) as Q.
  cbn in Q. rewrite S in Q. inv Q. destruct H1 as (w' & A & B). eauto.
Qed.

End CKLR_OPS.

(** ** Related units *)

Record vunit_inject (f: meminj) (x1 x2: vunit) : Prop := {
  vi_status: vu_status x1 = vu_status x2;
  vi_cmd: vu_cmd x1 = vu_cmd x2;
  vi_pc: vu_pc x1 = vu_pc x2;
  vi_ret: Val.inject f (vu_ret x1) (vu_ret x2);
  vi_regs: forall r, Val.inject f (vu_regs x1) # r (vu_regs x2) # r;
}.

Lemma vunit_inject_incr f f' x1 x2:
  inject_incr f f' -> vunit_inject f x1 x2 -> vunit_inject f' x1 x2.
Proof.
  intros I [A B C D E]. constructor; auto. eapply val_inject_incr; eauto.
  intros r. eapply val_inject_incr; eauto.
Qed.

Lemma regs_inject_list f (rs1 rs2: regset) l:
  (forall r, Val.inject f rs1 # r rs2 # r) -> Val.inject_list f rs1 ## l rs2 ## l.
Proof. intros H. induction l; cbn; constructor; auto. Qed.

Lemma regs_inject_set f (rs1 rs2: regset) r v1 v2:
  (forall r, Val.inject f rs1 # r rs2 # r) -> Val.inject f v1 v2 ->
  forall r', Val.inject f (rs1 # r <- v1) # r' (rs2 # r <- v2) # r'.
Proof. intros H V r'. rewrite !Regmap.gsspec. destruct peq; auto. Qed.

Lemma vready_inject f x1 x2: vunit_inject f x1 x2 -> (vready x1 <-> vready x2).
Proof. intros [A B _ _ _]. unfold vready. rewrite A, B. tauto. Qed.

Lemma ensure_type_inject f v1 v2 t:
  Val.inject f v1 v2 -> Val.inject f (Val.ensure_type v1 t) (Val.ensure_type v2 t).
Proof.
  intros V. inv V; destruct t; cbn; try constructor; try (destruct Archi.ptr64; econstructor; eauto).
Qed.

(** ** The native environment *)

Lemma empty_stbl_match f pub: Genv.match_stbls f (Genv.empty_stbl pub) (Genv.empty_stbl pub).
Proof.
  constructor; cbn; intros.
  - reflexivity.
  - exfalso; eapply Mem.empty_in; eauto.
  - exfalso; eapply Mem.empty_in; eauto.
  - rewrite !PTree.gempty. split; discriminate.
  - rewrite !NMap.gi. reflexivity.
  - split; intros X; exfalso; eapply Mem.empty_in; eauto.
Qed.

Lemma native_match f: Genv.match_stbls f native_ge native_ge.
Proof. apply empty_stbl_match. Qed.

(** ** Clock cycles and bus accesses of related units *)

Section UNIT.

Context (R: cklr) (w: world R) (fn: function).
Let f := mi R w.

Lemma vtick_inject m1 m2 x1 x1' x2:
  match_mem R w m1 m2 -> vunit_inject f x1 x2 -> vtick fn m1 x1 x1' ->
  exists x2', vtick fn m2 x2 x2' /\ vunit_inject f x1' x2'.
Proof.
  intros M X T. destruct X as [XS XC XP XR XG].
  inv T.
  - eexists; split. apply vtick_start; congruence.
    constructor; cbn; auto.
  - eexists; split. apply vtick_resume; congruence.
    constructor; cbn; auto.
  - eexists; split. eapply vtick_upcall; try congruence. rewrite <- XP; eauto. eauto.
    constructor; cbn; auto.
  - eexists; split. eapply vtick_nop; try congruence. rewrite <- XP; eauto.
    constructor; cbn; auto.
  - pose proof (eval_operation_rel R w native_ge native_ge (native_match _) Vundef Vundef
                  (Val.val_inject_undef _ _) op _ _ (regs_inject_list _ _ _ args XG) m1 m2 M) as E.
    rewrite H2 in E. inv E.
    eexists; split. eapply vtick_op; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto. apply regs_inject_set; auto.
  - pose proof (eval_condition_rel R w c _ _ (regs_inject_list _ _ _ args XG) m1 m2 M) as E.
    rewrite H2 in E. inv E.
    eexists; split. eapply vtick_cond; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto.
  - assert (J := XG r). rewrite H1 in J. inv J.
    eexists; split. eapply vtick_jump; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto.
  - eexists; split. eapply vtick_return; try congruence. rewrite <- XP; eauto.
    constructor; cbn; auto. destruct o; cbn; auto.
Qed.

Lemma vread_inject x1 x2 idx:
  vunit_inject f x1 x2 -> Val.inject f (vread x1 idx) (vread x2 idx).
Proof.
  intros [XS XC XP XR XG]. unfold vread.
  rewrite XS, XC, XP. repeat destruct zeq; auto. destruct zlt; auto.
Qed.

Lemma vwrite_inject x1 x2 x1' idx v1 v2:
  vunit_inject f x1 x2 -> Val.inject f v1 v2 -> vwrite fn x1 idx v1 = Some x1' ->
  exists x2', vwrite fn x2 idx v2 = Some x2' /\ vunit_inject f x1' x2'.
Proof.
  intros X V W. pose proof X as [XS XC XP XR XG]. unfold vwrite in *.
  destruct zeq.
  { destruct v1; try discriminate. inv V. destruct zlt; inv W.
    eexists; split; [reflexivity|]. constructor; cbn; auto. }
  destruct zeq.
  { destruct v1; try discriminate. inv V. destruct zle; [|discriminate]. destruct zle; inv W.
    eexists; split; [reflexivity|]. constructor; cbn; auto. }
  destruct zlt; [|discriminate]. destruct zle; inv W.
  eexists; split; [reflexivity|]. constructor; cbn; auto. apply regs_inject_set; auto.
Qed.

End UNIT.
