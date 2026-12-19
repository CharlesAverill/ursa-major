(** * The memory-resident device under CompCertO's memory relations

    For any CKLR [R]: if the memories of two queries are related, the
    devices decoded from them are related (same status, command and
    [pc]; registers related by the injection), their clock cycles and bus
    accesses are related, and storing related units back keeps the
    memories related. *)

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
Require Import UrsaMDev.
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
  - contradiction.
  - contradiction.
  - rewrite !PTree.gempty. split; discriminate.
  - rewrite !NMap.gi. reflexivity.
  - split; intros X; destruct X.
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

(** ** Storing and decoding units in related memories *)

Section STORE.

Context (R: cklr).

Definition cells_inject (f: meminj) (l1 l2: list (Z * val)) : Prop :=
  list_forall2 (fun c1 c2 => fst c1 = fst c2 /\ Val.inject f (snd c1) (snd c2)) l1 l2.

Lemma cells_inject_incr f f' l1 l2:
  inject_incr f f' -> cells_inject f l1 l2 -> cells_inject f' l1 l2.
Proof.
  intros I H. induction H; constructor; auto.
  destruct H as [A B]. split; auto. eapply val_inject_incr; eauto.
Qed.

Lemma rel_store_cells w m1 m2 b1 b2 l1 l2 m1':
  match_mem R w m1 m2 -> mi R w b1 = Some (b2, 0) -> cells_inject (mi R w) l1 l2 ->
  store_cells m1 b1 l1 = Some m1' ->
  exists m2' w', store_cells m2 b2 l2 = Some m2' /\ wacc R w w' /\ match_mem R w' m1' m2'.
Proof.
  intros M F C. revert w m1 m2 l2 M F C. induction l1 as [|[o1 v1] l1 IH]; intros w m1 m2 l2 M F C S;
    inv C; cbn in S.
  - inv S. exists m2, w. split; auto. split; auto. reflexivity.
  - destruct b0 as [o2 v2]. destruct H1 as [E V]. cbn in E, V. subst o2.
    destruct (Mem.store Many64 m1 b1 o1 v1) as [m1a|] eqn:S1; [|discriminate].
    edestruct rel_store as (m2a & w1 & S2 & A1 & M1); eauto.
    assert (I: inject_incr (mi R w) (mi R w1)) by (apply mi_acc; auto).
    edestruct IH as (m2' & w' & S3 & A2 & M2); eauto.
    + eapply cells_inject_incr; eauto.
    + exists m2', w'. cbn. rewrite S2. split; auto. split; auto. etransitivity; eauto.
Qed.

Lemma unit_cells_inject f o fn x1 x2:
  vunit_inject f x1 x2 -> cells_inject f (unit_cells o fn x1) (unit_cells o fn x2).
Proof.
  intros [XS XC XP XR XG]. unfold unit_cells. rewrite XS, XC, XP.
  repeat (constructor; [cbn; split; auto|]).
  induction (regs_upto (max_reg_function fn)); cbn; constructor; auto. cbn. split; auto.
Qed.

(** Decoding *)

Definition load_or_undef (m: mem) (b: block) (ofs: Z) : val :=
  match Mem.load Many64 m b ofs with Some v => v | None => Vundef end.

Definition load_regs (m: mem) (b: block) (o: Z) (l: list reg) (rs: regset) : regset :=
  List.fold_left (fun rs r => rs # r <- (load_or_undef m b (reg_cell o r))) l rs.

Lemma load_regs_spec m b o l rs r:
  (load_regs m b o l rs) # r = if In_dec peq r l then load_or_undef m b (reg_cell o r) else rs # r.
Proof.
  revert rs. induction l as [|r' l IH]; intros rs; cbn [load_regs fold_left].
  - destruct In_dec; [contradiction|auto].
  - unfold load_regs in IH. rewrite IH.
    destruct (In_dec peq r l), (In_dec peq r (r' :: l)); auto.
    + exfalso. apply n. right. auto.
    + destruct i; [subst; rewrite Regmap.gss; auto | contradiction].
    + rewrite Regmap.gso; auto. intros E. subst. apply n0. left; auto.
Qed.

Lemma rel_unit_in w m1 m2 b1 b2 o fn x1:
  match_mem R w m1 m2 -> mi R w b1 = Some (b2, 0) ->
  unit_in m1 b1 o fn x1 ->
  exists x2, unit_in m2 b2 o fn x2 /\ vunit_inject (mi R w) x1 x2.
Proof.
  intros M F U. destruct U as [US USR UC UCR UP UPR UR UG UU].
  edestruct rel_load as (vs & LS & IS); [exact M | exact F | exact US |]. inv IS.
  edestruct rel_load as (vc & LC & IC); [exact M | exact F | exact UC |]. inv IC.
  edestruct rel_load as (vp & LP & IP); [exact M | exact F | exact UP |]. inv IP.
  edestruct rel_load as (vr & LR & IR); [exact M | exact F | exact UR |].
  set (mr := max_reg_function fn).
  set (rs2 := load_regs m2 b2 o (regs_upto mr) (Regmap.init Vundef)).
  exists (mkvunit (vu_status x1) (vu_cmd x1) (vu_pc x1) vr rs2).
  assert (G: forall r, Ple r mr ->
             Mem.load Many64 m2 b2 (reg_cell o r) = Some rs2 # r /\
             Val.inject (mi R w) (vu_regs x1) # r rs2 # r).
  { intros r L. edestruct rel_load as (v2 & L2 & I2); [exact M | exact F | exact (UG r L) |].
    unfold rs2. rewrite load_regs_spec. destruct In_dec as [_|N].
    - unfold load_or_undef. rewrite L2. auto.
    - exfalso. apply N. apply regs_upto_spec. auto. }
  split.
  - constructor; cbn; auto.
    + intros r L. apply G; auto.
    + intros r L. unfold rs2. rewrite load_regs_spec. destruct In_dec as [I|_].
      * apply regs_upto_spec in I. unfold Ple, Plt in *. extlia.
      * apply Regmap.gi.
  - constructor; cbn; auto.
    intros r. destruct (plt mr r) as [L|L].
    + rewrite UU by auto. constructor.
    + apply G. unfold Ple, Plt in *. extlia.
Qed.

End STORE.
