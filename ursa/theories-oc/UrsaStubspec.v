(** * The shape of the code generated for a stub

    [transl_stub] (HWStub.v) builds the stub's RTL code backwards in a
    small state monad. This file gives a relational description of the
    resulting code ([stub_shape]: which instruction sits at which node)
    and proves that [transl_stub] produces code of that shape. The
    simulation proof (UrsaSplitproof.v) only uses [stub_shape]. *)

Require Import Coqlib.
Require Import Errors.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import RTLtyping.
Require Import Liveness.
Require Import KIR.
Require Import RTLtoKIR.
Require Import HWStub.

Local Open Scope bm_scope.

(** ** Monotonicity of the code-building monad *)

Definition wf_bs (s: bstate) : Prop :=
  forall n, Ple s.(b_nextnode) n -> s.(b_code)!n = None.

Definition incr (s s': bstate) : Prop :=
  Ple s.(b_nextnode) s'.(b_nextnode) /\
  (forall n, Plt n s.(b_nextnode) -> s'.(b_code)!n = s.(b_code)!n).

Definition incl (c c': code) : Prop := forall n i, c!n = Some i -> c'!n = Some i.

Lemma incl_refl c: incl c c.
Proof. red; auto. Qed.

Lemma incl_trans c1 c2 c3: incl c1 c2 -> incl c2 c3 -> incl c1 c3.
Proof. unfold incl; auto. Qed.

Lemma incr_trans s1 s2 s3: incr s1 s2 -> incr s2 s3 -> incr s1 s3.
Proof.
  intros [A B] [C D]. split. unfold Ple in *; lia.
  intros n Hn. rewrite D, B; auto. unfold Plt, Ple in *; lia.
Qed.

Lemma incr_incl s s': wf_bs s -> incr s s' -> incl s.(b_code) s'.(b_code).
Proof.
  intros W [_ E] n i H. destruct (plt n (b_nextnode s)).
  - rewrite E; auto.
  - rewrite W in H. discriminate. unfold Plt, Ple in *; lia.
Qed.

Definition good {A: Type} (m: bm A) : Prop :=
  forall s x s', m s = (x, s') -> wf_bs s -> wf_bs s' /\ incr s s'.

Lemma bbind_inv {A B: Type} (m: bm A) (k: A -> bm B) s y s'':
  bbind m k s = (y, s'') -> exists x s', m s = (x, s') /\ k x s' = (y, s'').
Proof. unfold bbind. destruct (m s) as [x s']. intros; eauto. Qed.

Lemma emit_spec i s x s':
  emit i s = (x, s') -> wf_bs s -> wf_bs s' /\ incr s s' /\ s'.(b_code)!x = Some i.
Proof.
  unfold emit; intros E W. inv E. split; [|split].
  - intros n Hn. cbn in *. rewrite PTree.gso. apply W. unfold Ple in *; lia.
    intro; subst; unfold Ple in Hn; lia.
  - split; cbn. unfold Ple; lia. intros n Hn. rewrite PTree.gso; auto.
    intro; subst; unfold Plt in Hn; lia.
  - cbn. apply PTree.gss.
Qed.

Lemma emit_good i: good (emit i).
Proof. intros s x s' E W. edestruct emit_spec as (A & B & _); eauto. Qed.

Lemma reserve_good: good reserve.
Proof.
  unfold reserve; intros s x s' E W. inv E. split.
  - intros n Hn. cbn in *. apply W. unfold Ple in *; lia.
  - split; cbn. unfold Ple; lia. auto.
Qed.

Lemma bret_good {A} (v: A): good (bret v).
Proof.
  unfold bret; intros s x s' E W. inv E. split; auto. split. unfold Ple; lia. auto.
Qed.

Lemma bbind_good {A B} (m: bm A) (k: A -> bm B):
  good m -> (forall x, good (k x)) -> good (bbind m k).
Proof.
  intros G1 G2 s y s'' E W. apply bbind_inv in E. destruct E as (x & s' & E1 & E2).
  destruct (G1 _ _ _ E1 W) as [W' I1]. destruct (G2 x _ _ _ E2 W') as [W'' I2].
  split; auto. eapply incr_trans; eauto.
Qed.

Lemma bfold_right_good {A} (f: A -> node -> bm node) l k:
  (forall x n, good (f x n)) -> good (bfold_right f l k).
Proof.
  intros G. induction l; cbn. apply bret_good. apply bbind_good; auto.
Qed.

Global Hint Resolve emit_good reserve_good bret_good bbind_good bfold_right_good : good.

(** [sat m P]: whatever the starting state, the result [x] of [m]
    satisfies [P c x] in every code [c] that contains the final code. *)
Definition sat {A: Type} (m: bm A) (P: code -> A -> Prop) : Prop :=
  forall s x s', m s = (x, s') -> wf_bs s -> forall c, incl s'.(b_code) c -> P c x.

Lemma bind_split {A B} (m: bm A) (k: A -> bm B) s y s'' c:
  good m -> (forall x, good (k x)) ->
  bbind m k s = (y, s'') -> wf_bs s -> incl s''.(b_code) c ->
  exists x s', m s = (x, s') /\ k x s' = (y, s'') /\ wf_bs s' /\ incl s'.(b_code) c.
Proof.
  intros G1 G2 E W I. apply bbind_inv in E. destruct E as (x & s' & E1 & E2).
  destruct (G1 _ _ _ E1 W) as [W' _]. destruct (G2 _ _ _ _ E2 W') as [_ I2].
  exists x, s'. split; auto. split; auto. split; auto.
  eapply incl_trans; eauto. apply incr_incl; auto.
Qed.

Lemma emit_sat i: sat (emit i) (fun c n => c!n = Some i).
Proof.
  intros s x s' E W c I. edestruct emit_spec as (_ & _ & C); eauto.
Qed.

Ltac prove_good :=
  first [ solve [eauto with good]
        | match goal with |- good (match ?e with _ => _ end) => destruct e; prove_good end
        | apply bfold_right_good; intros ? ?; prove_good
        | apply bbind_good; [prove_good | intros; prove_good] ].

Ltac bsplit H :=
  match type of H with
  | bbind ?m ?k ?s = (?y, ?s'') =>
    match goal with
    | W: wf_bs s, I: incl (b_code s'') ?c |- _ =>
      let G1 := fresh "G" in let G2 := fresh "G" in
      assert (G1: good m) by prove_good;
      assert (G2: forall x, good (k x)) by (intros; prove_good);
      let x := fresh "x" in let s1 := fresh "s" in let E := fresh "E" in
      let W' := fresh "W" in let I' := fresh "I" in let H' := fresh "H" in
      destruct (bind_split m k s y s'' c G1 G2 H W I) as (x & s1 & E & H' & W' & I');
      clear H G1 G2; rename H' into H; cbv beta in H
    end
  end.

(** ** Relational description of the generated code *)

(** The parameters of a stub: its unit number, the register types of
    the function, and its scratch registers. *)
Record sparams : Type := mk_sparams {
  sp_uid: Z; sp_env: regenv;
  sp_unit: reg; sp_idx: reg; sp_tmp: reg; sp_status: reg; sp_pc: reg; sp_ret: reg; sp_void: reg
}.

(** The nodes of the fixed part of a stub. *)
Record stub_nodes : Type := mk_nodes {
  sn_loop: node; sn_poll: node; sn_isdone: node; sn_isup: node;
  sn_upcall: node; sn_disp: node; sn_done: node; sn_start: node
}.

Section SPEC.

Variable P: sparams.
Local Notation uid := (sp_uid P).
Local Notation env := (sp_env P).
Local Notation r_unit := (sp_unit P).
Local Notation r_idx := (sp_idx P).
Local Notation r_tmp := (sp_tmp P).
Local Notation r_status := (sp_status P).
Local Notation r_pc := (sp_pc P).
Local Notation r_ret := (sp_ret P).
Local Notation r_void := (sp_void P).

Section CODE.

Variable c: code.

Definition read_at (n: node) (k: mmio_kind) (idx: Z) (dst: reg) (succ: node) : Prop :=
  exists n1 n2,
     c!n = Some (Iop (Ointconst (Int.repr uid)) nil r_unit n1)
  /\ c!n1 = Some (Iop (Ointconst (Int.repr idx)) nil r_idx n2)
  /\ c!n2 = Some (Icall (mmio_read_sig k) (inr (mmio_read_ident k)) (r_unit :: r_idx :: nil) dst succ).

Definition write_at (n: node) (k: mmio_kind) (idx: Z) (src: reg) (succ: node) : Prop :=
  exists n1 n2,
     c!n = Some (Iop (Ointconst (Int.repr uid)) nil r_unit n1)
  /\ c!n1 = Some (Iop (Ointconst (Int.repr idx)) nil r_idx n2)
  /\ c!n2 = Some (Icall (mmio_write_sig k) (inr (mmio_write_ident k))
                        (r_unit :: r_idx :: src :: nil) r_void succ).

Definition wconst_at (n: node) (idx: Z) (v: Z) (succ: node) : Prop :=
  exists n1,
     c!n = Some (Iop (Olongconst (Int64.repr v)) nil r_tmp n1)
  /\ write_at n1 MK_i64 idx r_tmp succ.

Fixpoint reads_at (n: node) (l: list reg) (succ: node) : Prop :=
  match l with
  | nil => n = succ
  | r :: l' => exists n',
      read_at n (mmio_kind_of_typ (env r)) (kreg_index (KRpseudo r)) r n' /\ reads_at n' l' succ
  end.

Fixpoint writes_at (n: node) (l: list reg) (succ: node) : Prop :=
  match l with
  | nil => n = succ
  | r :: l' => exists n',
      write_at n (mmio_kind_of_typ (env r)) (kreg_index (KRpseudo r)) r n' /\ writes_at n' l' succ
  end.

Definition resume_spec (n: node) (pc: node) (loop: node) : Prop :=
  exists n1, wconst_at n (kreg_index KRpc) (Zpos pc) n1 /\ wconst_at n1 (kreg_index KRcmd) cmd_resume loop.

Definition writeback_at (n: node) (defs: list reg) (succ: node) (loop: node) : Prop :=
  exists k, writes_at n defs k /\ resume_spec k succ loop.

Definition exec_at (saved: list reg) (i: instruction) (exec: node) (loop: node) : Prop :=
  match i with
  | Iop op args res s =>
      exists k, c!exec = Some (Iop op args res k) /\ writeback_at k (res :: nil) s loop
  | Iload chunk addr args dst s =>
      exists k, c!exec = Some (Iload chunk addr args dst k) /\ writeback_at k (dst :: nil) s loop
  | Istore chunk addr args src s =>
      exists k, c!exec = Some (Istore chunk addr args src k) /\ writeback_at k nil s loop
  | Icall sig ros args res s =>
      exists k, c!exec = Some (Icall sig ros args res k) /\
                writeback_at k (res :: List.filter (fun r => negb (Pos.eqb r res)) saved) s loop
  | Ibuiltin ef args res s =>
      exists k, c!exec = Some (Ibuiltin ef args res k) /\
                writeback_at k (params_of_builtin_res res) s loop
  | Icond cond args s1 s2 =>
      exists k1 k2, c!exec = Some (Icond cond args k1 k2) /\
                    writeback_at k1 nil s1 loop /\ writeback_at k2 nil s2 loop
  | Itailcall sig ros args => c!exec = Some (Itailcall sig ros args)
  | Inop s => resume_spec exec s loop
  | Ijumptable r tbl => c!exec = Some (Ijumptable r tbl)
  | Ireturn o => c!exec = Some (Ireturn o)
  end.

Definition service_uses (saved: list reg) (i: instruction) : list reg :=
  nodup_regs (instr_uses i ++ match i with
                              | Icall _ _ _ res _ => List.filter (fun r => negb (Pos.eqb r res)) saved
                              | _ => nil
                              end).

Definition service_at (site: node) (saved: list reg) (i: instruction) (loop: node) : Prop :=
  exists exec, reads_at site (service_uses saved i) exec /\ exec_at saved i exec loop.

Fixpoint dispatch_at (fc: code) (saved: node -> list reg) (n: node) (l: list node) (loop: node) : Prop :=
  match l with
  | nil => n = loop
  | x :: l' =>
      match fc!x with
      | Some i =>
          exists site next,
             c!n = Some (Icond (Ccompluimm Ceq (Int64.repr (Zpos x))) (r_pc :: nil) site next)
          /\ service_at site (saved x) i loop
          /\ dispatch_at fc saved next l' loop
      | None => dispatch_at fc saved n l' loop
      end
  end.

Definition done_at (sg: signature) (n: node) : Prop :=
  match ret_kind sg with
  | None => c!n = Some (Ireturn None)
  | Some k => exists n', read_at n k (kreg_index KRret) r_ret n' /\ c!n' = Some (Ireturn (Some r_ret))
  end.

Record stub_shape (f: function) (live: PMap.t Regset.t) (upcalls: list node) (entry: node)
                  (sn: stub_nodes) : Prop := {
  sh_entry_spec: writes_at entry (nodup_regs (f.(fn_params) ++ live_at_entry f live)) (sn_start sn);
  sh_start_spec: wconst_at (sn_start sn) (kreg_index KRcmd) cmd_start (sn_loop sn);
  sh_loop_spec: c!(sn_loop sn) = Some (Inop (sn_poll sn));
  sh_poll_spec: read_at (sn_poll sn) MK_i64 (kreg_index KRstatus) r_status (sn_isdone sn);
  sh_isdone_spec: c!(sn_isdone sn) = Some (Icond (Ccompluimm Ceq (Int64.repr st_done)) (r_status :: nil) (sn_done sn) (sn_isup sn));
  sh_isup_spec: c!(sn_isup sn) = Some (Icond (Ccompluimm Ceq (Int64.repr st_upcall)) (r_status :: nil) (sn_upcall sn) (sn_loop sn));
  sh_upcall_spec: read_at (sn_upcall sn) MK_i64 (kreg_index KRpc) r_pc (sn_disp sn);
  sh_disp_spec: dispatch_at f.(fn_code) (live_after live) (sn_disp sn) upcalls (sn_loop sn);
  sh_done_spec: done_at f.(fn_sig) (sn_done sn)
}.

End CODE.

(** ** The builders produce code of that shape *)

Lemma mmio_read_good k idx dst succ: good (mmio_read uid r_unit r_idx k idx dst succ).
Proof. unfold mmio_read. eauto 10 with good. Qed.

Lemma mmio_write_good k idx src succ: good (mmio_write uid r_unit r_idx r_void k idx src succ).
Proof. unfold mmio_write. eauto 10 with good. Qed.

Lemma mmio_write_const_good idx v succ: good (mmio_write_const uid r_unit r_idx r_tmp r_void idx v succ).
Proof. unfold mmio_write_const. apply bbind_good. apply mmio_write_good. eauto with good. Qed.

Lemma read_reg_good r succ: good (read_reg uid env r_unit r_idx r succ).
Proof. apply mmio_read_good. Qed.

Lemma write_reg_good r succ: good (write_reg uid env r_unit r_idx r_void r succ).
Proof. apply mmio_write_good. Qed.

Lemma resume_at_good pc loop: good (resume_at uid r_unit r_idx r_tmp r_void pc loop).
Proof. unfold resume_at. apply bbind_good; intros; apply mmio_write_const_good. Qed.

Lemma writeback_good defs s loop: good (writeback uid env r_unit r_idx r_tmp r_void defs s loop).
Proof.
  unfold writeback. apply bbind_good. apply resume_at_good.
  intros; apply bfold_right_good; intros; apply write_reg_good.
Qed.

#[local] Hint Resolve mmio_read_good mmio_write_good mmio_write_const_good read_reg_good
  write_reg_good resume_at_good writeback_good : good.

Lemma service_exec_good sg saved i loop: good (service_exec uid env r_unit r_idx r_tmp r_void sg saved i loop).
Proof. unfold service_exec. destruct i; eauto 10 with good. Qed.

#[local] Hint Resolve service_exec_good : good.

Lemma service_good sg saved i loop: good (service uid env r_unit r_idx r_tmp r_void sg saved i loop).
Proof.
  unfold service. apply bbind_good.
  - apply service_exec_good.
  - intros; apply bfold_right_good; intros; apply read_reg_good.
Qed.

#[local] Hint Resolve service_good : good.

Lemma dispatch_good sg saved fc l loop: good (dispatch uid env r_unit r_idx r_tmp r_pc r_void sg saved fc l loop).
Proof.
  unfold dispatch. apply bfold_right_good. intros n next. destruct (fc!n); eauto with good.
Qed.

#[local] Hint Resolve dispatch_good : good.

Lemma mmio_read_sat k idx dst succ:
  sat (mmio_read uid r_unit r_idx k idx dst succ) (fun c n => read_at c n k idx dst succ).
Proof.
  intros s n s' H W c INCL. unfold mmio_read in H.
  bsplit H. bsplit H.
  exists x0, x. split; [|split].
  - eapply emit_sat; eauto.
  - eapply emit_sat; eauto.
  - eapply emit_sat; eauto.
Qed.

Lemma mmio_write_sat k idx src succ:
  sat (mmio_write uid r_unit r_idx r_void k idx src succ) (fun c n => write_at c n k idx src succ).
Proof.
  intros s n s' H W c INCL. unfold mmio_write in H.
  bsplit H. bsplit H.
  exists x0, x. split; [|split].
  - eapply emit_sat; eauto.
  - eapply emit_sat; eauto.
  - eapply emit_sat; eauto.
Qed.

Lemma mmio_write_const_sat idx v succ:
  sat (mmio_write_const uid r_unit r_idx r_tmp r_void idx v succ) (fun c n => wconst_at c n idx v succ).
Proof.
  intros s n s' H W c INCL. unfold mmio_write_const in H.
  bsplit H. exists x. split.
  - eapply emit_sat; eauto.
  - eapply mmio_write_sat; eauto.
Qed.

Lemma reads_sat l succ:
  sat (bfold_right (read_reg uid env r_unit r_idx) l succ) (fun c n => reads_at c n l succ).
Proof.
  induction l as [|r l IH]; intros s n s' H W c INCL; cbn in *.
  - inv H. auto.
  - bsplit H. exists x. split.
    + eapply mmio_read_sat; eauto.
    + eapply IH; eauto.
Qed.

Lemma writes_sat l succ:
  sat (bfold_right (write_reg uid env r_unit r_idx r_void) l succ) (fun c n => writes_at c n l succ).
Proof.
  induction l as [|r l IH]; intros s n s' H W c INCL; cbn in *.
  - inv H. auto.
  - bsplit H. exists x. split.
    + eapply mmio_write_sat; eauto.
    + eapply IH; eauto.
Qed.

Lemma resume_sat pc loop:
  sat (resume_at uid r_unit r_idx r_tmp r_void pc loop) (fun c n => resume_spec c n pc loop).
Proof.
  intros s n s' H W c INCL. unfold resume_at in H.
  bsplit H. exists x. split.
  - eapply mmio_write_const_sat; eauto.
  - eapply mmio_write_const_sat; eauto.
Qed.

Lemma writeback_sat defs succ loop:
  sat (writeback uid env r_unit r_idx r_tmp r_void defs succ loop) (fun c n => writeback_at c n defs succ loop).
Proof.
  intros s n s' H W c INCL. unfold writeback in H.
  bsplit H. exists x. split.
  - eapply writes_sat; eauto.
  - eapply resume_sat; eauto.
Qed.

Ltac emit_then H :=
  bsplit H; eexists; split; [eapply emit_sat; eauto | eapply writeback_sat; eauto].

Lemma service_exec_sat sg saved i loop:
  sat (service_exec uid env r_unit r_idx r_tmp r_void sg saved i loop) (fun c n => exec_at c saved i n loop).
Proof.
  intros s x s' E W c INCL. unfold service_exec in E. destruct i; cbv beta iota in E; cbn.
  - eapply resume_sat; eauto.
  - emit_then E.
  - emit_then E.
  - emit_then E.
  - emit_then E.
  - eapply emit_sat; eauto.
  - emit_then E.
  - bsplit E. bsplit E. exists x0, x1. split; [|split].
    + eapply emit_sat; eauto.
    + eapply writeback_sat; eauto.
    + eapply writeback_sat; eauto.
  - eapply emit_sat; eauto.
  - eapply emit_sat; eauto.
Qed.

Lemma service_sat sg saved i loop:
  sat (service uid env r_unit r_idx r_tmp r_void sg saved i loop) (fun c n => service_at c n saved i loop).
Proof.
  intros s n s' H W c INCL. unfold service in H.
  bsplit H.
  exists x. split; [eapply reads_sat; eauto | eapply service_exec_sat; eauto].
Qed.

Lemma dispatch_sat sg saved fc l loop:
  sat (dispatch uid env r_unit r_idx r_tmp r_pc r_void sg saved fc l loop)
      (fun c n => dispatch_at c fc saved n l loop).
Proof.
  unfold dispatch. induction l as [|x l IH]; intros s n s' H W c INCL; cbn in *.
  - unfold bret in H. inv H. auto.
  - bsplit H. destruct (fc!x) as [i|].
    + bsplit H. exists x1, x0. split; [|split].
      * eapply emit_sat; eauto.
      * eapply service_sat; eauto.
      * eapply IH; eauto.
    + unfold bret in H. inv H. eapply IH; eauto.
Qed.

Lemma stub_code_shape f live upcalls s0 entry s:
  stub_code uid env r_unit r_idx r_tmp r_status r_pc r_ret r_void f live upcalls s0 = (entry, s) ->
  wf_bs s0 ->
  exists sn, stub_shape s.(b_code) f live upcalls entry sn.
Proof.
  intros H W0. unfold stub_code in H.
  apply bbind_inv in H. destruct H as (loop & s1 & E1 & H).
  unfold reserve in E1. inv E1.
  set (s1 := {| b_nextnode := Pos.succ (b_nextnode s0); b_code := b_code s0 |}) in *.
  assert (W1: wf_bs s1).
  { intros n Hn. apply W0. cbn in Hn. unfold Ple in *; lia. }
  (* the code after [fill] *)
  apply bbind_inv in H. destruct H as (n_done & s2 & E2 & H).
  apply bbind_inv in H. destruct H as (n_disp & s3 & E3 & H).
  apply bbind_inv in H. destruct H as (n_upcall & s4 & E4 & H).
  apply bbind_inv in H. destruct H as (n_isup & s5 & E5 & H).
  apply bbind_inv in H. destruct H as (n_isdone & s6 & E6 & H).
  apply bbind_inv in H. destruct H as (n_poll & s7 & E7 & H).
  apply bbind_inv in H. destruct H as (u & s8 & E8 & H).
  apply bbind_inv in H. destruct H as (n_start & s9 & E9 & H).
  assert (G2: good (match ret_kind (fn_sig f) with
                    | Some k => bdo n <- emit (Ireturn (Some r_ret)); mmio_read uid r_unit r_idx k (kreg_index KRret) r_ret n
                    | None => emit (Ireturn None)
                    end)).
  { destruct (ret_kind (fn_sig f)); eauto with good. }
  destruct (G2 _ _ _ E2 W1) as [W2 I2].
  destruct (dispatch_good _ _ _ _ _ _ _ _ E3 W2) as [W3 I3].
  destruct (mmio_read_good _ _ _ _ _ _ _ E4 W3) as [W4 I4].
  destruct (emit_spec _ _ _ _ E5 W4) as (W5 & I5 & C5).
  destruct (emit_spec _ _ _ _ E6 W5) as (W6 & I6 & C6).
  destruct (mmio_read_good _ _ _ _ _ _ _ E7 W6) as [W7 I7].
  (* fill *)
  unfold fill in E8. inv E8.
  set (s8 := {| b_nextnode := b_nextnode s7; b_code := PTree.set (b_nextnode s0) (Inop n_poll) (b_code s7) |}) in *.
  assert (I17: incr s1 s7).
  { apply incr_trans with s2; [exact I2|]. apply incr_trans with s3; [exact I3|].
    apply incr_trans with s4; [exact I4|]. apply incr_trans with s5; [exact I5|].
    apply incr_trans with s6; [exact I6|]. exact I7. }
  assert (LOOPNONE: (b_code s7) ! (b_nextnode s0) = None).
  { destruct I17 as [_ E]. rewrite E. cbn. apply W0. unfold Ple; lia. cbn. unfold Plt; lia. }
  assert (LOOPLT: Plt (b_nextnode s0) (b_nextnode s7)).
  { destruct I17 as [A _]. cbn in A. unfold Plt, Ple in *; lia. }
  assert (W8: wf_bs s8).
  { intros n Hn. cbn in *. rewrite PTree.gso. apply W7; auto. intro; subst; unfold Plt, Ple in *; lia. }
  assert (I78: incl (b_code s7) (b_code s8)).
  { intros n i Hn. cbn. rewrite PTree.gso; auto. intro; subst; congruence. }
  destruct (mmio_write_const_good _ _ _ _ _ _ E9 W8) as [W9 I9].
  destruct (bfold_right_good _ _ _ (fun r n => write_reg_good r n) _ _ _ H W9) as [W10 I10].
  (* inclusions into the final code *)
  assert (INC9: incl (b_code s9) (b_code s)) by (apply incr_incl; auto).
  assert (INC8: incl (b_code s8) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC7: incl (b_code s7) (b_code s)) by (eapply incl_trans; eauto).
  assert (INC6: incl (b_code s6) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC5: incl (b_code s5) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC4: incl (b_code s4) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC3: incl (b_code s3) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC2: incl (b_code s2) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  exists (mk_nodes (b_nextnode s0) n_poll n_isdone n_isup n_upcall n_disp n_done n_start).
  constructor; cbn.
  - eapply writes_sat; eauto. apply incl_refl.
  - eapply mmio_write_const_sat; eauto.
  - apply INC8. cbn. apply PTree.gss.
  - eapply mmio_read_sat; eauto.
  - apply INC6; exact C6.
  - apply INC5; exact C5.
  - eapply mmio_read_sat; eauto.
  - eapply dispatch_sat; eauto.
  - unfold done_at. destruct (ret_kind (fn_sig f)) as [k|].
    + apply bbind_inv in E2. destruct E2 as (n & s1' & E21 & E22).
      destruct (emit_spec _ _ _ _ E21 W1) as (W1' & _ & C1').
      destruct (mmio_read_good _ _ _ _ _ _ _ E22 W1') as [_ I1'].
      exists n. split.
      * eapply mmio_read_sat; eauto.
      * apply INC2. eapply incr_incl; eauto.
    + eapply emit_sat; eauto.
Qed.

End SPEC.

(** ** [transl_stub] *)

(** The scratch registers of the stub of [f] (see [transl_stub]). *)
Notation sr1 f := (Pos.succ (max_reg_function f)).
Notation sr2 f := (Pos.succ (sr1 f)).
Notation sr3 f := (Pos.succ (sr2 f)).
Notation sr4 f := (Pos.succ (sr3 f)).
Notation sr5 f := (Pos.succ (sr4 f)).
Notation sr6 f := (Pos.succ (sr5 f)).
Notation sr7 f := (Pos.succ (sr6 f)).

Definition stub_params (id: ident) (f: function) (env: regenv) : sparams :=
  mk_sparams (unit_id_of id) env (sr1 f) (sr2 f) (sr3 f) (sr4 f) (sr5 f) (sr6 f) (sr7 f).

Lemma transl_stub_shape id f upcalls tf:
  transl_stub id f upcalls = OK tf ->
  exists env live,
     type_function f = OK env
  /\ types_exact f env = true
  /\ Liveness.analyze (strict_function f) = Some live
  /\ stub_bounds_ok f = true
  /\ (forall r, In r (live_at_entry f live ++ List.concat (List.map (live_after live) upcalls)) ->
      Ple r (max_reg_function f) /\ In r (used_regs f))
  /\ tf.(fn_sig) = f.(fn_sig)
  /\ tf.(fn_params) = f.(fn_params)
  /\ tf.(fn_stacksize) = f.(fn_stacksize)
  /\ exists sn, stub_shape (stub_params id f env) tf.(fn_code) f live upcalls tf.(fn_entrypoint) sn.
Proof.
  unfold transl_stub. intros H.
  destruct (stub_bounds_ok f) eqn:B; cbn [negb] in H; [|discriminate].
  destruct (KIRwf.kd_wf (transl_function id f)); cbn [negb] in H; [|discriminate].
  destruct (type_function f) as [env|] eqn:T; cbn [bind] in H; [|discriminate].
  destruct (types_exact f env) eqn:TE; cbn [negb] in H; [|discriminate].
  destruct (analyze (strict_function f)) as [live|] eqn:A; [|discriminate].
  match type of H with
  | (if negb ?b then _ else _) = _ => destruct b eqn:R; cbn [negb] in H; [|discriminate]
  end.
  cbv zeta in H.
  match type of H with
  | match ?m with pair _ _ => _ end = _ => destruct m as [entry s] eqn:S
  end.
  injection H; intros <-.
  exists env, live. split; auto.
  split; auto. split; auto. split; auto. split.
  { intros r IN. rewrite forallb_forall in R. apply R in IN. apply andb_prop in IN. destruct IN as [IN U].
    apply Pos.leb_le in IN. split; [exact IN | exact (in_used_ok f r U)]. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (stub_code_shape (stub_params id f env) f live upcalls _ _ _ S
           (fun n _ => PTree.gempty instruction n)).
Qed.
