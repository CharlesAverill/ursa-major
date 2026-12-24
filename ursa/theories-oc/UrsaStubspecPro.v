(** * Ursa Major: relational description of the stubs of fast units
    ([HWStub.stub_code_pro], [HWStub.transl_stub_pro]).  They differ from
    [stub_code] at entry: the stub first runs the function's prologue (the [Oleal]
    instructions that HWAddr placed at the entry: base addresses, which
    only the CPU knows), then sends the parameters, the registers live
    at entry and the prologue's registers, then starts the unit, which
    starts after the prologue. *)

Require Import Coqlib Maps Errors AST Integers Values Op Registers RTL.
Require Import RTLtyping Liveness.
Require Import KIR KIRwf RTLtoKIR HWStub UrsaStubspec.

Local Open Scope bm_scope.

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

(** The prologue, from [n] to [succ]. *)
Fixpoint pro_at (n: node) (pro: list (reg * operation)) (succ: node) : Prop :=
  match pro with
  | nil => n = succ
  | (r, op) :: l => exists n', c!n = Some (Iop op nil r n') /\ pro_at n' l succ
  end.

(** The service sites, which do not read the registers that the stub
    keeps. *)
Definition service_keep_at (keep: PTree.t unit) (site: node) (saved: list reg) (i: instruction) (loop: node) : Prop :=
  exists exec, reads_at P c site (List.filter (fun r => negb (kept keep r)) (service_uses saved i)) exec /\
               exec_at P c saved i exec loop.

Fixpoint dispatch_keep_at (keep: PTree.t unit) (fc: code) (saved: node -> list reg) (n: node)
                          (l: list node) (loop: node) : Prop :=
  match l with
  | nil => n = loop
  | x :: l' =>
      match fc!x with
      | Some i =>
          exists site next,
             c!n = Some (Icond (Ccompluimm Ceq (Int64.repr (Zpos x))) (r_pc :: nil) site next)
          /\ service_keep_at keep site (saved x) i loop
          /\ dispatch_keep_at keep fc saved next l' loop
      | None => dispatch_keep_at keep fc saved n l' loop
      end
  end.

Record stub_shape_pro (f: function) (live: PMap.t Regset.t) (upcalls: list node)
                      (pro: list (reg * operation)) (keep: PTree.t unit) (entry: node) (sn: stub_nodes) : Prop := {
  shp_entry_spec: exists send,
     pro_at entry pro send /\
     writes_at P c send (nodup_regs (f.(fn_params) ++ live_at_entry f live ++ List.map fst pro)) (sn_start sn);
  shp_start_spec: wconst_at P c (sn_start sn) (kreg_index KRcmd) cmd_start (sn_loop sn);
  shp_loop_spec: c!(sn_loop sn) = Some (Inop (sn_poll sn));
  shp_poll_spec: read_at P c (sn_poll sn) MK_i64 (kreg_index KRstatus) r_status (sn_isdone sn);
  shp_isdone_spec: c!(sn_isdone sn) = Some (Icond (Ccompluimm Ceq (Int64.repr st_done)) (r_status :: nil) (sn_done sn) (sn_isup sn));
  shp_isup_spec: c!(sn_isup sn) = Some (Icond (Ccompluimm Ceq (Int64.repr st_upcall)) (r_status :: nil) (sn_upcall sn) (sn_loop sn));
  shp_upcall_spec: read_at P c (sn_upcall sn) MK_i64 (kreg_index KRpc) r_pc (sn_disp sn);
  shp_disp_spec: dispatch_keep_at keep f.(fn_code) (live_after live) (sn_disp sn) upcalls (sn_loop sn);
  shp_done_spec: done_at P c f.(fn_sig) (sn_done sn)
}.

End CODE.

Lemma pro_sat pro succ:
  sat (bfold_right (fun ro k => emit (Iop (snd ro) nil (fst ro) k)) pro succ)
      (fun c n => pro_at c n pro succ).
Proof.
  induction pro as [|[r op] pro IH]; intros s n s' H W c INCL; cbn in *.
  - inv H. auto.
  - bsplit H. exists x. split.
    + eapply emit_sat; eauto.
    + eapply IH; eauto.
Qed.

Lemma service_keep_good keep sg saved i loop:
  good (service_keep uid env r_unit r_idx r_tmp r_void keep sg saved i loop).
Proof.
  unfold service_keep. apply bbind_good; [apply service_exec_good|].
  intros. apply bfold_right_good. intros. apply read_reg_good.
Qed.

#[local] Hint Resolve emit_good bret_good service_keep_good : good.

Lemma dispatch_keep_good keep sg saved fc l loop:
  good (dispatch_keep uid env r_unit r_idx r_tmp r_pc r_void keep sg saved fc l loop).
Proof.
  unfold dispatch_keep. apply bfold_right_good. intros n next. destruct (fc!n); [|apply bret_good].
  apply bbind_good; [apply service_keep_good | intros; apply emit_good].
Qed.

Lemma service_keep_sat keep sg saved i loop:
  sat (service_keep uid env r_unit r_idx r_tmp r_void keep sg saved i loop)
      (fun c n => service_keep_at c keep n saved i loop).
Proof.
  intros s n s' H W c INCL. unfold service_keep in H.
  apply bbind_inv in H. destruct H as (x & s1 & E & H).
  destruct (service_exec_good P _ _ _ _ _ _ _ E W) as [W1 I1].
  assert (G: good (bfold_right (read_reg uid env r_unit r_idx)
                     (List.filter (fun r => negb (kept keep r)) (service_reads saved i)) x)).
  { apply bfold_right_good. intros. apply read_reg_good. }
  destruct (G _ _ _ H W1) as [W2 I2].
  exists x. split. eapply reads_sat; eauto.
  eapply service_exec_sat; eauto. eapply incl_trans; [apply incr_incl; eauto | auto].
Qed.

Lemma dispatch_keep_sat keep sg saved fc l loop:
  sat (dispatch_keep uid env r_unit r_idx r_tmp r_pc r_void keep sg saved fc l loop)
      (fun c n => dispatch_keep_at c keep fc saved n l loop).
Proof.
  unfold dispatch_keep. induction l as [|x l IH]; intros s n s' H W c INCL; cbn in *.
  - unfold bret in H. inv H. auto.
  - bsplit H. destruct (fc!x) as [i|].
    + bsplit H. exists x1, x0. split; [|split].
      * eapply emit_sat; eauto.
      * eapply service_keep_sat; eauto.
      * eapply IH; eauto.
    + unfold bret in H. inv H. eapply IH; eauto.
Qed.

Lemma stub_code_pro_shape f live upcalls pro keep s0 entry s:
  stub_code_pro uid env r_unit r_idx r_tmp r_status r_pc r_ret r_void f live upcalls pro keep s0 = (entry, s) ->
  wf_bs s0 ->
  exists sn, stub_shape_pro s.(b_code) f live upcalls pro keep entry sn.
Proof.
  intros H W0. unfold stub_code_pro in H.
  apply bbind_inv in H. destruct H as (loop & s1 & E1 & H).
  unfold reserve in E1. inv E1.
  set (s1 := {| b_nextnode := Pos.succ (b_nextnode s0); b_code := b_code s0 |}) in *.
  assert (W1: wf_bs s1).
  { intros n Hn. apply W0. cbn in Hn. unfold Ple in *; lia. }
  apply bbind_inv in H. destruct H as (n_done & s2 & E2 & H).
  cbv zeta in H.
  apply bbind_inv in H. destruct H as (n_disp & s3 & E3 & H).
  apply bbind_inv in H. destruct H as (n_upcall & s4 & E4 & H).
  apply bbind_inv in H. destruct H as (n_isup & s5 & E5 & H).
  apply bbind_inv in H. destruct H as (n_isdone & s6 & E6 & H).
  apply bbind_inv in H. destruct H as (n_poll & s7 & E7 & H).
  apply bbind_inv in H. destruct H as (u & s8 & E8 & H).
  apply bbind_inv in H. destruct H as (n_start & s9 & E9 & H).
  apply bbind_inv in H. destruct H as (n_send & s10 & E10 & H).
  assert (G2: good (match ret_kind (fn_sig f) with
                    | Some k => bdo n <- emit (Ireturn (Some r_ret)); mmio_read uid r_unit r_idx k (kreg_index KRret) r_ret n
                    | None => emit (Ireturn None)
                    end)).
  { destruct (ret_kind (fn_sig f)).
    - apply bbind_good; [apply emit_good | intros; apply mmio_read_good].
    - apply emit_good. }
  destruct (G2 _ _ _ E2 W1) as [W2 I2].
  destruct (dispatch_keep_good _ _ _ _ _ _ _ _ _ E3 W2) as [W3 I3].
  destruct (mmio_read_good P _ _ _ _ _ _ _ E4 W3) as [W4 I4].
  destruct (emit_spec _ _ _ _ E5 W4) as (W5 & I5 & C5).
  destruct (emit_spec _ _ _ _ E6 W5) as (W6 & I6 & C6).
  destruct (mmio_read_good P _ _ _ _ _ _ _ E7 W6) as [W7 I7].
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
  destruct (mmio_write_const_good P _ _ _ _ _ _ E9 W8) as [W9 I9].
  destruct (bfold_right_good _ _ _ (fun r n => write_reg_good P r n) _ _ _ E10 W9) as [W10 I10].
  assert (GP: forall l k, good (bfold_right (fun ro k => emit (Iop (snd ro) nil (fst ro) k)) l k)).
  { intros. apply bfold_right_good. intros. apply emit_good. }
  destruct (GP _ _ _ _ _ H W10) as [W11 I11].
  assert (INC10: incl (b_code s10) (b_code s)) by (apply incr_incl; auto).
  assert (INC9: incl (b_code s9) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC8: incl (b_code s8) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC7: incl (b_code s7) (b_code s)) by (eapply incl_trans; eauto).
  assert (INC6: incl (b_code s6) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC5: incl (b_code s5) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC4: incl (b_code s4) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC3: incl (b_code s3) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  assert (INC2: incl (b_code s2) (b_code s)) by (eapply incl_trans; [apply incr_incl; eauto|]; auto).
  exists (mk_nodes (b_nextnode s0) n_poll n_isdone n_isup n_upcall n_disp n_done n_start).
  constructor; cbn.
  - exists n_send. split.
    + eapply pro_sat; eauto. apply incl_refl.
    + eapply writes_sat; eauto.
  - eapply mmio_write_const_sat; eauto.
  - apply INC8. cbn. apply PTree.gss.
  - eapply mmio_read_sat; eauto.
  - apply INC6; exact C6.
  - apply INC5; exact C5.
  - eapply mmio_read_sat; eauto.
  - eapply dispatch_keep_sat; eauto.
  - unfold done_at. destruct (ret_kind (fn_sig f)) as [k|].
    + apply bbind_inv in E2. destruct E2 as (n & s1' & E21 & E22).
      destruct (emit_spec _ _ _ _ E21 W1) as (W1' & _ & C1').
      destruct (mmio_read_good P _ _ _ _ _ _ _ E22 W1') as [_ I1'].
      exists n. split.
      * eapply mmio_read_sat; eauto.
      * apply INC2. eapply incr_incl; eauto.
    + eapply emit_sat; eauto.
Qed.

End SPEC.

Lemma transl_stub_pro_shape id f d pro tf:
  transl_stub_pro id f d pro = OK tf ->
  exists env live,
     type_function f = OK env
  /\ types_exact f env = true
  /\ Liveness.analyze (strict_function f) = Some live
  /\ stub_bounds_ok f = true
  /\ kd_wf d = true
  /\ (forall r, In r (live_at_entry f live ++ List.map fst pro ++
                      List.concat (List.map (live_after live) d.(kd_upcalls))) ->
      Ple r (max_reg_function f) /\ In r (used_regs f))
  /\ tf.(fn_sig) = f.(fn_sig)
  /\ tf.(fn_params) = f.(fn_params)
  /\ tf.(fn_stacksize) = f.(fn_stacksize)
  /\ exists sn, stub_shape_pro (stub_params id f env) tf.(fn_code) f live d.(kd_upcalls) pro
                              (stub_keep f d.(kd_upcalls) (keep_cand f pro)) tf.(fn_entrypoint) sn.
Proof.
  unfold transl_stub_pro. intros H.
  destruct (stub_bounds_ok f) eqn:B; cbn [negb] in H; [|discriminate].
  destruct (kd_wf d) eqn:KW; cbn [negb] in H; [|discriminate].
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
  split; auto. split; auto. split; auto. split; auto. split.
  { intros r IN. rewrite forallb_forall in R. apply R in IN. apply andb_prop in IN. destruct IN as [IN U].
    apply Pos.leb_le in IN. split; [exact IN | exact (in_used_ok f r U)]. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (stub_code_pro_shape (stub_params id f env) f live (kd_upcalls d) pro _ _ _ _ S
           (fun n _ => PTree.gempty instruction n)).
Qed.

(** ** The registers that the stub keeps *)

Lemma stub_keep_ok f upcalls cand r:
  kept (stub_keep f upcalls cand) r = true ->
  Ple r (max_reg_function f) /\
  forall n i, f.(fn_code)!n = Some i -> ~ In n upcalls -> ~ In r (ndefs i).
Proof.
  unfold kept, stub_keep. cbv zeta.
  set (m := max_reg_function f).
  set (ups := fold_left (fun t n => PTree.set n tt t) upcalls (PTree.empty unit)).
  assert (UPS: forall n, ups!n <> None -> In n upcalls).
  { unfold ups. assert (G: forall l t n, (fold_left (fun t n => PTree.set n tt t) l t)!n <> None -> In n l \/ t!n <> None).
    { induction l as [|x l IH]; cbn; intros t n H; auto. destruct (IH _ _ H) as [|H']; auto.
      rewrite PTree.gsspec in H'. destruct (peq n x); auto. }
    intros n H. destruct (G _ _ _ H) as [|H']; auto. rewrite PTree.gempty in H'. congruence. }
  set (k0 := fold_left (fun k r => if Pos.leb r m then PTree.set r tt k else k) cand (PTree.empty unit)).
  assert (K0: k0!r <> None -> Ple r m).
  { unfold k0. assert (G: forall l k, (k!r <> None -> Ple r m) ->
      (fold_left (fun k r => if Pos.leb r m then PTree.set r tt k else k) l k)!r <> None -> Ple r m).
    { induction l as [|x l IH]; cbn; intros k H; auto. apply IH.
      destruct (Pos.leb_spec x m); auto. rewrite PTree.gsspec. destruct (peq r x); auto. subst; auto. }
    apply G. rewrite PTree.gempty. congruence. }
  assert (REM: forall l k, (fold_left (fun (k: PTree.t unit) r => PTree.remove r k) l k)!r <> None ->
                 k!r <> None /\ ~ In r l).
  { induction l as [|x l IH]; cbn; intros k H; auto. destruct (IH _ H) as [A B].
    rewrite PTree.grspec in A. destruct (PTree.elt_eq r x); [congruence|]. split; auto. intros [E|E]; auto. }
  rewrite PTree.fold_spec.
  assert (G: forall l k,
    (fold_left (fun (a: PTree.t unit) p => match ups!(fst p) with Some _ => a
                           | None => fold_left (fun k r => PTree.remove r k) (ndefs (snd p)) a end) l k)!r <> None ->
    k!r <> None /\ forall n i, In (n, i) l -> ~ In n upcalls -> ~ In r (ndefs i)).
  { induction l as [|[n i] l IH]; cbn [fold_left fst snd]; intros k H.
    - split; auto; intros ? ? [].
    - destruct (IH _ H) as [A B]. destruct (ups!n) eqn:U.
      + split; auto. intros n0 i0 [E|I] NU; eauto. inv E. exfalso. apply NU. apply UPS. congruence.
      + destruct (REM _ _ A) as [A1 A2]. split; auto. intros n0 i0 [E|I] NU; eauto. inv E. auto. }
  intros KP.
  assert (N: k0!r <> None /\ forall n i, In (n, i) (PTree.elements (fn_code f)) -> ~ In n upcalls -> ~ In r (ndefs i)).
  { apply G. intros E.
    pose proof (eq_trans (f_equal (fun o: option unit => match o with Some _ => true | None => false end) (eq_sym E)) KP) as X.
    discriminate X. }
  destruct N as [N1 N2]. split; auto. intros n i C. apply N2. apply PTree.elements_correct; auto.
Qed.
