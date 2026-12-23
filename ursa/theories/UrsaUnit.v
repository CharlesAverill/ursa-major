(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Layer 2, cycle level: the circuit generated for a hardware         *)
(*  function (its KIR rule, run once per clock cycle, and its MMIO     *)
(*  register map) refines the value-level unit of UrsaDevice.v,        *)
(*  modulo the encoding of values as 64-bit vectors (UrsaCircuit.v).   *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import KIR.
Require Import RTLtoKIR.
Require Import RTLtoKIRproof.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaCircuit HWArchproof.

Local Open Scope Z_scope.

(** * The dispatch tree selects the instruction at [pc] *)

Section DISPATCH.

Variable pcw: nat.
Variable W: kreg -> nat.
Variable st: kstate.
Variable pc: node.
Hypothesis PC: st KRpc = Zpos pc.

Definition keys_in (lo hi: Z) (l: list (node * instruction)) : Prop :=
  forall n j, In (n, j) l -> lo <= Zpos n < hi.

Lemma leaf_hit n i a wr st':
  n = pc -> Zpos n < two_power_nat pcw ->
  exec_kaction W st wr st' (tr_leaf pcw n i a) = exec_kaction W st wr st' (tr_instr pcw i).
Proof.
  intros -> B. unfold tr_leaf, pc_const, bin. cbn [exec_kaction eval_kexpr eval_binop].
  rewrite PC, mask_small by (split; [lia|auto]). rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma leaf_miss n i a wr st':
  n <> pc -> Zpos n < two_power_nat pcw ->
  exec_kaction W st wr st' (tr_leaf pcw n i a) = exec_kaction W st wr st' a.
Proof.
  intros N B. unfold tr_leaf, pc_const, bin. cbn [exec_kaction eval_kexpr eval_binop].
  rewrite PC, mask_small by (split; [lia|auto]).
  destruct (Z.eqb_spec (Zpos pc) (Zpos n)). congruence. reflexivity.
Qed.

Lemma chain_correct l i wr st':
  list_norepet (map fst l) -> In (pc, i) l ->
  (forall n j, In (n, j) l -> Zpos n < two_power_nat pcw) ->
  exec_kaction W st wr st'
    (List.fold_right (fun ni acc => tr_leaf pcw (fst ni) (snd ni) acc) KAskip l)
  = exec_kaction W st wr st' (tr_instr pcw i).
Proof.
  induction l as [|[n j] l IH]; intros NR IN B; [contradiction|].
  cbn [fold_right fst snd]. inversion NR as [|x y H1 H2]. clear NR. destruct IN as [E | IN].
  - injection E as E1 E2. subst n j. apply leaf_hit; eauto with coqlib.
  - assert (n <> pc). { intro; subst. apply H1. change pc with (fst (pc, i)). apply in_map; auto. }
    rewrite leaf_miss by eauto with coqlib. apply IH; eauto with coqlib.
Qed.

Lemma norepet_filter (f: node * instruction -> bool) (l: list (node * instruction)):
  list_norepet (map fst l) -> list_norepet (map fst (List.filter f l)).
Proof.
  induction l as [|[n j] l IH]; cbn; intros NR; auto. inversion NR as [|x y H1 H2]. clear NR.
  destruct (f (n, j)); cbn; auto. constructor; auto.
  intro IN. apply H1. apply list_in_map_inv in IN. destruct IN as ([n' j'] & E & IN).
  cbn in E; subst. apply filter_In in IN. change n' with (fst (n', j')). apply in_map. tauto.
Qed.

Lemma tr_range_correct fuel lo hi l i wr st':
  list_norepet (map fst l) -> In (pc, i) l -> keys_in lo hi l ->
  0 <= lo -> hi <= two_power_nat pcw ->
  exec_kaction W st wr st' (tr_range pcw fuel lo hi l) = exec_kaction W st wr st' (tr_instr pcw i).
Proof.
  revert lo hi l. induction fuel as [|fuel IH]; intros lo hi l NR IN K LO HI.
  - destruct l as [|[n j] [|x l]]; [contradiction| |].
    + destruct IN as [E|[]]. injection E as E1 E2. subst n j. cbn [tr_range].
      apply leaf_hit; auto. generalize (K pc i (or_introl eq_refl)). lia.
    + cbn [tr_range]. apply chain_correct; auto. intros n0 j0 I0. generalize (K _ _ I0). lia.
  - destruct l as [|[n j] [|[n2 j2] l]]; [contradiction| |].
    + destruct IN as [E|[]]. injection E as E1 E2. subst n j. cbn [tr_range].
      apply leaf_hit; auto. generalize (K pc i (or_introl eq_refl)). lia.
    + set (l0 := (n, j) :: (n2, j2) :: l) in *.
      assert (TWO: lo + 2 <= hi).
      { generalize (K n j (or_introl eq_refl)) (K n2 j2 (or_intror (or_introl eq_refl))).
        assert (n <> n2).
        { unfold l0 in NR. inversion NR as [|x y H1 H2]. intro E; rewrite E in H1. apply H1. cbn. auto. }
        intros. lia. }
      set (mid := (lo + hi) / 2).
      assert (MID: lo < mid < hi).
      { pose proof (Z.div_mod (lo + hi) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + hi) 2 ltac:(lia)).
        fold mid in H. lia. }
      unfold l0. cbn [tr_range]. fold l0 mid. unfold bin. cbn [exec_kaction eval_kexpr eval_binop].
      rewrite PC, (mask_small pcw mid) by lia. unfold cmp_val, bool_val.
      destruct (Z.ltb_spec (Zpos pc) mid); cbn [snd Z.eqb].
      * apply IH; try lia.
        -- apply norepet_filter; auto.
        -- apply filter_In. split; auto. apply Z.ltb_lt. cbn [fst]. lia.
        -- intros n0 j0 I0. apply filter_In in I0. destruct I0 as [I0 L0].
           cbn [fst] in L0. apply Z.ltb_lt in L0. generalize (K _ _ I0). lia.
      * apply IH; try lia.
        -- apply norepet_filter; auto.
        -- apply filter_In. split; auto. apply negb_true_iff. apply Z.ltb_ge. cbn [fst]. lia.
        -- intros n0 j0 I0. apply filter_In in I0. destruct I0 as [I0 L0].
           cbn [fst] in L0. apply negb_true_iff, Z.ltb_ge in L0. generalize (K _ _ I0). lia.
Qed.

Lemma tr_code_correct c i wr st':
  c!pc = Some i ->
  (forall n j, c!n = Some j -> Zpos n < two_power_nat pcw) ->
  exec_kaction W st wr st' (tr_code pcw c) = exec_kaction W st wr st' (tr_instr pcw i).
Proof.
  intros C B. unfold tr_code. apply tr_range_correct.
  - apply PTree.elements_keys_norepet.
  - apply PTree.elements_correct; auto.
  - intros n j IN. apply PTree.elements_complete in IN. generalize (B _ _ IN). lia.
  - lia.
  - lia.
Qed.

End DISPATCH.

(** * Executing writes *)

Definition kset (st: kstate) (r: kreg) (v: Z) : kstate :=
  fun r' => if kreg_eq r' r then v else st r'.

Lemma kset_same st r v: kset st r v r = v.
Proof. unfold kset. destruct (kreg_eq r r); congruence. Qed.

Lemma kset_other st r v r': r' <> r -> kset st r v r' = st r'.
Proof. unfold kset. intros. destruct (kreg_eq r' r); congruence. Qed.

Section EXEC.

Variable W: kreg -> nat.
Variable st: kstate.

Lemma exec_write r e wr st':
  ~ In r wr ->
  exec_kaction W st wr st' (KAwrite r e) =
  Some (r :: wr, kset st' r (mask (W r) (snd (eval_kexpr W st e)))).
Proof.
  intros N. cbn [exec_kaction]. destruct (In_dec kreg_eq r wr); [contradiction|]. reflexivity.
Qed.

Lemma exec_seq a1 a2 wr st':
  exec_kaction W st wr st' (KAseq a1 a2) =
  match exec_kaction W st wr st' a1 with
  | Some (w1, s1) => exec_kaction W st w1 s1 a2
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma exec_if_eq r w0 k a1 a2 wr st':
  exec_kaction W st wr st' (KAif (bin KEq (KEread r) (KEconst w0 k)) a1 a2) =
  if Z.eqb (st r) (mask w0 k) then exec_kaction W st wr st' a1 else exec_kaction W st wr st' a2.
Proof.
  unfold bin. cbn [exec_kaction eval_kexpr eval_binop]. unfold bool_val.
  destruct (Z.eqb (st r) (mask w0 k)); reflexivity.
Qed.

Lemma exec_if c a1 a2 wr st':
  exec_kaction W st wr st' (KAif c a1 a2) =
  if Z.eqb (snd (eval_kexpr W st c)) 0 then exec_kaction W st wr st' a2 else exec_kaction W st wr st' a1.
Proof. reflexivity. Qed.

End EXEC.

Lemma upcall_instr pcw i: needs_upcall i = true -> tr_instr pcw i = set_status st_upcall.
Proof.
  destruct i; cbn; intros N; try discriminate; auto.
  - destruct (tr_operation o l); [discriminate|auto].
  - destruct (tr_condition c l); [discriminate|auto].
Qed.

(** * The unit of one hardware function *)

Section UNIT.

Context `{P64: PTR64}.
Variable base: block -> Z.
Notation enc := (encodes (penc base)).
Variable id: ident.
Variable f: function.
Hypothesis BOUNDS: stub_bounds_ok f = true.

Notation W := (kreg_width (transl_function id f)).
Notation pcw := (pc_width f).
Notation maxpc := (max_pc_function f).

Lemma W64: pseudo_64 W.
Proof. intros r; reflexivity. Qed.

Lemma bounds_max: Zpos maxpc < two_p 62.
Proof.
  generalize BOUNDS. unfold stub_bounds_ok, stub_bounds_ok_with. intros B.
  repeat (apply andb_prop in B; destruct B as [B ?]). apply Z.ltb_lt; auto.
Qed.

Lemma bounds_succ pc i s: f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Ple s maxpc.
Proof.
  intros C IN. generalize BOUNDS. unfold stub_bounds_ok, stub_bounds_ok_with. intros B.
  apply andb_prop in B; destruct B as [B _]. apply andb_prop in B; destruct B as [_ B].
  rewrite PTree_Properties.for_all_correct in B. specialize (B _ _ C). cbv beta in B.
  assert (F: forallb (fun s => Pos.leb s maxpc) (successors_instr i) = true).
  { destruct i; auto. destruct b; auto; discriminate. }
  rewrite forallb_forall in F. apply Pos.leb_le. auto.
Qed.

Lemma bounds_entry: Ple f.(fn_entrypoint) maxpc.
Proof.
  generalize BOUNDS. unfold stub_bounds_ok, stub_bounds_ok_with. intros B.
  apply andb_prop in B; destruct B as [_ B]. apply Pos.leb_le; auto.
Qed.

Lemma pc_fits n: Ple n maxpc -> Zpos n < two_power_nat pcw.
Proof.
  intros L. unfold pc_width. rewrite two_power_nat_equiv.
  pose proof (Z.log2_nonneg (Zpos maxpc)).
  rewrite Nat2Z.inj_add, Z2Nat.id by auto.
  pose proof (Z.log2_spec (Zpos maxpc) ltac:(lia)).
  change (Z.of_nat 1) with 1. rewrite Z.add_1_r.
  unfold Ple in L. lia.
Qed.

Lemma code_fits n j: f.(fn_code)!n = Some j -> Zpos n < two_power_nat pcw.
Proof. intros C. apply pc_fits. eapply max_pc_function_sound; eauto. Qed.

Lemma mask_pc n: Ple n maxpc -> mask pcw (mask pcw (Zpos n)) = Zpos n.
Proof.
  intros L. pose proof (pc_fits n L). rewrite (mask_small pcw (Zpos n)) by lia. apply mask_small; lia.
Qed.

(** The circuit state [st] encodes the value-level unit [x]. *)
Record unit_enc (x: vunit) (st: kstate) : Prop := {
  ue_status: st KRstatus = vu_status x;
  ue_cmd: st KRcmd = vu_cmd x;
  ue_pc: st KRpc = Zpos (vu_pc x);
  ue_ret: enc (vu_ret x) (st KRret);
  ue_regs: forall r, enc (vu_regs x)#r (st (KRpseudo r));
  ue_status_rng: 0 <= vu_status x < 4;
  ue_cmd_rng: 0 <= vu_cmd x < 4;
  ue_pc_rng: Ple (vu_pc x) maxpc
}.

Lemma jumptable_eval st r n tbl s:
  st (KRpseudo r) = Int.unsigned n ->
  forall i, 0 <= i <= Int.unsigned n ->
  list_nth_z tbl (Int.unsigned n - i) = Some s ->
  eval_kexpr W st (jumptable pcw (lo32 (rd r)) tbl i) = (pcw, mask pcw (Zpos s)).
Proof.
  intros R. induction tbl as [|t tbl IH]; intros i I N; [discriminate|].
  cbn [jumptable]. unfold bin, lo32, rd. cbn [eval_kexpr eval_binop eval_unop].
  rewrite ?W64, R. cbn [eval_unop Z.of_nat]. rewrite Z.shiftr_0_r, int_unsigned_mask_32.
  rewrite (mask_small 32 i) by (change (two_power_nat 32) with Int.modulus;
                               generalize (Int.unsigned_range n); lia).
  unfold bool_val. cbn [list_nth_z] in N.
  destruct (Z.eqb_spec (Int.unsigned n) i).
  - subst i. rewrite Z.sub_diag in N. cbn in N. inv N. reflexivity.
  - cbn [snd Z.eqb]. destruct (zeq (Int.unsigned n - i) 0). lia.
    apply IH. lia. rewrite <- N. f_equal. lia.
Qed.

Theorem unit_tick m x x' st:
  realizes base m -> vtick f m x x' -> unit_enc x st ->
  exists st', kcycle W (kd_rule (transl_function id f)) st = Some st' /\ unit_enc x' st'.
Proof.
  intros REAL T E.
  assert (RULE: kd_rule (transl_function id f) = unit_rule pcw f.(fn_entrypoint) f.(fn_code))
    by reflexivity.
  unfold kcycle. rewrite RULE. unfold unit_rule, cmd_is.
  rewrite !exec_if_eq. rewrite (ue_status _ _ E), (ue_cmd _ _ E).
  change (mask ctl_width st_busy) with 1. change (mask ctl_width cmd_start) with 1.
  change (mask ctl_width cmd_resume) with 2.
  inversion T as [y S C | y S C | y i S C U | y s S C | y op args res s e v S C TR EV
                 | y c args s1 s2 e b S C TR EV | y r tbl n s S C R N | y o S C]; subst y x'.
  - (* start *)
    unfold st_busy in S. rewrite (proj2 (Z.eqb_neq _ _) S). unfold cmd_start in C. rewrite C. cbn [Z.eqb Pos.eqb].
    unfold set_pc, set_status, clear_cmd, pc_const.
    rewrite exec_seq, exec_write by auto. rewrite exec_seq, exec_write by (cbn; intuition discriminate).
    rewrite exec_write by (cbn; intuition discriminate).
    eexists; split; [reflexivity|]. cbn [eval_kexpr snd].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other, kset_same by discriminate. reflexivity.
    + rewrite kset_same. reflexivity.
    + rewrite !kset_other by discriminate. rewrite kset_same. apply mask_pc. apply bounds_entry.
    + rewrite !kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_busy; lia.
    + unfold cmd_none; lia.
    + apply bounds_entry.
  - (* resume *)
    unfold st_busy in S. rewrite (proj2 (Z.eqb_neq _ _) S). unfold cmd_resume in C. rewrite C. cbn [Z.eqb Pos.eqb].
    unfold set_status, clear_cmd.
    rewrite exec_seq, exec_write by auto. rewrite exec_write by (cbn; intuition discriminate).
    eexists; split; [reflexivity|]. cbn [eval_kexpr snd].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other, kset_same by discriminate. reflexivity.
    + rewrite kset_same. reflexivity.
    + rewrite !kset_other by discriminate. apply (ue_pc _ _ E).
    + rewrite !kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_busy; lia.
    + unfold cmd_none; lia.
    + apply (ue_pc_rng _ _ E).
  - (* upcall *)
    unfold st_busy in S. rewrite S. cbn [Z.eqb Pos.eqb].
    rewrite (tr_code_correct pcw W st (vu_pc x) (ue_pc _ _ E) _ i) by (auto; apply code_fits).
    rewrite upcall_instr by auto. unfold set_status. rewrite exec_write by auto.
    eexists; split; [reflexivity|]. cbn [eval_kexpr snd].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_same. reflexivity.
    + rewrite kset_other by discriminate. apply (ue_cmd _ _ E).
    + rewrite kset_other by discriminate. apply (ue_pc _ _ E).
    + rewrite kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r. rewrite kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_upcall; lia.
    + apply (ue_cmd_rng _ _ E).
    + apply (ue_pc_rng _ _ E).
  - (* nop *)
    unfold st_busy in S. rewrite S. cbn [Z.eqb Pos.eqb].
    rewrite (tr_code_correct pcw W st (vu_pc x) (ue_pc _ _ E) _ _) by (eauto; apply code_fits).
    cbn [tr_instr]. unfold set_pc, pc_const. rewrite exec_write by auto.
    eexists; split; [reflexivity|]. cbn [eval_kexpr snd].
    assert (L: Ple s maxpc) by (eapply bounds_succ; eauto; cbn; auto).
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other by discriminate. rewrite (ue_status _ _ E), S. reflexivity.
    + rewrite kset_other by discriminate. apply (ue_cmd _ _ E).
    + rewrite kset_same. apply mask_pc; auto.
    + rewrite kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r. rewrite kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_busy; lia.
    + apply (ue_cmd_rng _ _ E).
    + auto.
  - (* native operation *)
    unfold st_busy in S. rewrite S. cbn [Z.eqb Pos.eqb].
    rewrite (tr_code_correct pcw W st (vu_pc x) (ue_pc _ _ E) _ _) by (eauto; apply code_fits).
    cbn [tr_instr]. rewrite TR. unfold set_pc, pc_const.
    rewrite exec_seq, exec_write by auto. rewrite exec_write by (cbn; intuition discriminate).
    eexists; split; [reflexivity|]. cbn [eval_kexpr snd].
    assert (L: Ple s maxpc) by (eapply bounds_succ; eauto; cbn; auto).
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite !kset_other by discriminate. rewrite (ue_status _ _ E), S. reflexivity.
    + rewrite !kset_other by discriminate. apply (ue_cmd _ _ E).
    + rewrite kset_same. apply mask_pc; auto.
    + rewrite !kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r. rewrite kset_other by discriminate. destruct (peq r res).
      * subst r. rewrite kset_same, Regmap.gss.
        eapply tr_operation_correct; eauto. apply W64.
        intros r' _. apply (ue_regs _ _ E).
      * rewrite kset_other by congruence. rewrite Regmap.gso by auto. apply (ue_regs _ _ E).
    + unfold st_busy; lia.
    + apply (ue_cmd_rng _ _ E).
    + auto.
  - (* native condition *)
    unfold st_busy in S. rewrite S. cbn [Z.eqb Pos.eqb].
    rewrite (tr_code_correct pcw W st (vu_pc x) (ue_pc _ _ E) _ _) by (eauto; apply code_fits).
    cbn [tr_instr]. rewrite TR. rewrite exec_write by auto.
    eexists; split; [reflexivity|]. cbn [eval_kexpr].
    erewrite (tr_condition_correct base W W64 st m REAL c args e (vu_regs x) b TR)
      by (eauto; intros r' _; apply (ue_regs _ _ E)).
    assert (L: Ple (if b then s1 else s2) maxpc)
      by (eapply bounds_succ; eauto; destruct b; cbn; auto).
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other by discriminate. rewrite (ue_status _ _ E), S. reflexivity.
    + rewrite kset_other by discriminate. apply (ue_cmd _ _ E).
    + rewrite kset_same. unfold pc_const. destruct b; cbn [bit Z.eqb eval_kexpr snd]; apply mask_pc; auto.
    + rewrite kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r. rewrite kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_busy; lia.
    + apply (ue_cmd_rng _ _ E).
    + auto.
  - (* jump table *)
    unfold st_busy in S. rewrite S. cbn [Z.eqb Pos.eqb].
    rewrite (tr_code_correct pcw W st (vu_pc x) (ue_pc _ _ E) _ _) by (eauto; apply code_fits).
    cbn [tr_instr]. rewrite exec_write by auto.
    eexists; split; [reflexivity|].
    assert (RE: st (KRpseudo r) = Int.unsigned n).
    { generalize (ue_regs _ _ E r). rewrite R. auto. }
    rewrite (jumptable_eval st r n tbl s RE 0)
      by (first [rewrite Z.sub_0_r; auto | generalize (Int.unsigned_range n); lia]).
    cbn [snd].
    assert (L: Ple s maxpc) by (eapply bounds_succ; eauto; cbn; eapply list_nth_z_in; eauto).
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other by discriminate. rewrite (ue_status _ _ E), S. reflexivity.
    + rewrite kset_other by discriminate. apply (ue_cmd _ _ E).
    + rewrite kset_same. apply mask_pc; auto.
    + rewrite kset_other by discriminate. apply (ue_ret _ _ E).
    + intros r'. rewrite kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_busy; lia.
    + apply (ue_cmd_rng _ _ E).
    + auto.
  - (* return *)
    unfold st_busy in S. rewrite S. cbn [Z.eqb Pos.eqb].
    rewrite (tr_code_correct pcw W st (vu_pc x) (ue_pc _ _ E) _ _) by (eauto; apply code_fits).
    assert (EX: exists e, tr_instr pcw (Ireturn o) = KAseq (KAwrite KRret e) (set_status st_done)
                         /\ enc (regmap_optget o Vundef (vu_regs x)) (mask 64 (snd (eval_kexpr W st e)))).
    { destruct o as [r|]; cbn [tr_instr regmap_optget]; eexists; split; eauto.
      - unfold rd. cbn [eval_kexpr snd]. apply enc_mask. apply (ue_regs _ _ E).
      - exact I. }
    destruct EX as (e & TI & ENC). rewrite TI. unfold set_status.
    rewrite exec_seq, exec_write by auto. rewrite exec_write by (cbn; intuition discriminate).
    eexists; split; [reflexivity|]. cbn [eval_kexpr snd].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_same. reflexivity.
    + rewrite !kset_other by discriminate. apply (ue_cmd _ _ E).
    + rewrite !kset_other by discriminate. apply (ue_pc _ _ E).
    + rewrite kset_other, kset_same by discriminate. exact ENC.
    + intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ E).
    + unfold st_done; lia.
    + apply (ue_cmd_rng _ _ E).
    + apply (ue_pc_rng _ _ E).
Qed.

End UNIT.

(** * The MMIO register map of the circuit *)

(** What a bus read of word [idx] returns (the 64-bit contents of the
    register at that index), and what a bus write of [z] to it does.
    These mirror [vread] and [vwrite]; [hwgen] wires the Kôika
    registers to the bus with this map. *)
Definition kread (st: kstate) (idx: Z) : Z :=
  if zeq idx (kreg_index KRstatus) then st KRstatus
  else if zeq idx (kreg_index KRpc) then st KRpc
  else if zeq idx (kreg_index KRret) then st KRret
  else if zeq idx (kreg_index KRcmd) then st KRcmd
  else if zlt 16 idx then st (KRpseudo (Z.to_pos (idx - 16)))
  else 0.

Definition kwrite (W: kreg -> nat) (st: kstate) (idx: Z) (z: Z) : kstate :=
  if zeq idx (kreg_index KRcmd) then kset st KRcmd (mask (W KRcmd) z)
  else if zeq idx (kreg_index KRpc) then kset st KRpc (mask (W KRpc) z)
  else if zlt 16 idx then kset st (KRpseudo (Z.to_pos (idx - 16))) (mask (W (KRpseudo (Z.to_pos (idx - 16)))) z)
  else st.

(** The reset state of the circuit, and the value-level unit it encodes. *)
Definition kinit : kstate :=
  fun r => match r with KRpc => 1 | _ => 0 end.

Notation vinit_unit := vreset.

Lemma vinit_unit_ready: vready vinit_unit.
Proof. unfold vready, vinit_unit; cbn. unfold st_idle, st_busy, cmd_none. split; congruence. Qed.

Section MMIO.

Context `{P64: PTR64}.
Variable base: block -> Z.
Notation enc := (encodes (penc base)).
Variable id: ident.
Variable f: function.
Notation W := (kreg_width (transl_function id f)).
Notation pcw := (pc_width f).
Notation maxpc := (max_pc_function f).

Lemma kinit_enc: unit_enc base f vinit_unit kinit.
Proof.
  constructor; cbn; auto.
  - intros r. rewrite Regmap.gi. exact I.
  - unfold st_idle; lia.
  - unfold cmd_none; lia.
  - unfold Ple. lia.
Qed.

Lemma enc_small z: 0 <= z < Int64.modulus -> enc (Vlong (Int64.repr z)) z.
Proof. intros. cbn. rewrite Int64.unsigned_repr; auto. unfold Int64.max_unsigned. lia. Qed.

Theorem kread_correct x st idx:
  stub_bounds_ok f = true -> unit_enc base f x st -> enc (vread x idx) (kread st idx).
Proof.
  intros B E. unfold vread, kread.
  assert (PCB: Zpos (vu_pc x) < two_p 62).
  { generalize (bounds_max f B) (ue_pc_rng _ _ _ _ E). unfold Ple. lia. }
  destruct (zeq idx (kreg_index KRstatus)).
  { rewrite (ue_status _ _ _ _ E). apply enc_small. generalize (ue_status_rng _ _ _ _ E).
    change Int64.modulus with 18446744073709551616. lia. }
  destruct (zeq idx (kreg_index KRpc)).
  { rewrite (ue_pc _ _ _ _ E). apply enc_small. change Int64.modulus with 18446744073709551616.
    change (two_p 62) with 4611686018427387904 in PCB. lia. }
  destruct (zeq idx (kreg_index KRret)). { apply (ue_ret _ _ _ _ E). }
  destruct (zeq idx (kreg_index KRcmd)).
  { rewrite (ue_cmd _ _ _ _ E). apply enc_small. generalize (ue_cmd_rng _ _ _ _ E).
    change Int64.modulus with 18446744073709551616. lia. }
  destruct (zlt 16 idx). { apply (ue_regs _ _ _ _ E). }
  exact I.
Qed.

(** A bus write that the value-level device accepts keeps the encoding.
    [z] is what the CPU puts on the bus, an encoding of the value [v]. *)
Theorem kwrite_correct x x' st idx v z:
  stub_bounds_ok f = true -> unit_enc base f x st ->
  vwrite f x idx v = Some x' -> enc v z ->
  unit_enc base f x' (kwrite W st idx z).
Proof.
  intros B E WR ENC. unfold vwrite, kwrite in *.
  destruct (zeq idx (kreg_index KRcmd)).
  { destruct v as [| | n | | |]; try discriminate. destruct (zlt (Int64.unsigned n) 4) as [R|]; [|discriminate].
    pose proof (Int64.unsigned_range n). inv WR. cbn in ENC. subst z.
    replace (W KRcmd) with 2%nat by reflexivity.
    rewrite (mask_small 2) by (change (two_power_nat 2) with 4; lia).
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    - rewrite kset_other by discriminate. apply (ue_status _ _ _ _ E).
    - apply kset_same.
    - rewrite kset_other by discriminate. apply (ue_pc _ _ _ _ E).
    - rewrite kset_other by discriminate. apply (ue_ret _ _ _ _ E).
    - intros r. rewrite kset_other by discriminate. apply (ue_regs _ _ _ _ E).
    - apply (ue_status_rng _ _ _ _ E).
    - lia.
    - apply (ue_pc_rng _ _ _ _ E). }
  destruct (zeq idx (kreg_index KRpc)).
  { destruct v as [| | k | | |]; try discriminate.
    destruct (zle 1 (Int64.unsigned k)); [|discriminate].
    destruct (zle (Int64.unsigned k) (Zpos maxpc)); [|discriminate]. inv WR. cbn in ENC. subst z.
    assert (L: Ple (Z.to_pos (Int64.unsigned k)) maxpc) by (unfold Ple; lia).
    replace (W KRpc) with pcw by reflexivity.
    rewrite (mask_small pcw).
    2: { generalize (pc_fits f (Z.to_pos (Int64.unsigned k)) L). lia. }
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    - rewrite kset_other by discriminate. apply (ue_status _ _ _ _ E).
    - rewrite kset_other by discriminate. apply (ue_cmd _ _ _ _ E).
    - rewrite kset_same. lia.
    - rewrite kset_other by discriminate. apply (ue_ret _ _ _ _ E).
    - intros r. rewrite kset_other by discriminate. apply (ue_regs _ _ _ _ E).
    - apply (ue_status_rng _ _ _ _ E).
    - apply (ue_cmd_rng _ _ _ _ E).
    - auto. }
  destruct (zlt 16 idx); [|discriminate]. inv WR.
  constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
  - rewrite kset_other by discriminate. apply (ue_status _ _ _ _ E).
  - rewrite kset_other by discriminate. apply (ue_cmd _ _ _ _ E).
  - rewrite kset_other by discriminate. apply (ue_pc _ _ _ _ E).
  - rewrite kset_other by discriminate. apply (ue_ret _ _ _ _ E).
  - intros r. destruct (peq r (Z.to_pos (idx - 16))).
    + subst r. rewrite kset_same, Regmap.gss. replace (W _) with 64%nat by reflexivity.
      apply enc_mask; auto.
    + rewrite kset_other by congruence. rewrite Regmap.gso by auto. apply (ue_regs _ _ _ _ E).
  - apply (ue_status_rng _ _ _ _ E).
  - apply (ue_cmd_rng _ _ _ _ E).
  - apply (ue_pc_rng _ _ _ _ E).
Qed.

End MMIO.

(** * Layer 2: the circuit device refines the value-level device *)

(** A circuit device: the state of every unit's registers.  It encodes a
    value-level device when each unit's circuit state encodes that unit. *)
Section DEVICE.

Context `{P64: PTR64}.
Variable H: Z -> option (ident * function).
Variable base: block -> Z.
Notation enc := (encodes (penc base)).

Definition cdev := Z -> kstate.

Definition dev_enc (d: Z -> vunit) (c: cdev) : Prop :=
  forall u id f, H u = Some (id, f) -> stub_bounds_ok f = true -> unit_enc base f (d u) (c u).

Definition cupd (c: cdev) (u: Z) (st: kstate) : cdev :=
  fun u' => if zeq u' u then st else c u'.

Definition vupd' (d: Z -> vunit) (u: Z) (x: vunit) : Z -> vunit :=
  fun u' => if zeq u' u then x else d u'.

Hypothesis H_inj: forall u id f id' f', H u = Some (id, f) -> H u = Some (id', f') -> f = f'.

Theorem dev_init: dev_enc (fun _ => vinit_unit) (fun _ => kinit).
Proof. intros u id f _ _. apply kinit_enc. Qed.

(** One clock cycle of unit [u]. *)
Theorem dev_tick d c u id f m x':
  realizes base m -> dev_enc d c -> H u = Some (id, f) -> stub_bounds_ok f = true ->
  vtick f m (d u) x' ->
  exists st', kcycle (kreg_width (transl_function id f)) (kd_rule (transl_function id f)) (c u) = Some st'
           /\ dev_enc (vupd' d u x') (cupd c u st').
Proof.
  intros REAL DE HU B T.
  destruct (unit_tick base id f B m (d u) x' (c u) REAL T (DE u id f HU B)) as (st' & K & E').
  exists st'; split; auto.
  intros u' id' f' HU' B'. unfold vupd', cupd. destruct (zeq u' u).
  - subst u'. rewrite HU in HU'. inv HU'. auto.
  - apply DE with id'; auto.
Qed.

(** A bus read returns bits that encode the value-level answer. *)
Theorem dev_read d c u id f idx:
  dev_enc d c -> H u = Some (id, f) -> stub_bounds_ok f = true ->
  enc (vread (d u) idx) (kread (c u) idx).
Proof. intros DE HU B. eapply kread_correct; eauto. Qed.

(** A bus write the stub makes keeps the encoding. *)
Theorem dev_write d c u id f idx v z x':
  dev_enc d c -> H u = Some (id, f) -> stub_bounds_ok f = true ->
  vwrite f (d u) idx v = Some x' -> enc v z ->
  dev_enc (vupd' d u x') (cupd c u (kwrite (kreg_width (transl_function id f)) (c u) idx z)).
Proof.
  intros DE HU B WR ENC u' id' f' HU' B'. unfold vupd', cupd. destruct (zeq u' u).
  - subst u'. rewrite HU in HU'. inv HU'. eapply kwrite_correct; eauto.
  - apply DE with id'; auto.
Qed.

End DEVICE.
