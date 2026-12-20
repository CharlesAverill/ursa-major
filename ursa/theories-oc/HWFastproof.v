(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Correctness of the fast units of HWFast (ccomp -fhw-fast), at the  *)
(*  level of the circuit: one clock cycle of a fast unit executes a    *)
(*  chain of RTL steps of the value-level unit (UrsaDevice.vtick).     *)
(*  See docs/correctness.md, section 3c.                               *)
(*                                                                     *)
(*  This file covers the units without memory ports                    *)
(*  ([o_memport = false]): chaining and if-conversion.                 *)
(*                                                                     *)
(* *********************************************************************)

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
Require Import KIR.
Require Import RTLtoKIR.
Require Import RTLtoKIRproof.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaCircuit.
Require Import UrsaUnit.
Require Import HWFast.

Local Open Scope Z_scope.

(** * Symbolic composition: substitution and flushing *)

Section SUBST.

Variable W: kreg -> nat.
Variable st: kstate.

(** The state in which the pending writes [env] of the cycle have been
    made (without the final masking of a register write). *)
Definition upd (env: PTree.t kexpr) : kstate :=
  fun r => match r with
           | KRpseudo p => match env!p with Some e => snd (eval_kexpr W st e) | None => st r end
           | _ => st r
           end.

(** Every pending value has the width of its register. *)
Definition env_ok (env: PTree.t kexpr) : Prop :=
  forall p e, env!p = Some e -> fst (eval_kexpr W st e) = W (KRpseudo p).

Lemma subst_eval env e:
  env_ok env -> eval_kexpr W st (subst env e) = eval_kexpr W (upd env) e.
Proof.
  intros OK. induction e as [w v | r | op e1 IH | op e1 IH1 e2 IH2 | c IHc e1 IH1 e2 IH2];
  cbn [subst eval_kexpr].
  - reflexivity.
  - destruct r; try reflexivity. unfold upd. destruct (env!r) as [e|] eqn:E; [|reflexivity].
    rewrite <- (OK _ _ E). try (destruct (eval_kexpr W st e); reflexivity).
  - rewrite IH; reflexivity.
  - rewrite IH1, IH2; reflexivity.
  - rewrite IHc, IH1, IH2; reflexivity.
Qed.

Lemma env_ok_empty: env_ok (PTree.empty _).
Proof. intros p e E. rewrite PTree.gempty in E. discriminate. Qed.

Lemma upd_empty r: upd (PTree.empty _) r = st r.
Proof. destruct r; cbn; auto. Qed.

(** Flushing: the pending values are written, then the tail runs. *)

Definition wrote (l: list (positive * kexpr)) : list kreg :=
  map (fun p => KRpseudo (fst p)) l.

Fixpoint setl (st1: kstate) (l: list (positive * kexpr)) : kstate :=
  match l with
  | nil => st1
  | x :: l' => kset (setl st1 l') (KRpseudo (fst x)) (mask (W (KRpseudo (fst x))) (snd (eval_kexpr W st (snd x))))
  end.

Lemma exec_fold_flush l a w0 st1:
  list_norepet (map fst l) ->
  (forall p, In p (map fst l) -> ~ In (KRpseudo p) w0) ->
  exec_kaction W st w0 st1
    (fold_left (fun acc p => KAseq (HWFast.wr (fst p) (snd p)) acc) l a) =
  exec_kaction W st (wrote l ++ w0) (setl st1 l) a.
Proof.
  revert a w0 st1. induction l as [|[p e] l IH]; intros a wr0 st1 NR D; cbn [fold_left]; auto.
  inversion NR as [|x y N1 N2]; subst. rewrite IH; auto.
  - unfold HWFast.wr at 1. rewrite exec_seq, exec_write.
    + reflexivity.
    + intros IN. apply in_app_or in IN. destruct IN as [IN|IN].
      * apply N1. unfold wrote in IN. apply list_in_map_inv in IN.
        destruct IN as ([p' e'] & E & IN). cbn in E. inv E. change p' with (fst (p', e')).
        apply in_map; auto.
      * eapply D; eauto. cbn; auto.
  - intros p' IN. eapply D. cbn; auto.
Qed.

(** The written state, on the pseudo-registers. *)
Lemma setl_pseudo st1 l p:
  list_norepet (map fst l) ->
  setl st1 l (KRpseudo p) =
  match find (fun x => Pos.eqb (fst x) p) l with
  | Some x => mask (W (KRpseudo p)) (snd (eval_kexpr W st (snd x)))
  | None => st1 (KRpseudo p)
  end.
Proof.
  induction l as [|[q e] l IH]; intros NR; cbn; auto.
  inversion NR; subst. destruct (Pos.eqb_spec q p).
  - subst q. apply kset_same.
  - rewrite kset_other by congruence. auto.
Qed.

Lemma setl_other st1 l r: (forall p, r <> KRpseudo p) -> setl st1 l r = st1 r.
Proof.
  intros N. induction l as [|x l IH]; cbn; auto. rewrite kset_other; auto.
Qed.

Lemma find_elements (env: PTree.t kexpr) p:
  find (fun x => Pos.eqb (fst x) p) (PTree.elements env) =
  match env!p with Some e => Some (p, e) | None => None end.
Proof.
  destruct (env!p) as [e|] eqn:E.
  - apply PTree.elements_correct in E.
    assert (NR := PTree.elements_keys_norepet env).
    revert NR E. generalize (PTree.elements env). induction l as [|[q e'] l IH]; intros NR IN; [contradiction|].
    inversion NR; subst. cbn. destruct (Pos.eqb_spec q p).
    + subst q. destruct IN as [E1|IN]. congruence.
      exfalso. apply H1. change p with (fst (p, e)). apply in_map; auto.
    + destruct IN as [E1|IN]. congruence. auto.
  - destruct (find _ _) as [[q e']|] eqn:F; auto.
    apply find_some in F. destruct F as [IN EQ]. apply Pos.eqb_eq in EQ. cbn in EQ. subst q.
    apply PTree.elements_complete in IN. congruence.
Qed.

Definition flushed (env: PTree.t kexpr) (st1: kstate) : kstate :=
  setl st1 (PTree.elements env).

Lemma flushed_pseudo env st1 p:
  flushed env st1 (KRpseudo p) =
  match env!p with Some e => mask (W (KRpseudo p)) (snd (eval_kexpr W st e)) | None => st1 (KRpseudo p) end.
Proof.
  unfold flushed. rewrite setl_pseudo by apply PTree.elements_keys_norepet.
  rewrite find_elements. destruct (env!p); auto.
Qed.

Lemma flushed_other env st1 r: (forall p, r <> KRpseudo p) -> flushed env st1 r = st1 r.
Proof. apply setl_other. Qed.

Lemma exec_flush env a w0 st1:
  (forall p, env!p <> None -> ~ In (KRpseudo p) w0) ->
  exec_kaction W st w0 st1 (flush env a) =
  exec_kaction W st (wrote (PTree.elements env) ++ w0) (flushed env st1) a.
Proof.
  intros D. unfold flush. rewrite PTree.fold_spec. apply exec_fold_flush.
  - apply PTree.elements_keys_norepet.
  - intros p IN. apply D. apply list_in_map_inv in IN. destruct IN as ([q e] & E & IN).
    cbn in E; subst q. apply PTree.elements_complete in IN. congruence.
Qed.

Lemma notin_wrote r l w0:
  (forall p, r <> KRpseudo p) -> ~ In r w0 -> ~ In r (wrote l ++ w0).
Proof.
  intros N1 N2 IN. apply in_app_or in IN. destruct IN as [IN|IN]; auto.
  unfold wrote in IN. apply list_in_map_inv in IN. destruct IN as (x & E & _). eapply N1; eauto.
Qed.

End SUBST.

(** * The dispatch on the state *)

Section DISPATCH.

Variable pcw: nat.
Variable W: kreg -> nat.
Variable st: kstate.
Variable pc: node.
Hypothesis PC: st KRpc = Zpos pc.

Lemma dleaf_hit n a rest wr st':
  n = pc -> Zpos n < two_power_nat pcw ->
  exec_kaction W st wr st' (leaf pcw n a rest) = exec_kaction W st wr st' a.
Proof.
  intros -> B. unfold leaf, pc_const, bin. cbn [exec_kaction eval_kexpr eval_binop].
  rewrite PC, mask_small by (split; [lia|auto]). rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma dleaf_miss n a rest wr st':
  n <> pc -> Zpos n < two_power_nat pcw ->
  exec_kaction W st wr st' (leaf pcw n a rest) = exec_kaction W st wr st' rest.
Proof.
  intros N B. unfold leaf, pc_const, bin. cbn [exec_kaction eval_kexpr eval_binop].
  rewrite PC, mask_small by (split; [lia|auto]).
  destruct (Z.eqb_spec (Zpos pc) (Zpos n)). congruence. reflexivity.
Qed.

Lemma dchain_correct l a wr st':
  list_norepet (map fst l) -> In (pc, a) l ->
  (forall n j, In (n, j) l -> Zpos n < two_power_nat pcw) ->
  exec_kaction W st wr st'
    (List.fold_right (fun na acc => leaf pcw (fst na) (snd na) acc) KAskip l)
  = exec_kaction W st wr st' a.
Proof.
  induction l as [|[n j] l IH]; intros NR IN B; [contradiction|].
  cbn [fold_right fst snd]. inversion NR as [|x y H1 H2]. clear NR. destruct IN as [E | IN].
  - injection E as E1 E2. subst n j. apply dleaf_hit; eauto with coqlib.
  - assert (n <> pc). { intro; subst. apply H1. change pc with (fst (pc, a)). apply in_map; auto. }
    rewrite dleaf_miss by eauto with coqlib. apply IH; eauto with coqlib.
Qed.

Lemma dnorepet_filter (g: node * kaction -> bool) (l: list (node * kaction)):
  list_norepet (map fst l) -> list_norepet (map fst (List.filter g l)).
Proof.
  induction l as [|[n j] l IH]; cbn; intros NR; auto. inversion NR as [|x y H1 H2]. clear NR.
  destruct (g (n, j)); cbn; auto. constructor; auto.
  intro IN. apply H1. apply list_in_map_inv in IN. destruct IN as ([n' j'] & E & IN).
  cbn in E; subst. apply filter_In in IN. change n' with (fst (n', j')). apply in_map. tauto.
Qed.

Lemma dispatch_correct fuel lo hi l a wr st':
  list_norepet (map fst l) -> In (pc, a) l ->
  (forall n j, In (n, j) l -> lo <= Zpos n < hi) ->
  0 <= lo -> hi <= two_power_nat pcw ->
  exec_kaction W st wr st' (dispatch pcw fuel lo hi l) = exec_kaction W st wr st' a.
Proof.
  revert lo hi l. induction fuel as [|fuel IH]; intros lo hi l NR IN K LO HI.
  - destruct l as [|[n j] [|x l]]; [contradiction| |].
    + destruct IN as [E|[]]. injection E as E1 E2. subst n j. cbn [dispatch].
      apply dleaf_hit; auto. generalize (K pc a (or_introl eq_refl)). lia.
    + cbn [dispatch]. apply dchain_correct; auto. intros n0 j0 I0. generalize (K _ _ I0). lia.
  - destruct l as [|[n j] [|[n2 j2] l]]; [contradiction| |].
    + destruct IN as [E|[]]. injection E as E1 E2. subst n j. cbn [dispatch].
      apply dleaf_hit; auto. generalize (K pc a (or_introl eq_refl)). lia.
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
      unfold l0. cbn [dispatch]. fold l0 mid. unfold bin. cbn [exec_kaction eval_kexpr eval_binop].
      rewrite PC, (mask_small pcw mid) by lia. unfold cmp_val, bool_val.
      destruct (Z.ltb_spec (Zpos pc) mid); cbn [snd Z.eqb].
      * apply IH; try lia.
        -- apply dnorepet_filter; auto.
        -- apply filter_In. split; auto. apply Z.ltb_lt. cbn [fst]. lia.
        -- intros n0 j0 I0. apply filter_In in I0. destruct I0 as [I0 L0].
           cbn [fst] in L0. apply Z.ltb_lt in L0. generalize (K _ _ I0). lia.
      * apply IH; try lia.
        -- apply dnorepet_filter; auto.
        -- apply filter_In. split; auto. apply negb_true_iff. apply Z.ltb_ge. cbn [fst]. lia.
        -- intros n0 j0 I0. apply filter_In in I0. destruct I0 as [I0 L0].
           cbn [fst] in L0. apply negb_true_iff, Z.ltb_ge in L0. generalize (K _ _ I0). lia.
Qed.

Lemma dispatch_sts (sts: PTree.t kaction) a wr st':
  sts!pc = Some a ->
  (forall n j, sts!n = Some j -> Zpos n < two_power_nat pcw) ->
  exec_kaction W st wr st' (dispatch pcw (S pcw) 0 (two_power_nat pcw) (PTree.elements sts)) =
  exec_kaction W st wr st' a.
Proof.
  intros S B. apply dispatch_correct.
  - apply PTree.elements_keys_norepet.
  - apply PTree.elements_correct; auto.
  - intros n j IN. apply PTree.elements_complete in IN. generalize (B _ _ IN). lia.
  - lia.
  - lia.
Qed.

End DISPATCH.

(** * The states of the worklist are blocks *)

Lemma states_blocks opts f pcw fuel bf todo acc:
  (forall n a, acc!n = Some a -> a = fst (block opts f pcw bf n)) ->
  forall n a, (states opts f pcw fuel bf todo acc)!n = Some a -> a = fst (block opts f pcw bf n).
Proof.
  revert todo acc. induction fuel as [|fuel IH]; intros todo acc INV; cbn [states]; auto.
  destruct todo as [|n0 todo]; auto.
  destruct (acc!n0). { apply IH; auto. }
  destruct (block opts f pcw bf n0) as [a0 ex0] eqn:B. apply IH.
  intros n a. rewrite PTree.gsspec. destruct (peq n n0).
  - subst. intros E; inv E. rewrite B; auto.
  - apply INV.
Qed.

(** * One RTL step of the value-level unit, by instruction *)

Definition vstep_instr (f: function) (m: mem) (x: vunit) (i: instruction) (x': vunit) : Prop :=
  if needs_upcall i then x' = mkvunit st_upcall x.(vu_cmd) x.(vu_pc) x.(vu_ret) x.(vu_regs) else
  match i with
  | Inop s => x' = mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs)
  | Iop op args res s =>
      exists e v, tr_operation op args = Some e /\
        eval_operation native_ge Vundef op x.(vu_regs)##args m = Some v /\
        x' = mkvunit st_busy x.(vu_cmd) s x.(vu_ret) (x.(vu_regs)#res <- v)
  | Icond c args s1 s2 =>
      exists e b, tr_condition c args = Some e /\ eval_condition c x.(vu_regs)##args m = Some b /\
        x' = mkvunit st_busy x.(vu_cmd) (if b then s1 else s2) x.(vu_ret) x.(vu_regs)
  | Ijumptable r tbl =>
      exists n s, x.(vu_regs)#r = Vint n /\ list_nth_z tbl (Int.unsigned n) = Some s /\
        x' = mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs)
  | Ireturn o =>
      x' = mkvunit st_done x.(vu_cmd) x.(vu_pc) (regmap_optget o Vundef x.(vu_regs)) x.(vu_regs)
  | _ => False
  end.

Lemma vtick_busy f m x x':
  vu_status x = st_busy -> vtick f m x x' ->
  exists i, f.(fn_code)!(vu_pc x) = Some i /\ vstep_instr f m x i x'.
Proof.
  intros B T. inversion T; subst; try congruence; eexists; split; eauto; unfold vstep_instr.
  - rewrite H1. auto.
  - reflexivity.
  - cbn. rewrite H1. eauto.
  - cbn. rewrite H1. eauto.
  - cbn. eauto.
  - reflexivity.
Qed.

(** Determinism of the value-level unit, when it is busy. *)
Lemma vtick_busy_det f m x x1 x2:
  vu_status x = st_busy -> vtick f m x x1 -> vtick f m x x2 -> x1 = x2.
Proof.
  intros B T1 T2. destruct (vtick_busy f m x x1 B T1) as (i & C & S1).
  destruct (vtick_busy f m x x2 B T2) as (i' & C' & S2). rewrite C in C'. inv C'.
  unfold vstep_instr in *. destruct (needs_upcall i'); [congruence|].
  destruct i'; try contradiction; try congruence.
  - destruct S1 as (e & v & E & V & ->). destruct S2 as (e' & v' & E' & V' & ->).
    rewrite V in V'. inv V'. reflexivity.
  - destruct S1 as (e & b & E & V & ->). destruct S2 as (e' & b' & E' & V' & ->).
    rewrite V in V'. inv V'. reflexivity.
  - destruct S1 as (n & s & E & V & ->). destruct S2 as (n' & s' & E' & V' & ->).
    rewrite E in E'. inv E'. rewrite V in V'. inv V'. reflexivity.
Qed.

Lemma fast_upcall_nomem opts i: o_memport opts = false -> fast_upcall opts i = needs_upcall i.
Proof. intros N. unfold fast_upcall, mem_addr. rewrite N. destruct i; reflexivity. Qed.

Lemma subst_jumptable pcw env idx tbl i:
  subst env (jumptable pcw idx tbl i) = jumptable pcw (subst env idx) tbl i.
Proof.
  revert i. induction tbl as [|t tbl IH]; intros i; cbn; auto. rewrite IH. reflexivity.
Qed.

Lemma jumptable_eval' pcw W st r n tbl s:
  pseudo_64 W ->
  st (KRpseudo r) = Int.unsigned n ->
  forall i, 0 <= i <= Int.unsigned n ->
  list_nth_z tbl (Int.unsigned n - i) = Some s ->
  eval_kexpr W st (jumptable pcw (lo32 (rd r)) tbl i) = (pcw, mask pcw (Zpos s)).
Proof.
  intros W64 R. induction tbl as [|t tbl IH]; intros i I N; [discriminate|].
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

(** * A cycle of a fast unit is a chain of RTL steps *)

Section CHAIN.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Variable f: function.
(** Every successor is a node of the function (HWStub.stub_bounds_ok). *)
Hypothesis SUCCB: forall pc i s, f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Ple s (max_pc_function f).
Notation pcw := (pc_width f).
Notation maxpc := (max_pc_function f).
Notation W := (HWFast.W pcw).

Lemma W64f: pseudo_64 W.
Proof. intros r; reflexivity. Qed.

Section STATE.

(** The state at the beginning of the cycle. *)
Variable st: kstate.

(** The value-level unit [x] is at node [n] of the chain, with pending
    writes [env]: the circuit state, with the pending writes made,
    encodes [x]. *)
Record pinv (x: vunit) (env: PTree.t kexpr) (n: node) : Prop := {
  pi_status: st KRstatus = st_busy;
  pi_xstatus: vu_status x = st_busy;
  pi_cmd: st KRcmd = vu_cmd x;
  pi_cmd_rng: 0 <= vu_cmd x < 4;
  pi_pc: vu_pc x = n;
  pi_pc_rng: Ple n maxpc;
  pi_ret: enc (vu_ret x) (st KRret);
  pi_env: env_ok W st env;
  pi_regs: forall r, enc (vu_regs x)#r (upd W st env (KRpseudo r))
}.

(** The cycle's action [a] ends with a state encoding [x]; if [x] is
    busy, it is at one of the exits [xs]. *)
Definition res_ok (a: kaction) (x: vunit) (xs: list node) : Prop :=
  exists w st', exec_kaction W st nil st a = Some (w, st') /\ unit_enc base f x st' /\
                (vu_status x = st_busy -> In (vu_pc x) xs).

Lemma ue_build x env n x' st':
  pinv x env n ->
  st' KRstatus = vu_status x' -> 0 <= vu_status x' < 4 ->
  vu_cmd x' = vu_cmd x -> st' KRcmd = st KRcmd ->
  st' KRpc = Zpos (vu_pc x') -> Ple (vu_pc x') maxpc ->
  enc (vu_ret x') (st' KRret) ->
  vu_regs x' = vu_regs x ->
  (forall r, st' (KRpseudo r) = flushed W st env st (KRpseudo r)) ->
  unit_enc base f x' st'.
Proof.
  intros P S SR C1 C2 PC PR R RG RS. constructor; auto.
  - rewrite C2, C1. apply (pi_cmd _ _ _ P).
  - intros r. rewrite RS, flushed_pseudo, RG. generalize (pi_regs _ _ _ P r). unfold upd.
    destruct (env!r); auto. apply enc_mask.
  - rewrite C1. apply (pi_cmd_rng _ _ _ P).
Qed.

Ltac notin := let H := fresh in intros H; cbn [In] in H;
  repeat match type of H with _ \/ _ => destruct H as [H|H]; [discriminate|] end;
  apply in_app_or in H; destruct H as [H|H];
  [unfold wrote in H; apply list_in_map_inv in H; destruct H as (? & H & _); discriminate
  | cbn in H; contradiction].

Lemma nil_disj (env: PTree.t kexpr): forall p, env!p <> None -> ~ In (KRpseudo p) nil.
Proof. intros p _ []. Qed.

Lemma mask_ctl s: 0 <= s < 4 -> mask ctl_width (mask ctl_width s) = s.
Proof.
  intros R. change ctl_width with 2%nat. rewrite (mask_small 2 s); rewrite ?mask_small; auto;
  change (two_power_nat 2) with 4; lia.
Qed.

Lemma stop_ok x env n: pinv x env n -> res_ok (flush env (goto pcw n)) x (n :: nil).
Proof.
  intros P. unfold res_ok. rewrite exec_flush by apply nil_disj.
  unfold goto, set_pc, pc_const. rewrite exec_write by notin.
  do 2 eexists; split; [reflexivity|]. split.
  - eapply (ue_build _ _ _ _ _ P); [ | | reflexivity | | | | | reflexivity | ]; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs eval_kexpr snd].
    + rewrite kset_other, flushed_other by discriminate. rewrite (pi_status _ _ _ P). symmetry; apply (pi_xstatus _ _ _ P).
    + rewrite (pi_xstatus _ _ _ P). unfold st_busy; lia.
    + rewrite kset_other, flushed_other by discriminate. auto.
    + rewrite kset_same. rewrite (pi_pc _ _ _ P). apply mask_pc. apply (pi_pc_rng _ _ _ P).
    + rewrite (pi_pc _ _ _ P). apply (pi_pc_rng _ _ _ P).
    + rewrite kset_other, flushed_other by discriminate. apply (pi_ret _ _ _ P).
    + intros r. rewrite kset_other by discriminate. auto.
  - intros _. rewrite (pi_pc _ _ _ P). cbn; auto.
Qed.

Lemma ENCargs x env n args:
  pinv x env n -> forall r, In r args -> enc (vu_regs x)#r (upd W st env (KRpseudo r)).
Proof. intros P r _. apply (pi_regs _ _ _ P). Qed.

Theorem chain_step x fuel first env cd nb n:
  pinv x env n ->
  let r := chain opts f pcw fuel first env cd nb false n in
  (res_ok (fst r) x (snd r) /\ (first = false \/ fuel = O \/ f.(fn_code)!n = None))
  \/ (forall m x', realizes base m -> vtick f m x x' ->
        res_ok (fst r) x' (snd r)
        \/ exists fuel' env' cd' nb' n',
             (fuel' < fuel)%nat /\ pinv x' env' n' /\
             (forall w0 st0, exec_kaction W st w0 st0 (fst r) =
                exec_kaction W st w0 st0 (fst (chain opts f pcw fuel' false env' cd' nb' false n'))) /\
             incl (snd (chain opts f pcw fuel' false env' cd' nb' false n')) (snd r)).
Proof.
  intros P r. unfold r; clear r.
  destruct fuel as [|fuel].
  { left. split; auto. apply stop_ok; auto. }
  destruct (f.(fn_code)!n) as [i|] eqn:C.
  2: { left. cbn [chain]. rewrite C. split; auto. apply stop_ok; auto. }
  assert (STEP: forall m x', vtick f m x x' -> vstep_instr f m x i x').
  { intros m x' T. destruct (vtick_busy f m x x' (pi_xstatus _ _ _ P) T) as (i' & C' & S).
    rewrite (pi_pc _ _ _ P), C in C'. inv C'. auto. }
  cbn [chain]. rewrite C. rewrite fast_upcall_nomem by auto.
  destruct (needs_upcall i) eqn:U.
  { (* upcall *)
    right. intros m x' REAL T. left. specialize (STEP m x' T). unfold vstep_instr in STEP.
    rewrite U in STEP. subst x'. unfold res_ok. cbn [fst snd].
    rewrite exec_flush by apply nil_disj. unfold goto, set_pc, pc_const, set_status.
    rewrite exec_seq, exec_write by notin. rewrite exec_write by notin.
    do 2 eexists; split; [reflexivity|]. split.
    - eapply (ue_build _ _ _ _ _ P); [ | | reflexivity | | | | | reflexivity | ]; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs eval_kexpr snd vu_status vu_cmd vu_pc vu_ret vu_regs].
      + rewrite kset_same. reflexivity.
      + unfold st_upcall; lia.
      + rewrite !kset_other, flushed_other by discriminate. auto.
      + rewrite kset_other, kset_same by discriminate. rewrite (pi_pc _ _ _ P). apply mask_pc. apply (pi_pc_rng _ _ _ P).
      + rewrite (pi_pc _ _ _ P). apply (pi_pc_rng _ _ _ P).
      + rewrite !kset_other, flushed_other by discriminate. apply (pi_ret _ _ _ P).
      + intros r. rewrite !kset_other by discriminate. auto.
    - cbn. unfold st_upcall, st_busy. congruence. }
  assert (STEP': forall m x', vtick f m x x' -> match i with
      | Inop s => x' = mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs)
      | Iop op args res s =>
          exists e v, tr_operation op args = Some e /\
            eval_operation native_ge Vundef op x.(vu_regs)##args m = Some v /\
            x' = mkvunit st_busy x.(vu_cmd) s x.(vu_ret) (x.(vu_regs)#res <- v)
      | Icond c args s1 s2 =>
          exists e b, tr_condition c args = Some e /\ eval_condition c x.(vu_regs)##args m = Some b /\
            x' = mkvunit st_busy x.(vu_cmd) (if b then s1 else s2) x.(vu_ret) x.(vu_regs)
      | Ijumptable r tbl =>
          exists n s, x.(vu_regs)#r = Vint n /\ list_nth_z tbl (Int.unsigned n) = Some s /\
            x' = mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs)
      | Ireturn o =>
          x' = mkvunit st_done x.(vu_cmd) x.(vu_pc) (regmap_optget o Vundef x.(vu_regs)) x.(vu_regs)
      | _ => False
      end).
  { intros m x' T. specialize (STEP m x' T). unfold vstep_instr in STEP. rewrite U in STEP. auto. }
  clear STEP.
  assert (SUCC: forall s, In s (successors_instr i) -> Ple s maxpc).
  { intros s IN. eapply SUCCB; eauto. }
  destruct i as [ | op args res s | | | | | | c args s1 s2 | r tbl | o].
  - (* Inop *)
    right. intros m x' REAL T. right. specialize (STEP' m x' T). subst x'.
    exists fuel, env, cd, nb, n0. split; [lia|]. split; [|split; [reflexivity | apply incl_refl]].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; auto;
      try apply (pi_status _ _ _ P); try apply (pi_cmd _ _ _ P); try apply (pi_cmd_rng _ _ _ P);
      try apply (pi_ret _ _ _ P); try apply (pi_env _ _ _ P); try apply (pi_regs _ _ _ P).
    apply SUCC; cbn; auto.
  - (* Iop *)
    cbn in U. destruct (tr_operation op args) as [e|] eqn:TR; [|discriminate].
    set (e' := w64 (subst env e)).
    destruct (fits opts first cd e') eqn:FITS.
    2: { left. split. apply stop_ok; auto. left. unfold fits in FITS. destruct first; auto. }
    right. intros m x' REAL T. right. destruct (STEP' m x' T) as (e0 & v & TR0 & EV & ->).
    try rewrite TR in TR0. inv TR0.
    exists fuel, (PTree.set res e' env), cd, nb, s. split; [lia|].
    split; [|split; [reflexivity | apply incl_refl]].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; auto;
      try apply (pi_status _ _ _ P); try apply (pi_cmd _ _ _ P); try apply (pi_cmd_rng _ _ _ P);
      try apply (pi_ret _ _ _ P).
    + apply SUCC; cbn; auto.
    + intros p e1. rewrite PTree.gsspec. destruct (peq p res).
      * intros E; inv E. unfold e', w64. cbn [eval_kexpr]. destruct (eval_kexpr _ _ _); reflexivity.
      * apply (pi_env _ _ _ P).
    + intros r. unfold upd at 1. rewrite PTree.gsspec, Regmap.gsspec. destruct (peq r res).
      * unfold e', w64. cbn [eval_kexpr]. rewrite subst_eval by apply (pi_env _ _ _ P).
        destruct (eval_kexpr W (upd W st env) e0) as [w z] eqn:EE. cbn [eval_unop snd].
        change z with (snd (w, z)). rewrite <- EE.
        eapply tr_operation_correct; eauto. apply W64f. eapply ENCargs; eauto.
      * apply (pi_regs _ _ _ P).
  - (* Iload *) cbn in U; discriminate.
  - (* Istore *) cbn in U; discriminate.
  - (* Icall *) cbn in U; discriminate.
  - (* Itailcall *) cbn in U; discriminate.
  - (* Ibuiltin *) cbn in U; discriminate.
  - (* Icond *)
    cbn in U. destruct (tr_condition c args) as [e|] eqn:TR; [|discriminate].
    set (e' := subst env e).
    destruct (fits opts first cd e') eqn:FITS; cbn [negb].
    2: { left. split. apply stop_ok; auto. left. unfold fits in FITS. destruct first; auto. }
    assert (EVC: forall m b, realizes base m -> eval_condition c (vu_regs x)##args m = Some b ->
                 snd (eval_kexpr W st e') = bit b).
    { intros m b REAL EV. unfold e'. rewrite subst_eval by apply (pi_env _ _ _ P).
      eapply tr_condition_correct; eauto. apply W64f. eapply ENCargs; eauto. }
    destruct nb as [|nb].
    + (* the branch ends the cycle *)
      right. intros m x' REAL T. left. destruct (STEP' m x' T) as (e0 & b & TR0 & EV & ->).
      try rewrite TR in TR0. inv TR0. unfold res_ok. cbn [fst snd].
      rewrite exec_flush by apply nil_disj. rewrite exec_write by notin.
      do 2 eexists; split; [reflexivity|].
      assert (L: Ple (if b then s1 else s2) maxpc) by (destruct b; apply SUCC; cbn; auto).
      split.
      * eapply (ue_build _ _ _ _ _ P); [ | | reflexivity | | | | | reflexivity | ]; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs eval_kexpr snd vu_status vu_cmd vu_pc vu_ret vu_regs].
        -- rewrite kset_other, flushed_other by discriminate. rewrite (pi_status _ _ _ P). reflexivity.
        -- unfold st_busy; lia.
        -- rewrite kset_other, flushed_other by discriminate. auto.
        -- rewrite kset_same. rewrite (EVC m b REAL EV). unfold pc_const.
           destruct b; cbn [bit Z.eqb eval_kexpr snd]; apply mask_pc; auto.
        -- auto.
        -- rewrite kset_other, flushed_other by discriminate. apply (pi_ret _ _ _ P).
        -- intros r. rewrite kset_other by discriminate. auto.
      * intros _. cbn [vu_pc]. destruct b; cbn; auto.
    + (* if-conversion: both sides in the cycle *)
      right. intros m x' REAL T. right. destruct (STEP' m x' T) as (e0 & b & TR0 & EV & ->).
      try rewrite TR in TR0. inv TR0.
      destruct (chain opts f pcw fuel false env (S (Nat.max cd (edepth e'))) nb false s1) as [a1 x1] eqn:C1.
      destruct (chain opts f pcw fuel false env (S (Nat.max cd (edepth e'))) nb false s2) as [a2 x2] eqn:C2.
      cbn [fst snd].
      exists fuel, env, (S (Nat.max cd (edepth e'))), nb, (if b then s1 else s2). split; [lia|].
      split; [|split].
      * constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; auto;
          try apply (pi_status _ _ _ P); try apply (pi_cmd _ _ _ P); try apply (pi_cmd_rng _ _ _ P);
          try apply (pi_ret _ _ _ P); try apply (pi_env _ _ _ P); try apply (pi_regs _ _ _ P).
        destruct b; apply SUCC; cbn; auto.
      * intros w0 st0. rewrite exec_if, (EVC m b REAL EV).
        destruct b; cbn [bit Z.eqb]; [rewrite C1 | rewrite C2]; reflexivity.
      * destruct b; [rewrite C1 | rewrite C2]; cbn [snd]; intros y IN; apply in_or_app; auto.
  - (* Ijumptable *)
    right. intros m x' REAL T. left. destruct (STEP' m x' T) as (k & s & R & N & ->).
    unfold res_ok. cbn [fst snd].
    rewrite exec_flush by apply nil_disj. rewrite exec_write by notin.
    do 2 eexists; split; [reflexivity|].
    assert (L: Ple s maxpc) by (apply SUCC; cbn; eapply list_nth_z_in; eauto).
    split.
    + eapply (ue_build _ _ _ _ _ P); [ | | reflexivity | | | | | reflexivity | ]; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs eval_kexpr snd vu_status vu_cmd vu_pc vu_ret vu_regs].
      * rewrite kset_other, flushed_other by discriminate. rewrite (pi_status _ _ _ P). reflexivity.
      * unfold st_busy; lia.
      * rewrite kset_other, flushed_other by discriminate. auto.
      * rewrite kset_same. change (lo32 (subst env (rd r))) with (subst env (lo32 (rd r))). rewrite <- subst_jumptable, subst_eval by apply (pi_env _ _ _ P).
        rewrite (jumptable_eval' pcw W (upd W st env) r k tbl s W64f) with (i := 0).
        -- cbn [snd]. apply mask_pc; auto.
        -- generalize (pi_regs _ _ _ P r). rewrite R. auto.
        -- generalize (Int.unsigned_range k); lia.
        -- rewrite Z.sub_0_r; auto.
      * auto.
      * rewrite kset_other, flushed_other by discriminate. apply (pi_ret _ _ _ P).
      * intros r'. rewrite kset_other by discriminate. auto.
    + intros _. cbn [vu_pc]. eapply list_nth_z_in; eauto.
  - (* Ireturn *)
    right. intros m x' REAL T. left. specialize (STEP' m x' T). subst x'.
    unfold res_ok. cbn [fst snd].
    rewrite exec_flush by apply nil_disj. unfold set_status, goto, set_pc, pc_const.
    rewrite exec_seq, exec_write by notin. rewrite exec_seq, exec_write by notin.
    rewrite exec_write by notin.
    do 2 eexists; split; [reflexivity|]. split.
    + eapply (ue_build _ _ _ _ _ P); [ | | reflexivity | | | | | reflexivity | ]; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs eval_kexpr snd].
      * rewrite kset_same. reflexivity.
      * unfold st_done; lia.
      * rewrite !kset_other, flushed_other by discriminate. auto.
      * rewrite !kset_other, kset_same by discriminate. rewrite (pi_pc _ _ _ P).
        apply mask_pc. apply (pi_pc_rng _ _ _ P).
      * rewrite (pi_pc _ _ _ P). apply (pi_pc_rng _ _ _ P).
      * rewrite kset_other, kset_same by discriminate.
        destruct o as [r|]; cbn [regmap_optget]; [|exact I].
        rewrite subst_eval by apply (pi_env _ _ _ P). unfold rd. cbn [eval_kexpr snd].
        apply enc_mask. apply (pi_regs _ _ _ P).
      * intros r. rewrite !kset_other by discriminate. auto.
    + cbn. unfold st_done, st_busy. congruence.
Qed.

End STATE.

End CHAIN.
