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
Require Import HWFast0.
Require Import HWFast0proof.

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
  exec_kaction W st w0 st1 (flush0 env a) =
  exec_kaction W st (wrote (PTree.elements env) ++ w0) (flushed env st1) a.
Proof.
  intros D. unfold flush0. rewrite PTree.fold_spec. apply exec_fold_flush.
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

Lemma dchain_miss l wr st':
  (forall a, ~ In (pc, a) l) ->
  (forall n j, In (n, j) l -> Zpos n < two_power_nat pcw) ->
  exec_kaction W st wr st'
    (List.fold_right (fun na acc => leaf pcw (fst na) (snd na) acc) KAskip l)
  = exec_kaction W st wr st' KAskip.
Proof.
  induction l as [|[n j] l IH]; intros N B; auto.
  cbn [fold_right fst snd]. rewrite dleaf_miss.
  - apply IH; eauto with coqlib. intros a I. apply (N a). right; auto.
  - intros E. subst n. apply (N j). left; auto.
  - eauto with coqlib.
Qed.

Lemma dispatch_miss fuel lo hi l wr st':
  (forall a, ~ In (pc, a) l) ->
  (forall n j, In (n, j) l -> lo <= Zpos n < hi) ->
  0 <= lo -> hi <= two_power_nat pcw ->
  exec_kaction W st wr st' (dispatch pcw fuel lo hi l) = exec_kaction W st wr st' KAskip.
Proof.
  revert lo hi l. induction fuel as [|fuel IH]; intros lo hi l N K LO HI.
  - destruct l as [|[n j] [|x l]]; auto.
    + cbn [dispatch]. apply dleaf_miss.
      * intros E; subst n. apply (N j). left; auto.
      * generalize (K n j (or_introl eq_refl)). lia.
    + cbn [dispatch]. apply dchain_miss; auto. intros n0 j0 I0. generalize (K _ _ I0). lia.
  - destruct l as [|[n j] [|[n2 j2] l]]; auto.
    + cbn [dispatch]. apply dleaf_miss.
      * intros E; subst n. apply (N j). left; auto.
      * generalize (K n j (or_introl eq_refl)). lia.
    + set (l0 := (n, j) :: (n2, j2) :: l) in *.
      set (mid := (lo + hi) / 2).
      assert (MID: lo <= mid < hi).
      { generalize (K n j (or_introl eq_refl)). intros.
        pose proof (Z.div_mod (lo + hi) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + hi) 2 ltac:(lia)).
        fold mid in H0. lia. }
      unfold l0. cbn [dispatch]. fold l0 mid. unfold bin. cbn [exec_kaction eval_kexpr eval_binop].
      rewrite PC, (mask_small pcw mid) by lia. unfold cmp_val, bool_val.
      destruct (Z.ltb_spec (Zpos pc) mid); cbn [snd Z.eqb].
      * apply IH; try lia.
        -- intros a I. apply filter_In in I. apply (N a). tauto.
        -- intros n0 j0 I0. apply filter_In in I0. destruct I0 as [I0 L0].
           cbn [fst] in L0. apply Z.ltb_lt in L0. generalize (K _ _ I0). lia.
      * apply IH; try lia.
        -- intros a I. apply filter_In in I. apply (N a). tauto.
        -- intros n0 j0 I0. apply filter_In in I0. destruct I0 as [I0 L0].
           cbn [fst] in L0. apply negb_true_iff, Z.ltb_ge in L0. generalize (K _ _ I0). lia.
Qed.

Lemma dispatch_sts_miss (sts: PTree.t kaction) wr st':
  sts!pc = None ->
  (forall n j, sts!n = Some j -> Zpos n < two_power_nat pcw) ->
  exec_kaction W st wr st' (dispatch pcw (S pcw) 0 (two_power_nat pcw) (PTree.elements sts)) =
  exec_kaction W st wr st' KAskip.
Proof.
  intros S B. apply dispatch_miss.
  - intros a I. apply PTree.elements_complete in I. congruence.
  - intros n j IN. apply PTree.elements_complete in IN. generalize (B _ _ IN). lia.
  - lia.
  - lia.
Qed.

End DISPATCH.

(** * The states of the worklist are blocks *)

Lemma states_blocks opts f pcw fuel bf todo acc:
  (forall n a, acc!n = Some a -> a = fst (block0 opts f pcw bf n)) ->
  forall n a, (states0 opts f pcw fuel bf todo acc)!n = Some a -> a = fst (block0 opts f pcw bf n).
Proof.
  revert todo acc. induction fuel as [|fuel IH]; intros todo acc INV; cbn [states0]; auto.
  destruct todo as [|n0 todo]; auto.
  destruct (acc!n0). { apply IH; auto. }
  destruct (block0 opts f pcw bf n0) as [a0 ex0] eqn:B. apply IH.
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

Lemma fast_upcall_nomem opts i: o_memport opts = false -> fast_upcall0 opts i = needs_upcall i.
Proof. intros N. unfold fast_upcall0, mem_addr. rewrite N. destruct i; reflexivity. Qed.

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

(** The control of [HWFast.chain], at the value level: whether the chain
    stops before node [n], ends with its step, or goes on (to the
    successor that the step takes) with the given position. *)
Inductive ckind_t : Type :=
  | KStop
  | KEnd
  | KNext (fuel: nat) (env: PTree.t kexpr) (cd nb: nat).

Definition ckind (opts: options) (f: function) (fuel: nat) (first: bool) (env: PTree.t kexpr)
                 (cd nb: nat) (n: node) : ckind_t :=
  match fuel with
  | O => KStop
  | S fuel' =>
    match f.(fn_code)!n with
    | None => KStop
    | Some i =>
      if fast_upcall0 opts i then KEnd else
      match i with
      | Inop s => KNext fuel' env cd nb
      | Iop op args res s =>
          match tr_operation op args with
          | Some e =>
              if fits opts first cd (w64 (subst env e))
              then KNext fuel' (PTree.set res (w64 (subst env e)) env) cd nb else KStop
          | None => KStop
          end
      | Icond c args s1 s2 =>
          match tr_condition c args with
          | Some e =>
              if fits opts first cd (subst env e) then
                match nb with
                | S nb' => KNext fuel' env (S (Nat.max cd (edepth (subst env e)))) nb'
                | O => KEnd
                end
              else KStop
          | None => KStop
          end
      | Ijumptable _ _ | Ireturn _ => KEnd
      | _ => KStop
      end
    end
  end.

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

Lemma stop_ok x env n: pinv x env n -> res_ok (flush0 env (goto pcw n)) x (n :: nil).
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

Theorem chain_kind x fuel first env cd nb n:
  pinv x env n ->
  let r := chain0 opts f pcw fuel first env cd nb false n in
  match ckind opts f fuel first env cd nb n with
  | KStop => res_ok (fst r) x (snd r) /\ (first = false \/ fuel = O \/ f.(fn_code)!n = None)
  | KEnd => forall m x', realizes base m -> vtick f m x x' -> res_ok (fst r) x' (snd r)
  | KNext fuel' env' cd' nb' =>
      (fuel' < fuel)%nat /\
      forall m x', realizes base m -> vtick f m x x' ->
        pinv x' env' (vu_pc x') /\
        (forall w0 st0, exec_kaction W st w0 st0 (fst r) =
           exec_kaction W st w0 st0 (fst (chain0 opts f pcw fuel' false env' cd' nb' false (vu_pc x')))) /\
        incl (snd (chain0 opts f pcw fuel' false env' cd' nb' false (vu_pc x'))) (snd r)
  end.
Proof.
  intros P r. unfold r; clear r.
  destruct fuel as [|fuel].
  { cbn [ckind]. split; auto. apply stop_ok; auto. }
  destruct (f.(fn_code)!n) as [i|] eqn:C.
  2: { cbn [ckind chain0]. rewrite C. split; auto. apply stop_ok; auto. }
  assert (STEP: forall m x', vtick f m x x' -> vstep_instr f m x i x').
  { intros m x' T. destruct (vtick_busy f m x x' (pi_xstatus _ _ _ P) T) as (i' & C' & S).
    rewrite (pi_pc _ _ _ P), C in C'. inv C'. auto. }
  cbn [ckind chain0]. rewrite C. rewrite !fast_upcall_nomem by auto.
  destruct (needs_upcall i) eqn:U.
  { (* upcall *)
    intros m x' REAL T. specialize (STEP m x' T). unfold vstep_instr in STEP.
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
    split; [lia|]. intros m x' REAL T. specialize (STEP' m x' T). subst x'.
    cbn [vu_pc]. split; [|split; [reflexivity | apply incl_refl]].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; auto;
      try apply (pi_status _ _ _ P); try apply (pi_cmd _ _ _ P); try apply (pi_cmd_rng _ _ _ P);
      try apply (pi_ret _ _ _ P); try apply (pi_env _ _ _ P); try apply (pi_regs _ _ _ P).
    apply SUCC; cbn; auto.
  - (* Iop *)
    cbn in U. destruct (tr_operation op args) as [e|] eqn:TR; [|discriminate].
    set (e' := w64 (subst env e)).
    destruct (fits opts first cd e') eqn:FITS.
    2: { split. apply stop_ok; auto. left. unfold fits in FITS. destruct first; auto. }
    split; [lia|]. intros m x' REAL T. destruct (STEP' m x' T) as (e0 & v & TR0 & EV & ->).
    try rewrite TR in TR0. inv TR0. cbn [vu_pc].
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
    2: { split. apply stop_ok; auto. left. unfold fits in FITS. destruct first; auto. }
    assert (EVC: forall m b, realizes base m -> eval_condition c (vu_regs x)##args m = Some b ->
                 snd (eval_kexpr W st e') = bit b).
    { intros m b REAL EV. unfold e'. rewrite subst_eval by apply (pi_env _ _ _ P).
      eapply tr_condition_correct; eauto. apply W64f. eapply ENCargs; eauto. }
    destruct nb as [|nb].
    + (* the branch ends the cycle *)
      intros m x' REAL T. destruct (STEP' m x' T) as (e0 & b & TR0 & EV & ->).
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
      split; [lia|]. intros m x' REAL T. destruct (STEP' m x' T) as (e0 & b & TR0 & EV & ->).
      try rewrite TR in TR0. inv TR0.
      destruct (chain0 opts f pcw fuel false env (S (Nat.max cd (edepth e'))) nb false s1) as [a1 x1] eqn:C1.
      destruct (chain0 opts f pcw fuel false env (S (Nat.max cd (edepth e'))) nb false s2) as [a2 x2] eqn:C2.
      cbn [fst snd vu_pc].
      split; [|split].
      * constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; auto;
          try apply (pi_status _ _ _ P); try apply (pi_cmd _ _ _ P); try apply (pi_cmd_rng _ _ _ P);
          try apply (pi_ret _ _ _ P); try apply (pi_env _ _ _ P); try apply (pi_regs _ _ _ P).
        destruct b; apply SUCC; cbn; auto.
      * intros w0 st0. rewrite exec_if, (EVC m b REAL EV).
        destruct b; cbn [bit Z.eqb]; [rewrite C1 | rewrite C2]; reflexivity.
      * destruct b; [rewrite C1 | rewrite C2]; cbn [snd]; intros y IN; apply in_or_app; auto.
  - (* Ijumptable *)
    intros m x' REAL T. destruct (STEP' m x' T) as (k & s & R & N & ->).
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
    intros m x' REAL T. specialize (STEP' m x' T). subst x'.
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

Theorem chain_step x fuel first env cd nb n:
  pinv x env n ->
  let r := chain0 opts f pcw fuel first env cd nb false n in
  (res_ok (fst r) x (snd r) /\ (first = false \/ fuel = O \/ f.(fn_code)!n = None))
  \/ (forall m x', realizes base m -> vtick f m x x' ->
        res_ok (fst r) x' (snd r)
        \/ exists fuel' env' cd' nb' n',
             (fuel' < fuel)%nat /\ pinv x' env' n' /\
             (forall w0 st0, exec_kaction W st w0 st0 (fst r) =
                exec_kaction W st w0 st0 (fst (chain0 opts f pcw fuel' false env' cd' nb' false n'))) /\
             incl (snd (chain0 opts f pcw fuel' false env' cd' nb' false n')) (snd r)).
Proof.
  intros P r. generalize (chain_kind x fuel first env cd nb n P). fold r.
  destruct (ckind opts f fuel first env cd nb n) as [| |fuel' env' cd' nb'].
  - intros K. left; auto.
  - intros K. right. intros m x' REAL T. left. eauto.
  - intros [LT K]. right. intros m x' REAL T. right. destruct (K m x' REAL T) as (P' & EQ & INC).
    exists fuel', env', cd', nb', (vu_pc x'). auto.
Qed.

End STATE.

(** * A fast unit's cycles refine the value-level unit's steps

    The circuit lags behind the value-level unit within a block: the
    circuit state [st] still encodes the block's head, while the unit
    [x] is at a later node of the block's chain; the cycle that the
    circuit will run is the rest of the chain from [x].  The measure is
    the chain's remaining fuel. *)

Section CYCLE.

Variable sts: PTree.t kaction.
Variable bf: nat.
Hypothesis BF: bf <> O.
Hypothesis STS_BLOCK: forall n a, sts!n = Some a -> a = fst (block0 opts f pcw bf n).
Hypothesis STS_PC: forall n a, sts!n = Some a -> Ple n maxpc.
Hypothesis STS_CLOSED:
  forall n a, sts!n = Some a -> forall s, In s (snd (block0 opts f pcw bf n)) -> sts!s <> None.
Hypothesis STS_ENTRY: sts!(f.(fn_entrypoint)) <> None.

Notation rule := (fast_rule pcw f.(fn_entrypoint) sts).

Lemma block_nomem n:
  block0 opts f pcw bf n = chain0 opts f pcw bf true (PTree.empty _) O (o_branches opts) false n.
Proof.
  unfold block0. destruct (f.(fn_code)!n) as [[]|]; try reflexivity.
  unfold mem_addr. rewrite NOMEM. reflexivity.
Qed.

Lemma exec_rule_busy st n a:
  st KRstatus = st_busy -> st KRpc = Zpos n -> sts!n = Some a ->
  exec_kaction W st nil st rule = exec_kaction W st nil st a.
Proof.
  intros S PC A. unfold fast_rule. rewrite exec_if_eq, S.
  replace (Z.eqb st_busy (mask ctl_width st_busy)) with true by reflexivity.
  apply (dispatch_sts pcw W st n PC); auto. intros n0 j J. apply pc_fits. eapply STS_PC; eauto.
Qed.

Definition fmatch (i: nat) (st: kstate) (x: vunit) : Prop :=
  (vu_status x <> st_busy /\ unit_enc base f x st)
  \/ (exists first env cd nb n,
        pinv st x env n /\
        exec_kaction W st nil st rule =
          exec_kaction W st nil st (fst (chain0 opts f pcw i first env cd nb false n)) /\
        (forall s, In s (snd (chain0 opts f pcw i first env cd nb false n)) -> sts!s <> None)).

Lemma at_head st x a:
  unit_enc base f x st -> vu_status x = st_busy -> sts!(vu_pc x) = Some a ->
  pinv st x (PTree.empty _) (vu_pc x) /\
  exec_kaction W st nil st rule =
    exec_kaction W st nil st (fst (chain0 opts f pcw bf true (PTree.empty _) O (o_branches opts) false (vu_pc x))) /\
  (forall s, In s (snd (chain0 opts f pcw bf true (PTree.empty _) O (o_branches opts) false (vu_pc x))) -> sts!s <> None).
Proof.
  intros E B A. split; [|split].
  - constructor; auto.
    + rewrite (ue_status _ _ _ _ E). auto.
    + apply (ue_cmd _ _ _ _ E).
    + apply (ue_cmd_rng _ _ _ _ E).
    + apply (ue_pc_rng _ _ _ _ E).
    + apply (ue_ret _ _ _ _ E).
    + apply env_ok_empty.
    + intros r. rewrite upd_empty. apply (ue_regs _ _ _ _ E).
  - rewrite (exec_rule_busy st (vu_pc x) a); auto.
    + rewrite (STS_BLOCK _ _ A), block_nomem. auto.
    + rewrite (ue_status _ _ _ _ E); auto.
    + apply (ue_pc _ _ _ _ E).
  - rewrite <- block_nomem. eapply STS_CLOSED; eauto.
Qed.

Lemma fmatch_head st x a:
  unit_enc base f x st -> vu_status x = st_busy -> sts!(vu_pc x) = Some a -> fmatch bf st x.
Proof.
  intros E B A. right. exists true, (PTree.empty _), O, (o_branches opts), (vu_pc x). apply at_head with a; auto.
Qed.

Lemma fmatch_synced st x:
  unit_enc base f x st -> (vu_status x = st_busy -> sts!(vu_pc x) <> None) -> exists i, fmatch i st x.
Proof.
  intros E H. destruct (zeq (vu_status x) st_busy) as [B|B].
  - destruct (sts!(vu_pc x)) as [a|] eqn:A; [|exfalso; apply (H B); auto].
    exists bf. eapply fmatch_head; eauto.
  - exists O. left. auto.
Qed.

Lemma kcycle_exec st a w st1:
  exec_kaction W st nil st rule = exec_kaction W st nil st a ->
  exec_kaction W st nil st a = Some (w, st1) ->
  kcycle W rule st = Some st1.
Proof. intros E1 E2. unfold kcycle. rewrite E1, E2. auto. Qed.

(** The end of a cycle that the unit reached by its own steps. *)
Lemma res_fmatch st a x xs:
  exec_kaction W st nil st rule = exec_kaction W st nil st a ->
  (forall s, In s xs -> sts!s <> None) ->
  res_ok st a x xs ->
  exists st1 i, kcycle W rule st = Some st1 /\ fmatch i st1 x.
Proof.
  intros E CL (w & st1 & EX & ENC & IN). exists st1.
  destruct (fmatch_synced st1 x ENC) as [i M].
  - intros B. apply CL. auto.
  - exists i; split; auto. eapply kcycle_exec; eauto.
Qed.

(** A head with code always makes progress in its cycle. *)
Lemma head_step st x a m x':
  unit_enc base f x st -> vu_status x = st_busy -> sts!(vu_pc x) = Some a ->
  realizes base m -> vtick f m x x' ->
  (exists st1 i, kcycle W rule st = Some st1 /\ fmatch i st1 x')
  \/ (exists i, (i < bf)%nat /\ fmatch i st x').
Proof.
  intros E B A REAL T. destruct (at_head st x a E B A) as (P & EX & CL).
  destruct (chain_step st x bf true (PTree.empty _) O (o_branches opts) (vu_pc x) P) as [[STOP NP] | STEP].
  - exfalso. destruct NP as [NP|[NP|NP]]; try discriminate; try contradiction.
    destruct (vtick_busy f m x x' B T) as (i & C & _). congruence.
  - destruct (STEP m x' REAL T) as [R | (fuel' & env' & cd' & nb' & n' & LT & P' & EQ & INC)].
    + left. eapply res_fmatch; eauto.
    + right. exists fuel'. split; auto. right. exists false, env', cd', nb', n'. split; auto. split.
      * rewrite EX. apply EQ.
      * intros s IN. apply CL. apply INC; auto.
Qed.

Theorem fast_cycle i st x m x':
  fmatch i st x -> realizes base m -> vtick f m x x' ->
  (vu_status x <> st_busy -> vu_cmd x = cmd_resume -> sts!(vu_pc x) <> None) ->
  (exists i', (i' < i)%nat /\ fmatch i' st x')
  \/ (exists st1 i', kcycle W rule st = Some st1 /\ fmatch i' st1 x')
  \/ (exists st1 st2 i', kcycle W rule st = Some st1 /\ kcycle W rule st1 = Some st2 /\ fmatch i' st2 x').
Proof.
  intros M REAL T RES. destruct M as [[NB E] | (first & env & cd & nb & n & P & EX & CL)].
  - (* the unit is not busy: START or RESUME *)
    right; left.
    unfold kcycle, fast_rule, cmd_is. rewrite !exec_if_eq. rewrite (ue_status _ _ _ _ E), (ue_cmd _ _ _ _ E).
    change (mask ctl_width st_busy) with 1. change (mask ctl_width cmd_start) with 1.
    change (mask ctl_width cmd_resume) with 2.
    inversion T as [y S C | y S C | y i0 S C U | y s S C | y op args res s e v S C TR EV
                   | y c args s1 s2 e b S C TR EV | y r tbl n s S C R N | y o S C]; subst y x';
      try (exfalso; apply NB; auto; fail).
    + unfold st_busy in S. rewrite (proj2 (Z.eqb_neq _ _) S). unfold cmd_start in C. rewrite C. cbn [Z.eqb Pos.eqb].
      unfold set_pc, set_status, clear_cmd, pc_const.
      rewrite exec_seq, exec_write by auto. rewrite exec_seq, exec_write by (cbn; intuition discriminate).
      rewrite exec_write by (cbn; intuition discriminate).
      cbn [eval_kexpr snd].
      set (st1 := kset (kset (kset st KRpc (mask (W KRpc) (mask pcw (Zpos (fn_entrypoint f)))))
                             KRstatus (mask (W KRstatus) (mask ctl_width st_busy)))
                       KRcmd (mask (W KRcmd) (mask ctl_width cmd_none))).
      destruct (sts!(fn_entrypoint f)) as [a|] eqn:A; [|congruence].
      exists st1, bf. split; auto. eapply fmatch_head; eauto.
      assert (LE: Ple (fn_entrypoint f) maxpc).
      { eapply STS_PC; eauto. }
      constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; unfold st1.
      * rewrite kset_other, kset_same by discriminate. reflexivity.
      * rewrite kset_same. reflexivity.
      * rewrite !kset_other by discriminate. rewrite kset_same. apply mask_pc. auto.
      * rewrite !kset_other by discriminate. apply (ue_ret _ _ _ _ E).
      * intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ _ _ E).
      * unfold st_busy; lia.
      * unfold cmd_none; lia.
      * auto.
    + unfold st_busy in S. rewrite (proj2 (Z.eqb_neq _ _) S). unfold cmd_resume in C. rewrite C. cbn [Z.eqb Pos.eqb].
      unfold set_status, clear_cmd.
      rewrite exec_seq, exec_write by auto. rewrite exec_write by (cbn; intuition discriminate).
      cbn [eval_kexpr snd].
      set (st1 := kset (kset st KRstatus (mask (W KRstatus) (mask ctl_width st_busy)))
                       KRcmd (mask (W KRcmd) (mask ctl_width cmd_none))).
      destruct (sts!(vu_pc x)) as [a|] eqn:A; [|exfalso; apply (RES NB C); auto].
      exists st1, bf. split; auto. eapply fmatch_head; eauto.
      constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]; unfold st1.
      * rewrite kset_other, kset_same by discriminate. reflexivity.
      * rewrite kset_same. reflexivity.
      * rewrite !kset_other by discriminate. apply (ue_pc _ _ _ _ E).
      * rewrite !kset_other by discriminate. apply (ue_ret _ _ _ _ E).
      * intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ _ _ E).
      * unfold st_busy; lia.
      * unfold cmd_none; lia.
      * apply (ue_pc_rng _ _ _ _ E).
  - (* the unit is in a chain *)
    destruct (chain_step st x i first env cd nb n P) as [[STOP _] | STEP].
    + (* the chain stops at [x]: the circuit catches up, then [x] is a head *)
      destruct STOP as (w & st1 & EX1 & E1 & IN1).
      assert (B: vu_status x = st_busy) by apply (pi_xstatus _ _ _ _ P).
      destruct (sts!(vu_pc x)) as [a|] eqn:A; [|exfalso; eapply CL; eauto].
      assert (K1: kcycle W rule st = Some st1) by (eapply kcycle_exec; eauto).
      destruct (head_step st1 x a m x' E1 B A REAL T) as [(st2 & i' & K2 & M2) | (i' & _ & M2)].
      * right; right. exists st1, st2, i'. auto.
      * right; left. exists st1, i'. auto.
    + destruct (STEP m x' REAL T) as [R | (fuel' & env' & cd' & nb' & n' & LT & P' & EQ & INC)].
      * right; left. eapply res_fmatch; eauto.
      * left. exists fuel'. split; auto. right. exists false, env', cd', nb', n'. split; auto. split.
        -- rewrite EX. apply EQ.
        -- intros s IN. apply CL. apply INC; auto.
Qed.

(** * Fast value-level units

    A fast unit at the value level: a clock cycle of a busy unit at a
    head runs the whole chain of the head's block, through the steps of
    the one-step unit (UrsaDevice.vtick), all in the memory of the cycle.
    A busy unit whose [pc] is not a head does nothing (the circuit's
    dispatch has no state for it). *)

Inductive vchain (m: mem) : nat -> bool -> PTree.t kexpr -> nat -> nat -> vunit -> vunit -> Prop :=
  | vchain_stop fuel first env cd nb x:
      ckind opts f fuel first env cd nb (vu_pc x) = KStop ->
      vchain m fuel first env cd nb x x
  | vchain_end fuel first env cd nb x x':
      ckind opts f fuel first env cd nb (vu_pc x) = KEnd ->
      vtick f m x x' ->
      vchain m fuel first env cd nb x x'
  | vchain_next fuel first env cd nb x x1 x' fuel' env' cd' nb':
      ckind opts f fuel first env cd nb (vu_pc x) = KNext fuel' env' cd' nb' ->
      vtick f m x x1 ->
      vchain m fuel' false env' cd' nb' x1 x' ->
      vchain m fuel first env cd nb x x'.

Inductive vfast (m: mem) : vunit -> vunit -> Prop :=
  | vfast_idle x x':
      vu_status x <> st_busy -> vtick f m x x' -> vfast m x x'
  | vfast_lost x:
      vu_status x = st_busy -> sts!(vu_pc x) = None -> vfast m x x
  | vfast_block x x':
      vu_status x = st_busy -> sts!(vu_pc x) <> None ->
      vchain m bf true (PTree.empty _) O (o_branches opts) x x' -> vfast m x x'.

Lemma entry_rng: Ple (fn_entrypoint f) maxpc.
Proof.
  destruct (sts!(fn_entrypoint f)) as [a|] eqn:A; [eapply STS_PC; eauto | congruence].
Qed.

Lemma idle_cycle st x m x':
  unit_enc base f x st -> vu_status x <> st_busy -> vtick f m x x' ->
  exists st1, kcycle W rule st = Some st1 /\ unit_enc base f x' st1.
Proof.
  intros E NB T.
  unfold kcycle, fast_rule, cmd_is. rewrite !exec_if_eq. rewrite (ue_status _ _ _ _ E), (ue_cmd _ _ _ _ E).
  change (mask ctl_width st_busy) with 1. change (mask ctl_width cmd_start) with 1.
  change (mask ctl_width cmd_resume) with 2.
  inversion T as [y S C | y S C | y i0 S C U | y s S C | y op args res s e v S C TR EV
                 | y c args s1 s2 e b S C TR EV | y r tbl n s S C R N | y o S C]; subst y x';
    try (exfalso; apply NB; auto; fail).
  - unfold st_busy in S. rewrite (proj2 (Z.eqb_neq _ _) S). unfold cmd_start in C. rewrite C. cbn [Z.eqb Pos.eqb].
    unfold set_pc, set_status, clear_cmd, pc_const.
    rewrite exec_seq, exec_write by auto. rewrite exec_seq, exec_write by (cbn; intuition discriminate).
    rewrite exec_write by (cbn; intuition discriminate).
    cbn [eval_kexpr snd]. eexists; split; [reflexivity|].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other, kset_same by discriminate. reflexivity.
    + rewrite kset_same. reflexivity.
    + rewrite !kset_other by discriminate. rewrite kset_same. apply mask_pc. apply entry_rng.
    + rewrite !kset_other by discriminate. apply (ue_ret _ _ _ _ E).
    + intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ _ _ E).
    + unfold st_busy; lia.
    + unfold cmd_none; lia.
    + apply entry_rng.
  - unfold st_busy in S. rewrite (proj2 (Z.eqb_neq _ _) S). unfold cmd_resume in C. rewrite C. cbn [Z.eqb Pos.eqb].
    unfold set_status, clear_cmd.
    rewrite exec_seq, exec_write by auto. rewrite exec_write by (cbn; intuition discriminate).
    cbn [eval_kexpr snd]. eexists; split; [reflexivity|].
    constructor; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs].
    + rewrite kset_other, kset_same by discriminate. reflexivity.
    + rewrite kset_same. reflexivity.
    + rewrite !kset_other by discriminate. apply (ue_pc _ _ _ _ E).
    + rewrite !kset_other by discriminate. apply (ue_ret _ _ _ _ E).
    + intros r. rewrite !kset_other by discriminate. apply (ue_regs _ _ _ _ E).
    + unfold st_busy; lia.
    + unfold cmd_none; lia.
    + apply (ue_pc_rng _ _ _ _ E).
Qed.

Lemma vchain_cycle st m fuel first env cd nb y y':
  realizes base m ->
  vchain m fuel first env cd nb y y' ->
  pinv st y env (vu_pc y) ->
  exec_kaction W st nil st rule =
    exec_kaction W st nil st (fst (chain0 opts f pcw fuel first env cd nb false (vu_pc y))) ->
  exists st1, kcycle W rule st = Some st1 /\ unit_enc base f y' st1.
Proof.
  intros REAL. induction 1 as [fuel first env cd nb x K | fuel first env cd nb x x' K T
                              | fuel first env cd nb x x1 x' fuel' env' cd' nb' K T V IH];
  intros P EX; generalize (chain_kind st x fuel first env cd nb (vu_pc x) P); rewrite K; cbv zeta.
  - intros [(w & st1 & E1 & ENC & _) _]. exists st1. split; auto. eapply kcycle_exec; eauto.
  - intros R. destruct (R m x' REAL T) as (w & st1 & E1 & ENC & _). exists st1. split; auto.
    eapply kcycle_exec; eauto.
  - intros [_ R]. destruct (R m x1 REAL T) as (P1 & EQ & _). apply IH; auto. rewrite EX. apply EQ.
Qed.

(** The circuit refines the fast value-level unit, cycle for cycle. *)
Theorem vfast_cycle st m x x':
  unit_enc base f x st -> realizes base m -> vfast m x x' ->
  exists st1, kcycle W rule st = Some st1 /\ unit_enc base f x' st1.
Proof.
  intros E REAL V. destruct V as [x x' NB T | x B N | x x' B N C].
  - eapply idle_cycle; eauto.
  - exists st. split; auto. unfold kcycle, fast_rule. rewrite exec_if_eq, (ue_status _ _ _ _ E), B.
    replace (Z.eqb st_busy (mask ctl_width st_busy)) with true by reflexivity.
    rewrite (dispatch_sts_miss pcw W st (vu_pc x) (ue_pc _ _ _ _ E) sts); auto.
    intros n0 j J. apply pc_fits. eapply STS_PC; eauto.
  - destruct (sts!(vu_pc x)) as [a|] eqn:A; [|congruence].
    destruct (at_head st x a E B A) as (P & EX & _).
    eapply vchain_cycle; eauto.
Qed.

(** Determinism of the fast value-level unit, and prefixes of chains
    (for the split: the CPU-side RTL function runs the block one step
    at a time). *)

Lemma ckind_next_busy fuel first env cd nb x m x1 fuel' env' cd' nb':
  ckind opts f fuel first env cd nb (vu_pc x) = KNext fuel' env' cd' nb' ->
  vu_status x = st_busy -> vtick f m x x1 -> vu_status x1 = st_busy.
Proof.
  intros K B T. destruct (vtick_busy f m x x1 B T) as (i & C & S).
  unfold ckind in K. destruct fuel as [|fuel]; [discriminate|]. rewrite C in K.
  rewrite fast_upcall_nomem in K by auto. unfold vstep_instr in S.
  destruct (needs_upcall i) eqn:U; [discriminate|].
  destruct i; try discriminate.
  - subst x1. reflexivity.
  - destruct S as (e & v & _ & _ & ->). reflexivity.
  - destruct S as (e & b & _ & _ & ->). reflexivity.
Qed.

Lemma vchain_det m fuel first env cd nb x x1 x2:
  vu_status x = st_busy ->
  vchain m fuel first env cd nb x x1 -> vchain m fuel first env cd nb x x2 -> x1 = x2.
Proof.
  intros B V1. revert x2. induction V1 as [fuel first env cd nb x K | fuel first env cd nb x x' K T
                                          | fuel first env cd nb x x1 x' fuel' env' cd' nb' K T V IH];
  intros x2 V2; inversion V2; subst; try congruence.
  - eapply vtick_busy_det; eauto.
  - match goal with K1: ckind _ _ _ _ _ _ _ _ = KNext ?a ?b ?c ?d,
                    K2: ckind _ _ _ _ _ _ _ _ = KNext ?a' ?b' ?c' ?d' |- _ =>
      rewrite K1 in K2; injection K2; intros; subst end.
    match goal with T1: vtick f m x x1, T2: vtick f m x ?y |- _ =>
      assert (y = x1) by (eapply vtick_busy_det; eauto); subst y end.
    apply IH; auto. eapply ckind_next_busy; eauto.
Qed.

Lemma vfast_det m x x1 x2: vfast m x x1 -> vfast m x x2 -> x1 = x2.
Proof.
  intros V1 V2. destruct V1 as [x x' NB T | x B N | x x' B N C]; inversion V2; subst; try congruence.
  - inversion T; inversion H0; subst; try congruence;
      exfalso; unfold cmd_start, cmd_resume in *; congruence.
  - eapply vchain_det; eauto.
Qed.

(** A prefix of a chain: the unit went from [x0] (at position [P0]) to
    [x] (at position [P]) by steps that continue the chain. *)
Inductive vprefix (m: mem) :
  nat -> bool -> PTree.t kexpr -> nat -> nat -> vunit ->
  nat -> bool -> PTree.t kexpr -> nat -> nat -> vunit -> Prop :=
  | vprefix_refl fuel first env cd nb x:
      vprefix m fuel first env cd nb x fuel first env cd nb x
  | vprefix_step fuel first env cd nb x x1 fuel' env' cd' nb' fuel2 first2 env2 cd2 nb2 x2:
      ckind opts f fuel first env cd nb (vu_pc x) = KNext fuel' env' cd' nb' ->
      vtick f m x x1 ->
      vprefix m fuel' false env' cd' nb' x1 fuel2 first2 env2 cd2 nb2 x2 ->
      vprefix m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2.

Lemma vprefix_chain m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2 x':
  vprefix m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2 ->
  vchain m fuel2 first2 env2 cd2 nb2 x2 x' ->
  vchain m fuel first env cd nb x x'.
Proof.
  induction 1; intros V; auto. eapply vchain_next; eauto.
Qed.

Lemma vprefix_snoc m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2 x3 fuel' env' cd' nb':
  vprefix m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2 ->
  ckind opts f fuel2 first2 env2 cd2 nb2 (vu_pc x2) = KNext fuel' env' cd' nb' ->
  vtick f m x2 x3 ->
  vprefix m fuel first env cd nb x fuel' false env' cd' nb' x3.
Proof.
  induction 1; intros K T.
  - eapply vprefix_step; eauto. constructor.
  - eapply vprefix_step; eauto.
Qed.

(** Runs: the steps of the unit between two interactions with the CPU,
    each in a realized memory, are cycles of the circuit. *)

Inductive vrun : vunit -> vunit -> Prop :=
  | vrun_refl x: vrun x x
  | vrun_step x m x1 x2:
      realizes base m -> vtick f m x x1 ->
      (vu_status x <> st_busy -> vu_cmd x = cmd_resume -> sts!(vu_pc x) <> None) ->
      vrun x1 x2 -> vrun x x2.

Inductive kstar : kstate -> kstate -> Prop :=
  | kstar_refl st: kstar st st
  | kstar_step st st1 st2: kcycle W rule st = Some st1 -> kstar st1 st2 -> kstar st st2.

Theorem fast_run x x':
  vrun x x' -> forall i st, fmatch i st x -> exists i' st', kstar st st' /\ fmatch i' st' x'.
Proof.
  induction 1 as [x | x m x1 x2 REAL T RES R IH]; intros i st M.
  - exists i, st. split; auto. constructor.
  - destruct (fast_cycle i st x m x1 M REAL T RES)
      as [(i1 & _ & M1) | [(st1 & i1 & K1 & M1) | (st1 & st2 & i1 & K1 & K2 & M1)]].
    + apply IH with i1; auto.
    + destruct (IH i1 st1 M1) as (i' & st' & KS & M'). exists i', st'. split; auto. econstructor; eauto.
    + destruct (IH i1 st2 M1) as (i' & st' & KS & M'). exists i', st'. split; auto.
      econstructor; eauto. econstructor; eauto.
Qed.

(** In particular, when the unit stops (for an upcall or at the end), the
    circuit encodes it. *)
Corollary fast_run_ready x x' st:
  unit_enc base f x st -> vu_status x <> st_busy -> vrun x x' -> vu_status x' <> st_busy ->
  exists st', kstar st st' /\ unit_enc base f x' st'.
Proof.
  intros E NB R NB'. destruct (fast_run x x' R O st (or_introl (conj NB E))) as (i' & st' & K & M).
  exists st'. split; auto.
  destruct M as [[_ E'] | (first & env & cd & nb & n & P & _)]; auto.
  exfalso. apply NB'. apply (pi_xstatus _ _ _ _ P).
Qed.

End CYCLE.

End CHAIN.

(** * The design emitted by the compiler *)

Section DESIGN.

Variable base: Values.block -> Z.
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Hypothesis NONARROW: o_narrow opts = false.
Variable id: ident.
Variable f0: function.
Hypothesis BOUNDS: stub_bounds_ok f0 = true.
Hypothesis CHECK: fast_check opts f0 = true.

Notation f := (fast_fn f0).
Notation d := (HWFast.transl_function opts id f0).
Notation sts := (fast_states opts f0).

Lemma fast_fn_code: (fast_fn f0).(fn_code) = f0.(fn_code).
Proof. reflexivity. Qed.

Lemma fast_width: forall r, kreg_width d r = HWFast.W (pc_width f) r.
Proof.
  intros r. change (pc_width f) with (pc_width f0).
  assert (E: fast_pcw opts f0 = pc_width f0) by (apply fast_pcw_eq; auto).
  destruct r; cbn; rewrite ?E; reflexivity.
Qed.

Lemma fast_rule_eq: kd_rule d = fast_rule (pc_width f) f.(fn_entrypoint) sts.
Proof. change (pc_width f) with (pc_width f0). cbn. rewrite fast_pcw_eq by auto. reflexivity. Qed.

Lemma fast_kw: kreg_width d = HWFast.W (pc_width f).
Proof.
  change (kreg_width d) with (HWFast.W (fast_pcw opts f0)).
  change (pc_width f) with (pc_width f0). rewrite fast_pcw_eq by auto. reflexivity.
Qed.

Lemma fast_succb pc i s:
  f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Ple s (max_pc_function f).
Proof. intros C IN. exact (bounds_succ f0 BOUNDS pc i s C IN). Qed.

(** The blocks of [f0] and of [f] (the same code) are the same. *)
Lemma chain0_code f1 f2 pcw:
  fn_code f1 = fn_code f2 -> max_reg_function f1 = max_reg_function f2 ->
  forall fuel first env cd nb smem n,
  chain0 opts f1 pcw fuel first env cd nb smem n = chain0 opts f2 pcw fuel first env cd nb smem n.
Proof.
  intros C M. induction fuel as [|fuel IH]; intros; cbn [chain0]; auto.
  rewrite C. destruct (fn_code f2)!n as [i|]; auto.
  unfold mport_of, mrf. rewrite M.
  destruct (fast_upcall0 opts i); auto.
  destruct i; auto;
    repeat (first [rewrite IH
                  | match goal with |- context [match ?x with _ => _ end] => destruct x end]); auto.
Qed.

Lemma block0_fn pcw bf n: block0 opts f pcw bf n = block0 opts f0 pcw bf n.
Proof.
  unfold block0. cbn [fn_code fast_fn]. unfold mport_of.
  destruct (fn_code f0)!n as [[]|]; rewrite ?(chain0_code f f0) by reflexivity; auto.
Qed.

Lemma fast_sts_block n a: sts!n = Some a -> a = fst (block0 opts f (pc_width f) (block_fuel f0) n).
Proof.
  change (pc_width f) with (pc_width f0).
  rewrite fast_states_eq by auto. rewrite block0_fn.
  apply states_blocks. intros n0 a0 E. rewrite PTree.gempty in E. discriminate.
Qed.

Lemma fast_check_spec:
  (forall n, In n (fast_todo opts f0) -> sts!n <> None) /\
  (forall n a, sts!n = Some a ->
     Ple n (max_pc_function f) /\
     forall s, In s (snd (block0 opts f (pc_width f) (block_fuel f0) n)) -> sts!s <> None).
Proof.
  change (pc_width f) with (pc_width f0). change (max_pc_function f) with (max_pc_function f0).
  generalize CHECK. unfold fast_check, fast_states.
  generalize (fast_key_eq opts NOMEM NOFPU NONARROW f0).
  rewrite fast_pcw_eq by auto. fold (fast_part opts f0). rewrite fast_part_none by auto.
  destruct (fast_gen opts f0) as [sts0 key]. cbn [fst snd]. intros K. subst key.
  intros C. apply andb_prop in C. destruct C as [C1 C2].
  rewrite forallb_forall in C1. rewrite PTree_Properties.for_all_correct in C2. split.
  - intros n IN. specialize (C1 n IN). destruct (sts0!n); congruence.
  - intros n a E. specialize (C2 n a E). apply andb_prop in C2. destruct C2 as [_ C2].
    unfold mpf in C2. destruct (Pos.leb n (max_pc_function f0)) eqn:L; [|discriminate].
    split. apply Pos.leb_le; auto.
    rewrite block_eq in C2 by (auto using narrow_regs_none). rewrite block0_fn.
    intros s IN. rewrite forallb_forall in C2.
    specialize (C2 (TN s) (in_map _ _ _ IN)). cbn in C2. destruct (sts0!s); congruence.
Qed.

Lemma fast_entry_in: sts!(f.(fn_entrypoint)) <> None.
Proof. apply (proj1 fast_check_spec). cbn. auto. Qed.

(** The resumption points of the stub are heads. *)
Lemma fast_resume_in n: In n (upcall_succs opts f (pc_width f0)) -> sts!n <> None.
Proof. intros IN. apply (proj1 fast_check_spec). unfold fast_todo. rewrite fast_pcw_eq by auto. cbn. auto. Qed.

Theorem fast_design_cycle i st x m x':
  fmatch base opts f sts i st x -> realizes base m -> vtick f m x x' ->
  (vu_status x <> st_busy -> vu_cmd x = cmd_resume -> sts!(vu_pc x) <> None) ->
  (exists i', (i' < i)%nat /\ fmatch base opts f sts i' st x')
  \/ (exists st1 i', kcycle (kreg_width d) (kd_rule d) st = Some st1 /\ fmatch base opts f sts i' st1 x')
  \/ (exists st1 st2 i', kcycle (kreg_width d) (kd_rule d) st = Some st1 /\
                         kcycle (kreg_width d) (kd_rule d) st1 = Some st2 /\ fmatch base opts f sts i' st2 x').
Proof.
  rewrite fast_kw, fast_rule_eq. intros M REAL T RES.
  exact (fast_cycle base opts NOMEM f fast_succb sts (block_fuel f0) ltac:(discriminate)
           fast_sts_block (fun n a E => proj1 (proj2 fast_check_spec n a E))
           (fun n a E => proj2 (proj2 fast_check_spec n a E)) fast_entry_in i st x m x' M REAL T RES).
Qed.

(** A ready unit is synchronized: the circuit encodes it. *)
Lemma fmatch_ready i st x: fmatch base opts f sts i st x -> vu_status x <> st_busy -> unit_enc base f x st.
Proof.
  intros [[_ E] | (first & env & cd & nb & n & P & _)] NB; auto.
  exfalso. apply NB. apply (pi_xstatus _ _ _ _ _ _ P).
Qed.

(** A run of the unit, from a ready state to the next, in realized
    memories: the circuit of the design makes cycles to a state that
    encodes the unit when it stops. *)
Corollary fast_design_run x x' st:
  unit_enc base f x st -> vu_status x <> st_busy -> vrun base f sts x x' -> vu_status x' <> st_busy ->
  exists st', kstar f sts st st' /\ unit_enc base f x' st'.
Proof.
  exact (fast_run_ready base opts NOMEM f fast_succb sts (block_fuel f0) ltac:(discriminate)
           fast_sts_block (fun n a E => proj1 (proj2 fast_check_spec n a E))
           (fun n a E => proj2 (proj2 fast_check_spec n a E)) fast_entry_in x x' st).
Qed.

(** The circuit of the design refines the fast value-level unit, cycle
    for cycle. *)
Theorem fast_design_vfast st m x x':
  unit_enc base f x st -> realizes base m -> vfast opts f sts (block_fuel f0) m x x' ->
  exists st1, kcycle (kreg_width d) (kd_rule d) st = Some st1 /\ unit_enc base f x' st1.
Proof.
  rewrite fast_kw, fast_rule_eq.
  exact (vfast_cycle base opts NOMEM f fast_succb sts (block_fuel f0) ltac:(discriminate)
           fast_sts_block (fun n a E => proj1 (proj2 fast_check_spec n a E))
           (fun n a E => proj2 (proj2 fast_check_spec n a E)) fast_entry_in st m x x').
Qed.

End DESIGN.
