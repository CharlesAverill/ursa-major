(** * Correctness of scheduling ([HWSchedCheck]), within a run

    A run is a function on the registers and the memory ([estep],
    [exec]); the checked transformations compute the same registers and
    the same memory. *)

Require Import Coqlib Maps AST Integers Values Memory Memdata Globalenvs.
Require Import Op Registers RTL.
Require Import HWSchedCheck HWMemComm.

Local Open Scope Z_scope.

Section RUN.

Variable ge: Genv.symtbl.
Variable sp: val.

Definition rstate : Type := (regset * mem)%type.

Definition estep (i: instruction) (s: rstate) : option rstate :=
  let (rs, m) := s in
  match i with
  | Inop _ => Some (rs, m)
  | Iop op args res _ =>
      match eval_operation ge sp op rs##args m with
      | Some v => Some (rs#res <- v, m)
      | None => None
      end
  | Iload ch a args dst _ =>
      match eval_addressing ge sp a rs##args with
      | Some va => match Mem.loadv ch m va with
                   | Some v => Some (rs#dst <- v, m)
                   | None => None
                   end
      | None => None
      end
  | Istore ch a args src _ =>
      match eval_addressing ge sp a rs##args with
      | Some va => match Mem.storev ch m va rs#src with
                   | Some m' => Some (rs, m')
                   | None => None
                   end
      | None => None
      end
  | _ => None
  end.

Fixpoint exec (l: list instruction) (s: rstate) : option rstate :=
  match l with
  | nil => Some s
  | i :: l' => match estep i s with Some s' => exec l' s' | None => None end
  end.

Lemma exec_app l1 l2 s:
  exec (l1 ++ l2) s = match exec l1 s with Some s' => exec l2 s' | None => None end.
Proof.
  revert s. induction l1 as [|i l IH]; intros s; cbn; auto. destruct (estep i s); auto.
Qed.

(** ** Address facts *)

Definition pblock (b: pbase) (blk: block) : Prop :=
  match b with
  | Psym id => Genv.find_symbol ge id = Some blk
  | Pstk => exists o, sp = Vptr blk o
  end.

Definition pval (b: pbase) (o: Z) : val :=
  match b with
  | Psym id => Genv.symbol_address ge id (Ptrofs.repr o)
  | Pstk => Val.offset_ptr sp (Ptrofs.repr o)
  end.

Definition pok (p: fact) (v: val) : Prop :=
  match p with
  | (b, Some o) => v = pval b o
  | (b, None) => v = Vundef \/ exists blk o, v = Vptr blk o /\ pblock b blk
  end.

Definition holds (k: facts) (rs: regset) : Prop := forall r p, k!r = Some p -> pok p rs#r.

Lemma pval_cases b o: pval b o = Vundef \/ exists blk o', pval b o = Vptr blk o' /\ pblock b blk.
Proof.
  destruct b; cbn.
  - unfold Genv.symbol_address. destruct (Genv.find_symbol ge id) eqn:F; eauto.
  - destruct sp eqn:E; cbn; eauto. right. eauto.
Qed.

Lemma pok_none b o v: pok (b, o) v -> pok (b, None) v.
Proof. destruct o; auto. cbn. intros ->. apply pval_cases. Qed.

Lemma pok_block b o blk x: pok (b, o) (Vptr blk x) -> pblock b blk.
Proof. intros P. apply pok_none in P. destruct P as [|(? & ? & E & B)]; [discriminate|]. inv E; auto. Qed.

Lemma ofs_add x o n:
  Ptrofs.add (Ptrofs.add x (Ptrofs.repr o)) (Ptrofs.of_int64 (Int64.repr n)) = Ptrofs.add x (Ptrofs.repr (o + n)).
Proof.
  rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.of_int64.
  apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add.
  - apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
  - apply Ptrofs.eqm_trans with (Int64.unsigned (Int64.repr n)).
    apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
    change (Int64.eqm (Int64.unsigned (Int64.repr n)) n). apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma pval_add b o n: Val.addl (pval b o) (Vlong (Int64.repr n)) = pval b (o + n).
Proof.
  destruct b; cbn.
  - unfold Genv.symbol_address. destruct (Genv.find_symbol ge id); auto. cbn.
    change Archi.ptr64 with true. cbn. f_equal.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr o)), ofs_add, Ptrofs.add_zero_l. auto.
  - destruct sp; auto. cbn. change Archi.ptr64 with true. cbn. f_equal. apply ofs_add.
Qed.

Lemma pok_addl b v v2: pok (b, None) v -> pok (b, None) (Val.addl v v2).
Proof.
  intros [->|(blk & o & -> & B)]; cbn; auto. change Archi.ptr64 with true. cbn.
  destruct v2; auto. right; eauto.
Qed.

Lemma eval64 a vl: eval_addressing ge sp a vl = eval_addressing64 ge sp a vl.
Proof. unfold eval_addressing. change Archi.ptr64 with true. auto. Qed.

Lemma resolve_ok k rs a args p v:
  holds k rs -> resolve k a args = Some p -> eval_addressing64 ge sp a rs##args = Some v -> pok p v.
Proof.
  intros K R E. destruct a; cbn in R; try discriminate.
  - (* Aindexed *)
    destruct args as [|r [|]]; try discriminate. cbn in E. inv E.
    destruct (k!r) as [[b [o|]]|] eqn:F; inv R; specialize (K _ _ F).
    + cbn in K |- *. rewrite K. apply pval_add.
    + apply pok_addl; auto.
  - (* Aindexed2 *)
    destruct args as [|r1 [|r2 [|]]]; try discriminate. cbn in E. inv E.
    destruct (k!r1) as [[b o]|] eqn:F1.
    + inv R. apply pok_addl, pok_addl. eapply pok_none; eauto.
    + destruct (k!r2) as [[b o]|] eqn:F2; inv R. apply pok_addl.
      rewrite Val.addl_commut. apply pok_addl. eapply pok_none; eauto.
  - (* Aindexed2scaled *)
    destruct args as [|r1 [|r2 [|]]]; try discriminate. cbn in E. inv E.
    destruct (k!r1) as [[b o]|] eqn:F1; inv R. apply pok_addl. eapply pok_none; eauto.
  - (* Aglobal *)
    destruct args; inv R. cbn in E. inv E. cbn. rewrite Ptrofs.repr_unsigned. auto.
  - (* Ainstack *)
    destruct args; inv R. cbn in E. inv E. cbn. rewrite Ptrofs.repr_unsigned. auto.
Qed.

Lemma holds_remove k rs r v: holds k rs -> holds (PTree.remove r k) (rs#r <- v).
Proof.
  intros K q p. rewrite PTree.grspec. destruct (PTree.elt_eq q r); [discriminate|].
  intros E. rewrite Regmap.gso; auto.
Qed.

Lemma holds_setk k rs r q v:
  holds k rs -> (forall p, q = Some p -> pok p v) -> holds (setk r q k) (rs#r <- v).
Proof.
  intros K Q. destruct q as [p|]; [|apply holds_remove; auto]. cbn.
  intros x p'. rewrite PTree.gsspec, Regmap.gsspec. destruct (peq x r); auto.
Qed.

Lemma holds_op k rs m op args res s v:
  holds k rs -> eval_operation ge sp op rs##args m = Some v ->
  holds (transfer k (Iop op args res s)) (rs#res <- v).
Proof.
  intros K E.
  assert (D: holds (PTree.remove res k) (rs#res <- v)) by (apply holds_remove; auto).
  destruct op; try exact D; cbn [transfer].
  - destruct args as [|r [|]]; auto. cbn in E. inv E. apply holds_setk; auto.
  - apply holds_setk; [exact K|]. intros p R. eapply resolve_ok; [exact K | exact R | exact E].
Qed.

Lemma holds_step k i rs m rs' m':
  holds k rs -> estep i (rs, m) = Some (rs', m') -> holds (transfer k i) rs'.
Proof.
  intros K E. destruct i; cbn [estep] in E; try discriminate.
  - inv E; auto.
  - destruct (eval_operation _ _ _ _ _) eqn:EV; inv E. eapply holds_op; eauto.
  - destruct (eval_addressing _ _ _ _); [|discriminate]. destruct (Mem.loadv _ _ _); inv E.
    apply holds_remove; auto.
  - destruct (eval_addressing _ _ _ _); [|discriminate]. destruct (Mem.storev _ _ _ _); inv E. auto.
Qed.

Lemma fact_le_ok p q v: fact_le p q = true -> pok q v -> pok p v.
Proof.
  destruct p as [b1 o1], q as [b2 o2]. unfold fact_le. cbn [fst snd]. intros L P.
  apply andb_prop in L as [L1 L2].
  assert (b1 = b2).
  { destruct b1, b2; cbn in L1; try discriminate; auto. apply Pos.eqb_eq in L1. congruence. }
  subst b2. destruct o1; [|eapply pok_none; eauto]. destruct o2; [|discriminate].
  apply Z.eqb_eq in L2. subst; auto.
Qed.

Lemma weaker_ok k' k rs: weaker k' k = true -> holds k rs -> holds k' rs.
Proof.
  unfold weaker. rewrite PTree_Properties.for_all_correct. intros W K r p E.
  specialize (W r p E). destruct (k!r) eqn:F; [|discriminate]. eapply fact_le_ok; eauto.
Qed.

(** ** Disjoint accesses *)

Lemma apart_ok z o1 s1 o2 s2:
  apart o1 s1 o2 s2 = true ->
  let x1 := (z + o1) mod Ptrofs.modulus in let x2 := (z + o2) mod Ptrofs.modulus in
  x1 + s1 <= x2 \/ x2 + s2 <= x1.
Proof.
  unfold apart. intros A. apply andb_prop in A as [A1 A2]. apply Z.leb_le in A1, A2.
  assert (P: Ptrofs.modulus > 0) by apply Ptrofs.modulus_pos.
  cbv zeta. set (M := Ptrofs.modulus) in *. set (d := (o2 - o1) mod M) in *.
  assert (R1 := Z_mod_lt (z + o1) M P). assert (R2 := Z_mod_lt (z + o2) M P).
  assert (RD := Z_mod_lt (o2 - o1) M P). fold d in RD.
  assert (E: (z + o2) mod M = ((z + o1) mod M + d) mod M).
  { unfold d. rewrite <- Zplus_mod. f_equal. lia. }
  set (x1 := (z + o1) mod M) in *. rewrite E in *.
  destruct (zlt (x1 + d) M).
  - rewrite Z.mod_small by lia. lia.
  - replace (x1 + d) with ((x1 + d - M) + 1 * M) by lia. rewrite Z_mod_plus_full, Z.mod_small by lia. lia.
Qed.

Lemma ofs_unsigned x o: Ptrofs.unsigned (Ptrofs.add x (Ptrofs.repr o)) = (Ptrofs.unsigned x + o) mod Ptrofs.modulus.
Proof.
  unfold Ptrofs.add. rewrite Ptrofs.unsigned_repr_eq, Ptrofs.unsigned_repr_eq.
  rewrite Zplus_mod_idemp_r. auto.
Qed.

(** The part of an address apart from its offset. *)
Definition acore (a: addressing) (vl: list val) : option val :=
  match a, vl with
  | Aindexed _, v1 :: nil => Some v1
  | Aindexed2 _, v1 :: v2 :: nil => Some (Val.addl v1 v2)
  | Ascaled sc _, v1 :: nil => Some (Val.mull v1 (Vlong (Int64.repr sc)))
  | Aindexed2scaled sc _, v1 :: v2 :: nil => Some (Val.addl v1 (Val.mull v2 (Vlong (Int64.repr sc))))
  | _, _ => None
  end.

Lemma acore_ok a o a0 vl v:
  aoffset a = Some (o, a0) -> eval_addressing64 ge sp a vl = Some v ->
  exists x, acore a0 vl = Some x /\ v = Val.addl x (Vlong (Int64.repr o)).
Proof.
  destruct a; cbn; intros A E; inv A; cbn;
  destruct vl as [|v1 [|v2 [|]]]; inv E; eauto.
  eexists; split; eauto. rewrite Val.addl_assoc. auto.
Qed.

Lemma addl_ptr x o blk y:
  Vptr blk y = Val.addl x (Vlong (Int64.repr o)) ->
  exists z, x = Vptr blk z /\ y = Ptrofs.add z (Ptrofs.repr o).
Proof.
  destruct x; cbn; try discriminate. change Archi.ptr64 with true. cbn. intros E. inv E.
  eexists; split; eauto. f_equal. unfold Ptrofs.of_int64. apply Ptrofs.eqm_samerepr.
  exact (Int64.eqm_sym _ _ (Int64.eqm_unsigned_repr o)).
Qed.

Lemma disjoint_ok k rs a1 args1 s1 a2 args2 s2 b1 o1 b2 o2:
  disjoint k a1 args1 s1 a2 args2 s2 = true -> holds k rs ->
  eval_addressing ge sp a1 rs##args1 = Some (Vptr b1 o1) ->
  eval_addressing ge sp a2 rs##args2 = Some (Vptr b2 o2) ->
  b1 <> b2 \/ Ptrofs.unsigned o1 + s1 <= Ptrofs.unsigned o2 \/ Ptrofs.unsigned o2 + s2 <= Ptrofs.unsigned o1.
Proof.
  intros D K. rewrite !eval64. intros E1 E2. unfold disjoint in D. apply orb_prop in D as [D|D].
  - destruct (aoffset a1) as [[x1 c1]|] eqn:A1; [|discriminate].
    destruct (aoffset a2) as [[x2 c2]|] eqn:A2; [|discriminate].
    destruct (eq_addressing c1 c2); [|discriminate]. destruct (list_eq_dec peq args1 args2); [|discriminate].
    subst c2 args2.
    destruct (acore_ok _ _ _ _ _ A1 E1) as (v & C1 & V1). destruct (acore_ok _ _ _ _ _ A2 E2) as (v' & C2 & V2).
    assert (v' = v) by congruence. subst v'.
    destruct (addl_ptr _ _ _ _ V1) as (z & -> & ->). destruct (addl_ptr _ _ _ _ V2) as (z' & Z & ->). inv Z.
    right. rewrite !ofs_unsigned. apply apart_ok; auto.
  - destruct (resolve k a1 args1) as [[p1 x1]|] eqn:R1; [|discriminate].
    destruct (resolve k a2 args2) as [[p2 x2]|] eqn:R2; [|discriminate].
    assert (P1 := resolve_ok _ _ _ _ _ _ K R1 E1). assert (P2 := resolve_ok _ _ _ _ _ _ K R2 E2).
    destruct p1 as [i|], p2 as [j|]; try discriminate.
    + destruct (Pos.eqb_spec i j) as [->|N].
      * destruct x1 as [x1|]; [|discriminate]. destruct x2 as [x2|]; [|discriminate].
        cbn in P1, P2. unfold Genv.symbol_address in *. destruct (Genv.find_symbol ge j); [|discriminate].
        inv P1. inv P2. right.
        rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr x1)), <- (Ptrofs.add_zero_l (Ptrofs.repr x2)), !ofs_unsigned.
        apply apart_ok; auto.
      * left. intros <-. apply N. apply pok_block in P1, P2. cbn in P1, P2.
        eapply Genv.find_symbol_injective; eauto.
    + destruct x1 as [x1|]; [|discriminate]. destruct x2 as [x2|]; [|discriminate].
      cbn in P1, P2. destruct sp; try discriminate. cbn in P1, P2. inv P1. inv P2. right.
      rewrite !ofs_unsigned. apply apart_ok; auto.
Qed.

(** ** Independent instructions can be swapped *)

Lemma nomeet_ok l1 l2 r: nomeet l1 l2 = true -> In r l1 -> ~ In r l2.
Proof.
  unfold nomeet. rewrite forallb_forall. intros N I. specialize (N r I).
  destruct (in_dec peq r l2); auto. discriminate.
Qed.

Lemma args_set (rs: regset) d v l: ~ In d l -> (rs#d <- v)##l = rs##l.
Proof.
  induction l as [|r l IH]; cbn; intros N; auto. rewrite IH, Regmap.gso; intuition.
Qed.

Lemma regs_comm (rs: regset) r1 v1 r2 v2: r1 <> r2 -> rs#r1 <- v1#r2 <- v2 = rs#r2 <- v2#r1 <- v1.
Proof.
  intros N. destruct rs as [d t]. unfold Regmap.set, PMap.set. cbn. f_equal.
  apply PTree.extensionality. intros i. rewrite !PTree.gsspec.
  destruct (peq i r2), (peq i r1); auto. congruence.
Qed.

(** What an instruction other than a store does: at most a definition. *)
Definition def_of (i: instruction) (s: rstate) : option (option (reg * val)) :=
  let (rs, m) := s in
  match i with
  | Inop _ => Some None
  | Iop op args res _ =>
      match eval_operation ge sp op rs##args m with Some v => Some (Some (res, v)) | None => None end
  | Iload ch a args dst _ =>
      match eval_addressing ge sp a rs##args with
      | Some va => match Mem.loadv ch m va with Some v => Some (Some (dst, v)) | None => None end
      | None => None
      end
  | _ => None
  end.

Definition write (o: option (reg * val)) (rs: regset) : regset :=
  match o with Some (r, v) => rs#r <- v | None => rs end.

Definition is_store (i: instruction) : bool := match i with Istore _ _ _ _ _ => true | _ => false end.

Lemma estep_def i rs m: is_store i = false ->
  estep i (rs, m) = match def_of i (rs, m) with Some o => Some (write o rs, m) | None => None end.
Proof.
  destruct i; cbn; intros S; try discriminate; auto.
  - destruct (eval_operation _ _ _ _ _); auto.
  - destruct (eval_addressing _ _ _ _); auto. destruct (Mem.loadv _ _ _); auto.
Qed.

Lemma def_of_reg i rs m r v: def_of i (rs, m) = Some (Some (r, v)) -> In r (sdefs i).
Proof.
  destruct i; cbn; try discriminate.
  - destruct (eval_operation _ _ _ _ _); intros E; inv E; auto.
  - destruct (eval_addressing _ _ _ _); [|discriminate].
    destruct (Mem.loadv _ _ _); intros E; inv E; auto.
Qed.

Lemma write_args o rs l: (forall r v, o = Some (r, v) -> ~ In r l) -> (write o rs)##l = rs##l.
Proof. destruct o as [[r v]|]; cbn; auto. intros N. apply args_set. eapply N; eauto. Qed.

(** The definition does not depend on registers it does not use. *)
Lemma def_of_write i o rs m: (forall r v, o = Some (r, v) -> ~ In r (suses i)) ->
  def_of i (write o rs, m) = def_of i (rs, m).
Proof. destruct i; cbn; intros N; auto; rewrite write_args; auto. Qed.

(** ... nor on an independent store. *)
Lemma def_of_store k i c a args src s rs m va m':
  holds k rs -> is_store i = false ->
  (indep_mem k (Istore c a args src s) i = true \/ indep_mem k i (Istore c a args src s) = true) ->
  eval_addressing ge sp a rs##args = Some va -> Mem.storev c m va rs#src = Some m' ->
  def_of i (rs, m') = def_of i (rs, m).
Proof.
  intros K NS IM EA ST. destruct i; cbn in NS |- *; auto; try discriminate.
  - assert (D: op_depends_on_memory o = false).
    { cbn in IM. destruct (op_depends_on_memory o); auto. destruct IM; discriminate. }
    rewrite (op_depends_on_memory_correct ge sp o (rs##l) m' m D). auto.
  - destruct (eval_addressing ge sp a0 rs##l) as [vb|] eqn:EB; auto.
    destruct va as [| | | | |b1 o1]; try discriminate. destruct vb as [| | | | |b2 o2]; auto.
    apply Mem.storev_store in ST. cbn [Mem.loadv]. destruct zle; auto.
    replace (Mem.load m0 m' b2 (Ptrofs.unsigned o2)) with (Mem.load m0 m b2 (Ptrofs.unsigned o2)); auto.
    symmetry. eapply Mem.load_store_other; eauto.
    destruct IM as [IM|IM]; cbn in IM.
    + destruct (disjoint_ok _ _ _ _ _ _ _ _ _ _ _ _ IM K EA EB) as [D|[D|D]]; auto.
    + destruct (disjoint_ok _ _ _ _ _ _ _ _ _ _ _ _ IM K EB EA) as [D|[D|D]]; auto.
Qed.

Lemma swap k j i rs m s1 s2:
  holds k rs -> indep k j i = true ->
  estep j (rs, m) = Some s1 -> estep i s1 = Some s2 ->
  exists s1', estep i (rs, m) = Some s1' /\ estep j s1' = Some s2.
Proof.
  intros K IN E1 E2. unfold indep in IN.
  apply andb_prop in IN as [IN IM]. apply andb_prop in IN as [IN N3]. apply andb_prop in IN as [N1 N2].
  destruct (is_store j) eqn:SJ; destruct (is_store i) eqn:SI.
  - (* two stores *)
    destruct j; try discriminate. destruct i; try discriminate. cbn in E1.
    destruct (eval_addressing ge sp a rs##l) as [va|] eqn:EA; [|discriminate].
    destruct (Mem.storev m0 m va rs#r) as [mj|] eqn:S1; inv E1. cbn in E2.
    destruct (eval_addressing ge sp a0 rs##l0) as [vb|] eqn:EB; [|discriminate].
    destruct (Mem.storev m1 mj vb rs#r0) as [mi|] eqn:S2; inv E2.
    destruct va as [| | | | |b1 o1]; try discriminate. destruct vb as [| | | | |b2 o2]; try discriminate.
    cbn in S1, S2, IM. destruct zle as [L1|] in S1; [|discriminate]. destruct zle as [L2|] in S2; [|discriminate].
    destruct (store_comm _ _ _ _ _ _ _ _ _ _ _ S1 S2) as (m1' & S1' & S2').
    { exact (disjoint_ok _ _ _ _ _ _ _ _ _ _ _ _ IM K EA EB). }
    exists (rs, m1'). cbn. rewrite EA, EB. cbn. rewrite !zle_true by assumption. rewrite S1', S2'. auto.
  - (* a store, then a definition *)
    destruct j; try discriminate. cbn in E1.
    destruct (eval_addressing ge sp a rs##l) as [va|] eqn:EA; [|discriminate].
    destruct (Mem.storev m0 m va rs#r) as [m1|] eqn:S1; inv E1.
    rewrite estep_def in E2 by auto. rewrite estep_def by auto.
    rewrite (def_of_store k i m0 a l r n rs m va m1) in E2; auto.
    destruct (def_of i (rs, m)) as [o|] eqn:D; inv E2.
    eexists; split; eauto. cbn.
    assert (U: forall r' v, o = Some (r', v) -> ~ In r' (r :: l)).
    { intros r' v -> I. apply def_of_reg in D. eapply nomeet_ok; eauto. }
    assert (WA := write_args o rs (r :: l) U). cbn in WA. injection WA; intros W1 W2.
    rewrite W1, W2, EA, S1. auto.
  - (* a definition, then a store *)
    rewrite estep_def in E1 by auto. destruct (def_of j (rs, m)) as [o|] eqn:D; inv E1.
    destruct i; try discriminate. cbn in E2.
    assert (U: forall r' v, o = Some (r', v) -> ~ In r' (r :: l)).
    { intros r' v ->. apply def_of_reg in D. eapply nomeet_ok; eauto. }
    assert (WA := write_args o rs (r :: l) U). cbn in WA. injection WA; intros W1 W2.
    rewrite W1, W2 in E2.
    destruct (eval_addressing ge sp a rs##l) as [va|] eqn:EA; [|discriminate].
    destruct (Mem.storev m0 m va rs#r) as [m1|] eqn:S1; inv E2.
    exists (rs, m1). split. cbn. rewrite EA, S1. auto.
    rewrite estep_def by auto. rewrite (def_of_store k j m0 a l r n rs m va m1); auto. rewrite D. auto.
  - (* two definitions *)
    rewrite estep_def in E1 by auto. destruct (def_of j (rs, m)) as [o|] eqn:D; inv E1.
    rewrite estep_def in E2 by auto. rewrite estep_def by auto.
    rewrite def_of_write in E2.
    2: { intros r v ->. apply def_of_reg in D. eapply nomeet_ok; eauto. }
    destruct (def_of i (rs, m)) as [o'|] eqn:D'; inv E2.
    eexists; split; eauto. rewrite estep_def by auto. rewrite def_of_write, D.
    2: { intros r v -> I. apply def_of_reg in D'. eapply nomeet_ok; eauto. }
    f_equal. f_equal. destruct o as [[r v]|], o' as [[r' v']|]; cbn; auto.
    apply regs_comm. intros ->. apply def_of_reg in D, D'.
    exact (nomeet_ok _ _ _ N2 D D').
Qed.

(** ** Moving, reordering, pruning *)

Lemma pick_ok l: forall k n i l' rs m s',
  holds k rs -> pick k l n = Some (i, l') -> exec l (rs, m) = Some s' ->
  exec (i :: l') (rs, m) = Some s'.
Proof.
  induction l as [|j l IH]; intros k n i l' rs m s' K P E; [destruct n; discriminate|].
  destruct n as [|n]; cbn in P. inv P; auto.
  destruct (pick (transfer k j) l n) as [[i0 l0]|] eqn:P1; [|discriminate].
  destruct (indep k j i0) eqn:IN; inv P.
  cbn [exec] in E. destruct (estep j (rs, m)) as [[rs1 m1]|] eqn:S1; [|discriminate].
  assert (E' := IH _ _ _ _ _ _ _ (holds_step _ _ _ _ _ _ K S1) P1 E). cbn [exec] in E'.
  destruct (estep i (rs1, m1)) as [s2|] eqn:S2; [|discriminate].
  destruct (swap _ _ _ _ _ _ _ K IN S1 S2) as (s1' & S1' & S2').
  cbn [exec]. rewrite S1', S2'. auto.
Qed.

Lemma reorder_ok order: forall k l l' rs m s',
  holds k rs -> reorder k l order = Some l' -> exec l (rs, m) = Some s' -> exec l' (rs, m) = Some s'.
Proof.
  induction order as [|n order IH]; intros k l l' rs m s' K R E; cbn in R.
  - destruct l; inv R; auto.
  - destruct (pick k l n) as [[i l1]|] eqn:P; [|discriminate].
    destruct (reorder (transfer k i) l1 order) as [r|] eqn:R1; inv R.
    assert (E1 := pick_ok _ _ _ _ _ _ _ _ K P E). cbn [exec] in *.
    destruct (estep i (rs, m)) as [[rs1 m1]|] eqn:S1; [|discriminate].
    eapply IH; eauto. eapply holds_step; eauto.
Qed.

Lemma dead_ok l: forall k i rs m s',
  holds k rs -> dead k i l = true -> exec (i :: l) (rs, m) = Some s' -> exec l (rs, m) = Some s'.
Proof.
  induction l as [|j l IH]; intros k i rs m s' K D E; [discriminate|].
  cbn [dead] in D. destruct (same_store i j) eqn:SS.
  - clear D. rename SS into D. destruct i; try discriminate. destruct j; try discriminate. cbn in D.
    destruct (chunk_eq m0 m1); [|discriminate]. destruct (eq_addressing a a0); [|discriminate].
    destruct (list_eq_dec peq l0 l1); [|discriminate]. subst m1 a0 l1.
    cbn in E |- *. destruct (eval_addressing ge sp a rs##l0) as [va|] eqn:EA; [|discriminate].
    destruct (Mem.storev m0 m va rs#r) as [m1|] eqn:S1; [|discriminate]. cbn [estep] in E. rewrite EA in E.
    destruct (Mem.storev m0 m1 va rs#r0) as [m2|] eqn:S2; [|discriminate].
    destruct va; try discriminate. cbn in *. destruct zle as [L1|]; [|discriminate].
    rewrite (store_over _ _ _ _ _ _ _ _ S1 S2). auto.
  - destruct (indep k i j) eqn:IN; [|discriminate]. cbn [exec] in E.
    destruct (estep i (rs, m)) as [s1|] eqn:S1; [|discriminate].
    destruct (estep j s1) as [s2|] eqn:S2; [|discriminate].
    destruct (swap _ _ _ _ _ _ _ K IN S1 S2) as ([rs1 m1] & S1' & S2').
    cbn [exec]. rewrite S1'. eapply IH; eauto. eapply holds_step; eauto.
    cbn [exec]. rewrite S2'. auto.
Qed.

Lemma prune_ok l: forall k flags l' rs m s',
  holds k rs -> prune k l flags = Some l' -> exec l (rs, m) = Some s' -> exec l' (rs, m) = Some s'.
Proof.
  induction l as [|i l IH]; intros k flags l' rs m s' K P E.
  { cbn in P. inv P. auto. }
  assert (KEEP: forall fl, match prune (transfer k i) l fl with Some r => Some (i :: r) | None => None end = Some l' ->
                exec l' (rs, m) = Some s').
  { intros fl P1. destruct (prune (transfer k i) l fl) as [r|] eqn:P2; inv P1. cbn [exec] in *.
    destruct (estep i (rs, m)) as [[rs1 m1]|] eqn:S1; [|discriminate].
    eapply IH; eauto. eapply holds_step; eauto. }
  destruct flags as [|[] fl]; cbn in P; eauto.
  destruct i; try discriminate.
  - cbn in E. eauto.
  - destruct (dead k (Istore m0 a l0 r n) l) eqn:D; [|discriminate].
    eapply IH; eauto. eapply dead_ok; eauto.
Qed.

End RUN.
