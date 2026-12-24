(** Ursa Major: [HWFast]'s translation coincides with the reference
    model [HWFast0] when there are no memory ports, no FPU ports, no
    narrowing and no frame partitioning: nothing is ever in flight, so
    no wait state is made, and every target is a node. *)

Require Import Coqlib Maps AST Integers Op Registers RTL Memdata.
Require Import KIR KIRwf RTLtoKIR HWFast HWFast0.

Section EQ.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable f: function.
Variable pcw: nat.
Variable narrow: PTree.t unit.
Hypothesis NONARROW: forall r, narrow!r = None.

Lemma mem_addr_none a args: mem_addr opts a args = None.
Proof. unfold mem_addr. rewrite NOMEM. auto. Qed.

Lemma fast_upcall_eq i: fast_upcall opts i = fast_upcall0 opts i.
Proof.
  destruct i; simpl; rewrite ?mem_addr_none; auto.
  destruct (tr_opx opts o l); auto. destruct (fpu_op o l) as [[[? ?] ?]|]; auto.
  rewrite NOFPU; auto.
Qed.

Lemma flush_eq env a: flush narrow env a = flush0 env a.
Proof.
  unfold flush, flush0. rewrite !PTree.fold_spec.
  generalize (PTree.elements env) a. induction l as [|[r e] l IH]; intros a0; simpl; auto.
  unfold narrowed. rewrite NONARROW. apply IH.
Qed.

Lemma touches_nil i: touches nil i = false.
Proof.
  unfold touches. simpl. destruct (instr_defs i); [|rewrite orb_false_r]; rewrite ?orb_false_r;
  induction (instr_uses i); simpl; auto.
Qed.

Lemma part_access_none a args: part_access None a args = None.
Proof. reflexivity. Qed.

Theorem chain_eq fuel first env cd nb smem smem' key n:
  chain opts f pcw narrow None fuel first env cd nb smem nil key n =
  (fst (chain0 opts f pcw fuel first env cd nb smem' n),
   List.map TN (snd (chain0 opts f pcw fuel first env cd nb smem' n)), key).
Proof.
  revert first env cd nb smem smem' key n.
  induction fuel as [|fuel IH]; intros first env cd nb smem smem' key n.
  { simpl. rewrite flush_eq. auto. }
  simpl. destruct (fn_code f)!n as [i|] eqn:C.
  2: { rewrite flush_eq. auto. }
  rewrite touches_nil, fast_upcall_eq.
  destruct (fast_upcall0 opts i) eqn:U.
  { rewrite flush_eq. auto. }
  destruct i; simpl in U; rewrite ?mem_addr_none in U; try discriminate.
  - (* Inop *) apply IH.
  - (* Iop *)
    destruct (tr_opx opts o l) eqn:T; try discriminate.
    match goal with |- context [if fitx ?o ?f ?a ?b ?n ?c ?d ?e then _ else _] => destruct (fitx o f a b n c d e) end;
      [apply IH | rewrite flush_eq; auto].
  - (* Iload *)
    destruct (tr_loadx opts m a l) eqn:T; try discriminate.
    match goal with |- context [if fitx ?o ?f ?a ?b ?n ?c ?d ?e then _ else _] => destruct (fitx o f a b n c d e) end;
      [apply IH | rewrite flush_eq; auto].
  - (* Icond *)
    destruct (tr_condition c l) eqn:T; try discriminate.
    match goal with |- context [negb (fitx ?o ?f ?a ?b ?n ?c ?d ?e)] => destruct (fitx o f a b n c d e) end;
      simpl; [|rewrite flush_eq; auto].
    destruct nb as [|nb'].
    + rewrite flush_eq. auto.
    + rewrite (IH false env _ nb' smem smem' key n0).
      rewrite (IH false env _ nb' smem smem' key n1).
      destruct (chain0 opts f pcw fuel false env _ nb' smem' n0) as [a1 x1].
      destruct (chain0 opts f pcw fuel false env _ nb' smem' n1) as [a2 x2].
      simpl. rewrite map_app. auto.
  - (* Ijumptable *) rewrite flush_eq. auto.
  - (* Ireturn *) rewrite flush_eq. auto.
Qed.

Theorem block_eq fuel key n:
  block opts f pcw narrow None fuel key n =
  (fst (block0 opts f pcw fuel n), List.map TN (snd (block0 opts f pcw fuel n)), key).
Proof.
  unfold block, block0.
  assert (E: chain opts f pcw narrow None fuel true (PTree.empty _) O (o_branches opts) O nil key n =
             (fst (chain0 opts f pcw fuel true (PTree.empty _) O (o_branches opts) false n),
              List.map TN (snd (chain0 opts f pcw fuel true (PTree.empty _) O (o_branches opts) false n)), key))
    by apply chain_eq.
  rewrite E. destruct (fn_code f)!n as [[]|]; auto. rewrite mem_addr_none. auto.
Qed.

Theorem states_eq fuel bf todo key acc:
  states opts f pcw narrow None fuel bf (List.map TN todo) key acc =
  (states0 opts f pcw fuel bf todo acc, key).
Proof.
  revert todo acc. induction fuel as [|fuel IH]; intros todo acc; simpl; auto.
  destruct todo as [|n todo']; simpl; auto.
  destruct acc!n; auto.
  rewrite block_eq. destruct (block0 opts f pcw bf n) as [a x]. simpl.
  rewrite <- map_app. apply IH.
Qed.

End EQ.

(** * Whole functions *)

Section FUNCTION.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Hypothesis NONARROW: o_narrow opts = false.
Variable f0: function.

Lemma narrow_regs_none r: (narrow_regs opts f0)!r = None.
Proof. unfold narrow_regs. rewrite NONARROW. apply PTree.gempty. Qed.

Lemma fast_part_none: fast_part opts f0 = None.
Proof. unfold fast_part. rewrite NOMEM. reflexivity. Qed.

Definition sfuel0 (f0: function) : nat :=
  let f := fast_fn f0 in
  let nsucc := PTree.fold (fun k _ i => k + S (List.length (successors_instr i)))%nat f.(fn_code) O in
  16 * (nsucc + List.length (f.(fn_entrypoint) :: upcall_succs opts f (fast_pcw opts f0)) + 1).

Lemma gen_states_eq pcw:
  gen_states opts f0 (fast_fn f0) pcw =
  (states0 opts f0 pcw
     (let f := fast_fn f0 in
      let nsucc := PTree.fold (fun k _ i => k + S (List.length (successors_instr i)))%nat f.(fn_code) O in
      16 * (nsucc + List.length (f.(fn_entrypoint) :: upcall_succs opts f pcw) + 1))
     (block_fuel f0) (fn_entrypoint (fast_fn f0) :: upcall_succs opts (fast_fn f0) pcw) (PTree.empty _),
   (nil, Pos.succ (max_pc_function f0))).
Proof.
  unfold gen_states. fold (fast_part opts f0). rewrite fast_part_none.
  change (List.map TN (fn_entrypoint (fast_fn f0) :: upcall_succs opts (fast_fn f0) pcw))
    with (List.map TN (fn_entrypoint (fast_fn f0) :: upcall_succs opts (fast_fn f0) pcw)).
  rewrite states_eq; auto. apply narrow_regs_none.
Qed.

Theorem fast_pcw_eq: fast_pcw opts f0 = pc_width f0.
Proof.
  unfold fast_pcw, memo2. rewrite gen_states_eq. simpl. rewrite Pos.pred_succ.
  unfold pc_width. apply Nat.max_id.
Qed.

Theorem fast_states_eq:
  fast_states opts f0 =
  states0 opts f0 (pc_width f0) (sfuel0 f0) (block_fuel f0) (fast_todo opts f0) (PTree.empty _).
Proof.
  unfold fast_states, fast_gen, memo2, sfuel0, fast_todo. rewrite gen_states_eq. simpl.
  rewrite fast_pcw_eq. reflexivity.
Qed.

Theorem fast_key_eq: snd (fast_gen opts f0) = (nil, Pos.succ (max_pc_function f0)).
Proof. unfold fast_gen, memo2. rewrite gen_states_eq. reflexivity. Qed.

End FUNCTION.
