(** * Ursa Major: what runs in hardware

    The correctness theorems would also hold of units that hand every
    instruction back to the CPU.  These units do not: a unit asks the CPU
    only for the instructions that [needs_upcall] lists ([xneeds] for
    [-fhw-fast]): calls, builtins, and the operations that have no
    translation to hardware.  If a function has none, its unit never asks
    ([unit_native], [fast_unit_native]). *)

Require Import Coqlib Maps AST Integers Values Memory Op Registers RTL.
Require Import KIR RTLtoKIR UrsaDevice HWFast HWFastproof HWNarrowproof UrsaXtick UrsaFastLift.

Theorem unit_upcall f m x x':
  vtick f m x x' -> vu_status x' = st_upcall ->
  exists i, f.(fn_code)!(vu_pc x') = Some i /\ needs_upcall i = true.
Proof. intros T U. inv T; try discriminate. eauto. Qed.

Corollary unit_native f m x x':
  (forall pc i, f.(fn_code)!pc = Some i -> needs_upcall i = false) ->
  vtick f m x x' -> vu_status x' <> st_upcall.
Proof. intros N T U. destruct (unit_upcall _ _ _ _ T U) as (i & C & E). rewrite (N _ _ C) in E. discriminate. Qed.

Section FAST.

Variable opts: options.

(** The CPU has to execute [i] for a fast unit.  Stores are not among
    these: the memory adapter performs them. *)
Definition cpu_does (i: instruction) : Prop := xneeds opts i = true /\ xstore opts i = None.

Lemma xtick_upcall_inv f m x x':
  xtick opts f m x x' -> vu_status x' = st_upcall -> exists i, f.(fn_code)!(vu_pc x') = Some i /\ cpu_does i.
Proof. intros T U. inv T; try discriminate. unfold cpu_does. eauto. Qed.

Hypothesis NOMEM: o_memport opts = false.

(** A unit that stops does not go on in the same cycle. *)
Lemma next_no_upcall f m fuel first env cd nb x x1 fuel' env' cd' nb':
  ckind opts f fuel first env cd nb (vu_pc x) = KNext fuel' env' cd' nb' ->
  xtick opts f m x x1 -> vu_status x1 <> st_upcall.
Proof.
  intros K T U. inv T; try discriminate. destruct fuel as [|fuel0]; [discriminate|]. cbn [ckind] in K.
  match goal with C: (fn_code f) ! _ = Some _, N: xneeds _ _ = true |- _ =>
    rewrite C, (fast_upcall_nomem _ _ NOMEM), N in K end.
  discriminate.
Qed.

Lemma vchain_upcall f m fuel first env cd nb x x':
  vchain opts f m fuel first env cd nb x x' -> vu_status x' = st_upcall ->
  vu_status x = st_upcall \/ exists i, f.(fn_code)!(vu_pc x') = Some i /\ cpu_does i.
Proof.
  induction 1 as [| fuel first env cd nb x x' K T | fuel first env cd nb x x1 x' fuel' env' cd' nb' K T C IH]; intros U; auto.
  - right. eapply xtick_upcall_inv; eauto.
  - destruct (IH U) as [U1|]; auto. exfalso. exact (next_no_upcall _ _ _ _ _ _ _ _ _ _ _ _ _ K T U1).
Qed.

(** A unit that stops for the CPU is at an instruction that the CPU has
    to execute. *)
Theorem fast_unit_upcall f0 m x x':
  vfast_n opts f0 m x x' -> vu_status x <> st_upcall -> vu_status x' = st_upcall ->
  exists i, (fast_fn f0).(fn_code)!(vu_pc x') = Some i /\ cpu_does i.
Proof.
  assert (V: forall sts bf y y', vfast opts (fast_fn f0) sts bf m y y' ->
            vu_status y <> st_upcall -> vu_status y' = st_upcall ->
            exists i, (fast_fn f0).(fn_code)!(vu_pc y') = Some i /\ cpu_does i).
  { intros sts bf y y' F N U. inv F.
    - eapply xtick_upcall_inv; eauto.
    - congruence.
    - match goal with C: vchain _ _ _ _ _ _ _ _ _ _ |- _ => destruct (vchain_upcall _ _ _ _ _ _ _ _ _ C U); [congruence | auto] end. }
  intros T N U. inv T; [|cbn [vnorm vu_status vu_pc] in *]; eapply V; eauto.
Qed.

Corollary fast_unit_native f0 m x x':
  (forall pc i, (fast_fn f0).(fn_code)!pc = Some i -> xneeds opts i = false \/ xstore opts i <> None) ->
  vfast_n opts f0 m x x' -> vu_status x <> st_upcall -> vu_status x' <> st_upcall.
Proof.
  intros N T X U. destruct (fast_unit_upcall _ _ _ _ T X U) as (i & C & A & B).
  destruct (N _ _ C); congruence.
Qed.

End FAST.
