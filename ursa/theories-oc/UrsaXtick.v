(** Ursa Major: the RTL steps of a fast unit whose loads and
    floating-point operations may be requests to the adapter
    ([HWFast.o_ext]).  [xtick] is [UrsaDevice.vtick], except that it
    executes those instructions ([xneeds]: the others are still handed to
    the CPU). *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs Op Registers RTL.
Require Import CKLR.
Require Import RTLrel.
Require Import KIR RTLtoKIR RTLtoKIRproof HWStub UrsaDevice UrsaCircuit UrsaUnit UrsaLayer2 UrsaVRel.
Require Import HWFast HWFast0 UrsaAdapter.

Local Open Scope Z_scope.

Definition xneeds (opts: options) (i: instruction) : bool :=
  match i with
  | Iop op args _ _ => match tr_opx opts op args with Some _ => false | None => true end
  | Iload ch a args _ _ => match tr_loadx opts ch a args with Some _ => false | None => true end
  | _ => needs_upcall i
  end.

Lemma fast_upcall_nomem opts i: o_memport opts = false -> fast_upcall0 opts i = xneeds opts i.
Proof. intros N. unfold fast_upcall0, mem_addr. rewrite N. destruct i; reflexivity. Qed.

Inductive xtick (opts: options) (f: function) (m: mem) : vunit -> vunit -> Prop :=
  | xtick_start x:
      x.(vu_status) <> st_busy -> x.(vu_cmd) = cmd_start ->
      xtick opts f m x (mkvunit st_busy cmd_none f.(fn_entrypoint) x.(vu_ret) x.(vu_regs))
  | xtick_resume x:
      x.(vu_status) <> st_busy -> x.(vu_cmd) = cmd_resume ->
      xtick opts f m x (mkvunit st_busy cmd_none x.(vu_pc) x.(vu_ret) x.(vu_regs))
  | xtick_upcall x i:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some i -> xneeds opts i = true ->
      xstore opts i = None ->
      xtick opts f m x (mkvunit st_upcall x.(vu_cmd) x.(vu_pc) x.(vu_ret) x.(vu_regs))
  | xtick_store x i ch a args src s ea va:
      (* stop with the address in [ret]: the adapter stores ([UrsaFastLift]) *)
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some i ->
      xstore opts i = Some (ch, a, args, src, s, ea) ->
      eval_addressing native_ge Vundef a x.(vu_regs)##args = Some va ->
      xtick opts f m x (mkvunit st_idle x.(vu_cmd) x.(vu_pc) va x.(vu_regs))
  | xtick_nop x s:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Inop s) ->
      xtick opts f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs))
  | xtick_op x op args res s e v:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Iop op args res s) ->
      tr_opx opts op args = Some e ->
      eval_operation native_ge Vundef op x.(vu_regs)##args m = Some v ->
      xtick opts f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) (x.(vu_regs)#res <- v))
  | xtick_load x ch a args dst s e va v:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Iload ch a args dst s) ->
      tr_loadx opts ch a args = Some e ->
      eval_addressing native_ge Vundef a x.(vu_regs)##args = Some va ->
      Mem.loadv ch m va = Some v ->
      xtick opts f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) (x.(vu_regs)#dst <- v))
  | xtick_cond x c args s1 s2 e b:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Icond c args s1 s2) ->
      tr_condition c args = Some e ->
      eval_condition c x.(vu_regs)##args m = Some b ->
      xtick opts f m x (mkvunit st_busy x.(vu_cmd) (if b then s1 else s2) x.(vu_ret) x.(vu_regs))
  | xtick_jump x r tbl n s:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Ijumptable r tbl) ->
      x.(vu_regs)#r = Vint n -> list_nth_z tbl (Int.unsigned n) = Some s ->
      xtick opts f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs))
  (* what the registers hold after a call is not said: the unit can clear
     them ([HWFast.last_env]) *)
  | xtick_return x o:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Ireturn o) ->
      xtick opts f m x (mkvunit st_done x.(vu_cmd) x.(vu_pc) (regmap_optget o Vundef x.(vu_regs)) (Regmap.init Vundef)).

Lemma xtick_ranges opts f m x x':
  stub_bounds_ok f = true -> xtick opts f m x x' -> vranges f x -> vranges f x'.
Proof.
  intros B T (RS & RC & RP).
  inversion T; subst; unfold vranges; cbn [vu_status vu_cmd vu_pc];
    unfold st_busy, st_upcall, st_done, st_idle, cmd_none; (split; [lia|]); (split; [lia|]); auto.
  - apply bounds_entry; auto.
  - eapply bounds_succ; eauto. cbn; auto.
  - eapply bounds_succ; eauto. cbn; auto.
  - eapply bounds_succ; eauto. cbn; auto.
  - eapply bounds_succ; eauto. destruct b; cbn; auto.
  - eapply bounds_succ; eauto. cbn. eapply list_nth_z_in; eauto.
Qed.

Section INJECT.

Context (R: cklr) (w: world R) (opts: options) (fn: function).
Notation f := (mi R w).

Lemma xtick_inject m1 m2 x1 x1' x2:
  match_mem R w m1 m2 -> vunit_inject f x1 x2 -> xtick opts fn m1 x1 x1' ->
  exists x2', xtick opts fn m2 x2 x2' /\ vunit_inject f x1' x2'.
Proof.
  intros M X T. destruct X as [XS XC XP XR XG].
  inv T.
  - eexists; split. apply xtick_start; congruence.
    constructor; cbn; auto.
  - eexists; split. apply xtick_resume; congruence.
    constructor; cbn; auto.
  - eexists; split. eapply xtick_upcall with (i := i); try congruence; auto.
    constructor; cbn; auto.
  - pose proof (eval_addressing_rel R w native_ge native_ge (native_match _) Vundef Vundef
                  (Val.val_inject_undef _ _) a _ _ (regs_inject_list _ _ _ args XG)) as E.
    rewrite H2 in E. inv E.
    eexists; split. eapply xtick_store; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto.
  - eexists; split. eapply xtick_nop; try congruence. rewrite <- XP; eauto.
    constructor; cbn; auto.
  - pose proof (eval_operation_rel R w native_ge native_ge (native_match _) Vundef Vundef
                  (Val.val_inject_undef _ _) op _ _ (regs_inject_list _ _ _ args XG) m1 m2 M) as E.
    rewrite H2 in E. inv E.
    eexists; split. eapply xtick_op; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto. apply regs_inject_set; auto.
  - pose proof (eval_addressing_rel R w native_ge native_ge (native_match _) Vundef Vundef
                  (Val.val_inject_undef _ _) a _ _ (regs_inject_list _ _ _ args XG)) as E.
    rewrite H2 in E. inv E.
    match goal with V: Val.inject _ va ?vb |- _ =>
      pose proof (cklr_loadv R w ch m1 m2 M va vb V) as L end.
    rewrite H3 in L. inv L.
    eexists; split. eapply xtick_load; try congruence. rewrite <- XP; eauto. eauto. eauto. eauto.
    constructor; cbn; auto. apply regs_inject_set; auto.
  - pose proof (eval_condition_rel R w c _ _ (regs_inject_list _ _ _ args XG) m1 m2 M) as E.
    rewrite H2 in E. inv E.
    eexists; split. eapply xtick_cond; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto.
  - assert (J := XG r). rewrite H1 in J. inv J.
    eexists; split. eapply xtick_jump; try congruence. rewrite <- XP; eauto. eauto. eauto.
    constructor; cbn; auto.
  - eexists; split. eapply xtick_return; try congruence. rewrite <- XP; eauto.
    constructor; cbn; auto. destruct o; cbn; auto.
Qed.

End INJECT.

Lemma xstore_inv opts i ch a args src s ea:
  xstore opts i = Some (ch, a, args, src, s, ea) ->
  i = Istore ch a args src s /\ tr_addressing64 a args = Some ea /\ xneeds opts i = true.
Proof.
  destruct i; cbn; try discriminate. destruct (o_ext opts); [|discriminate].
  destruct (tr_addressing64 _ _) eqn:T; [|discriminate]. intros E; inv E. auto.
Qed.

(** ** The requests compute the operations *)

Section CORRECT.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).
Variable W: kreg -> nat.
Hypothesis W64: pseudo_64 W.
Variable st: kstate.
Variable m: mem.
Hypothesis REAL: realizes base m.
Hypothesis ADAPT: adapter_ok base m (fun f a b => st (KRext f a b)).

Lemma tr_opx_correct opts op args e (rs: regset) v:
  tr_opx opts op args = Some e ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_operation empty_ge Vundef op rs##args m = Some v ->
  enc v (mask 64 (snd (eval_kexpr W st e))).
Proof.
  unfold tr_opx. destruct (tr_operation op args) as [e0|] eqn:TR.
  { intros E; inv E. intros. eapply tr_operation_correct; eauto. }
  destruct (o_ext opts); [|discriminate].
  destruct (fpu_op op args) as [[[code a] b]|] eqn:FP; [|discriminate].
  intros E ENC EV; inv E. cbn [eval_kexpr snd rd]. change data_width with 64%nat. rewrite mask_mask.
  assert (IN: In a args /\ In b args).
  { destruct op; cbn in FP; try discriminate;
      repeat match type of FP with
             | match ?x with _ => _ end = _ => destruct x; try discriminate
             end; inv FP; cbn; auto. }
  eapply (ao_fpu _ _ _ ADAPT); eauto; apply ENC; tauto.
Qed.

Lemma tr_addressing64_range a args ea:
  tr_addressing64 a args = Some ea -> mask 64 (snd (eval_kexpr W st ea)) = snd (eval_kexpr W st ea).
Proof.
  destruct a; cbn [tr_addressing64]; try discriminate;
  destruct args as [|a1 [|a2 [|]]]; try discriminate; intros E; inv E;
  unfold bin, rd, z64c; cbn [eval_kexpr eval_binop snd]; rewrite !W64; apply mask_mask.
Qed.

Lemma tr_addressing64_correct a args ea (rs: regset) va:
  tr_addressing64 a args = Some ea ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_addressing empty_ge Vundef a rs##args = Some va ->
  enc va (mask 64 (snd (eval_kexpr W st ea))).
Proof.
  intros TA ENC EV. eapply (tr_operation_correct base W W64 st) with (op := Oleal a) (rs := rs); eauto.
Qed.

Lemma tr_loadx_correct opts ch a args e (rs: regset) va v:
  tr_loadx opts ch a args = Some e ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_addressing empty_ge Vundef a rs##args = Some va -> Mem.loadv ch m va = Some v ->
  enc v (mask 64 (snd (eval_kexpr W st e))).
Proof.
  unfold tr_loadx. destruct (o_ext opts); [|discriminate].
  destruct (tr_addressing64 a args) as [ea|] eqn:TA; [|discriminate].
  intros E ENC EV LD; inv E.
  assert (EA: enc va (mask 64 (snd (eval_kexpr W st ea)))).
  { eapply (tr_operation_correct base W W64 st) with (op := Oleal a) (rs := rs); eauto. }
  destruct va as [| | | | |b o]; try discriminate.
  set (z := snd (eval_kexpr W st ea)) in *.
  assert (EA': penc base b o z) by (unfold z; rewrite <- (tr_addressing64_range _ _ _ TA); exact EA).
  apply enc_mask.
  replace (snd (eval_kexpr W st (load_ext ch (KEext (load_code ch) ea (KEconst 64 0)))))
    with (load_val ch (mask 64 (st (KRext (load_code ch) z 0)))).
  2: { unfold load_val. destruct ch; reflexivity. }
  eapply (ao_load _ _ _ ADAPT); eauto.
Qed.

End CORRECT.
