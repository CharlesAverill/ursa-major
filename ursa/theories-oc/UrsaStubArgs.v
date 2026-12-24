(** * Ursa Major: which argument goes to which register

    The stub of a hardware function writes the arguments of a call to the
    unit before START ([HWStub.stub_code_pro]).  [stub_sends]: when it gets
    to START, the register of the parameter at position [k]
    ([nth_error (fn_params f) k]) holds argument [k], and each base register
    holds the address that the prologue computes.  So two calls with the
    same public arguments, and with the globals and the stack frame at the
    same addresses, start their units with the same public registers
    ([public_same]).

    This is about the stub in RTL, next to the units of [UrsaDevice], as is
    the simulation [ursa_split_fast_correct]. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Events Globalenvs.
Require Import Op Registers RTL RTLtyping Liveness.
Require Import KIR RTLtoKIR HWStub UrsaStubspec UrsaStubspecPro UrsaCompiler.
Require Import LanguageInterface Smallstep UrsaGenv UrsaDevice UrsaPoll Invariant UrsaTyping.
Require Import UrsaSplitproof.
Require Import HWFast HWFast0 HWFast0proof HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift.
Require Import UrsaSplitFastproof UrsaPublic.
Import ListNotations.

(** The registers of the parameters, at entry. *)
Lemma init_nth args params: list_norepet params -> forall k r v,
  nth_error params k = Some r -> nth_error args k = Some v -> (init_regs args params) # r = v.
Proof.
  revert args. induction params as [|r0 params IH]; intros args N k r v P A; [destruct k; discriminate|]. inv N.
  destruct args as [|v0 args]; [destruct k; discriminate|]. cbn [init_regs]. destruct k as [|k]; cbn [nth_error] in P, A.
  - inv P. inv A. apply Regmap.gss.
  - rewrite Regmap.gso; [eauto|]. intros ->. apply nth_error_In in P. contradiction.
Qed.

Lemma argtypes_length args l: Val.has_argtype_list args l -> length args = length l.
Proof.
  exact (@list_forall2_length _ _ _ _ _).
Qed.

(** The prologue: it sets each of its registers to an address. *)
Fixpoint pro_regs (l: list (reg * operation)) (vs: list val) (rs: regset) : regset :=
  match l, vs with (r, _) :: l, v :: vs => pro_regs l vs (rs # r <- v) | _, _ => rs end.

Lemma pro_regs_out l r: ~ In r (map fst l) -> forall vs rs, (pro_regs l vs rs) # r = rs # r.
Proof.
  induction l as [|[r0 op] l IH]; intros N vs rs; [reflexivity|]. destruct vs as [|v vs]; [reflexivity|]. cbn [pro_regs map fst In] in *.
  rewrite IH by tauto. apply Regmap.gso. intros ->. tauto.
Qed.

Section STUB.

Variables p tp: RTL.program.
Variable opts: options.
Hypothesis NOFPU: o_fports opts = O.
Variable units: int -> option function.
Variable se: Genv.symtbl.
Hypothesis DEFMAP: forall id, option_rel (match_globdef tp opts units) ((prog_defmap p)!id) ((prog_defmap tp)!id).
Hypothesis VALID: Genv.valid_for (erase_program p) se.
Let tge := genv_of se tp.
Notation TL := (vproduct_fp opts units tp se).

Variables (id: ident) (f tf: function) (env: regenv) (live: PMap.t Regset.t) (upcalls: list node) (sn: stub_nodes).
Hypothesis HW: hw_data tp opts units id f tf env live upcalls sn.
Let u := uid_of id.

(** The addresses, for a frame at [sp]. *)
Definition bases_at (sp: val) (m: mem) (vs: list val) : Prop :=
  list_forall2 (fun ro v => eval_operation tge sp (snd ro) nil m = Some v) (fst (prologue_of f)) vs.

Lemma run_pro stk sp m d send: forall l vs n rs, pro_at (fn_code tf) n l send ->
  list_forall2 (fun ro v => eval_operation tge sp (snd ro) nil m = Some v) l vs ->
  Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp send (pro_regs l vs rs) m, d).
Proof.
  induction l as [|[r op] l IH]; intros vs n rs PR EV; inv EV; cbn [pro_at pro_regs] in *; [subst; apply star_refl|].
  destruct PR as (n' & C & PR). eapply star_step with (t1 := E0) (t2 := E0); [|apply (IH _ n'); eassumption | reflexivity].
  apply gpstep_internal. eapply exec_Iop; [exact C | assumption].
Qed.

(** The stub's run, from the call to START. *)
Theorem stub_sends stk vf args m d m' b vs:
  Genv.find_funct tge vf = Some (Internal tf) -> Val.has_argtype_list args f.(fn_sig).(sig_args) ->
  Mem.alloc m 0 f.(fn_stacksize) = (m', b) -> bases_at (Vptr b Ptrofs.zero) m' vs -> vready (d u) ->
  exists rs d', Star TL (Callstate stk vf args m, d) E0 (State stk tf (Vptr b Ptrofs.zero) (sn_start sn) rs m', d') /\
    (forall k r, nth_error (fn_params f) k = Some r -> ~ In r (map fst (fst (prologue_of f))) ->
       nth_error args k = Some ((vu_regs (d' u)) # r)) /\
    (forall r, In r (map fst (fst (prologue_of f))) -> (vu_regs (d' u)) # r = (pro_regs (fst (prologue_of f)) vs (Regmap.init Vundef)) # r) /\
    vready (d' u).
Proof.
  intros FF AT AL EV RY. destruct (hd_shape _ _ _ _ _ _ _ _ _ _ HW) as [(send & PRO & SEND) _ _ _ _ _ _ _ _].
  set (pro := fst (prologue_of f)) in *. set (l := nodup_regs (fn_params f ++ live_at_entry f live ++ map fst pro)) in *.
  set (rs0 := pro_regs pro vs (init_regs args (fn_params f))).
  assert (ON: forall r, In r l -> on_bus opts f r = true).
  { intros r IN. unfold on_bus, stub_regs. rewrite (hd_live _ _ _ _ _ _ _ _ _ _ HW).
    match goal with |- context [in_dec peq r ?l0] => destruct (in_dec peq r l0) as [|NI]; [apply orb_true_r|] end.
    exfalso. apply NI. rewrite nodup_regs_in. apply in_or_app. left. unfold l in IN. rewrite nodup_regs_in in IN. exact IN. }
  destruct (exec_writes p tp opts NOFPU units DEFMAP se VALID id f tf env live upcalls sn HW stk (Vptr b Ptrofs.zero) l send (sn_start sn) rs0 m' d SEND RY ON)
    as (rs1 & d1 & S1 & _ & _ & ST1 & CM1 & _ & _ & IN1 & _).
  { intros r IN. unfold l in IN. rewrite nodup_regs_in in IN. apply in_app_or in IN. destruct IN as [IN|IN]; [apply max_reg_function_params; exact IN|].
    apply (hd_live_bounded _ _ _ _ _ _ _ _ _ _ HW). rewrite app_assoc. apply in_or_app. left. exact IN. }
  exists rs1, d1. split; [|split; [|split]].
  - eapply star_step with (t1 := E0) (t2 := E0); [|eapply star_trans; [apply run_pro; [exact PRO | exact EV] | exact S1 | reflexivity] | reflexivity].
    apply gpstep_internal. rewrite <- (hd_params _ _ _ _ _ _ _ _ _ _ HW). econstructor; [exact FF | rewrite (hd_sig _ _ _ _ _ _ _ _ _ _ HW); exact AT | rewrite (hd_stack _ _ _ _ _ _ _ _ _ _ HW); exact AL].
  - intros k r P N. fold u in IN1. rewrite IN1 by (unfold l; rewrite nodup_regs_in; apply in_or_app; left; exact (nth_error_In _ _ P)).
    unfold rs0. rewrite pro_regs_out by exact N.
    assert (LEN: length args = length (fn_params f)).
    { pose proof (wt_params _ _ (hd_wt _ _ _ _ _ _ _ _ _ _ HW)) as WP. apply (f_equal (@length _)) in WP. rewrite length_map in WP. rewrite WP.
      unfold proj_sig_args. rewrite length_map. exact (argtypes_length _ _ AT). }
    destruct (nth_error args k) as [v|] eqn:A.
    + f_equal. symmetry. eapply init_nth; eauto. exact (wt_norepet _ _ (hd_wt _ _ _ _ _ _ _ _ _ _ HW)).
    + apply nth_error_None in A. assert (k < length (fn_params f))%nat by (apply nth_error_Some; congruence). lia.
  - intros r IN. fold u in IN1. rewrite IN1 by (unfold l; rewrite nodup_regs_in; apply in_or_app; right; apply in_or_app; right; exact IN).
    unfold rs0. assert (LV: list_forall2 (fun (_: reg * operation) (_: val) => True) pro vs) by (eapply list_forall2_imply; [exact EV | auto]).
    clear - IN LV. generalize (init_regs args (fn_params f)) (Regmap.init Vundef). revert vs LV IN. induction pro as [|[r0 op] pro IH]; intros vs LV IN rs rs'; [contradiction|]. inv LV. cbn [pro_regs].
    destruct (in_dec peq r (map fst pro)) as [I|N]; [apply IH; auto|]. rewrite !pro_regs_out by exact N. destruct IN as [<-|IN]; [rewrite !Regmap.gss; reflexivity | contradiction].
  - split; [fold u in ST1; rewrite ST1; exact (proj1 RY) | fold u in CM1; rewrite CM1; exact (proj2 RY)].
Qed.

End STUB.

(** Two calls of a stub of [f], perhaps in two programs.  If their arguments
    at the public positions [ks] are the same, and the addresses of the
    prologue too, both get to START with units that hold the same in all
    registers of [public_regs]. *)
Theorem public_same p1 tp1 opts1 units1 se1 id1 f tf1 env1 live1 ups1 sn1 p2 tp2 opts2 units2 se2 id2 tf2 env2 live2 ups2 sn2:
  o_fports opts1 = O -> o_fports opts2 = O ->
  (forall id, option_rel (match_globdef tp1 opts1 units1) ((prog_defmap p1)!id) ((prog_defmap tp1)!id)) -> Genv.valid_for (erase_program p1) se1 ->
  (forall id, option_rel (match_globdef tp2 opts2 units2) ((prog_defmap p2)!id) ((prog_defmap tp2)!id)) -> Genv.valid_for (erase_program p2) se2 ->
  hw_data tp1 opts1 units1 id1 f tf1 env1 live1 ups1 sn1 -> hw_data tp2 opts2 units2 id2 f tf2 env2 live2 ups2 sn2 ->
  forall stk1 vf1 args1 m1 d1 m1' b1 stk2 vf2 args2 m2 d2 m2' b2 vs ks pub,
  Genv.find_funct (genv_of se1 tp1) vf1 = Some (Internal tf1) -> Genv.find_funct (genv_of se2 tp2) vf2 = Some (Internal tf2) ->
  Val.has_argtype_list args1 f.(fn_sig).(sig_args) -> Val.has_argtype_list args2 f.(fn_sig).(sig_args) ->
  Mem.alloc m1 0 f.(fn_stacksize) = (m1', b1) -> Mem.alloc m2 0 f.(fn_stacksize) = (m2', b2) ->
  vready (d1 (uid_of id1)) -> vready (d2 (uid_of id2)) ->
  bases_at tp1 se1 f (Vptr b1 Ptrofs.zero) m1' vs -> bases_at tp2 se2 f (Vptr b2 Ptrofs.zero) m2' vs ->
  public_regs (fn_params f) ks (map fst (fst (prologue_of f))) = Some pub ->
  (forall k, In k ks -> nth_error args1 k = nth_error args2 k) ->
  exists rs1 d1' rs2 d2',
    Star (vproduct_fp opts1 units1 tp1 se1) (Callstate stk1 vf1 args1 m1, d1) E0 (State stk1 tf1 (Vptr b1 Ptrofs.zero) (sn_start sn1) rs1 m1', d1') /\
    Star (vproduct_fp opts2 units2 tp2 se2) (Callstate stk2 vf2 args2 m2, d2) E0 (State stk2 tf2 (Vptr b2 Ptrofs.zero) (sn_start sn2) rs2 m2', d2') /\
    forall r, In r pub -> (vu_regs (d1' (uid_of id1))) # r = (vu_regs (d2' (uid_of id2))) # r.
Proof.
  intros NF1 NF2 DM1 V1 DM2 V2 H1 H2 stk1 vf1 args1 m1 d1 m1' b1 stk2 vf2 args2 m2 d2 m2' b2 vs ks pub F1 F2 A1 A2 L1 L2 R1 R2 B1 B2 PU SAME.
  destruct (stub_sends _ _ _ NF1 _ _ DM1 V1 _ _ _ _ _ _ _ H1 stk1 vf1 args1 m1 d1 m1' b1 vs F1 A1 L1 B1 R1) as (rs1 & d1' & S1 & P1 & Q1 & _).
  destruct (stub_sends _ _ _ NF2 _ _ DM2 V2 _ _ _ _ _ _ _ H2 stk2 vf2 args2 m2 d2 m2' b2 vs F2 A2 L2 B2 R2) as (rs2 & d2' & S2 & P2 & Q2 & _).
  exists rs1, d1', rs2, d2'. split; [exact S1|]. split; [exact S2|]. intros r IN.
  destruct (in_dec peq r (map fst (fst (prologue_of f)))) as [B|N]; [rewrite Q1, Q2 by exact B; reflexivity|].
  destruct (public_regs_in _ _ _ _ _ PU IN) as [(k & IK & K)|B]; [|contradiction].
  specialize (P1 k r K N). specialize (P2 k r K N). rewrite (SAME k IK) in P1. congruence.
Qed.

(** The compiler's output is like this: a function of the program is left
    as it is, or is replaced by such a stub. *)
Theorem split_stubs opts p tp designs units:
  o_memport opts = false -> o_fports opts = O -> ursa_split_fast opts p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  forall id, option_rel (match_globdef tp opts units) ((prog_defmap p)!id) ((prog_defmap tp)!id).
Proof.
  unfold ursa_split_fast. intros NM NF H UNITS id.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H. apply mmap_inversion in M.
  assert (DEFS: list_forall2 (dsplit opts (List.concat (List.map snd l))) (prog_defs p) (List.map fst l)).
  { apply split_defs_rel; auto. intros r IN x IX. apply in_concat. exists (snd r). split; auto. apply in_map; auto. }
  destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. destruct ((prog_defmap tp)!id) as [g|]; constructor. destruct g; constructor. apply match_fundef_same.
  - destruct (negb (mmio_decls_ok p)) eqn:MP; [discriminate|].
    destruct (negb (uids_distinct (List.map (fun d0 => kd_name (fst d0)) (d :: ds)))) eqn:UD; [discriminate|].
    inv H. apply negb_false_iff in MP. apply negb_false_iff in UD.
    eapply split_match_defmap with (p := p) (designs := d :: ds); eauto; try (rewrite <- DS; auto); try congruence.
Qed.
