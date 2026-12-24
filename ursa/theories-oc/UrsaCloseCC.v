(** * Ursa Major: the compiler's conventions let the environment act

    The library functions [lib] are called through their symbols.  Every
    convention of the chain is compatible with their execution
    ([UrsaClose.ecompat]), because CompCert's external calls commute with
    memory injections and extensions.

    In CompCertO, [external_call] of an [EF_external] is empty: such calls
    leave the component.  Their semantics is CompCert's
    [external_functions_sem], which is what [external_call] gives for
    [EF_runtime] (or the semantics of the builtin, for the name of one). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant InvariantC.
Require Import KIR HWStub UrsaDevice UrsaKAsm UrsaKAsmProof.
Require Import UrsaSplitproof UrsaVRel UrsaFrontOC UrsaValues UrsaClose.
Require Asm.
Require Import PregClass.

(** ** The environment, for C calls, assembly calls, and next to the units *)

Section ENV.

Variable lib: ident -> option (String.string * signature).

Inductive env_c (se: Genv.symtbl) : c_query -> trace -> c_reply -> Prop :=
  | env_c_intro b id n sg args m t res m':
      Genv.find_symbol se id = Some b -> lib id = Some (n, sg) ->
      external_call (EF_runtime n sg) se args m t res m' ->
      env_c se (cq (Vptr b Ptrofs.zero) sg args m) t (cr res m').

(** The registers after a library function, as in [Asm.step]: the result,
    the callee-save registers, and [PC] at the return address. *)
Definition asm_lib_ret (sg: signature) (v: val) (rs: Asm.regset) : Asm.regset :=
  Asm.Pregmap.set Asm.PC (rs preg_ra) (asm_ret sg v (Asm.undef_caller_save_regs rs)).

Inductive env_asm (se: Genv.symtbl) : query Asm.li_asm -> trace -> reply Asm.li_asm -> Prop :=
  | env_asm_intro b id n sg rs m t res m':
      Genv.find_symbol se id = Some b -> lib id = Some (n, sg) ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      external_call (EF_runtime n sg) se (asm_args sg rs m) m t res m' ->
      env_asm se (rs, m) t (asm_lib_ret sg res rs, m').

(** The environment does not touch the units. *)
Inductive env_dev {li} (e: env_sem li) (D: Type) (se: Genv.symtbl) :
    query (li_dev li D) -> trace -> reply (li_dev li D) -> Prop :=
  | env_dev_intro q d t r: e se q t r -> env_dev e D se (q, d) t (r, d).

Lemma ecompat_ro: ecompat ro env_c env_c.
Proof.
  intros [ge m0] se1 se2 q1 q2 t r1 S Q X. inv S. inv Q.
  match goal with H: query_inv _ _ _ |- _ => inv H end. inv X.
  exists (cr res m'), tt. split; [exact I|]. split; [econstructor; eassumption|].
  constructor. constructor. eapply ro_acc_external; eassumption.
Qed.

Lemma ecompat_wt: ecompat wt_c env_c env_c.
Proof.
  intros [ge sg0] se1 se2 q1 q2 t r1 S Q X. inv S. inv Q.
  match goal with H: query_inv _ _ _ |- _ => destruct H as [E _] end. inv X.
  match goal with H: external_call _ _ _ _ _ _ _ |- _ =>
    pose proof (external_call_well_typed _ _ _ _ _ _ _ H) as TY end.
  exists (cr res m'), tt. split; [exact I|]. split; [econstructor; eassumption|].
  constructor. exact TY.
Qed.

Lemma ecompat_ext: ecompat c_ext env_c env_c.
Proof.
  intros [m1 m2 Hm] se1 se2 q1 q2 t r1 S Q X. cbn in S. subst se2. inv Q. inv X.
  match goal with H: match_mem _ _ _ _ |- _ => inv H end.
  match goal with H: Val.inject _ (Vptr _ _) _ |- _ => apply val_inject_id in H; inv H end.
  assert (LD: Val.lessdef_list vargs1 vargs2) by (apply val_inject_list_lessdef; assumption).
  exploit external_call_mem_extends; [eassumption | exact Hm | exact LD |].
  intros (v' & m2' & E & V & ME & U & FP).
  exists (cr v' m2'), (extw m' m2' ME). split.
  { constructor.
    - eapply external_call_tid; eassumption.
    - eapply external_call_tid; eassumption.
    - eapply external_call_support; eassumption.
    - eapply external_call_support; eassumption.
    - red. intros. eapply external_call_max_perm; eassumption.
    - red. intros. eapply external_call_max_perm; eassumption. }
  split; [econstructor; eassumption|].
  constructor; [apply val_inject_id; exact V | constructor].
Qed.

Lemma ecompat_injp: ecompat c_injp env_c env_c.
Proof.
  intros [j m1 m2 Hm] se1 se2 q1 q2 t r1 S Q X. inv S. inv Q. inv X.
  match goal with H: match_mem _ _ _ _ |- _ => inv H end.
  match goal with MS: Genv.match_stbls j se1 se2, F: Genv.find_symbol se1 id = Some b |- _ =>
    destruct (Genv.find_symbol_match MS id F) as (b2 & JB & F2) end.
  match goal with H: Val.inject _ (Vptr _ _) _ |- _ => inversion H; clear H; subst end.
  cbn [mi injp injp_mi] in *.
  match goal with A: j b = Some (b2, 0), B: j b = Some _ |- _ => rewrite A in B; inv B end.
  exploit external_call_mem_inject; [eassumption | eassumption | exact Hm | eassumption |].
  intros (j' & v' & m2' & E & V & MI & U1 & U2 & INC & SEP & LOC & NB1 & NB2 & FP).
  assert (TL: injp_acc_tl (injpw j _ _ Hm) (injpw j' m' m2' MI)).
  { constructor; auto; red; intros;
      solve [ eapply external_call_readonly; eassumption
            | eapply external_call_max_perm; eassumption ]. }
  exists (cr v' m2'), (injpw j' m' m2' MI). split; [apply injp_acc_tl_e; exact TL|].
  split; [rewrite Ptrofs.add_zero; econstructor; eassumption|].
  constructor; [exact V | constructor].
Qed.

(** ** Assembly calls *)

Lemma asm_lib_ret_res sg v rs:
  rs_getpair (map_rpair Asm.preg_of (loc_result sg)) (asm_lib_ret sg v rs) = v.
Proof.
  destruct (loc_result_one sg) as (r0 & E & _). generalize (asm_ret_res sg v (Asm.undef_caller_save_regs rs)).
  unfold asm_lib_ret. rewrite E. cbn. intros R. rewrite Asm.Pregmap.gso; auto.
  apply Asmgenproof0.preg_of_not_PC.
Qed.

Lemma asm_lib_ret_saved sg v rs r:
  is_callee_save r = true -> asm_lib_ret sg v rs (Asm.preg_of r) = rs (Asm.preg_of r).
Proof.
  intros CS. destruct (loc_result_one sg) as (r0 & E & CS0). unfold asm_lib_ret.
  rewrite Asm.Pregmap.gso by apply Asmgenproof0.preg_of_not_PC.
  rewrite (asm_ret_other sg v _ _ r0 E).
  - unfold Asm.undef_caller_save_regs. destruct (orb _ _) eqn:O; auto.
    exfalso. apply orb_false_elim in O. destruct O as [_ O].
    destruct (in_dec _ _ _) as [IN|NIN]; [discriminate|]. apply NIN. apply in_map.
    apply filter_In. split; auto. apply all_mregs_complete.
  - apply Asmgenproof0.preg_of_not_PC.
  - intros EQ. apply Asmgenproof0.preg_of_injective in EQ. congruence.
Qed.

Lemma asm_lib_ret_sp sg v rs: asm_lib_ret sg v rs preg_sp = rs preg_sp.
Proof.
  destruct (loc_result_one sg) as (r0 & E & _). unfold asm_lib_ret.
  rewrite Asm.Pregmap.gso by discriminate. rewrite (asm_ret_other sg v _ _ r0 E); try discriminate; auto.
  intros EQ. symmetry in EQ. exact (Asmgenproof0.preg_of_not_SP r0 EQ).
Qed.

Lemma asm_lib_ret_pc sg v rs: asm_lib_ret sg v rs Asm.PC = rs preg_ra.
Proof. apply Asm.Pregmap.gss. Qed.

Lemma asm_lib_ret_lessdef sg v v' rs rs':
  Val.lessdef v v' -> (forall r, Val.lessdef (rs r) (rs' r)) ->
  forall r, Val.lessdef (asm_lib_ret sg v rs r) (asm_lib_ret sg v' rs' r).
Proof.
  intros V RS r. destruct (loc_result_one sg) as (r0 & E & _).
  unfold asm_lib_ret, asm_ret. rewrite E. cbn. unfold Asm.Pregmap.set.
  destruct (Asm.PregEq.eq r Asm.PC); auto.
  destruct (Asm.PregEq.eq r (Asm.preg_of r0)); auto.
  unfold Asm.undef_caller_save_regs. destruct (orb _ _); auto.
Qed.

Lemma asm_args_lessdef sg rs rs' m m':
  Mem.extends m m' -> (forall r, Val.lessdef (rs r) (rs' r)) ->
  Val.lessdef_list (asm_args sg rs m) (asm_args sg rs' m').
Proof.
  intros ME RS. unfold asm_args. induction (loc_arguments sg) as [|p l IH]; cbn; constructor; auto.
  apply getpair_lessdef. intros loc. apply make_locset_rs_lessdef; auto.
Qed.

Lemma ecompat_asm_injp: ecompat cc_c_asm_injp_new env_c env_asm.
Proof.
  intros w se1 se2 q1 q2 t r1 S Q X. inv Q. inv S. inv X.
  match goal with MS: Genv.match_stbls j se1 se2, F: Genv.find_symbol se1 id = Some b |- _ =>
    destruct (Genv.find_symbol_match MS id F) as (b2 & JB & F2) end.
  match goal with H: Val.inject _ (Vptr b Ptrofs.zero) _ |- _ => rename H into VF end.
  assert (PCV: rs Asm.PC = Vptr b2 Ptrofs.zero).
  { subst tvf. inversion VF as [ | | | |bb1 oo1 bb2 oo2 dd JB' O1 O2 O3|].
    rewrite JB in JB'. inv JB'. rewrite Ptrofs.add_zero. auto. }
  exploit external_call_mem_inject; [eassumption | eassumption | exact Hm | eassumption |].
  intros (j' & v' & m2' & E & V & MI & U1 & U2 & INC & SEP & LOC & NB1 & NB2 & FP).
  assert (TL: injp_acc_tl (injpw j _ _ Hm) (injpw j' m' m2' MI)).
  { constructor; auto; red; intros;
      solve [ eapply external_call_readonly; eassumption
            | eapply external_call_max_perm; eassumption ]. }
  exists (asm_lib_ret sg v' rs, m2'), (injpw j' m' m2' MI).
  split; [apply injp_acc_tl_e; exact TL|].
  split; [econstructor; eassumption|].
  constructor.
  - rewrite asm_lib_ret_res. exact V.
  - intros r CS. apply asm_lib_ret_saved; auto.
  - apply asm_lib_ret_sp.
  - apply asm_lib_ret_pc.
Qed.

Lemma ecompat_asm_ext: ecompat asm_ext env_asm env_asm.
Proof.
  intros [m1 m2 Hm] se1 se2 q1 q2 t r1 S Q X. cbn in S. subst se2. inv X.
  destruct q2 as [rs2 m2']. destruct Q as (RS & PCD & MM). inv MM.
  assert (RSL: forall r, Val.lessdef (rs r) (rs2 r)).
  { intros r. apply val_inject_id. apply RS. }
  assert (PCV: rs2 Asm.PC = Vptr b Ptrofs.zero).
  { generalize (RSL Asm.PC). match goal with P: rs Asm.PC = _ |- _ => rewrite P end. intros L; inv L; auto. }
  exploit external_call_mem_extends; [eassumption | exact Hm | apply asm_args_lessdef; [exact Hm | exact RSL] |].
  intros (v' & m2'' & E & V & ME & U & FP).
  exists (asm_lib_ret sg v' rs2, m2''), (extw m' m2'' ME). split.
  { constructor.
    - eapply external_call_tid; eassumption.
    - eapply external_call_tid; eassumption.
    - eapply external_call_support; eassumption.
    - eapply external_call_support; eassumption.
    - red. intros. eapply external_call_max_perm; eassumption.
    - red. intros. eapply external_call_max_perm; eassumption. }
  split; [econstructor; eassumption|].
  split; [|constructor]. intros r. apply val_inject_id. apply asm_lib_ret_lessdef; auto.
Qed.

Lemma ecompat_compcert: ecompat cc_compcert env_c env_asm.
Proof.
  unfold cc_compcert.
  eapply ecompat_compose; [apply ecompat_ro|].
  eapply ecompat_compose; [apply ecompat_wt|].
  eapply ecompat_compose; [apply ecompat_asm_injp | apply ecompat_asm_ext].
Qed.

(** ** Next to the units *)

Lemma ecompat_ready:
  ecompat (cc_unit_world (wt_c @ cc_ready)%cc) env_c (env_dev env_c vdev).
Proof.
  intros [[se0 [ge sg0]] u] se1 se2 q1 [q2 d] t r1 [S1 S2] (q & Q1 & Q2 & RD) X.
  cbn in S2, Q2, RD. subst q. inv S1. inv Q1.
  match goal with H: query_inv _ _ _ |- _ => destruct H as [E _] end. inv X.
  match goal with H: external_call _ _ _ _ _ _ _ |- _ =>
    pose proof (external_call_well_typed _ _ _ _ _ _ _ H) as TY end.
  exists (cr res m', d), tt. split; [exact I|].
  split; [constructor; econstructor; eassumption|].
  exists (cr res m'). split; [constructor; exact TY | split; [reflexivity | exact RD]].
Qed.

Lemma ecompat_compcert_v: ecompat cc_compcert_v (env_dev env_c vdev) (env_dev env_asm vdev).
Proof.
  intros w se1 se2 [q1 d] [q2 d2] t r1 S [Q D] X. inv X. cbn [fst snd] in Q, D.
  match goal with H: env_c _ _ _ _ |- _ => destruct (ecompat_compcert w se1 se2 q1 q2 t r S Q H) as (r2 & gw & A & X2 & R) end.
  exists (r2, d2), gw. split; [exact A|]. split; [constructor; exact X2|].
  split; [exact R|]. cbn [snd]. rewrite wj_set. eapply drelv_incr; [|exact D].
  apply gw_acce_incr. exact A.
Qed.

(** The front end, and the whole chain. *)
Lemma ecompat_front: ecompat cc_front env_c env_c.
Proof.
  unfold cc_front.
  repeat first [ eapply ecompat_compose | apply ecompat_ro | apply ecompat_wt | apply ecompat_ext | apply ecompat_injp ].
Qed.

Theorem ecompat_chain:
  ecompat (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v) env_c (env_dev env_asm vdev).
Proof.
  eapply ecompat_compose; [apply ecompat_front|].
  eapply ecompat_compose; [apply ecompat_ready | apply ecompat_compcert_v].
Qed.

End ENV.
