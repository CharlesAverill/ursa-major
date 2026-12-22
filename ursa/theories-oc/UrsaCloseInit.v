(** * Ursa Major: the initial states of whole programs

    The source is started by a call to [main] in the program's initial
    memory; the assembly program with [PC] at [main], a null return
    address and a stack pointer, next to units after reset.  Every
    convention of the chain relates these calls, and equal exit codes
    ([UrsaClose.icompat]). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant InvariantC.
Require Import KIR HWStub UrsaDevice UrsaKAsm UrsaKAsmProof.
Require Import UrsaSplitproof UrsaVRel UrsaFrontOC UrsaValues UrsaClose UrsaCloseCC.
Require Asm.


Definition main_sg : signature := mksignature nil (Tret Tint) cc_default.

Section INIT.

Variable sk: AST.program unit unit.
Let se := Genv.symboltbl sk.

Inductive start_c : c_query -> Prop :=
  | start_c_intro m0 b:
      Genv.init_mem sk = Some m0 -> Genv.find_symbol se (prog_main sk) = Some b ->
      start_c (cq (Vptr b Ptrofs.zero) main_sg nil m0).

Definition finish_c (r: c_reply) (i: int) : Prop := cr_retval r = Vint i.

Definition init_regs (b sp: block) : Asm.regset :=
  Asm.Pregmap.set (Asm.IR Asm.RSP) (Vptr sp Ptrofs.zero)
    (Asm.Pregmap.set Asm.RA Vnullptr
      (Asm.Pregmap.set Asm.PC (Vptr b Ptrofs.zero) (Asm.Pregmap.init Vundef))).

Inductive start_asm : query Asm.li_asm -> Prop :=
  | start_asm_intro m0 b m sp:
      Genv.init_mem sk = Some m0 -> Genv.find_symbol se (prog_main sk) = Some b ->
      Mem.alloc m0 0 0 = (m, sp) ->
      start_asm (init_regs b sp, m).

Definition finish_asm (r: reply Asm.li_asm) (i: int) : Prop :=
  fst r Asm.PC = Vnullptr /\ fst r (Asm.IR Asm.RAX) = Vint i.

(** Next to the units, which are at reset. *)
Definition start_dev {li} (st: query li -> Prop) (q: query (li_dev li vdev)) : Prop :=
  st (fst q) /\ snd q = (fun _ => vreset).
Definition finish_dev {li} (fi: reply li -> int -> Prop) (r: reply (li_dev li vdev)) (i: int) : Prop :=
  fi (fst r) i.

Lemma init_stbls m0: Genv.init_mem sk = Some m0 -> Genv.match_stbls (Mem.flat_inj (Mem.support m0)) se se.
Proof.
  intros I. pose proof (Genv.init_mem_genv_sup _ I) as SUP. unfold se.
  assert (FI: forall b1 b2 d, Mem.flat_inj (Mem.support m0) b1 = Some (b2, d) -> b2 = b1).
  { intros b1 b2 d. unfold Mem.flat_inj. destruct Mem.sup_dec; intros E; inv E; auto. }
  constructor.
  - auto.
  - intros b1 B. rewrite SUP in B. exists b1. unfold Mem.flat_inj. rewrite pred_dec_true; auto.
  - intros b2 B. rewrite SUP in B. exists b2. unfold Mem.flat_inj. rewrite pred_dec_true; auto.
  - intros b1 b2 d F id. rewrite (FI _ _ _ F). tauto.
  - intros b1 b2 d F. rewrite (FI _ _ _ F). auto.
  - intros b1 b2 d F. rewrite (FI _ _ _ F). tauto.
Qed.

Lemma main_inject m0 b: Genv.init_mem sk = Some m0 -> Genv.find_symbol se (prog_main sk) = Some b ->
  Mem.flat_inj (Mem.support m0) b = Some (b, 0).
Proof.
  intros I F. unfold Mem.flat_inj. rewrite pred_dec_true; auto.
  rewrite <- (Genv.init_mem_genv_sup _ I). eapply Genv.genv_symb_range; eauto.
Qed.

Lemma icompat_ro: icompat ro se start_c finish_c start_c finish_c.
Proof.
  intros q1 Q. inv Q. exists (row se m0), (cq (Vptr b Ptrofs.zero) main_sg nil m0).
  split; [constructor; reflexivity|].
  split. { constructor. constructor. eapply initial_ro_sound; [eassumption | reflexivity]. }
  split; [econstructor; eassumption|].
  intros gw r1 r2 i R F. inv R. exact F.
Qed.

Lemma icompat_wt: icompat wt_c se start_c finish_c start_c finish_c.
Proof.
  intros q1 Q. inv Q. exists (se, main_sg), (cq (Vptr b Ptrofs.zero) main_sg nil m0).
  split; [constructor; reflexivity|].
  split. { constructor. split; [reflexivity | exact I]. }
  split; [econstructor; eassumption|].
  intros gw r1 r2 i R F. inv R. exact F.
Qed.

Lemma icompat_ext: icompat c_ext se start_c finish_c start_c finish_c.
Proof.
  intros q1 Q. inv Q. exists (extw m0 m0 (Mem.extends_refl m0)), (cq (Vptr b Ptrofs.zero) main_sg nil m0).
  split; [reflexivity|].
  split. { constructor; [apply val_inject_id; constructor | constructor | constructor | discriminate]. }
  split; [econstructor; eassumption|].
  intros gw r1 r2 i R F. inv R. unfold finish_c in *. cbn [cr_retval] in *. subst.
  match goal with V: Val.inject _ (Vint i) _ |- _ => inv V end. auto.
Qed.

Lemma icompat_injp: icompat c_injp se start_c finish_c start_c finish_c.
Proof.
  intros q1 Q. inv Q.
  match goal with I0: Genv.init_mem sk = Some m0, F: Genv.find_symbol _ _ = Some b |- _ =>
    pose proof (Genv.initmem_inject _ I0) as MI; pose proof (init_stbls m0 I0) as MS;
    pose proof (main_inject m0 b I0 F) as JB; pose proof (Genv.init_mem_genv_sup _ I0) as SUP end.
  exists (injpw _ m0 m0 MI), (cq (Vptr b Ptrofs.zero) main_sg nil m0).
  split. { constructor; [exact MS | unfold se; rewrite SUP; apply Mem.sup_include_refl | unfold se; rewrite SUP; apply Mem.sup_include_refl]. }
  split. { constructor; [econstructor; [exact JB | reflexivity] | constructor | constructor | discriminate]. }
  split; [econstructor; eassumption|].
  intros gw r1 r2 i R F. inv R. unfold finish_c in *. cbn [cr_retval] in *. subst.
  match goal with V: Val.inject _ (Vint i) _ |- _ => inv V end. auto.
Qed.

Lemma icompat_front: icompat cc_front se start_c finish_c start_c finish_c.
Proof.
  unfold cc_front.
  repeat first [ eapply icompat_compose | apply icompat_ro | apply icompat_wt | apply icompat_ext | apply icompat_injp ].
Qed.

Lemma icompat_ready:
  icompat (cc_unit_world (wt_c @ cc_ready)%cc) se start_c finish_c (start_dev start_c) (finish_dev finish_c).
Proof.
  intros q1 Q. inversion Q. subst.
  exists ((se, (se, main_sg)), tt), (cq (Vptr b Ptrofs.zero) main_sg nil m0, fun _ => vreset).
  split; [split; [constructor; reflexivity | reflexivity]|].
  split. { eexists. split; [constructor; split; [reflexivity | exact I]|]. split; [reflexivity|].
           intros u. split; cbn; unfold st_idle, st_busy; [lia | reflexivity]. }
  split; [split; [exact Q | reflexivity]|].
  intros gw r1 [r2 d] i (r & R1 & R2 & _) F. cbn in R2. subst r. inv R1. exact F.
Qed.

Lemma icompat_asm_injp: icompat cc_c_asm_injp_new se start_c finish_c start_asm finish_asm.
Proof.
  intros q1 Q. inv Q.
  match goal with I0: Genv.init_mem sk = Some m0, F0: Genv.find_symbol _ _ = Some b |- _ =>
    rename I0 into IM; rename F0 into FM end.
  destruct (Mem.alloc m0 0 0) as [tm sp] eqn:AL.
  pose proof (Genv.init_mem_genv_sup _ IM) as SUP.
  assert (MI: Mem.inject (Mem.flat_inj (Mem.support m0)) m0 tm).
  { eapply Mem.alloc_right_inject; [apply (Genv.initmem_inject _ IM) | exact AL]. }
  assert (NA: loc_arguments main_sg = nil).
  { unfold main_sg, loc_arguments. destruct Archi.ptr64; auto. destruct Archi.win64; auto. }
  assert (SZ: size_arguments main_sg = 0).
  { unfold size_arguments, size_arguments_raw. rewrite NA. reflexivity. }
  exists (cajw (injpw _ m0 tm MI) main_sg (init_regs b sp)), (init_regs b sp, tm).
  split.
  { constructor; [apply init_stbls; exact IM | unfold se; rewrite SUP; apply Mem.sup_include_refl |].
    unfold se. rewrite SUP. rewrite (Mem.support_alloc _ _ _ _ _ AL). cbn. eauto with mem. }
  split.
  { econstructor.
    - rewrite NA. constructor.
    - econstructor; [apply main_inject; [exact IM | exact FM] | reflexivity].
    - intros b0 ofs L. rewrite SZ in L. inv L. extlia.
    - cbn. unfold Tptr. replace Archi.ptr64 with true by reflexivity. reflexivity.
    - cbn. unfold Tptr, Vnullptr. replace Archi.ptr64 with true by reflexivity. reflexivity.
    - cbn. constructor. eapply Mem.valid_new_block. exact AL.
    - cbn. constructor. rewrite (Mem.alloc_result _ _ _ _ _ AL). cbn.
      rewrite (Mem.support_alloc _ _ _ _ _ AL). reflexivity.
    - constructor. exact SZ.
    - discriminate.
    - cbn. unfold Vnullptr. replace Archi.ptr64 with true by reflexivity. discriminate. }
  split; [econstructor; eassumption|].
  intros gw r1 r2 i R F. inv R. unfold finish_c in F. cbn [cr_retval] in F. subst.
  split; cbn [fst].
  - match goal with P: _ Asm.PC = _ |- _ => rewrite P end. reflexivity.
  - match goal with V: Val.inject _ (Vint i) _ |- _ => inv V end. auto.
Qed.

Lemma icompat_asm_ext: icompat asm_ext se start_asm finish_asm start_asm finish_asm.
Proof.
  intros q1 Q. inversion Q. subst.
  exists (extw m m (Mem.extends_refl m)), (init_regs b sp, m).
  split; [reflexivity|].
  split. { split; [intros r; apply val_inject_id; constructor|]. split; [cbn; discriminate | constructor]. }
  split; [exact Q|].
  intros gw [rs1 m1] [rs2 m2] i [R _] [F1 F2]. cbn [fst] in *. split; cbn [fst].
  - generalize (R Asm.PC). rewrite F1. unfold Vnullptr. replace Archi.ptr64 with true by reflexivity.
    intros V. inv V. auto.
  - generalize (R (Asm.IR Asm.RAX)). rewrite F2. intros V. inv V. auto.
Qed.

Lemma icompat_compcert: icompat cc_compcert se start_c finish_c start_asm finish_asm.
Proof.
  unfold cc_compcert.
  eapply icompat_compose; [apply icompat_ro|].
  eapply icompat_compose; [apply icompat_wt|].
  eapply icompat_compose; [apply icompat_asm_injp | apply icompat_asm_ext].
Qed.

Lemma icompat_compcert_v:
  icompat cc_compcert_v se (start_dev start_c) (finish_dev finish_c) (start_dev start_asm) (finish_dev finish_asm).
Proof.
  intros [q1 d] [Q D]. cbn [fst snd] in Q, D. subst d.
  destruct (icompat_compcert q1 Q) as (w & q2 & S & M & Q2 & FIN).
  exists w, (q2, fun _ => vreset). split; [exact S|].
  split. { split; [exact M|]. intros u. cbn [snd]. apply vreset_inject. }
  split; [split; [exact Q2 | reflexivity]|].
  intros gw [r1 d1] [r2 d2] i [R _] F. exact (FIN gw r1 r2 i R F).
Qed.

Theorem icompat_chain:
  icompat (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v) se
          start_c finish_c (start_dev start_asm) (finish_dev finish_asm).
Proof.
  eapply icompat_compose; [apply icompat_front|].
  eapply icompat_compose; [apply icompat_ready | apply icompat_compcert_v].
Qed.

End INIT.
