(** * The structural part of CompCertO's C-to-Asm convention, for the
      memory-resident device

    [cc_c_locset @ cc_locset_mach @ cc_mach_asm] is transparent for the
    device ([mdev_c] at C, [mdev_asm] at Asm) and for its precondition.
    On x86-64 the arguments of the MMIO functions are passed in
    registers (in both the ELF and Win64 conventions), so they occupy no
    stack area and the C-level and Asm-level memories coincide at device
    calls. *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Registers.
Require Import Locations.
Require Import Conventions.
Require Import LanguageInterface.
Require Import Invariant.
Require Import CKLR.
Require Import Smallstep.
Require Import CallconvAlgebra.
Require Import Mach.
Require Import Asm.
Require Import CallConv.
Require Import Asmgenproof0.
Require Import KIR.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaMProduct.
Require Import UrsaMDev.
Require Import UrsaMDevRel.
Require Import UrsaMTransp.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

(** ** The MMIO signatures on x86-64 *)

Definition mmio_sig (sg: signature) : Prop :=
  exists k, sg = mmio_read_sig k \/ sg = mmio_write_sig k.

Definition reg_args (sg: signature) : Prop :=
  forall p, In p (loc_arguments sg) -> exists r, p = One (R r).

Lemma mmio_reg_args sg: mmio_sig sg -> reg_args sg.
Proof.
  intros (k & [E|E]) p IN; subst; unfold loc_arguments in IN; cbn in IN;
    destruct Archi.win64; destruct k; cbn in IN;
    repeat (destruct IN as [IN|IN]; [subst; eexists; reflexivity|]); contradiction.
Qed.

Lemma mmio_size_arguments sg: mmio_sig sg -> size_arguments sg = 0.
Proof.
  intros (k & [E|E]); subst; unfold size_arguments, size_arguments_raw, loc_arguments; cbn;
    destruct Archi.win64; destruct k; reflexivity.
Qed.

Lemma loc_result_one sg: exists r, loc_result sg = One r.
Proof.
  unfold loc_result, loc_result_64. cbn. destruct proj_sig_res; eauto.
Qed.

Lemma args_removed_mmio sg sp m m_:
  mmio_sig sg -> args_removed sg sp m m_ -> m_ = m.
Proof.
  intros MS AR. inv AR; auto. rewrite mmio_size_arguments in H1 by auto. lia.
Qed.

Lemma reg_args_getpair sg ls1 ls2:
  reg_args sg -> (forall r, ls1 (R r) = ls2 (R r)) ->
  map (fun p => Locmap.getpair p ls1) (loc_arguments sg) =
  map (fun p => Locmap.getpair p ls2) (loc_arguments sg).
Proof.
  intros RA E. apply map_ext_in. intros p IN.
  destruct (RA p IN) as (r & ->). cbn. auto.
Qed.

Lemma loc_init_args_0 sp b ofs: ~ loc_init_args 0 sp b ofs.
Proof. intros L. inv L. unfold offset_sarg in *. lia. Qed.

Lemma unchanged_on_init_args_0 sp m m':
  Mem.sup_include (Mem.support m) (Mem.support m') ->
  Mem.unchanged_on (loc_init_args 0 sp) m m'.
Proof.
  intros S. constructor; auto; intros; exfalso; eapply loc_init_args_0; eauto.
Qed.

Lemma store_cells_support m b l m':
  store_cells m b l = Some m' -> Mem.support m' = Mem.support m.
Proof.
  revert m. induction l as [|[o v] l IH]; intros m S; cbn in S.
  - inv S. auto.
  - destruct Mem.store as [m1|] eqn:S1; [|discriminate].
    rewrite (IH _ S). eapply Mem.support_store; eauto.
Qed.

Definition cc_struct : callconv li_c li_asm := cc_c_locset @ cc_locset_mach @ cc_mach_asm.

(** The arguments seen at Asm are those seen at C. *)
Lemma asm_args_make_locset sg mrs rs m sp m':
  reg_args sg -> (forall r, mrs r = rs (preg_of r)) ->
  map (fun p => Locmap.getpair p (make_locset mrs m sp)) (loc_arguments sg) = asm_args sg rs m'.
Proof.
  intros RA E. unfold asm_args. apply reg_args_getpair; auto.
Qed.

Lemma unit_in_loads m1 m2 b o f x:
  (forall ofs v, Mem.load Many64 m1 b ofs = Some v -> Mem.load Many64 m2 b ofs = Some v) ->
  unit_in m1 b o f x -> unit_in m2 b o f x.
Proof.
  intros L [A1 A2 A3 A4 A5 A6 A7 A8 A9]. constructor; auto.
Qed.

Section STRUCT.

Context (H: int -> option RTL.function) (lay: int -> Z).
Let DC := mdev_c H lay.
Let DA := mdev_asm H lay.

(** Inverting a structural query at a device call. *)
Lemma struct_query_inv se_a sg se_b lw rs nb q1 q2 vf args m:
  match_query cc_struct (se_a, sg, (se_b, lw, (rs, nb))) q1 q2 ->
  q1 = cq vf sg args m -> mmio_sig sg ->
  exists mrs sp ra,
    lw = lmw sg mrs m sp /\ nb = Mem.support m /\ q2 = (rs, m) /\
    vf = rs PC /\ sp = rs SP /\ ra = rs RA /\
    (forall r, mrs r = rs (preg_of r)) /\
    args = asm_args sg rs m /\
    rs PC <> Vundef /\ valid_blockv (Mem.support m) (rs SP) /\ rs RA <> Vundef /\
    Val.has_type sp Tptr /\ Val.has_type ra Tptr.
Proof.
  intros (ql & Q1 & (qm & Q2 & Q3)) E MS. subst q1. cbn in Q1, Q2, Q3.
  inv Q1. inv Q2.
  match goal with AR: args_removed _ _ _ _ |- _ => pose proof (args_removed_mmio _ _ _ _ MS AR) end.
  subst. inv Q3.
  match goal with RR: forall r, ?mrs r = rs (preg_of r) |- _ => exists mrs end.
  exists rs#SP, rs#RA.
  repeat (split; [solve [auto]|]).
  split. apply asm_args_make_locset; auto. apply mmio_reg_args; auto.
  auto.
Qed.

Lemma struct_query_intro se sg mrs rs m args:
  mmio_sig sg ->
  (forall r, mrs r = rs (preg_of r)) ->
  args = asm_args sg rs m ->
  rs PC <> Vundef -> valid_blockv (Mem.support m) (rs SP) -> rs RA <> Vundef ->
  Val.has_type (rs SP) Tptr -> Val.has_type (rs RA) Tptr ->
  match_query cc_struct (se, sg, (se, lmw sg mrs m (rs SP), (rs, Mem.support m)))
              (cq (rs PC) sg args m) (rs, m).
Proof.
  intros MS RR E HPC HSP HRA TSP TRA.
  exists (lq (rs PC) sg (make_locset mrs m (rs SP)) m). split.
  - constructor. subst. symmetry. apply asm_args_make_locset; auto. apply mmio_reg_args; auto.
  - exists (mq (rs PC) (rs SP) (rs RA) mrs m). split.
    + constructor; auto. constructor. unfold tailcall_possible. apply mmio_size_arguments; auto.
    + cbn. constructor; auto.
Qed.

Lemma struct_reply_sub se sg mrs rs sp m m':
  mmio_sig sg -> Mem.support m' = Mem.support m ->
  reply_sub cc_struct (se, sg, (se, lmw sg mrs m' sp, (rs, Mem.support m')))
                      (se, sg, (se, lmw sg mrs m sp, (rs, Mem.support m))).
Proof.
  intros MS SUP r1 r2 (rl & R1 & (rm & R2 & R3)).
  exists rl. split; auto. exists rm. cbn in R2, R3. split.
  - inv R2. constructor; auto.
    rewrite mmio_size_arguments in * by auto.
    apply unchanged_on_init_args_0. rewrite <- SUP. eapply Mem.unchanged_on_support; eauto.
  - inv R3. constructor; auto. rewrite <- SUP. auto.
Qed.

Lemma struct_reply_intro se sg mrs rs sp m v m':
  mmio_sig sg -> (forall r, mrs r = rs (preg_of r)) ->
  Mem.sup_include (Mem.support m) (Mem.support m') ->
  match_reply cc_struct (se, sg, (se, lmw sg mrs m sp, (rs, Mem.support m)))
              (cr v m') (asm_ret sg v rs, m').
Proof.
  intros MS RR SUP.
  destruct (loc_result_one sg) as (res & LR).
  pose proof (loc_result_caller_save sg) as CS. rewrite LR in CS. cbn in CS.
  set (mrs' := Mach.set_pair (loc_result sg) v mrs).
  set (ls' := fun l => match l with R r => mrs' r | S _ _ _ => Vundef end).
  exists (lr ls' m'). split.
  - constructor. rewrite LR. cbn. unfold ls', mrs'. rewrite LR. cbn. rewrite Regmap.gss. auto.
  - exists (mr mrs' m'). split.
    + constructor; auto.
      * intros r CSr. unfold mrs'. rewrite LR. cbn. rewrite Regmap.gso; auto.
        intros ->. congruence.
      * apply Mem.unchanged_on_refl.
      * rewrite mmio_size_arguments by auto. apply unchanged_on_init_args_0; auto.
      * rewrite mmio_size_arguments by auto. intros b ofs k p L. exfalso. eapply loc_init_args_0; eauto.
    + cbn. constructor.
      * unfold asm_ret. rewrite LR. cbn. idtac.
        rewrite Pregmap.gso; auto. apply not_eq_sym. apply preg_of_not_SP.
      * unfold asm_ret. apply Pregmap.gss.
      * auto.
      * intros r. unfold asm_ret, mrs'. rewrite LR. cbn.
        rewrite Pregmap.gso by (destruct r; discriminate).
        destruct (mreg_eq r res) as [->|NE].
        -- rewrite Regmap.gss, Pregmap.gss. auto.
        -- rewrite Regmap.gso by auto. rewrite Pregmap.gso; auto.
           intros E. apply NE. apply preg_of_injective; auto.
Qed.

Lemma struct_query_sg w q1 q2:
  match_query cc_struct w q1 q2 -> cq_sg q1 = snd (fst w) /\ True.
Proof.
  destruct w as [[sa sg] w2]. intros (ql & Q1 & _). cbn in Q1. inv Q1. auto.
Qed.

Lemma struct_senv w se1 se2: match_senv cc_struct w se1 se2 -> se1 = se2.
Proof. destruct w as [[sa sg] [[sb lw] [rs nb]]]. intros [E1 [E2 E3]]. cbn in *. congruence. Qed.

Lemma struct_transparent: transparent cc_struct DC DA.
Proof.
  constructor.
  - intros w se1 se2 q1 q2 Hse Hq. apply struct_senv in Hse. subst se2.
    destruct w as [[sa sg] [[sb lw] [rs nb]]].
    destruct Hq as (ql & Q1 & (qm & Q2 & Q3)). cbn in Q1, Q2, Q3.
    inv Q1. inv Q2. inv Q3. cbn.
    split; intros MM; inv MM.
    + eapply mmio_asm_read; eauto.
    + eapply mmio_asm_write; eauto.
    + match goal with E: rs PC = _ |- _ => rewrite E end. eapply mmio_query_read; eauto.
    + match goal with E: rs PC = _ |- _ => rewrite E end. eapply mmio_query_write; eauto.
  - intros w se1 se2 q1 q2 m1' Hse Hq _ T. pose proof (struct_senv _ _ _ Hse). subst se2.
    destruct w as [[sa sg] [[sb lw] [rs nb]]].
    destruct Hse as [E1 [E2 E3]]. cbn in E1, E2, E3. subst.
    cbn in T. inv T.
    destruct (struct_query_sg _ _ _ Hq) as [Esg _]. cbn in Esg. subst sg.
    assert (MS: mmio_sig (mmio_read_sig k)) by (exists k; auto).
    edestruct (struct_query_inv _ _ _ _ _ _ _ _ _ _ _ Hq eq_refl MS)
      as (mrs & sp & ra & -> & -> & -> & EPC & ESP & ERA & RR & EA &
          HPC & HSP & HRA & TSP & TRA).
    subst sp ra.
    assert (SUP: Mem.support m1' = Mem.support m).
    { match goal with D: dtick _ _ _ _ _ _ _ |- _ => inv D end. eapply store_cells_support; eauto. }
    exists m1', (sb, mmio_read_sig k, (sb, lmw (mmio_read_sig k) mrs m1' (rs SP), (rs, Mem.support m1'))).
    split; [|split; [|split]].
    + cbn. econstructor; eauto; rewrite <- EA; auto.
    + cbn. auto.
    + cbn [md_setmem DC DA mdev_c mdev_asm setmem_c setmem_asm cq_vf cq_sg cq_args fst].
      rewrite EPC. apply struct_query_intro; auto.
      * unfold asm_args in *. rewrite EA. apply reg_args_getpair; [apply mmio_reg_args; auto | reflexivity].
      * rewrite SUP. auto.
    + apply struct_reply_sub; auto.
  - intros w se1 se2 q1 q2 r1 Hse Hq _ A. pose proof (struct_senv _ _ _ Hse). subst se2.
    destruct w as [[sa sg] [[sb lw] [rs nb]]].
    destruct Hse as [E1 [E2 E3]]. cbn in E1, E2, E3. subst.
    cbn in A. inv A;
      destruct (struct_query_sg _ _ _ Hq) as [Esg _]; cbn in Esg; subst sg.
    + assert (MS: mmio_sig (mmio_read_sig k)) by (exists k; auto).
      edestruct (struct_query_inv _ _ _ _ _ _ _ _ _ _ _ Hq eq_refl MS)
        as (mrs & sp & ra & -> & -> & -> & EPC & ESP & ERA & RR & EA &
            HPC & HSP & HRA & TSP & TRA).
      eexists. split.
      * cbn. eapply manswer_asm_read; eauto; rewrite <- EA; auto.
      * apply struct_reply_intro; auto.
    + assert (MS: mmio_sig (mmio_write_sig k)) by (exists k; auto).
      edestruct (struct_query_inv _ _ _ _ _ _ _ _ _ _ _ Hq eq_refl MS)
        as (mrs & sp & ra & -> & -> & -> & EPC & ESP & ERA & RR & EA &
            HPC & HSP & HRA & TSP & TRA).
      eexists. split.
      * cbn. eapply manswer_asm_write; eauto; rewrite <- EA; auto.
      * apply struct_reply_intro; auto.
        match goal with D: dwrite _ _ _ _ _ _ _ _ |- _ => inv D end.
        match goal with S: store_cells _ _ _ = Some _ |- _ => rewrite (store_cells_support _ _ _ _ S) end. apply Mem.sup_include_refl.
Qed.

Lemma dev_ready_loads se m1 m2:
  (forall b ofs v, Mem.load Many64 m1 b ofs = Some v -> Mem.load Many64 m2 b ofs = Some v) ->
  (forall b ofs, Mem.perm m1 b ofs Cur Writable -> Mem.perm m2 b ofs Cur Writable) ->
  dev_ready H lay se m1 -> dev_ready H lay se m2.
Proof.
  intros L P (bd & S & RD). exists bd. split; auto. intros u f Hu.
  destruct (RD u f Hu) as ((x & U & XS) & RP). split.
  - exists x. split; auto. eapply unit_in_loads; [|eauto]. intros; eauto.
  - intros ofs Hofs. auto.
Qed.

Lemma struct_reset_transparent: reset_transparent cc_struct DC DA.
Proof.
  intros w se1 se2 q1 q2 q1' Hse Hq Rs. pose proof (struct_senv _ _ _ Hse). subst se2.
  cbn in Rs. inv Rs. exists q2, w. split; [|split; [auto|split; [auto|intros r1 r2 Hr; exact Hr]]].
  destruct w as [[sa sg] [[sb lw] [rs nb]]].
  destruct Hse as [E1 [E2 E3]]. cbn in E1, E2, E3. subst.
  destruct Hq as (ql & Q1 & (qm & Q2 & Q3)). cbn in Q1, Q2, Q3.
  inv Q1. inv Q2. inv Q3. cbn. constructor. cbn in *.
  match goal with AR: args_removed _ _ _ _ |- _ => inv AR end; auto.
  eapply dev_ready_loads; [| |eassumption].
  - intros b ofs v L. eapply Mem.load_free_2; eauto.
  - intros b ofs PM. eapply Mem.perm_free_3; eauto.
Qed.

End STRUCT.

(** ** [cc_asm R] keeps the device idle *)

Lemma cc_asm_reset_transparent R H lay: reset_transparent (cc_asm R) (mdev_asm H lay) (mdev_asm H lay).
Proof.
  intros w se1 se2 q1 q2 q1' Hse Hq Rs. cbn in Rs. inv Rs.
  exists q2, w. split; [|split; [auto|split; [auto|intros r1 r2 Hr; exact Hr]]].
  destruct q2 as [rs2 m2]. cbn in Hq. destruct Hq as (_ & _ & M).
  constructor. eapply dev_ready_rel; [exact Hse|eauto|eauto].
Qed.

(** ** Equivalent conventions *)

Section EQUIV.

Context {liA1 liA2 liB1 liB2: language_interface}.
Context (D1: mdevice liA1 liB1) (D2: mdevice liA2 liB2).

Lemma transparent_cceqv (cc cc': callconv liA1 liA2):
  cceqv cc cc' -> transparent cc D1 D2 -> transparent cc' D1 D2.
Proof.
  intros [R1 R2] T. constructor.
  - intros w' se1 se2 q1 q2 Hse Hq.
    destruct (R2 w' se1 se2 q1 q2 Hse Hq) as (w & Hse0 & Hq0 & _).
    eapply tr_mmio; eauto.
  - intros w' se1 se2 q1 q2 m1' Hse Hq M Tk.
    destruct (R2 w' se1 se2 q1 q2 Hse Hq) as (w & Hse0 & Hq0 & Hr0).
    edestruct (tr_tick _ _ _ T) as (m2' & w1 & Tk2 & Hse1 & Hq1 & S1); eauto.
    destruct (R1 w1 se1 se2 _ _ Hse1 Hq1) as (w1' & Hse1' & Hq1' & Hr1').
    exists m2', w1'. split; auto. split; auto. split; auto.
    intros r1 r2 Hr. apply Hr0. apply S1. apply Hr1'. auto.
  - intros w' se1 se2 q1 q2 r1 Hse Hq M A.
    destruct (R2 w' se1 se2 q1 q2 Hse Hq) as (w & Hse0 & Hq0 & Hr0).
    edestruct (tr_answer _ _ _ T) as (r2 & A2 & Hr); eauto.
Qed.

Lemma reset_transparent_cceqv (cc cc': callconv liB1 liB2):
  cceqv cc cc' -> reset_transparent cc D1 D2 -> reset_transparent cc' D1 D2.
Proof.
  intros [R1 R2] T w' se1 se2 q1 q2 q1' Hse Hq Rs.
  destruct (R2 w' se1 se2 q1 q2 Hse Hq) as (w & Hse0 & Hq0 & Hr0).
  edestruct T as (q2' & w1 & Rs2 & Hse1 & Hq1 & S1); eauto.
  destruct (R1 w1 se1 se2 _ _ Hse1 Hq1) as (w1' & Hse1' & Hq1' & Hr1').
  exists q2', w1'. split; auto. split; auto. split; auto.
  intros r1 r2 Hr. apply Hr0. apply S1. apply Hr1'. auto.
Qed.

End EQUIV.

(** ** CompCertO's conventions *)

Require Import InjectFootprint.
Require Import Inject.
Require Import Compiler.

Section COMPCERT.

Context (H: int -> option RTL.function) (lay: int -> Z).

Theorem cc_compcert_dom_transparent:
  transparent cc_compcert_dom (mdev_c H lay) (mdev_asm H lay).
Proof.
  unfold cc_compcert_dom.
  eapply compose_transparent. apply ro_transparent.
  eapply compose_transparent. apply wt_c_transparent.
  eapply compose_transparent. apply cc_c_transparent.
  apply struct_transparent.
Qed.

Theorem cc_compcert_cod_reset_transparent:
  reset_transparent cc_compcert_cod (mdev_c H lay) (mdev_asm H lay).
Proof.
  unfold cc_compcert_cod.
  eapply compose_reset_transparent. apply ro_reset_transparent.
  eapply compose_reset_transparent. apply wt_c_reset_transparent.
  eapply compose_reset_transparent. apply cc_c_reset_transparent.
  assert (E: cceqv (cc_struct @ cc_asm inj)
                   (cc_c_locset @ cc_locset_mach @ cc_mach_asm @ cc_asm inj)).
  { unfold cc_struct. rewrite !cc_compose_assoc. reflexivity. }
  eapply reset_transparent_cceqv. apply E.
  eapply compose_reset_transparent. apply struct_reset_transparent.
  apply cc_asm_reset_transparent.
Qed.

End COMPCERT.
