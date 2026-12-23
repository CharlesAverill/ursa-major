(** * Ursa Major: the program next to its hardware, with words on the bus

    In [UrsaMain.hardware] the state has, next to the CPU and the netlists,
    the values that the units' registers stand for, and a read gives the
    CPU the recorded value.  Here is the system without them ([words]).
    Its state is the CPU and the netlists.  A read gives what
    [UrsaDecode.decode] makes of the bits that the port has latched, and a
    store by the adapter goes to the address in the unit's register and
    writes what [decode_mem] makes of the bits in the other one.

    What the bits don't say is whether a 64-bit word is a number or an
    address, and of which block.  That is all that is left open: it is an
    argument of a step ([a: prov]), used only when the CPU reads a data
    register as a 64-bit integer, or the adapter stores one.  A [strategy]
    says which it is, from what has happened so far in the run.

    [ursa_words]: for each placement of the blocks there is a strategy, such
    that in every run of the system the events are the source's, it does
    not get stuck but for lack of room, and if it ends, the source ends so;
    and if it runs for ever, with fair clocks, so does the source.

    Why: such a run is one of [UrsaMain.hardware], where the CPU's
    registers and memory may be less defined: the units' registers can
    stand for an undefined value there, and always hold bits here
    ([cpu_le]). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject Extends Ext Eventsrel.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require UrsaXtick.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Import UrsaFrontOC UrsaBackOC UrsaSplitFastproof UrsaFastEnd.
Require Asm Asmrel Clight RTLtyping UrsaStubspecPro.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical ClassicalEpsilon.

Local Open Scope Z_scope.

(** ** A CPU whose registers and memory are more defined does the same *)

Definition regs_le (rs1 rs2: Asm.regset) : Prop := forall r, Val.lessdef (rs1 r) (rs2 r).

(** Of the arguments and results of calls: the registers and the memory. *)
Definition ask_le (q1 q2: Asm.regset * mem) : Prop := regs_le (fst q1) (fst q2) /\ Mem.extends (snd q1) (snd q2).

Section CPU.

Variable asm: Asm.program.
Variable se: Genv.symtbl.
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).

Inductive cpu_le : cpu -> cpu -> Prop :=
  | cpu_le_intro nb rs1 m1 rs2 m2 live:
      regs_le rs1 rs2 -> Mem.extends m1 m2 -> cpu_le (nb, Asm.State rs1 m1 live) (nb, Asm.State rs2 m2 live).

Lemma regs_le_ptr rs1 rs2 r b o: regs_le rs1 rs2 -> rs1 r = Vptr b o -> rs2 r = Vptr b o.
Proof. intros R E. pose proof (R r) as X. rewrite E in X. inv X. reflexivity. Qed.

Lemma regs_le_int rs1 rs2 r n: regs_le rs1 rs2 -> rs1 r = Vint n -> rs2 r = Vint n.
Proof. intros R E. pose proof (R r) as X. rewrite E in X. inv X. reflexivity. Qed.

Lemma inner_sp_le nb v1 v2 l: Val.lessdef v1 v2 -> Asm.inner_sp nb v1 = Some l -> Asm.inner_sp nb v2 = Some l.
Proof. intros V E. inv V; [exact E | discriminate]. Qed.

Lemma cpu_step s1 t s1' s2:
  Smallstep.step L (Smallstep.globalenv L) s1 t s1' -> cpu_le s1 s2 ->
  exists s2', Smallstep.step L (Smallstep.globalenv L) s2 t s2' /\ cpu_le s1' s2'.
Proof.
  intros ST LE. inv LE. rename H into RS. rename H0 into ME. destruct s1' as [nb' a1']. destruct ST as [ST ->].
  set (w := extw m1 m2 ME).
  assert (NB: Asmrel.init_nb_match ext w nb nb).
  { intros v1 v2 V. unfold Asm.inner_sp. apply val_inject_id in V. inv V; [destruct v2; constructor; reflexivity | constructor]. }
  assert (RI: Asmrel.regset_inject ext w rs1 rs2) by (intros r; apply val_inject_id; apply RS).
  inv ST; match goal with P: rs1 Asm.PC = _ |- _ => pose proof (regs_le_ptr _ _ _ _ _ RS P) as PC2 end.
  - (* an instruction *)
    assert (RI': Asmrel.regset_inject' ext w rs1 rs2).
    { intros r. split; [intros _; exact (RI r)|]. intros ->. match goal with P: rs1 Asm.PC = _ |- _ => rewrite P end. rewrite PC2. constructor. reflexivity. }
    pose proof (Asmrel.exec_instr_match ext w nb nb NB (Genv.globalenv se asm) (Genv.globalenv se asm) (Genv.match_stbls_id _) f i rs1 rs2 RI' m1 m2 (ext_match_mem_intro _ _ ME)) as (w' & _ & OM).
    match goal with E: Asm.exec_instr _ _ _ _ _ _ = _ |- _ => change (Smallstep.globalenv L) with (Genv.globalenv se asm) in E; rewrite E in OM end. inversion OM as [x y RS' u v MM' l1 l2 EQ|]; subst. inv MM'.
    eexists (nb, _). split; [split; [eapply Asm.exec_step_internal; eauto; symmetry; eassumption | reflexivity]|]. constructor; [|assumption].
    intros r. apply val_inject_id. exact (RS' r).
  - (* a builtin *)
    exploit (eval_builtin_args_rel ext w); [exact (Genv.match_stbls_id _) | exact RI | exact (RI (Asm.IR Asm.RSP)) | exact (ext_match_mem_intro _ _ ME) | eassumption |].
    intros (vargs' & EV2 & VL). apply val_inject_list_lessdef in VL.
    exploit external_call_mem_extends; [eassumption | exact ME | exact VL |]. intros (res' & m3 & CALL2 & V & ME2 & _ & _).
    eexists (nb, _). split; [split; [eapply Asm.exec_step_builtin; eauto | reflexivity]|]. constructor; [|assumption].
    intros r. apply val_inject_id. refine (_ r : Val.inject (mi ext w) _ _).
    apply Asmrel.nextinstr_nf_inject. apply Asmrel.set_res_inject; [apply val_inject_id; exact V | apply Asmrel.undef_regs_inject; exact RI].
  - (* a runtime function *)
    exploit (Asmrel.extcall_arguments_inject ext w); [exact RI | exact (ext_match_mem_intro _ _ ME) | eassumption |].
    intros (vargs' & EV2 & VL). apply val_inject_list_lessdef in VL.
    exploit external_call_mem_extends; [eassumption | exact ME | exact VL |]. intros (res' & m3 & CALL2 & V & ME2 & _ & _).
    eexists (nb, _). split; [split; [eapply Asm.exec_step_external; eauto; eapply inner_sp_le; [apply RS | eassumption] | reflexivity]|]. constructor; [|assumption].
    intros r. apply val_inject_id. refine (_ r : Val.inject (mi ext w) _ _).
    apply Asmrel.set_inject; [exact (RI Asm.RA)|]. apply Asmrel.set_pair_inject; [apply val_inject_id; exact V | apply Asmrel.under_caller_save_regs_inject; exact RI].
Qed.

Lemma cpu_receptive s t1 s1 t2:
  Smallstep.step L (Smallstep.globalenv L) s t1 s1 -> match_traces se t1 t2 ->
  exists s2, Smallstep.step L (Smallstep.globalenv L) s t2 s2.
Proof.
  destruct s as [nb s], s1 as [nb1 s1]. intros [ST ->] M. inv ST.
  - inv M. eexists (_, _). split; [eapply Asm.exec_step_internal; eauto | reflexivity].
  - edestruct external_call_receptive as (v2 & m2 & E2); [eassumption | exact M |].
    eexists (_, _). split; [eapply Asm.exec_step_builtin; eauto | reflexivity].
  - edestruct external_call_receptive as (v2 & m2 & E2); [eassumption | exact M |].
    eexists (_, _). split; [eapply Asm.exec_step_external; eauto | reflexivity].
Qed.

(** What the more defined one does, the other one does, if it does
    anything. *)
Lemma cpu_back s1 t s1' s2 t2 s2':
  Smallstep.step L (Smallstep.globalenv L) s1 t s1' -> cpu_le s1 s2 -> Smallstep.step L (Smallstep.globalenv L) s2 t2 s2' ->
  exists s, Smallstep.step L (Smallstep.globalenv L) s1 t2 s /\ cpu_le s s2'.
Proof.
  pose proof (Asm.semantics_determinate asm se) as D. intros S1 LE S2.
  destruct (cpu_step _ _ _ _ S1 LE) as (x & X1 & _). destruct (sd_determ D _ _ _ _ _ X1 S2) as [M _].
  destruct (cpu_receptive _ _ _ _ S1 M) as (s & S3). destruct (cpu_step _ _ _ _ S3 LE) as (y & Y1 & LY).
  destruct (sd_determ D _ _ _ _ _ Y1 S2) as [_ E]. rewrite (E eq_refl) in LY. eauto.
Qed.

Lemma cpu_at s1 q1 s2: Smallstep.at_external L s1 q1 -> cpu_le s1 s2 -> exists q2, Smallstep.at_external L s2 q2 /\ ask_le q1 q2.
Proof.
  intros A LE. inv LE. cbn in A. inv A. exists (rs2, m2). split; [|split; assumption]. cbn. econstructor.
  destruct (rs1 Asm.PC) eqn:P; try discriminate. rewrite (regs_le_ptr _ _ _ _ _ H P). eassumption.
Qed.

Lemma cpu_after s1 r1 s1' s2 r2:
  Smallstep.after_external L s1 r1 s1' -> cpu_le s1 s2 -> ask_le r1 r2 ->
  exists s2', Smallstep.after_external L s2 r2 s2' /\ cpu_le s1' s2'.
Proof.
  intros A LE [RS ME]. inv LE. destruct s1' as [nb' a']. cbn in A. destruct A as [A ->]. inv A. destruct r2 as [rs2' m2']. cbn [fst snd] in *.
  eexists (nb, _). split; [split; [|reflexivity]|].
  - econstructor; [|eapply inner_sp_le; [apply RS | eassumption]].
    rewrite <- (Mem.mext_sup _ _ H0), <- (Mem.mext_sup _ _ ME). assumption.
  - constructor; assumption.
Qed.

Lemma cpu_final s1 r1 s2: Smallstep.final_state L s1 r1 -> cpu_le s1 s2 -> exists r2, Smallstep.final_state L s2 r2 /\ ask_le r1 r2.
Proof. intros F LE. inv LE. cbn in F. inv F. exists (rs2, m2). split; [constructor | split; assumption]. Qed.

Lemma finish_le r1 r2 i: ask_le r1 r2 -> finish_asm r1 i -> finish_asm r2 i.
Proof. intros [RS _] [A B]. split; [pose proof (RS Asm.PC) as X; rewrite A in X; inv X; reflexivity | exact (regs_le_int _ _ _ _ RS B)]. Qed.

Lemma at_ptr s q: Smallstep.at_external L s q -> exists b, fst q Asm.PC = Vptr b Ptrofs.zero.
Proof.
  destruct s as [nb s]. intros A. cbn in A. inv A. cbn [fst]. match goal with F: Genv.find_funct _ ?v = _ |- _ =>
    apply Genv.find_funct_inv in F as X; destruct X as (b & E); rewrite E; eauto end.
Qed.

Lemma env_le lib q1 t r1 q2: env_asm lib se q1 t r1 -> ask_le q1 q2 -> exists r2, env_asm lib se q2 t r2 /\ ask_le r1 r2.
Proof.
  intros E [RS ME]. destruct q1 as [rs1 m1], q2 as [rs2 m2]. cbn [fst snd] in *.
  destruct (ecompat_asm_ext lib (extw m1 m2 ME) se se (rs1, m1) (rs2, m2) t r1) as (r2 & w' & _ & E2 & RR); [reflexivity | | exact E |].
  - split; [intros r; apply val_inject_id; apply RS|]. split; [inv E; congruence | constructor].
  - exists r2. split; [exact E2|]. destruct r1 as [rr1 mm1], r2 as [rr2 mm2]. destruct RR as [R2 M2]. inv M2.
    split; [intros r; apply val_inject_id; apply R2 | assumption].
Qed.

Lemma env_back lib q1 t r1 q2 t2 r2:
  env_asm lib se q1 t r1 -> ask_le q1 q2 -> env_asm lib se q2 t2 r2 -> exists r, env_asm lib se q1 t2 r /\ ask_le r r2.
Proof.
  intros E1 LE E2. destruct (env_le _ _ _ _ _ E1 LE) as (x & X1 & _).
  assert (DET: forall q ta ra tb rb, env_asm lib se q ta ra -> env_asm lib se q tb rb -> match_traces se ta tb /\ (ta = tb -> ra = rb)).
  { intros q ta ra tb rb A B. set (d0 := (fun _ => vreset) : vdev).
    destruct (env_asm_determ lib se (q, d0) ta (ra, d0) tb (rb, d0)) as [M F]; [constructor; exact A | constructor; exact B|].
    split; [exact M|]. intros EQ. pose proof (F EQ). congruence. }
  destruct (DET _ _ _ _ _ X1 E2) as [M _].
  assert (R1: exists r, env_asm lib se q1 t2 r).
  { inv E1. edestruct external_call_receptive as (v & mm & Y); [eassumption | exact M|]. eexists. econstructor; eauto. }
  destruct R1 as (r & R1). destruct (env_le _ _ _ _ _ R1 LE) as (y & Y1 & LY).
  destruct (DET _ _ _ _ _ Y1 E2) as [_ E]. rewrite (E eq_refl) in LY. eauto.
Qed.

(** The answer of a read. *)
Lemma asm_ret_le sg v1 v2 rs1 rs2: Val.lessdef v1 v2 -> regs_le rs1 rs2 -> regs_le (asm_ret sg v1 rs1) (asm_ret sg v2 rs2).
Proof.
  intros V RS r. destruct (loc_result_one sg) as (r0 & E & _). unfold asm_ret. rewrite E. cbn. unfold Asm.Pregmap.set.
  destruct (Asm.PregEq.eq r Asm.PC); [apply RS|]. destruct (Asm.PregEq.eq r (Asm.preg_of r0)); [exact V | apply RS].
Qed.

(** It leaves the stack pointer alone. *)
Lemma asm_ret_sp sg v rs: asm_ret sg v rs (Asm.IR Asm.RSP) = rs (Asm.IR Asm.RSP).
Proof.
  destruct (loc_result_one sg) as (r0 & E & CS). unfold asm_ret. rewrite E. cbn. unfold Asm.Pregmap.set.
  destruct (Asm.PregEq.eq _ _) as [X|_]; [destruct r0; discriminate X | reflexivity].
Qed.

Lemma asm_lib_ret_sp sg v rs: asm_lib_ret sg v rs (Asm.IR Asm.RSP) = rs (Asm.IR Asm.RSP).
Proof. transitivity (asm_ret sg v (Asm.undef_caller_save_regs rs) (Asm.IR Asm.RSP)); [reflexivity | rewrite asm_ret_sp; reflexivity]. Qed.

Lemma args_ints2 sg rs1 rs2 m1 m2 u i:
  regs_le rs1 rs2 -> Mem.extends m1 m2 -> asm_args sg rs1 m1 = Vint u :: Vint i :: nil -> asm_args sg rs2 m2 = Vint u :: Vint i :: nil.
Proof.
  intros RS ME E. pose proof (asm_args_lessdef sg rs1 rs2 m1 m2 ME RS) as X. rewrite E in X. inv X.
  match goal with X: Val.lessdef_list (_ :: nil) _ |- _ => inv X end. match goal with X: Val.lessdef_list nil _ |- _ => inv X end.
  repeat match goal with X: Val.lessdef (Vint _) _ |- _ => inv X end. reflexivity.
Qed.

Lemma args_ints3 sg rs1 rs2 m1 m2 u i v:
  regs_le rs1 rs2 -> Mem.extends m1 m2 -> asm_args sg rs1 m1 = Vint u :: Vint i :: v :: nil ->
  exists v2, asm_args sg rs2 m2 = Vint u :: Vint i :: v2 :: nil /\ Val.lessdef v v2.
Proof.
  intros RS ME E. pose proof (asm_args_lessdef sg rs1 rs2 m1 m2 ME RS) as X. rewrite E in X. inv X.
  match goal with X: Val.lessdef_list (Vint i :: _) _ |- _ => inv X end. match goal with X: Val.lessdef_list (_ :: nil) _ |- _ => inv X end.
  match goal with X: Val.lessdef_list nil _ |- _ => inv X end.
  repeat match goal with X: Val.lessdef (Vint _) _ |- _ => inv X end. eauto.
Qed.

End CPU.

(** ** Memories *)

Lemma extends_live m1 m2 b o: Mem.extends m1 m2 -> live m1 b o -> live m2 b o.
Proof. intros E. apply Mem.perm_extends. exact E. Qed.

Lemma extends_block m1 m2 b: Mem.extends m1 m2 -> (Mem.valid_block m1 b <-> Mem.valid_block m2 b).
Proof. intros E. unfold Mem.valid_block. rewrite (Mem.mext_sup _ _ E). reflexivity. Qed.

Lemma placed_le base m1 m1' m2 m2': Mem.extends m1 m2 -> Mem.extends m1' m2' -> placed base m2 m2' -> placed base m1 m1'.
Proof.
  intros E E' [A B]. constructor.
  - intros b o NV LV. apply A; [rewrite <- (extends_block _ _ b E); exact NV | exact (extends_live _ _ _ _ E' LV)].
  - intros b1 o1 b2 o2 NV NE L1 L2. apply B; [rewrite <- (extends_block _ _ b1 E); exact NV | exact NE | |]; eapply extends_live; eauto.
Qed.

Lemma layout_le base m1 m2: Mem.extends m1 m2 -> layout base m2 -> layout base m1.
Proof. intros E [A B]. constructor; intros; [apply A | apply B; auto]; eapply extends_live; eauto. Qed.

Lemma adapter_ok_le base m1 m2 xt: Mem.extends m1 m2 -> adapter_ok base m2 xt -> adapter_ok base m1 xt.
Proof.
  assert (LE: forall v1 v2 z, Val.lessdef v1 v2 -> encodes (penc base) v2 z -> encodes (penc base) v1 z).
  { intros v1 v2 z V E. inv V; [exact E | exact I]. }
  intros E [A B]. constructor.
  - intros ch b o v z LD P. destruct (Mem.loadv_extends _ _ _ _ _ _ E LD (Val.lessdef_refl _)) as (v2 & L2 & V). eapply LE; eauto.
  - intros op args code a b rs v za zb F EV EA EB.
    exploit (@eval_operation_lessdef empty_ge Vundef op (rs##args) (rs##args) v m1 m2); auto.
    { clear. induction args; constructor; auto. }
    intros (v2 & EV2 & V).
    eapply LE; eauto.
Qed.

(** ** What the adapter stores *)

(** The value of a store of the bits [z] by chunk [ch].  Loads and stores
    of fragments ([Many32], [Many64]) are not in the code that the units
    run ([exact_chunk]). *)
Definition decode_mem (base: Values.block -> Z) (ch: memory_chunk) (a: prov) (z: Z) : val :=
  match ch with
  | Mint64 | Many64 => word base a z
  | Mfloat32 => Vsingle (Float32.of_bits (Int.repr z))
  | Mfloat64 => Vfloat (Float.of_bits (Int64.repr z))
  | _ => Vint (Int.repr z)
  end.

Definition exact_chunk (ch: memory_chunk) : Prop := match ch with Many32 | Many64 => False | _ => True end.

Lemma store_same_bytes ch m b o v v' m': encode_val ch v = encode_val ch v' -> Mem.store ch m b o v = Some m' -> Mem.store ch m b o v' = Some m'.
Proof.
  intros E ST. apply Mem.storebytes_store; [rewrite <- E; exact (Mem.store_storebytes _ _ _ _ _ _ ST)|].
  exact (proj2 (Mem.store_valid_access_3 _ _ _ _ _ _ ST)).
Qed.

(** If the bits encode [v], storing the decoded value is right. *)
Lemma decode_mem_store base ch v z m1 m2 b o m1':
  exact_chunk ch -> encodes (penc base) v z -> Mem.extends m1 m2 -> Mem.store ch m1 b o v = Some m1' ->
  exists m2', Mem.store ch m2 b o (decode_mem base ch (prov_of v) z) = Some m2' /\ Mem.extends m1' m2'.
Proof.
  intros EX E ME ST.
  assert (X: exists v1, encode_val ch v = encode_val ch v1 /\ Val.lessdef v1 (decode_mem base ch (prov_of v) z)).
  { destruct v; cbn [encodes] in E; destruct ch; try contradiction; cbn [decode_mem word prov_of];
      first [ exists Vundef; split; [reflexivity | constructor]
            | eexists; split; [reflexivity|];
              rewrite ?E, ?Int.repr_unsigned, ?Int64.repr_unsigned, ?Float.of_to_bits, ?Float32.of_to_bits; constructor
            | eexists; split; [reflexivity|]; rewrite (penc_ofs _ _ _ _ E); constructor ]. }
  destruct X as (v1 & EV & LE). apply (store_same_bytes _ _ _ _ _ _ _ EV) in ST. exact (Mem.store_within_extends _ _ _ _ _ _ _ _ ME ST LE).
Qed.

(** ** A unit's registers, from its netlist with the port *)

Definition whole (x: punit_t) : kunit := existT _ (bus_design (projT1 x)) (projT2 x).

Lemma whole_get kd e' e idx v: port_rel kd e' e -> kget kd e idx = Some v -> kget (bus_design kd) e' idx = Some v.
Proof.
  intros (st & RD & RB) G. unfold kget in *. destruct (kreg_of_idx idx) as [r|]; [|discriminate].
  destruct (kmap kd r) as [i|] eqn:M; [|discriminate]. injection G as <-.
  destruct (kmap (bus_design kd) r) as [j|] eqn:J.
  - f_equal. etransitivity; [exact (RB _ _ J) | symmetry; exact (RD _ _ M)].
  - destruct (kmap_mapped _ _ (mapped_mono kd r (kmap_is_mapped _ _ _ M)) J).
Qed.

Lemma ctl_get kd e' e r: port_rel kd e' e -> kd_mapped kd r = true -> kreg_of_idx (kreg_index r) = Some r ->
  exists v, kgetu (existT _ kd e) (kreg_index r) = Some v /\ kgetu (whole (existT _ kd e')) (kreg_index r) = Some v.
Proof.
  intros PR M K. pose proof PR as (st & RD & _). exists (st r). unfold kgetu, whole. cbn [projT1 projT2].
  pose proof (kget_ctl kd st e r RD M K) as G. split; [exact G | exact (whole_get _ _ _ _ _ PR G)].
Qed.

Lemma whole_ready kd e' e: port_rel kd e' e -> (kready (whole (existT _ kd e')) <-> kready (existT _ kd e)).
Proof.
  intros PR. destruct (ctl_get kd e' e KRstatus PR eq_refl eq_refl) as (s & S1 & S2). destruct (ctl_get kd e' e KRcmd PR eq_refl eq_refl) as (c & C1 & C2).
  unfold kready. rewrite S1, S2, C1, C2. reflexivity.
Qed.

Lemma whole_posted kd e' e: port_rel kd e' e -> kposted (whole (existT _ kd e')) = kposted (existT _ kd e).
Proof.
  intros PR. destruct (ctl_get kd e' e KRstatus PR eq_refl eq_refl) as (s & S1 & S2). destruct (ctl_get kd e' e KRpc PR eq_refl eq_refl) as (c & C1 & C2).
  unfold kposted. rewrite S1, S2, C1, C2. reflexivity.
Qed.

Lemma port_shows kd e' e: port_rel kd e' e -> exists z, plat (existT _ kd e') = Some z.
Proof. intros (st & _ & RB). exists (st (KRpseudo (rdreg kd))). exact (rd_get kd st e' RB). Qed.

(** The port shows 64 bits. *)
Lemma port_range x z: plat x = Some z -> 0 <= z < M64.
Proof.
  unfold plat, latched, kget. destruct (kreg_of_idx _) as [r|] eqn:K; [|discriminate]. destruct (kmap _ r) as [i|] eqn:M; [|discriminate].
  intros E. injection E as <-. unfold kreg_of_idx in K. repeat match type of K with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
  destruct (Z_lt_dec _ _); [|discriminate]. injection K as <-. pose proof (kmap_rw _ _ _ M) as W. cbn [kreg_width] in W.
  match goal with |- 0 <= UrsaBits.bz ?b < _ => pose proof (UrsaBits.bz_range b) as RG end. split; [exact (proj1 RG)|].
  eapply Z.lt_le_trans; [exact (proj2 RG)|]. rewrite W. vm_compute. discriminate.
Qed.

(** ** The system *)

Section SYSTEM.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
(** Whether the units run all the time, as in [UrsaMain.hardware]. *)
Variable free: bool.
Definition own_clock : Prop := free = true.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).

(** The CPU and the netlists. *)
Definition nstate : Type := (cpu * pdev)%type.
Definition n_mem (n: nstate) : mem := asm_mem (snd (fst n)).

Definition is_unit (u: int) : Prop := exists d, dunit_of designs u = Some d.

(** The registers that can hold a pointer: the return value, which is also
    the address of a store, and the function's.  The status, the command
    and [pc] are numbers. *)
Definition holds_data (i: int) : bool := Z.eqb (Int.unsigned i) (kreg_index KRret) || Z.ltb 16 (Int.unsigned i).
Definition prov_at (i: int) (a: prov) : prov := if holds_data i then a else None.

(** A read of the status that shows BUSY. *)
Definition read_label (u i: int) (bits: Z) : label :=
  if Z.eqb (Int.unsigned i) (kreg_index KRstatus) && Z.eqb bits st_busy then Busy u else Cpu.

(** A step.  [a]: the provenance of the word that the CPU or the memory
    gets in it, if it gets a 64-bit one. *)
Inductive nstep (a: prov) : label -> nstate -> trace -> nstate -> Prop :=
  (* the CPU *)
  | n_prog s t s' p:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> nstep a Cpu (s, p) t (s', p)
  | n_lib s q t r s' p:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      nstep a Cpu (s, p) t (s', p)
  (* a clock cycle of any unit, at any moment *)
  | n_clock s p u r z xt:
      own_clock -> is_unit u -> ix r ->
      nstep a (Clock u) (s, p) E0 (s, pupd p u (pcyc (w_tick r) z xt (p u)))
  (* a clock cycle of a unit that works, while the CPU waits for its
     status; its adapter's answers are right about the CPU's memory *)
  | n_clock_wait s q p u i r z xt:
      ~ own_clock -> Smallstep.at_external L s q -> access p1 q u i None -> Int.unsigned i = kreg_index KRstatus ->
      is_unit u -> ~ kready (whole (p u)) -> adapter_ok base (snd q) xt -> ix r ->
      nstep a (Clock u) (s, p) E0 (s, pupd p u (pcyc (w_tick r) z xt (p u)))
  (* a read: the CPU gets what the port shows, as a value *)
  | n_read s rs m s' p kk b u i z xt bits:
      Smallstep.at_external L s (rs, m) ->
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_read_sig kk) rs m = Vint u :: Vint i :: nil -> is_unit u ->
      ~ (Int.unsigned i = kreg_index KRstatus /\ kready (whole (p u)) /\ kposted (whole (p u)) <> None) ->
      plat (pcyc (w_idle (wire i)) z xt (p u)) = Some bits ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at i a) bits) rs, m) s' ->
      nstep a (read_label u i bits) (s, p) E0 (s', pupd p u (pcyc (w_idle (wire i)) z xt (p u)))
  (* a write: the bits of the value on the port *)
  | n_write s rs m s' p kk b u i v w z xt:
      Smallstep.at_external L s (rs, m) ->
      Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint i :: v :: nil -> is_unit u ->
      encodes (penc base) v z -> ix w ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      nstep a Cpu (s, p) E0 (s', pupd p u (pcyc (w_write (wire i) w) z xt (p u)))
  (* a read of the status of a unit that stopped at a store: the adapter
     writes the word [zd] at the address [za], which are in the unit's
     registers, and resumes the unit *)
  | n_store s rs m m' s' p kk b u i ch src n za zd bl o w1 xt1 w2 xt2:
      Smallstep.at_external L s (rs, m) ->
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_read_sig kk) rs m = Vint u :: Vint i :: nil -> is_unit u ->
      Int.unsigned i = kreg_index KRstatus -> kready (whole (p u)) -> kposted (whole (p u)) = Some (ch, src, n) ->
      kgetu (whole (p u)) (kreg_index KRret) = Some za -> kgetu (whole (p u)) (kreg_index (KRpseudo src)) = Some zd ->
      penc base bl o za -> Mem.valid_pointer m bl (Ptrofs.unsigned o) = true ->
      Mem.store ch m bl (Ptrofs.unsigned o) (decode_mem base ch a zd) = Some m' -> ix w1 -> ix w2 ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk None st_idle) rs, m') s' ->
      nstep a Cpu (s, p) E0 (s', pupd p u (pcyc (w_write (kreg_index KRcmd) w2) cmd_resume xt2
                                          (pcyc (w_write (kreg_index KRpc) w1) (Zpos n) xt1 (p u)))).

Definition nplaced (n n': nstate) : Prop := placed base (n_mem n) (n_mem n').

(** The start: the CPU at [main], every unit in its reset state, and the
    blocks of the initial memory apart. *)
Definition ninit (n: nstate) : Prop :=
  (exists q, start_asm (erased p1) q /\ Smallstep.initial_state L q (fst n)) /\ layout base (n_mem n) /\ preset designs (snd n).

Definition nfinal (n: nstate) (i: int) : Prop := exists r, finish_asm r i /\ Smallstep.final_state L (fst n) r.

(** *** Strategies

    Real hardware has no strategy.  A register of a CPU is 64 bits, and so
    is a word on the bus: the bits go from one to the other, and nothing
    asks what they stand for.  The question comes from CompCert's assembly
    semantics, where a register holds a number or a pointer.  It has to be
    answered for every word that enters a register from outside, here as
    for a word that a library function returns.

    That a strategy exists is not a way to make a wrong circuit right:
    - It can't change a bit.  Whatever it says, what the CPU gets stands for
      the bits that the port has latched ([UrsaDecode.same_bits]).  If they
      are wrong, no strategy helps.
    - It says nothing about 32-bit integers, floats, the status and [pc]
      ([provenance_used]).
    - A wrong one can only hurt.  A number taken for an address, or an
      address for a number or for one of another block, has the right bits,
      but the semantics does not define the load, the comparison or the
      multiplication that the program does with it: the run is stuck, where
      a real CPU would go on.  (Or a library function gets it, and CompCert
      says nothing of what it does with a value of the other kind.)  The
      theorem is that one answer is never stuck and does what the source
      does.
    - The step from there to a CPU whose registers hold bits is the one that
      CompCert's own theorem leaves open: that the machine does what the
      semantics says where it is defined.  It is not proved here, and
      neither is it that all strategies which don't get stuck do the same.

    A strategy is a function of what has happened, and it is there before the
    run ([ursa_words] says: there is a strategy such that for every run).
    So two runs that have been the same so far get the same answer, whatever
    comes after: it can't look ahead, at the program's future or at what its
    library functions will return.  The one of the proof
    ([from_hardware]) replays the run with values in place of bits, as the
    source program would have them, and says what the word is there. *)

(** What has happened in a run: the states, and the steps between them. *)
Inductive hist : Type :=
  | Start (n: nstate)
  | Then (h: hist) (l: label) (t: trace) (n: nstate).

Definition now (h: hist) : nstate := match h with Start n => n | Then _ _ _ n => n end.

(** Which words are addresses, and of which block. *)
Definition strategy : Type := hist -> prov.

Inductive wstep (pi: strategy) (l: label) : hist -> trace -> hist -> Prop :=
  | wstep_intro h t n: nstep (pi h) l (now h) t n -> nplaced (now h) n -> wstep pi l h t (Then h l t n).

Definition words (pi: strategy) : Closed.semantics :=
  {| Closed.state := hist;
     Closed.genvtype := unit;
     Closed.step _ h t h' := exists l, wstep pi l h t h';
     Closed.initial_state h := exists n, h = Start n /\ ninit n;
     Closed.final_state h i := nfinal (now h) i;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** The CPU can go on: it is a step of the CPU, not only a clock cycle. *)
Definition cpu_can (a: prov) (n: nstate) : Prop := exists l t n', (forall u, l <> Clock u) /\ nstep a l n t n' /\ nplaced n n'.
(** It could, but the program needs a block and there is no room for it. *)
Definition no_space (a: prov) (n: nstate) : Prop :=
  (exists l t n', (forall u, l <> Clock u) /\ nstep a l n t n') /\
  (forall l t n', (forall u, l <> Clock u) -> nstep a l n t n' -> ~ nplaced n n').

(** A unit that works, and that the CPU waits for, can have its clock
    cycle. *)
Definition can_clock (a: prov) (n: nstate) : Prop :=
  forall q u i, Smallstep.at_external L (fst n) q -> access p1 q u i None -> Int.unsigned i = kreg_index KRstatus ->
    is_unit u -> ~ kready (whole (snd n u)) ->
    exists n', nstep a (Clock u) n E0 n' /\ nplaced n n'.

(** The provenance matters only where the CPU reads a data register as a
    64-bit integer, or the adapter stores 64 bits of one. *)
Theorem provenance_used a a' l n t n': nstep a l n t n' ->
  nstep a' l n t n' \/
  (exists rs m b u i, Smallstep.at_external L (fst n) (rs, m) /\ Genv.find_symbol se (mmio_read_ident MK_i64) = Some b /\
     rs Asm.PC = Vptr b Ptrofs.zero /\ asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil /\ holds_data i = true) \/
  (exists u src s ch, kposted (whole (snd n u)) = Some (ch, src, s) /\ (ch = Mint64 \/ ch = Many64)).
Proof.
  intros ST. inv ST; try (left; econstructor; eassumption).
  - destruct (holds_data i) eqn:HD.
    + destruct kk; [left | right; left; do 5 eexists; cbn [fst]; eauto 6 | left | left]; eapply n_read; eassumption.
    + left. eapply n_read; try eassumption. unfold prov_at in *. rewrite HD in *. eassumption.
  - assert (X: decode_mem base ch a zd = decode_mem base ch a' zd \/ (ch = Mint64 \/ ch = Many64)) by (destruct ch; auto).
    destruct X as [X|X]; [left | right; right; exists u, src, n0, ch; auto]. rewrite X in *. eapply n_store; eassumption.
Qed.

(** ** Layouts *)

Lemma nstep_shrinks a l n t n': nstep a l n t n' -> shrinks (n_mem n) (n_mem n').
Proof.
  intros ST. unfold n_mem. inv ST; cbn [fst snd]; try apply shrinks_refl;
    try (match goal with A: Smallstep.at_external _ _ _, F: Smallstep.after_external _ _ _ _ |- _ =>
           destruct (ext_mem asm p1 _ _ _ _ A F) as [M1 M2]; rewrite M1, M2; cbn [snd] end).
  - destruct s as [nb a1], s' as [nb' a1']. match goal with X: Smallstep.step _ _ _ _ _ |- _ => destruct X as [X _]; cbn [snd]; eapply asm_step_shrinks; exact X end.
  - match goal with X: env_asm _ _ _ _ _ |- _ => inv X end. eapply shrinks_external; eauto.
  - apply shrinks_refl.
  - apply shrinks_refl.
  - eapply shrinks_store; eauto.
Qed.

Lemma nstep_layout a l n t n': nstep a l n t n' -> nplaced n n' -> layout base (n_mem n) -> layout base (n_mem n').
Proof. intros ST PL LAY. eapply layout_step; [exact LAY | eapply nstep_shrinks; eauto | exact PL]. Qed.

Lemma clocks a n: layout base (n_mem n) -> can_clock a n.
Proof.
  intros LAY q u i AT AC IX U NR. destruct n as [s p]. cbn [fst snd] in *. unfold n_mem in LAY. cbn [fst] in LAY.
  rewrite (at_mem asm _ _ _ AT) in LAY. pose proof (adapter_ref_ok base (snd q) (layout_realizes _ _ LAY)) as AO.
  destruct (classic own_clock) as [F|F].
  - eexists. split; [eapply (n_clock a s p u 0 0 (fun _ _ _ => 0)); auto; unfold ix; lia | apply placed_refl].
  - eexists. split; [eapply (n_clock_wait a s q p u i 0 0); eauto; unfold ix; lia | apply placed_refl].
Qed.

End SYSTEM.

(** ** Such a run is one of [UrsaMain.hardware] *)

Section FOLLOW.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable free: bool.
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation R := (kdev_rel base designs).
Notation hardware := (hardware base designs free tick2 ans2 asm lib p1).
Notation hstep := (hstep base designs free tick2 ans2 asm lib p1).
Notation hstate := (hstate asm).
Notation catch_up := (catch_up base designs tick2 p1).
Notation prel := (prel designs).
Notation nstate := (nstate asm).
Notation nstep := (nstep base designs free asm lib p1).
Notation nplaced := (nplaced base asm).

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RINJ: designs <> nil -> forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2.
Hypothesis WINJ: designs <> nil -> forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2.
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Hypothesis ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
  vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31).
(** What a read gets is of its type, and is about bits that the unit has. *)
Hypothesis READS: forall d k u i kd f b kk m v m' d', dunit_of designs u = Some (kd, f) -> R d k ->
  ans2 se d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
  Val.has_type v (proj_xtype (xtype_of_kind kk)) /\ (holds_data i = false -> prov_of v = None) /\
  (v = Vundef \/ exists z, kgetu (k u) (Int.unsigned i) = Some z).
(** So is what the adapter stores. *)
Hypothesis STORES: forall d k u i kd f b kk m v m' d' ch src n, dunit_of designs u = Some (kd, f) -> R d k ->
  ans2 se d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
  Int.unsigned i = kreg_index KRstatus -> kposted (k u) = Some (ch, src, n) ->
  exact_chunk ch /\ encodes (penc base) v st_idle /\
  (exists z, kgetu (k u) (kreg_index KRret) = Some z) /\ (exists z, kgetu (k u) (kreg_index (KRpseudo src)) = Some z).

(** What the CPU does next. *)
Inductive moves (s: cpu) (g: gdev) (p: pdev) : Prop :=
  | mv_final r i: Smallstep.final_state L s r -> finish_asm r i -> moves s g p
  | mv_prog t s': Smallstep.step L (Smallstep.globalenv L) s t s' -> moves s g p
  | mv_lib q t r s':
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' -> moves s g p
  (* it reads the status of a unit that works *)
  | mv_busy rs m s' u i b kd f:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_read_ident MK_i64) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil -> Int.unsigned i = kreg_index KRstatus ->
      dunit_of designs u = Some (kd, f) -> ~ kready (whole (p u)) ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig MK_i64) busy_reply rs, m) s' ->
      (free = false -> holds p (snd g) u /\ exists g', gtick_asm base designs tick2 se g (rs, m) g') -> moves s g p
  (* it reads or writes a register of a unit that is ready *)
  | mv_answer q r s' u kd f d k d' k':
      Smallstep.at_external L s q -> catch_up q g (d, k) -> R d k -> names_unit q u -> dunit_of designs u = Some (kd, f) ->
      holds p k u -> kready (k u) -> gans_asm base designs ans2 se (d, k) q r (d', k') -> Smallstep.after_external L s r s' ->
      moves s g p.

(** The states of the two systems. *)
Definition nrel (n: nstate) (h: hstate) : Prop :=
  cpu_le asm (fst (fst h)) (fst n) /\ snd h = snd n /\ layout base (n_mem asm n).

(** With provenance [a], the hardware does each step that [n] can do, and
    [n] can do one, if it is not the end. *)
Definition good (a: prov) (n: nstate) (h: hstate) : Prop :=
  (forall l t n', nstep a l n t n' -> nplaced n n' -> exists h', hstep l h t h' /\ placed base (h_mem asm h) (h_mem asm h') /\ nrel n' h') /\
  ((exists i, nfinal asm p1 n i) \/ exists l t n', (forall u, l <> Clock u) /\ nstep a l n t n').

Lemma cpu_le_mem s1 s2: cpu_le asm s1 s2 -> Mem.extends (asm_mem (snd s1)) (asm_mem (snd s2)).
Proof. intros LE. inv LE. assumption. Qed.

Lemma follow_mem a l n t n' h s1' g' p':
  nstep a l n t n' -> nplaced n n' -> nrel n h -> cpu_le asm s1' (fst n') ->
  p' = snd n' -> placed base (h_mem asm h) (h_mem asm (s1', g', p')) /\ nrel n' (s1', g', p').
Proof.
  intros ST PL (LE & EP & LAY) LE' ->. split; [|split; [exact LE' | split; [reflexivity | eapply nstep_layout; eauto]]].
  unfold h_mem. cbn [fst snd]. eapply placed_le; [exact (cpu_le_mem _ _ LE) | exact (cpu_le_mem _ _ LE') | exact PL].
Qed.

(** *** A clock cycle of units that run all the time *)

Lemma follow_clock a u n t n' h: own_clock free -> nrel n h -> nstep a (Clock u) n t n' -> nplaced n n' ->
  exists h', hstep (Clock u) h t h' /\ placed base (h_mem asm h) (h_mem asm h') /\ nrel n' h'.
Proof.
  intros FR NR ST PL. pose proof ST as ST0. inv ST; try contradiction.
  - destruct h as [[s1 g] p1']. destruct NR as (LE & EP & LAY). cbn [fst snd] in *. subst p1'.
    match goal with U: is_unit _ _ |- _ => destruct U as ([kd f] & D) end.
    eexists (s1, g, _). split; [eapply h_clock; eauto|].
    apply (follow_mem _ _ _ _ _ (s1, g, p) s1 g _ ST0 PL); [split; [exact LE | split; [reflexivity | exact LAY]] | exact LE | reflexivity].
  - match goal with E: _ = Clock _ |- _ => unfold read_label in E; destruct (_ && _); discriminate E end.
Qed.

(** *** Which function is called *)

Lemma ask_pc q1 q2 b: ask_le q1 q2 -> fst q1 Asm.PC = Vptr b Ptrofs.zero -> fst q2 Asm.PC = Vptr b Ptrofs.zero.
Proof. intros [RS _]. apply regs_le_ptr. exact RS. Qed.

Lemma mmio_le q1 q2 s: Smallstep.at_external L s q1 -> ask_le q1 q2 -> (mmio_asm se q1 <-> mmio_asm se q2).
Proof.
  intros AT LE. destruct (at_ptr _ _ _ _ AT) as (b0 & P1). pose proof (ask_pc _ _ _ LE P1) as P2.
  destruct q1 as [rs1 m1], q2 as [rs2 m2]. cbn [fst] in P1, P2.
  split; intros M; inv M; match goal with P: _ Asm.PC = Vptr ?b _ |- _ => assert (b = b0) by congruence; subst end;
    first [eapply mmio_asm_read; eauto; fail | eapply mmio_asm_write; eauto].
Qed.

Lemma same_read kk1 kk2 b: designs <> nil -> Genv.find_symbol se (mmio_read_ident kk1) = Some b -> Genv.find_symbol se (mmio_read_ident kk2) = Some b -> kk1 = kk2.
Proof. intros N A B. apply (RINJ N). eapply Genv.find_symbol_injective; eauto. Qed.
Lemma same_write kk1 kk2 b: designs <> nil -> Genv.find_symbol se (mmio_write_ident kk1) = Some b -> Genv.find_symbol se (mmio_write_ident kk2) = Some b -> kk1 = kk2.
Proof. intros N A B. apply (WINJ N). eapply Genv.find_symbol_injective; eauto. Qed.
Lemma read_not_write kk1 kk2 b: designs <> nil -> Genv.find_symbol se (mmio_read_ident kk1) = Some b -> Genv.find_symbol se (mmio_write_ident kk2) = Some b -> False.
Proof. intros N A B. apply (RW N kk1 kk2). eapply Genv.find_symbol_injective; eauto. Qed.

Lemma some_unit u x: dunit_of designs u = Some x -> designs <> nil.
Proof. unfold dunit_of. destruct designs; [discriminate | discriminate]. Qed.

(** *** The CPU by itself *)

Lemma busy_is u i z: read_label u i z = Cpu \/ read_label u i z = Busy u.
Proof. unfold read_label. destruct (_ && _); auto. Qed.

Ltac same_at D :=
  repeat match goal with
  | A: Smallstep.at_external _ ?s ?q, B: Smallstep.at_external _ ?s ?q' |- _ =>
      tryif constr_eq A B then fail else tryif constr_eq q q' then clear B else
      (let E := fresh "EQ" in pose proof (sd_at_external_determ D _ _ _ A B) as E; first [injection E as <- <- | subst q' | subst q]; clear B)
  end.

Lemma follow_cpu n s1 g p: nrel n (s1, g, p) ->
  (exists r i, Smallstep.final_state L s1 r /\ finish_asm r i) \/
  (exists t s', Smallstep.step L (Smallstep.globalenv L) s1 t s') \/
  (exists q t r s', Smallstep.at_external L s1 q /\ ~ mmio_asm se q /\ env_asm lib se q t r /\ Smallstep.after_external L s1 r s') ->
  good None n (s1, g, p).
Proof.
  pose proof (Asm.semantics_determinate asm se) as D.
  intros NR MV. destruct n as [s2 p2]. pose proof NR as (LE & EP & LAY). cbn [fst snd] in LE, EP. subst p2.
  destruct MV as [(r & i & F & FI)|[(t0 & s' & ST0)|(q & t0 & r & s' & AT & NM & EN & AF)]]; split.
  - intros l t n' ST PL. destruct (cpu_final _ _ _ _ _ F LE) as (r2 & F2 & _).
    destruct l as [|u|u]; [| |].
    2: { destruct (classic (own_clock free)) as [FR|WA]; [eapply follow_clock; eauto|]. inv ST; [contradiction | |].
         - exfalso. eapply (sd_final_noext D); eauto.
         - exfalso. eapply (sd_final_noext D); eauto. }
    all: exfalso; inv ST; first [eapply (sd_final_noext D); eauto; fail | eapply (sd_final_nostep D); eauto].
  - left. exists i. destruct (cpu_final _ _ _ _ _ F LE) as (r2 & F2 & RL). exists r2. split; [eapply finish_le; eauto | exact F2].
  - intros l t n' ST PL. destruct (cpu_step _ _ _ _ _ _ ST0 LE) as (x & X & _).
    destruct (classic (exists u, l = Clock u)) as [(u & ->)|NC].
    { destruct (classic (own_clock free)) as [FR|WA]; [eapply follow_clock; eauto|]. inv ST; [contradiction | |];
        exfalso; eapply (sd_at_external_nostep D); eauto. }
    pose proof ST as ST1. inv ST; try (exfalso; eapply (sd_at_external_nostep D); eauto; fail); try (exfalso; eauto; fail).
    destruct (cpu_back _ _ _ _ _ _ _ _ ST0 LE ltac:(eassumption)) as (y & Y & LY).
    exists (y, g, p). split; [apply h_prog; exact Y|]. eapply follow_mem; eauto.
  - right. destruct (cpu_step _ _ _ _ _ _ ST0 LE) as (x & X & _). exists Cpu, t0, (x, p). split; [discriminate | apply n_prog; exact X].
  - intros l t n' ST PL. destruct (cpu_at _ _ _ _ _ AT LE) as (q2 & AT2 & QL).
    assert (NM2: ~ mmio_asm se q2) by (rewrite <- (mmio_le _ _ _ AT QL); exact NM).
    destruct (classic (exists u, l = Clock u)) as [(u & ->)|NC].
    { destruct (classic (own_clock free)) as [FR|WA]; [eapply follow_clock; eauto|]. inv ST; [contradiction | |]; same_at D; exfalso; apply NM2.
      - match goal with A: access _ _ _ _ _ |- _ => inv A end; eapply mmio_asm_read; eauto.
      - eapply mmio_asm_read; eauto. }
    pose proof ST as ST1. inv ST; try (exfalso; eauto; fail).
    + exfalso. eapply (sd_at_external_nostep D); eauto.
    + same_at D.
      match goal with E2: env_asm _ _ q2 _ _ |- _ => destruct (env_back _ _ _ _ _ _ _ _ EN QL E2) as (y & Y & LY) end.
      assert (AF1: exists z, Smallstep.after_external L s1 y z).
      { inv EN. inv Y. destruct s1 as [nb a1]. destruct s' as [nb' a']. cbn in AF. destruct AF as [AF ->]. inv AF. cbn in AT. inv AT.
        eexists (nb, _). split; [|reflexivity]. econstructor.
        - eapply external_call_support; eauto.
        - rewrite asm_lib_ret_sp in *. eassumption. }
      destruct AF1 as (z & Z). destruct (cpu_after _ _ _ _ _ _ _ Z LE LY) as (z2 & Z2 & LZ).
      match goal with F2: Smallstep.after_external _ s2 _ _ |- _ => rewrite (sd_after_external_determ D _ _ _ _ Z2 F2) in LZ end.
      exists (z, g, p). split; [eapply h_lib; eauto|]. eapply follow_mem; eauto.
    + same_at D. exfalso. apply NM2. eapply mmio_asm_read; eauto.
    + same_at D. exfalso. apply NM2. eapply mmio_asm_write; eauto.
    + same_at D. exfalso. apply NM2. eapply mmio_asm_read; eauto.
  - right. destruct (cpu_at _ _ _ _ _ AT LE) as (q2 & AT2 & QL). destruct (env_le _ _ _ _ _ _ EN QL) as (r2 & E2 & RL).
    destruct (cpu_after _ _ _ _ _ _ _ AF LE RL) as (z2 & Z2 & _).
    exists Cpu, t0, (z2, p). split; [discriminate|]. eapply n_lib; eauto. intros M. apply NM. apply (mmio_le _ _ _ AT QL). exact M.
Qed.

(** *** The CPU waits *)

Lemma status_no_data i: Int.unsigned i = kreg_index KRstatus -> holds_data i = false.
Proof. unfold holds_data. intros ->. reflexivity. Qed.

Lemma prel_unit p b u kd f: prel p b -> dunit_of designs u = Some (kd, f) ->
  exists e e', p u = existT _ kd e' /\ b u = existT _ kd e /\ port_rel kd e' e /\
    (kready (whole (p u)) <-> kready (b u)) /\ kposted (whole (p u)) = kposted (b u).
Proof.
  intros PR D. destruct (PR _ _ _ D) as (e & e' & P & B & X). exists e, e'. rewrite P, B.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact X|]. split; [apply (whole_ready _ _ _ X) | apply whole_posted; exact X].
Qed.

(** The same cycle, with other answers of the adapter. *)
Lemma tick_with g q g' u xt: gtick_asm base designs tick2 se g q g' -> names_unit q u -> adapter_ok base (snd q) xt ->
  gtick_asm base designs tick2 se g q (fst g', kupd (snd g) u (ncycu xt (snd g u))).
Proof.
  intros T NU AO. inv T. cbn [fst snd] in *. econstructor; [eassumption | assumption | | eassumption].
  unfold names_unit in NU. cbn [fst snd] in NU. destruct (read_args kk rs m) as (l & E). unfold cview in *.
  match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv X end.
  match goal with A: _ :: _ = asm_args _ _ _ |- _ => rewrite E in A; injection A as A1 A2 end.
  assert (u0 = u) by congruence. subst u0. econstructor; eauto.
Qed.

Lemma follow_busy n s1 g p b0 rs m s1' u i b kd f:
  prel p b0 -> nrel n (s1, g, p) ->
  Smallstep.at_external L s1 (rs, m) -> Genv.find_symbol se (mmio_read_ident MK_i64) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
  asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil -> Int.unsigned i = kreg_index KRstatus ->
  dunit_of designs u = Some (kd, f) -> ~ kready (whole (p u)) ->
  Smallstep.after_external L s1 (asm_ret (mmio_read_sig MK_i64) busy_reply rs, m) s1' ->
  (free = false -> holds p (snd g) u /\ exists g', gtick_asm base designs tick2 se g (rs, m) g') ->
  good None n (s1, g, p).
Proof.
  pose proof (Asm.semantics_determinate asm se) as D.
  intros PR NR AT FS PC ARGS IX DU NRD AF TK. pose proof (some_unit _ _ DU) as NE.
  destruct n as [s2 p2]. pose proof NR as (LE & EP & LAY). cbn [fst snd] in LE, EP. subst p2.
  destruct (cpu_at _ _ _ _ _ AT LE) as ([rs2 m2] & AT2 & QL). pose proof QL as [RS ME]. cbn [fst snd] in RS, ME.
  pose proof (regs_le_ptr _ _ _ _ _ RS PC) as PC2. pose proof (args_ints2 _ _ _ _ _ _ _ RS ME ARGS) as ARGS2.
  assert (MM: mmio_asm se (rs2, m2)) by (eapply mmio_asm_read; eauto).
  destruct (prel_unit _ _ _ _ _ PR DU) as (e & e' & EP & EB & PO & KR & _).
  assert (NRB: ~ kready (b0 u)) by (rewrite <- KR; exact NRD).
  assert (SHOW: forall z xt, plat (pcyc (w_idle (wire i)) z xt (p u)) = Some st_busy).
  { intros z xt. exact (proj2 (proj2 (read_ok designs BOK p b0 u kd f i z xt PR DU)) NRB IX). }
  assert (RP: ask_le (asm_ret (mmio_read_sig MK_i64) busy_reply rs, m) (asm_ret (mmio_read_sig MK_i64) (decode base MK_i64 (prov_at i None) st_busy) rs2, m2)).
  { split; [|exact ME]. cbn [fst]. apply asm_ret_le; [|exact RS]. unfold prov_at. destruct (holds_data i); constructor. }
  destruct (cpu_after _ _ _ _ _ _ _ AF LE RP) as (s2' & AF2 & LE').
  split.
  - intros l t n' ST PL. destruct (classic (exists u, l = Clock u)) as [(v & ->)|NC].
    { destruct (classic (own_clock free)) as [FR|WA]; [eapply follow_clock; eauto|]. pose proof ST as ST1. inv ST; [contradiction | |].
      2: { match goal with E: _ = Clock _ |- _ => destruct (busy_is u0 i0 bits) as [X|X]; rewrite X in E; discriminate E end. }
      same_at D. pose proof (Bool.not_true_is_false _ WA) as FF. destruct (TK FF) as (HO & g' & T).
      assert (v = u).
      { match goal with A: access _ _ _ _ _ |- _ => pose proof (access_arg _ _ _ _ _ A) as N1 end. unfold names_unit, arg1 in N1. cbn [fst snd] in N1. rewrite ARGS2 in N1. cbn in N1. congruence. }
      subst v. assert (NU: names_unit (rs, m) u) by (unfold names_unit, arg1; cbn [fst snd]; rewrite ARGS; reflexivity).
      assert (AO: adapter_ok base (snd (rs, m)) xt) by (eapply adapter_ok_le; eauto).
      pose proof (tick_with _ _ _ _ _ T NU AO) as T2.
      exists (s1, (fst g', kupd (snd g) u (ncycu xt (snd g u))), pupd p u (pcyc (w_tick r) z xt (p u))). split.
      - eapply h_clock_wait; [exact FF | exact AT | exact NU | assumption | exact AO | exact T2 | reflexivity | exact HO].
      - eapply follow_mem; [exact ST1 | exact PL | exact NR | exact LE | reflexivity]. }
    pose proof ST as ST1. inv ST; try (exfalso; eauto; fail).
    + exfalso. eapply (sd_at_external_nostep D); eauto.
    + same_at D. contradiction.
    + same_at D. assert (b1 = b) by congruence. subst b1. pose proof (same_read _ _ _ NE FS ltac:(eassumption)). subst kk.
      match goal with A: asm_args _ rs2 m2 = _ |- _ => rewrite ARGS2 in A; injection A as <- <- end.
      match goal with A: plat _ = Some bits |- _ => rewrite SHOW in A; injection A as <- end.
      match goal with A: Smallstep.after_external _ s2 _ s' |- _ => rewrite (sd_after_external_determ D _ _ _ _ AF2 A) in LE' end.
      assert (LB: read_label u i st_busy = Busy u) by (unfold read_label; rewrite IX; reflexivity). rewrite LB.
      exists (s1', g, pupd p u (pcyc (w_idle (wire i)) z xt (p u))). rewrite LB in ST1. split.
      * eapply h_busy; [exact AT | reflexivity | eapply (access_read p1 MK_i64); eauto | exact IX | exact FS | exact PC | exact DU | apply SHOW | exact AF].
      * eapply follow_mem; [exact ST1 | exact PL | exact NR | exact LE' | reflexivity].
    + same_at D. assert (b1 = b) by congruence. subst b1. exfalso. eapply read_not_write; eauto.
    + same_at D. assert (b1 = b) by congruence. subst b1. pose proof (same_read _ _ _ NE FS ltac:(eassumption)). subst kk.
      match goal with A: asm_args _ rs2 m2 = _ |- _ => rewrite ARGS2 in A; injection A as <- <- end. contradiction.
  - right. eexists _, E0, (s2', _). split.
    2: { eapply (n_read base designs free asm lib p1 None s2 rs2 m2 s2' p MK_i64 b u i 0 (fun _ _ _ => 0) st_busy); eauto; [exists (kd, f); exact DU | tauto]. }
    intros v X. destruct (busy_is u i st_busy) as [Y|Y]; rewrite Y in X; discriminate X.
Qed.

(** *** The CPU reads or writes a register *)

Lemma names_le q1 q2 u: ask_le q1 q2 -> names_unit q1 u -> names_unit q2 u.
Proof.
  intros [RS ME] N. unfold names_unit, arg1 in *. destruct (read_two MK_i64 (fst q1) (snd q1)) as (x & y & E).
  pose proof (asm_args_lessdef (mmio_read_sig MK_i64) _ _ _ _ ME RS) as X. rewrite E in *. cbn [List.hd] in N. subst x. inv X.
  match goal with X: Val.lessdef (Vint u) _ |- _ => inv X end. reflexivity.
Qed.

Lemma follow_answer n s1 g p b0 q1 r1 s1' u kd f d k d' k':
  prel p b0 -> nrel n (s1, g, p) ->
  Smallstep.at_external L s1 q1 -> catch_up q1 g (d, k) -> R d k -> names_unit q1 u -> dunit_of designs u = Some (kd, f) ->
  holds p k u -> kready (k u) -> gans_asm base designs ans2 se (d, k) q1 r1 (d', k') -> Smallstep.after_external L s1 r1 s1' ->
  exists a, good a n (s1, g, p).
Proof.
  pose proof (Asm.semantics_determinate asm se) as D.
  intros PR NR AT CU REL NU DU HO KRD GA AF. pose proof (some_unit _ _ DU) as NE.
  destruct n as [s2 p2]. pose proof NR as (LE & EP & LAY). cbn [fst snd] in LE, EP. subst p2.
  destruct (cpu_at _ _ _ _ _ AT LE) as ([rs2 m2] & AT2 & QL). pose proof QL as [RS ME]. cbn [fst snd] in RS, ME.
  destruct (prel_unit _ _ _ _ _ PR DU) as (e & e' & EP & EB & PO & KR & PS).
  pose proof (holds_eq designs NREP _ _ _ _ _ _ PR DU HO) as KB. rewrite <- KB in KR, PS, EB.
  assert (RDW: kready (whole (p u))) by (apply KR; exact KRD).
  assert (LAYM: layout base m2). { unfold n_mem in LAY. cbn [fst] in LAY. rewrite (at_mem asm _ _ _ AT2) in LAY. exact LAY. }
  assert (CLK: forall a v t n', nstep a (Clock v) (s2, p) t n' -> nplaced (s2, p) n' ->
             exists h', hstep (Clock v) (s1, g, p) t h' /\ placed base (h_mem asm (s1, g, p)) (h_mem asm h') /\ nrel n' h').
  { intros a v t n' ST PL. destruct (classic (own_clock free)) as [FR|WA]; [eapply follow_clock; eauto|]. inv ST; [contradiction | |].
    2: { match goal with E: _ = Clock _ |- _ => destruct (busy_is u0 i bits) as [X|X]; rewrite X in E; discriminate E end. }
    same_at D. exfalso.
    match goal with A: access _ _ _ _ _ |- _ => pose proof (access_arg _ _ _ _ _ A) as N1 end. unfold names_unit in N1, NU. cbn [fst snd] in N1.
    assert (v = u).
    { pose proof (names_le _ _ _ QL NU) as X. unfold names_unit in X. cbn [fst snd] in X. congruence. }
    subst v. contradiction. }
  assert (NOTCPU: forall a l t n', nstep a l (s2, p) t n' -> (forall v, l <> Clock v) ->
             mmio_asm se (rs2, m2) -> forall Q: Prop, 
             (forall kk b v i z xt bits s', l = read_label v i bits -> t = E0 -> n' = (s', pupd p v (pcyc (w_idle (wire i)) z xt (p v))) ->
                Genv.find_symbol se (mmio_read_ident kk) = Some b -> rs2 Asm.PC = Vptr b Ptrofs.zero ->
                asm_args (mmio_read_sig kk) rs2 m2 = Vint v :: Vint i :: nil ->
                ~ (Int.unsigned i = kreg_index KRstatus /\ kready (whole (p v)) /\ kposted (whole (p v)) <> None) ->
                plat (pcyc (w_idle (wire i)) z xt (p v)) = Some bits ->
                Smallstep.after_external L s2 (asm_ret (mmio_read_sig kk) (decode base kk (prov_at i a) bits) rs2, m2) s' -> Q) ->
             (forall kk b v i vv w z xt s', l = Cpu -> t = E0 -> n' = (s', pupd p v (pcyc (w_write (wire i) w) z xt (p v))) ->
                Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs2 Asm.PC = Vptr b Ptrofs.zero ->
                asm_args (mmio_write_sig kk) rs2 m2 = Vint v :: Vint i :: vv :: nil -> encodes (penc base) vv z -> ix w ->
                Smallstep.after_external L s2 (asm_ret (mmio_write_sig kk) Vundef rs2, m2) s' -> Q) ->
             (forall kk b v i ch src n0 za zd bl o w1 xt1 w2 xt2 m' s', l = Cpu -> t = E0 ->
                n' = (s', pupd p v (pcyc (w_write (kreg_index KRcmd) w2) cmd_resume xt2 (pcyc (w_write (kreg_index KRpc) w1) (Zpos n0) xt1 (p v)))) ->
                Genv.find_symbol se (mmio_read_ident kk) = Some b -> rs2 Asm.PC = Vptr b Ptrofs.zero ->
                asm_args (mmio_read_sig kk) rs2 m2 = Vint v :: Vint i :: nil -> Int.unsigned i = kreg_index KRstatus ->
                kposted (whole (p v)) = Some (ch, src, n0) ->
                kgetu (whole (p v)) (kreg_index KRret) = Some za -> kgetu (whole (p v)) (kreg_index (KRpseudo src)) = Some zd ->
                penc base bl o za -> Mem.valid_pointer m2 bl (Ptrofs.unsigned o) = true ->
                Mem.store ch m2 bl (Ptrofs.unsigned o) (decode_mem base ch a zd) = Some m' -> ix w1 -> ix w2 ->
                Smallstep.after_external L s2 (asm_ret (mmio_read_sig kk) (decode base kk None st_idle) rs2, m') s' -> Q) -> Q).
  { intros a l t n' ST NC MM Q RD WR SR. inv ST; try (exfalso; eapply NC; reflexivity).
    - exfalso. eapply (sd_at_external_nostep D); eauto.
    - same_at D. contradiction.
    - same_at D. eapply RD; eauto.
    - same_at D. eapply WR; eauto.
    - same_at D. eapply SR; eauto. }
  inv GA.
  - (* a read *)
    match goal with A: Genv.find_symbol _ _ = Some b, B: rs _ = Vptr b _ |- _ => rename A into FS; rename B into PC end.
    match goal with A: kanswer _ _ _ _ _ _ _ |- _ => rename A into KA end. match goal with A: ans2 _ _ _ _ _ |- _ => rename A into AN end.
    pose proof (regs_le_ptr _ _ _ _ _ RS PC) as PC2. assert (MM: mmio_asm se (rs2, m2)) by (eapply mmio_asm_read; eauto).
    unfold cview in KA, AN. destruct (read_two kk rs m) as (x & y & ARGS). rewrite ARGS in KA, AN.
    assert (UX: x = Vint u). { destruct (read_args kk rs m) as (l & E). unfold names_unit in NU. cbn [fst snd] in NU. rewrite ARGS, NU in E. congruence. }
    subst x. inversion KA; subst.
    + (* of a register *)
      pose proof (args_ints2 _ _ _ _ _ _ _ RS ME ARGS) as ARGS2.
      match goal with X: dunit_of designs u = Some (?kd1, ?f1) |- _ => tryif constr_eq kd1 kd then fail else (rewrite DU in X; injection X as <- <-) | _ => idtac end.
      destruct (READS _ _ _ _ _ _ _ _ _ _ _ _ DU REL AN) as (TY & ND & BITS).
      destruct (ANSW _ _ _ _ _ _ _ _ _ _ _ DU AN) as (_ & ON & _).
      match goal with A: _ = _ -> kready _ /\ kposted _ = None |- _ => rename A into NOPO end.
      match goal with A: forall z, kgetu _ _ = Some z -> encodes _ _ z |- _ => rename A into ENC end.
      exists (prov_of v).
      assert (SHOW: forall z xt bits, plat (pcyc (w_idle (wire i)) z xt (p u)) = Some bits -> Val.lessdef v (decode base kk (prov_at i (prov_of v)) bits)).
      { intros z xt bits SH. destruct BITS as [->|(w & G)]; [constructor|].
        assert (X: plat (pcyc (w_idle (wire i)) z xt (p u)) = Some w).
        { rewrite KB in G. rewrite KB in KRD. exact (proj1 (proj2 (read_ok designs BOK p b0 u kd f i z xt PR DU)) ON KRD w G). }
        rewrite X in SH. injection SH as <-. unfold prov_at.
        destruct (holds_data i) eqn:HD; [|rewrite <- (ND eq_refl)]; apply decode_correct; auto. }
      assert (RP: forall bits, Val.lessdef v (decode base kk (prov_at i (prov_of v)) bits) ->
                ask_le (asm_ret (mmio_read_sig kk) v rs, m') (asm_ret (mmio_read_sig kk) (decode base kk (prov_at i (prov_of v)) bits) rs2, m2)).
      { intros bits V. split; [|exact ME]. cbn [fst]. apply asm_ret_le; [exact V | exact RS]. }
      split.
      * intros l t n' ST PL. destruct (classic (exists v, l = Clock v)) as [(w & ->)|NC]; [eauto|].
        apply (NOTCPU _ _ _ _ ST (fun w E => NC (ex_intro _ w E)) MM).
        -- intros kk2 b2 v2 i2 z xt bits s' -> -> -> FS2 PCB AR2 NP SH AF2. assert (b2 = b) by congruence. subst b2.
           pose proof (same_read _ _ _ NE FS FS2). subst kk2. rewrite ARGS2 in AR2. injection AR2 as <- <-.
           destruct (cpu_after _ _ _ _ _ _ _ AF LE (RP bits (SHOW _ _ _ SH))) as (z2 & Z2 & LZ). rewrite (sd_after_external_determ D _ _ _ _ Z2 AF2) in LZ.
           assert (LB: read_label u i bits = Cpu).
           { unfold read_label. destruct (Z.eqb_spec (Int.unsigned i) (kreg_index KRstatus)) as [IX|]; [|reflexivity]. destruct (Z.eqb_spec bits st_busy) as [->|]; [|reflexivity].
             exfalso. destruct (ctl_get _ _ _ KRstatus PO eq_refl eq_refl) as (w & W1 & _).
             assert (W2: kgetu (b0 u) (kreg_index KRstatus) = Some w) by (rewrite <- KB, EB; exact W1).
             rewrite KB in KRD. pose proof (proj1 (proj2 (read_ok designs BOK p b0 u kd f i z xt PR DU)) ON KRD w) as X. rewrite IX in X.
             specialize (X W2). rewrite X in SH. destruct KRD as [NB _]. congruence. }
           rewrite LB in *.
           exists (s1', (d', k'), pupd p u (pcyc (w_idle (wire i)) z xt (p u))). split.
           ++ eapply h_read; [exact AT | eapply (access_read p1 kk); eauto | exact CU | exact HO | | reflexivity | | exact AF].
              ** eapply gans_asm_read; eauto; unfold cview; rewrite ARGS; eassumption.
              ** intros w G. rewrite KB in G, KRD. exact (proj1 (proj2 (read_ok designs BOK p b0 u kd f i z xt PR DU)) ON KRD w G).
           ++ eapply follow_mem; [exact ST | exact PL | exact NR | exact LZ | reflexivity].
        -- intros. exfalso. assert (b1 = b) by congruence. subst b1. eapply read_not_write; eauto.
        -- intros kk2 b2 v2 i2 ch src n0 za zd bl o w1 xt1 w2 xt2 m3 s' _ _ _ FS2 PCB AR2 IX PO2. exfalso. assert (b2 = b) by congruence. subst b2.
           pose proof (same_read _ _ _ NE FS FS2). subst kk2. rewrite ARGS2 in AR2. injection AR2 as <- <-.
           rewrite PS in PO2. destruct (NOPO IX) as [_ X]. congruence.
      * right. destruct (PR _ _ _ DU) as (ex & ex' & PX & BX & POX).
        destruct (read_ok designs BOK p b0 u kd f i 0 (fun _ _ _ => 0) PR DU) as (PR2 & _).
        destruct (PR2 _ _ _ DU) as (ey & ey' & PY & _ & POY). destruct (port_shows _ _ _ POY) as (bits & SH). rewrite <- PY in SH.
        unfold pupd in SH. destruct (Int.eq_dec u u); [|congruence].
        destruct (cpu_after _ _ _ _ _ _ _ AF LE (RP bits (SHOW _ _ _ SH))) as (z2 & Z2 & _).
        eexists _, E0, (z2, _). split.
        2: { eapply (n_read base designs free asm lib p1 (prov_of v) s2 rs2 m2 z2 p kk b u i 0 (fun _ _ _ => 0) bits); eauto; [exists (kd, f); exact DU|].
             intros (IX & _ & X). apply X. rewrite PS. exact (proj2 (NOPO IX)). }
        intros w X. destruct (busy_is u i bits) as [Y|Y]; rewrite Y in X; discriminate X.
    + (* of the status, and the adapter stores *)
      pose proof (args_ints2 _ _ _ _ _ _ _ RS ME ARGS) as ARGS2.
      match goal with X: dunit_of designs u = Some (?kd1, ?f1) |- _ => tryif constr_eq kd1 kd then fail else (rewrite DU in X; injection X as <- <-) | _ => idtac end.
      destruct (READS _ _ _ _ _ _ _ _ _ _ _ _ DU REL AN) as (TY & ND & _).
      match goal with A: Int.unsigned i = _ |- _ => rename A into IX end. match goal with A: kposted _ = Some _ |- _ => rename A into PO1 end.
      match goal with A: Mem.storev ?c0 ?m0 ?va0 ?vd0 = Some _ |- _ => rename A into ST1; rename va0 into va; rename vd0 into vd end.
      destruct (STORES _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DU REL AN IX PO1) as (EX & EV & (za & G1) & (zd & G2)).
      match goal with A: forall z, kgetu _ (kreg_index KRret) = Some z -> _ |- _ => pose proof (A _ G1) as EA end.
      match goal with A: forall z, kgetu _ (kreg_index (KRpseudo _)) = Some z -> _ |- _ => pose proof (A _ G2) as ED end.
      assert (W: forall idx z, kgetu (k u) idx = Some z -> kgetu (whole (p u)) idx = Some z).
      { intros idx z G. rewrite EB in G. rewrite EP. exact (whole_get _ _ _ _ _ PO G). }
      pose proof (W _ _ G1) as G1'. pose proof (W _ _ G2) as G2'. rewrite <- PS in PO1.
      exists (prov_of vd). destruct va as [| | | | |bl o]; try discriminate ST1. apply Mem.storev_store in ST1. cbn [encodes] in EA.
      assert (VP: Mem.valid_pointer m2 bl (Ptrofs.unsigned o) = true).
      { eapply Mem.valid_pointer_extends; [exact ME|]. apply Mem.valid_pointer_nonempty_perm.
        pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ ST1) as [RP _]. eapply Mem.perm_implies; [apply RP; destruct ch; cbn; lia | constructor]. }
      destruct (decode_mem_store base ch vd zd _ _ _ _ _ EX ED ME ST1) as (m3 & ST2 & ME2).
      assert (V: Val.lessdef v (decode base kk None st_idle)).
      { rewrite <- (ND (status_no_data _ IX)). apply decode_correct; assumption. }
      assert (RP: ask_le (asm_ret (mmio_read_sig kk) v rs, m') (asm_ret (mmio_read_sig kk) (decode base kk None st_idle) rs2, m3)).
      { split; [cbn [fst]; apply asm_ret_le; assumption | exact ME2]. }
      destruct (cpu_after _ _ _ _ _ _ _ AF LE RP) as (z2 & Z2 & LZ).
      split.
      * intros l t n' ST PL. destruct (classic (exists v, l = Clock v)) as [(w & ->)|NC]; [eauto|].
        apply (NOTCPU _ _ _ _ ST (fun w E => NC (ex_intro _ w E)) MM).
        -- intros kk2 b2 v2 i2 z xt bits s' _ _ _ FS2 PCB AR2 NP _ _. exfalso. assert (b2 = b) by congruence. subst b2.
           pose proof (same_read _ _ _ NE FS FS2). subst kk2. rewrite ARGS2 in AR2. injection AR2 as <- <-.
           apply NP. split; [exact IX|]. split; [exact RDW|]. congruence.
        -- intros. exfalso. assert (b1 = b) by congruence. subst b1. eapply read_not_write; eauto.
        -- intros kk2 b2 v2 i2 ch2 src2 n0 za2 zd2 bl2 o2 w1 xt1 w2 xt2 m4 s' -> -> -> FS2 PCB AR2 _ PO2 Y1 Y2 PE VP2 ST3 I1 I2 AF2.
           assert (b2 = b) by congruence. subst b2. pose proof (same_read _ _ _ NE FS FS2). subst kk2. rewrite ARGS2 in AR2. injection AR2 as <- <-.
           rewrite PO1 in PO2. injection PO2 as <- <- <-. rewrite G1' in Y1. injection Y1 as <-. rewrite G2' in Y2. injection Y2 as <-.
           assert (BO: bl2 = bl /\ o2 = o).
           { pose proof (layout_realizes _ _ LAYM) as REAL.
             assert (WV: forall b o, Mem.valid_pointer m2 b (Ptrofs.unsigned o) = true -> Mem.weak_valid_pointer m2 b (Ptrofs.unsigned o) = true)
               by (intros ? ? X; unfold Mem.weak_valid_pointer; rewrite X; reflexivity).
             destruct (weak_points base m2 bl o za REAL EA (WV _ _ VP)) as (A1 & _ & O1).
             destruct (weak_points base m2 bl2 o2 za REAL PE (WV _ _ VP2)) as (A2 & _ & O2).
             pose proof (points_unique _ _ _ _ _ REAL (A2 VP2) (A1 VP)) as BB. split; [exact BB|]. subst bl2.
             rewrite <- (Ptrofs.repr_unsigned o2), <- (Ptrofs.repr_unsigned o). congruence. }
           destruct BO as [-> ->]. rewrite ST2 in ST3. injection ST3 as <-.
           rewrite (sd_after_external_determ D _ _ _ _ Z2 AF2) in LZ.
           match goal with |- exists h', hstep Cpu _ E0 h' /\ _ /\ nrel (?s0, ?pp) h' => eexists (s1', (d', _), pp) end. split.
           ++ eapply h_store; [exact AT | eapply (access_read p1 kk); eauto | exact IX | exact CU | exact HO | rewrite <- PS; exact PO1 |
                               | reflexivity | reflexivity | exact I1 | exact I2 | exact AF].
              eapply gans_asm_read; eauto; unfold cview; rewrite ARGS; eassumption.
           ++ eapply follow_mem; [exact ST | exact PL | exact NR | exact LZ | reflexivity].
      * right. eexists Cpu, E0, (z2, _). split; [discriminate|].
        eapply (n_store base designs free asm lib p1 (prov_of vd) s2 rs2 m2 m3 z2 p kk b u i) with (w1 := 0) (w2 := 0) (xt1 := fun _ _ _ => 0) (xt2 := fun _ _ _ => 0);
          eauto; [exists (kd, f); exact DU | unfold ix; lia | unfold ix; lia].
  - (* a write *)
    match goal with A: Genv.find_symbol _ _ = Some b, B: rs _ = Vptr b _ |- _ => rename A into FS; rename B into PC end.
    match goal with A: kanswer _ _ _ _ _ _ _ |- _ => rename A into KA end. match goal with A: ans2 _ _ _ _ _ |- _ => rename A into AN end.
    pose proof (regs_le_ptr _ _ _ _ _ RS PC) as PC2. assert (MM: mmio_asm se (rs2, m2)) by (eapply mmio_asm_write; eauto).
    unfold cview in KA, AN. destruct (write_three kk rs m) as (x & y & vw & ARGS). rewrite ARGS in KA, AN.
    assert (UX: x = Vint u). { destruct (write_args kk rs m) as (l & E). unfold names_unit in NU. cbn [fst snd] in NU. rewrite ARGS, NU in E. congruence. }
    subst x. inversion KA; subst.
    match goal with X: dunit_of designs u = Some (?kd1, ?f1) |- _ => tryif constr_eq kd1 kd then fail else (rewrite DU in X; injection X as <- <-) | _ => idtac end.
    destruct (ANSW _ _ _ _ _ _ _ _ _ _ _ DU AN) as (_ & ON & SM). specialize (SM ltac:(discriminate)).
    destruct (args_ints3 _ _ _ _ _ _ _ _ RS ME ARGS) as (vw2 & ARGS2 & VL).
    assert (RP: ask_le (asm_ret (mmio_write_sig kk) Vundef rs, m') (asm_ret (mmio_write_sig kk) Vundef rs2, m2)).
    { split; [cbn [fst]; apply asm_ret_le; [constructor | exact RS] | exact ME]. }
    destruct (cpu_after _ _ _ _ _ _ _ AF LE RP) as (z2 & Z2 & LZ).
    exists None. split.
    + intros l t n' ST PL. destruct (classic (exists v, l = Clock v)) as [(w & ->)|NC]; [eauto|].
      apply (NOTCPU _ _ _ _ ST (fun w E => NC (ex_intro _ w E)) MM).
      * intros. exfalso. assert (b1 = b) by congruence. subst b1. eapply read_not_write; eauto.
      * intros kk2 b2 v2 i2 vv w z1 xt s' -> -> -> FS2 PCB AR2 EN IW AF2. assert (b2 = b) by congruence. subst b2.
        pose proof (same_write _ _ _ NE FS FS2). subst kk2. rewrite ARGS2 in AR2. injection AR2 as <- <- <-.
        rewrite (sd_after_external_determ D _ _ _ _ Z2 AF2) in LZ.
        assert (EN1: encodes (penc base) vw z1) by (inv VL; [exact EN | exact Logic.I]).
        exists (s1', (d', kupd k u (kputu (k u) (Int.unsigned i) z1)), pupd p u (pcyc (w_write (wire i) w) z1 xt (p u))). split.
        -- eapply h_write; [exact AT | eapply (access_write p1 kk); eauto | exact EN1 | exact CU | exact HO | | reflexivity | exact SM | exact IW | exact AF].
           eapply gans_asm_write; eauto; unfold cview; rewrite ARGS; [eapply kanswer_write; eauto | eassumption].
        -- eapply follow_mem; [exact ST | exact PL | exact NR | exact LZ | reflexivity].
      * intros. exfalso. assert (b1 = b) by congruence. subst b1. eapply read_not_write; eauto.
    + right. eexists Cpu, E0, (z2, _). split; [discriminate|].
      eapply (n_write base designs free asm lib p1 None s2 rs2 m2 z2 p kk b u i vw2 0 (bits_of base vw2) (fun _ _ _ => 0)); eauto;
        [exists (kd, f); exact DU | apply bits_of_enc | unfold ix; lia].
Qed.

(** *** What the provenance is for *)

(** In [UrsaMain.hardware] and [UrsaCircuitsWhole], too, what a read gives
    the CPU is the decoder's: the recorded value adds a provenance to the
    bits of a data register, and nothing else.  Or it is undefined, and the
    decoder's is as good. *)
Theorem answer_decoded d k rs m r d' k' kk b:
  R d k -> gans_asm base designs ans2 se (d, k) (rs, m) r (d', k') ->
  Genv.find_symbol se (mmio_read_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
  exists u i v m', asm_args (mmio_read_sig kk) rs m = Vint u :: Vint i :: nil /\ r = (asm_ret (mmio_read_sig kk) v rs, m') /\
    (v = Vundef \/ exists bits, kgetu (k u) (Int.unsigned i) = Some bits /\ v = decode base kk (prov_at i (prov_of v)) bits).
Proof.
  intros REL GA FS PC. inv GA; match goal with P: rs Asm.PC = Vptr ?b1 _ |- _ => assert (b1 = b) by congruence; subst b1 end.
  - match goal with A: kanswer _ _ _ _ _ _ _ |- _ => rename A into KA end. match goal with A: ans2 _ _ _ _ _ |- _ => rename A into AN end.
    unfold cview in KA, AN. destruct (read_two kk0 rs m) as (x & y & ARGS). rewrite ARGS in KA, AN.
    assert (KK: exists u i kd f, x = Vint u /\ y = Vint i /\ dunit_of designs u = Some (kd, f) /\
              (forall z, kgetu (k u) (Int.unsigned i) = Some z -> encodes (penc base) v z)).
    { inversion KA; subst; do 4 eexists; (split; [reflexivity|]); (split; [reflexivity|]); (split; [eassumption|]); [assumption|].
      match goal with I: Int.unsigned _ = kreg_index KRstatus |- _ => rewrite I end. assumption. }
    destruct KK as (u & i & kd & f & -> & -> & DU & ENC).
    match goal with F: Genv.find_symbol _ (mmio_read_ident kk0) = _ |- _ => pose proof (same_read _ _ _ (some_unit _ _ DU) F FS) end. subst kk0.
    destruct (READS _ _ _ _ _ _ _ _ _ _ _ _ DU REL AN) as (TY & ND & BITS).
    exists u, i, v, m'. split; [exact ARGS|]. split; [reflexivity|]. destruct BITS as [V|(z & G)]; [left; exact V|].
    assert (X: Val.lessdef v (decode base kk (prov_at i (prov_of v)) z)).
    { unfold prov_at. destruct (holds_data i) eqn:HD; [|rewrite <- (ND eq_refl)]; apply decode_correct; auto. }
    inversion X as [w E1 E2|w E1 E2]; [right; exists z; split; [exact G | congruence] | left; reflexivity].
  - exfalso. match goal with A: kanswer _ _ _ _ _ _ _ |- _ => rename A into KA end. unfold cview in KA. destruct (write_three kk0 rs m) as (x & y & w & ARGS). rewrite ARGS in KA.
    inversion KA; subst. match goal with DU: dunit_of _ _ = Some _ |- _ => eapply (read_not_write _ _ _ (some_unit _ _ DU)); eauto end.
Qed.

(** *** Any step *)

Theorem follow n s1 g p b: prel p b -> nrel n (s1, g, p) -> moves s1 g p -> exists a, good a n (s1, g, p).
Proof.
  intros PR NR MV. destruct MV.
  - exists None. apply follow_cpu; [exact NR|]. left. eauto.
  - exists None. apply follow_cpu; [exact NR|]. right. left. eauto.
  - exists None. apply follow_cpu; [exact NR|]. right. right. exists q, t, r, s'. auto.
  - exists None. eapply follow_busy; eauto.
  - eapply follow_answer; eauto.
Qed.

(** If this is the end here, it is there. *)
Lemma follow_end n s1 g p i: nrel n (s1, g, p) -> moves s1 g p -> nfinal asm p1 n i -> Closed.final_state hardware (s1, g, p) i.
Proof.
  pose proof (Asm.semantics_determinate asm se) as D. intros (LE & _ & _) MV (r2 & FI & F). destruct n as [s2 p2]. cbn [fst snd] in *.
  assert (NOAT: forall q, Smallstep.at_external L s1 q -> False).
  { intros q AT. destruct (cpu_at _ _ _ _ _ AT LE) as (q2 & AT2 & _). exact (sd_final_noext D _ _ _ F AT2). }
  destruct MV as [r j F1 FJ | t s' ST | | |]; try (exfalso; eapply NOAT; eauto; fail).
  - destruct (cpu_final _ _ _ _ _ F1 LE) as (r3 & F3 & RL). pose proof (sd_final_determ D _ _ _ F3 F). subst r3.
    pose proof (finish_le _ _ _ RL FJ) as [_ B]. destruct FI as [_ A]. assert (i = j) by congruence. subst j. exists r. auto.
  - exfalso. destruct (cpu_step _ _ _ _ _ _ ST LE) as (x & X & _). exact (sd_final_nostep D _ _ F _ _ X).
Qed.

(** *** The strategy of a run of the hardware *)

Variable HINV: hstate -> Prop.
Hypothesis HV_init: forall h, Closed.initial_state hardware h -> HINV h.
Hypothesis HV_step: forall l h t h', HINV h -> hstep l h t h' -> placed base (h_mem asm h) (h_mem asm h') -> HINV h'.
Hypothesis HV_ports: forall h, HINV h -> exists b, prel (snd h) b.
Hypothesis HV_moves: forall h, HINV h -> moves (fst (fst h)) (snd (fst h)) (snd h).

Definition choose {A: Type} (Q: A -> Prop) : option A :=
  match excluded_middle_informative (exists x, Q x) with
  | left E => Some (proj1_sig (constructive_indefinite_description _ E))
  | right _ => None
  end.

Lemma choose_some {A: Type} (Q: A -> Prop): (exists x, Q x) -> exists x, choose Q = Some x /\ Q x.
Proof.
  intros E. unfold choose. destruct (excluded_middle_informative _) as [E'|N]; [|contradiction].
  eexists. split; [reflexivity|]. exact (proj2_sig (constructive_indefinite_description _ E')).
Qed.

(** The run of the hardware that a history stands for. *)
Fixpoint behind (h: hist asm) : option hstate :=
  match h with
  | Start _ n => choose (fun k => Closed.initial_state hardware k /\ nrel n k /\ HINV k)
  | Then _ h l t n =>
      match behind h with
      | Some k => choose (fun k' => hstep l k t k' /\ placed base (h_mem asm k) (h_mem asm k') /\ nrel n k' /\ HINV k')
      | None => None
      end
  end.

Definition from_hardware : strategy asm := fun h =>
  match behind h with
  | Some k => match choose (fun a => good a (now asm h) k) with Some a => a | None => None end
  | None => None
  end.

Definition stands (h: hist asm) (k: hstate) : Prop := behind h = Some k /\ nrel (now asm h) k /\ HINV k.

Notation WS := (words base designs free asm lib p1 from_hardware).
Notation wstep := (wstep base designs free asm lib p1 from_hardware).

Lemma stands_good h k: stands h k -> good (from_hardware h) (now asm h) k.
Proof.
  intros (B & NR & HI). unfold from_hardware. rewrite B. destruct k as [[s1 g] p]. destruct (HV_ports _ HI) as (b & PR).
  destruct (choose_some (fun a => good a (now asm h) (s1, g, p)) (follow _ _ _ _ _ PR NR (HV_moves _ HI))) as (a & -> & G). exact G.
Qed.

Lemma cpu_le_refl s: cpu_le asm s s.
Proof. destruct s as [nb [rs m l]]. constructor; [intros r; constructor | apply Mem.extends_refl]. Qed.

Lemma stands_init h: Closed.initial_state WS h -> exists k, Closed.initial_state hardware k /\ stands h k.
Proof.
  intros (n & -> & (q & Q & I) & LAY & PS). destruct n as [s p]. cbn [fst snd] in *.
  assert (IH: Closed.initial_state hardware (s, ((fun _ => vreset), kdev0 designs), p)).
  { split; [|exact PS]. split; [|exact LAY]. exists (q, ((fun _ => vreset), kdev0 designs)).
    split; [split; [exact Q | split; [reflexivity | apply kdev0_init]]|]. split; [exact I | split; reflexivity]. }
  destruct (choose_some (fun k => Closed.initial_state hardware k /\ nrel (s, p) k /\ HINV k)) as (k & C & IK & NR & HI).
  { eexists. split; [exact IH|]. split; [|exact (HV_init _ IH)]. split; [apply cpu_le_refl | split; [reflexivity | exact LAY]]. }
  exists k. split; [exact IK|]. split; [exact C | split; [exact NR | exact HI]].
Qed.

Lemma stands_step l h t h' k: stands h k -> wstep l h t h' -> exists k', hstep l k t k' /\ placed base (h_mem asm k) (h_mem asm k') /\ stands h' k'.
Proof.
  intros ST X. pose proof (stands_good _ _ ST) as [G _]. inv X.
  destruct (G _ _ _ ltac:(eassumption) ltac:(eassumption)) as (k1 & S1 & P1 & N1). destruct ST as (B & NR & HI).
  destruct (choose_some (fun k' => hstep l k t k' /\ placed base (h_mem asm k) (h_mem asm k') /\ nrel n k' /\ HINV k')) as (k' & C & S2 & P2 & N2 & I2); [eauto 7|].
  exists k'. split; [exact S2|]. split; [exact P2|]. split; [|split; [exact N2 | exact I2]]. cbn [behind]. rewrite B. exact C.
Qed.

Theorem stands_run h0 t h k0: star (Closed.step WS) tt h0 t h -> stands h0 k0 -> exists k, star (Closed.step hardware) tt k0 t k /\ stands h k.
Proof.
  intros R. revert k0. induction R as [h|h1 t1 h2 t2 h3 t (l & S1) _ IH E]; intros k0 ST; [exists k0; split; [apply star_refl | exact ST]|].
  destruct (stands_step _ _ _ _ _ ST S1) as (k1 & X1 & P1 & ST1). destruct (IH _ ST1) as (k2 & R2 & ST2).
  exists k2. split; [eapply star_step; [split; [exists l; exact X1 | exact P1] | exact R2 | exact E] | exact ST2].
Qed.

(** An infinite run. *)
Theorem stands_forever (y: nat -> hist asm) (tr: nat -> trace) (lb: nat -> label):
  Closed.initial_state WS (y O) -> (forall i, wstep (lb i) (y i) (tr i) (y (Datatypes.S i))) ->
  exists x: nat -> hstate, Closed.initial_state hardware (x O) /\
    forall i, hstep (lb i) (x i) (tr i) (x (Datatypes.S i)) /\ placed base (h_mem asm (x i)) (h_mem asm (x (Datatypes.S i))).
Proof.
  intros I ST. destruct (stands_init _ I) as (k0 & IK & S0).
  assert (ALL: forall i, exists k, stands (y i) k).
  { induction i as [|i (k & S1)]; [eauto|]. destruct (stands_step _ _ _ _ _ S1 (ST i)) as (k' & _ & _ & S2). eauto. }
  exists (fun i => match behind (y i) with Some k => k | None => k0 end). split.
  - destruct S0 as (B & _). rewrite B. exact IK.
  - intros i. destruct (ALL i) as (k & S1). destruct (stands_step _ _ _ _ _ S1 (ST i)) as (k' & X & P & S2).
    destruct S1 as (B1 & _). destruct S2 as (B2 & _). rewrite B1, B2. auto.
Qed.

(** It can go on. *)
Lemma stands_on h k: stands h k -> (exists i, Closed.final_state WS h i) \/ cpu_can base designs free asm lib p1 (from_hardware h) (now asm h) \/
  no_space base designs free asm lib p1 (from_hardware h) (now asm h).
Proof.
  intros ST. destruct (stands_good _ _ ST) as [_ [F|(l & t & n' & NC & X)]]; [left; exact F | right].
  destruct (classic (cpu_can base designs free asm lib p1 (from_hardware h) (now asm h))) as [C|N]; [left; exact C | right].
  split; [exists l, t, n'; auto|]. intros l1 t1 n1 NC1 X1 PL. apply N. exists l1, t1, n1. auto.
Qed.

Lemma stands_end h k i: stands h k -> Closed.final_state WS h i -> Closed.final_state hardware k i.
Proof. intros (_ & NR & HI) F. destruct k as [[s1 g] p]. eapply follow_end; [exact NR | exact (HV_moves _ HI) | exact F]. Qed.

End FOLLOW.

(** ** The two kinds of units *)

Section UNITS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Notation R := (kdev_rel base designs).

(** A register that the function uses is in the unit. *)
Lemma reg_there d k u kd f r: R d k -> dunit_of designs u = Some (kd, f) -> (forall p, In p (used_regs f) -> In p (kd_regs kd)) ->
  In r (used_regs f) -> exists z, kgetu (k u) (kreg_index (KRpseudo r)) = Some z.
Proof.
  intros REL D SUB IN. destruct (REL _ _ _ D) as (e & st & KU & _ & KR). rewrite KU. unfold kgetu. cbn [projT1 projT2].
  exists (st (KRpseudo r)). apply kget_ctl; [exact KR | |].
  - cbn. apply existsb_exists. exists r. split; [exact (SUB _ IN) | apply Pos.eqb_refl].
  - unfold kreg_of_idx. cbn [kreg_index]. repeat (match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end).
    destruct (Z_lt_dec _ _); [|lia]. do 2 f_equal. lia.
Qed.

Lemma ret_there d k u kd f: R d k -> dunit_of designs u = Some (kd, f) -> exists z, kgetu (k u) (kreg_index KRret) = Some z.
Proof.
  intros REL D. destruct (REL _ _ _ D) as (e & st & KU & _ & KR). rewrite KU. eexists. exact (kget_ctl kd st e KRret KR eq_refl eq_refl).
Qed.

(** What a read answers, if it is the register's value ([vread]). *)
Lemma reads_there d k u i kd f kk v: dunit_of designs u = Some (kd, f) -> R d k -> (forall p, In p (used_regs f) -> In p (kd_regs kd)) ->
  has_idx f (Int.unsigned i) \/ Int.unsigned i = kreg_index KRstatus -> v = typed_as (mmio_read_sig kk) (vread (d u) (Int.unsigned i)) ->
  Val.has_type v (proj_xtype (xtype_of_kind kk)) /\ (holds_data i = false -> prov_of v = None) /\
  (v = Vundef \/ exists z, kgetu (k u) (Int.unsigned i) = Some z).
Proof.
  intros D REL SUB HI ->. split; [exact (Val.ensure_has_type _ _)|]. pose proof (Int.unsigned_range i) as RG. split.
  - intros HD. unfold holds_data in HD. apply orb_false_iff in HD. destruct HD as [H1 H2]. apply Z.eqb_neq in H1. apply Z.ltb_ge in H2.
    destruct (typed_as_or (mmio_read_sig kk) (vread (d u) (Int.unsigned i))) as [T|T]; rewrite T; [|reflexivity]. unfold vread.
    destruct (zeq _ _); [reflexivity|]. destruct (zeq _ _); [reflexivity|]. destruct (zeq _ _); [contradiction|]. destruct (zeq _ _); [reflexivity|].
    destruct (zlt _ _); [lia | reflexivity].
  - destruct (REL _ _ _ D) as (e & st & KU & _ & KR).
    assert (CTL: forall r, kd_mapped kd r = true -> kreg_of_idx (kreg_index r) = Some r -> Int.unsigned i = kreg_index r -> exists z, kgetu (k u) (Int.unsigned i) = Some z).
    { intros r M K E. rewrite KU, E. eexists. exact (kget_ctl kd st e r KR M K). }
    destruct (zlt 16 (Int.unsigned i)) as [HIGH|LOW].
    + right. destruct HI as [HI|E]; [|rewrite E in HIGH; cbn in HIGH; lia].
      destruct (reg_there d k u kd f _ REL D SUB (HI HIGH)) as (z & G). exists z. rewrite <- G. f_equal. cbn [kreg_index]. lia.
    + unfold vread. destruct (zeq _ _) as [E|]; [right; eapply (CTL KRstatus); auto|]. destruct (zeq _ _) as [E|]; [right; eapply (CTL KRpc); auto|].
      destruct (zeq _ _) as [E|]; [right; eapply (CTL KRret); auto|]. destruct (zeq _ _) as [E|]; [right; eapply (CTL KRcmd); auto|].
      destruct (zlt _ _); [lia|]. left. destruct (typed_as_or (mmio_read_sig kk) Vundef) as [T|T]; exact T.
Qed.

(** *** Default units *)

Hypothesis OK: designs_ok designs.

Lemma default_reads se0 d k u i kd f b kk m v m' d': dunit_of designs u = Some (kd, f) -> R d k ->
  vanswer (units_of designs) se0 d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
  Val.has_type v (proj_xtype (xtype_of_kind kk)) /\ (holds_data i = false -> prov_of v = None) /\
  (v = Vundef \/ exists z, kgetu (k u) (Int.unsigned i) = Some z).
Proof.
  intros D REL A. inv A. match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as <- end.
  eapply reads_there; eauto. intros p IN. destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. rewrite KD. exact IN.
Qed.

End UNITS.

(** *** Units of [-fhw-fast] *)

Section FASTUNITS.

Variable base: Values.block -> Z.
Variable opts: HWFast.options.
Variable designs: list (kdesign * RTL.function).
Hypothesis OKF: UrsaFastLift.designs_ok_fast opts designs.
(** No store of a register without a type ([fast_exact]). *)
Hypothesis EXACT: forall kd f, In (kd, f) designs -> forall n ch a args src s, f.(fn_code)!n = Some (Istore ch a args src s) -> exact_chunk ch.
Notation R := (kdev_rel base designs).

Lemma fast_regs kd f: In (kd, f) designs -> forall p, In p (used_regs f) -> In p (kd_regs kd).
Proof. intros IN p U. destruct (OKF _ _ IN) as (KD & _). rewrite KD. cbn [kd_regs HWFast.transl_function]. apply in_or_app. left. exact U. Qed.

Lemma fast_reads se0 d k u i kd f b kk m v m' d': dunit_of designs u = Some (kd, f) -> R d k ->
  UrsaFastLift.vanswer_f opts (units_of designs) false se0 d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
  Val.has_type v (proj_xtype (xtype_of_kind kk)) /\ (holds_data i = false -> prov_of v = None) /\
  (v = Vundef \/ exists z, kgetu (k u) (Int.unsigned i) = Some z).
Proof.
  intros D REL A. inv A; match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as <- end;
    (eapply reads_there; [exact D | exact REL | exact (fast_regs _ _ (dunit_of_in _ _ _ _ D)) | auto | reflexivity]).
Qed.

Lemma fast_stores se0 d k u i kd f b kk m v m' d' ch src n: dunit_of designs u = Some (kd, f) -> R d k ->
  UrsaFastLift.vanswer_f opts (units_of designs) false se0 d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
  Int.unsigned i = kreg_index KRstatus -> kposted (k u) = Some (ch, src, n) ->
  exact_chunk ch /\ encodes (penc base) v st_idle /\
  (exists z, kgetu (k u) (kreg_index KRret) = Some z) /\ (exists z, kgetu (k u) (kreg_index (KRpseudo src)) = Some z).
Proof.
  intros D REL A IX PO. pose proof (dunit_of_in _ _ _ _ D) as IN. destruct (OKF _ _ IN) as (KD & _).
  assert (XP: UrsaFastLift.xposted opts f (d u) = Some (ch, src, n)).
  { destruct (REL _ _ _ D) as (e & st & KU & E & KR). rewrite KU in PO. exact (eq_trans (eq_sym (UrsaFastLift.kposted_iff base opts kd f _ st e KD E KR)) PO). }
  assert (V: v = typed_as (mmio_read_sig kk) (vread (d u) (Int.unsigned i))) by (inv A; reflexivity).
  unfold UrsaFastLift.xposted in XP. destruct (zeq _ _) as [SI|]; [|discriminate]. destruct (f.(fn_code)!(vu_pc (d u))) as [i0|] eqn:C; [|discriminate].
  unfold UrsaFastLift.xinfo in XP. destruct (HWFast.xstore opts i0) as [[[[[[ch0 a] args] src0] s0] ea]|] eqn:X; [|discriminate]. injection XP as -> -> ->.
  destruct (UrsaXtick.xstore_inv _ _ _ _ _ _ _ _ X) as (-> & _).
  split; [eapply EXACT; eauto|]. split; [|split; [eapply ret_there; eauto | eapply reg_there; eauto using fast_regs; eapply used_uses; [exact C | left; reflexivity]]].
  rewrite V, IX. unfold vread. cbn [kreg_index]. rewrite zeq_true, SI. apply typed_as_encodes. reflexivity.
Qed.

End FASTUNITS.

(** The stub moves every register by its type, which is exact, so no store
    is of fragments. *)
Lemma exact_stores f env n ch a args src s:
  RTLtyping.type_function f = OK env -> types_exact f env = true -> f.(fn_code)!n = Some (Istore ch a args src s) -> exact_chunk ch.
Proof.
  intros TY TE C. apply RTLtyping.type_function_correct in TY. pose proof (RTLtyping.wt_instrs _ _ TY _ _ C) as W. inv W.
  assert (EX: typ_exact (env src) = true).
  { eapply types_exact_reg; [exact TE|]. eapply max_reg_function_use; [exact C | left; reflexivity]. }
  match goal with W: env src = _ |- _ => rewrite W in EX end. destruct ch; try exact Logic.I; discriminate EX.
Qed.

Lemma split_def_exact opts d d' ds kd f: split_def_fast opts d = OK (d', ds) -> In (kd, f) ds ->
  exists env, RTLtyping.type_function f = OK env /\ types_exact f env = true.
Proof.
  destruct d as [id [[fd|ef]|v]]; unfold split_def_fast.
  2, 3: intros S IN; injection S; intros E1 E2; subst ds; contradiction.
  destruct (is_hardware_function id).
  2: intros S IN; injection S; intros E1 E2; subst ds; contradiction.
  destruct (HWFast.fast_check opts fd) eqn:CK.
  2: intros S; discriminate.
  change (negb true) with false. cbv iota.
  destruct (transl_stub_pro id fd (HWFast.transl_function opts id fd) (fst (HWFast.prologue_of fd))) as [stub|msg] eqn:TS.
  2: intros S; discriminate.
  intros S IN. injection S; intros E1 E2; subst ds.
  destruct IN as [E|F]; [|contradiction]. injection E; intros E3 E4; subst kd f.
  destruct (UrsaStubspecPro.transl_stub_pro_shape _ _ _ _ _ TS) as (env & live & TY & TE & _). eauto.
Qed.

Lemma fast_exact opts p tp designs: ursa_split_fast opts p = OK (tp, designs) ->
  forall kd f, In (kd, f) designs -> forall n ch a args src s, f.(fn_code)!n = Some (Istore ch a args src s) -> exact_chunk ch.
Proof.
  unfold ursa_split_fast. intros H.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  apply mmap_inversion in M.
  assert (D: designs = List.concat (List.map snd l)).
  { destruct (List.concat (List.map snd l)).
    - injection H; intros E1 E2; auto.
    - destruct (negb (mmio_decls_ok p)); [discriminate|].
      destruct (negb (uids_distinct _)); [discriminate|]. injection H; intros E1 E2; auto. }
  subst designs. clear H. intros kd f IN n ch a args src s C.
  assert (ALL: exists env, RTLtyping.type_function f = OK env /\ types_exact f env = true).
  { apply in_concat in IN. destruct IN as (ds & IN1 & IN2).
    apply list_in_map_inv in IN1. destruct IN1 as ([d' ds'] & E & IN1). cbn in E; subst ds'.
    induction M as [|d0 b0 l1 l2 S0 M IH].
    - contradiction.
    - destruct IN1 as [E|IN1]; auto. first [rewrite <- E in S0 | rewrite E in S0]; eapply split_def_exact; eauto. }
  destruct ALL as (env & TY & TE). exact (exact_stores _ _ _ _ _ _ _ _ TY TE C).
Qed.

(** ** What the CPU does next, in the two systems *)

Section MOVES.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation R := (kdev_rel base designs).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation G o := (circuits_whole base designs tick2 ans2 asm lib p1 o).
Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).

Hypothesis ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
  vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31).

(** With one BUSY to come, a read of the status of such a unit gets it. *)
Lemma poll_busy s d k q u kd f t s2:
  R d k -> Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u -> dunit_of designs u = Some (kd, f) -> ~ kready (k u) ->
  Closed.step (G zeros) tt ((s, (d, k)), ocons 1 zeros) t s2 ->
  exists rs m s' i b, q = (rs, m) /\ Genv.find_symbol se (mmio_read_ident MK_i64) = Some b /\ rs Asm.PC = Vptr b Ptrofs.zero /\
    asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil /\ Int.unsigned i = kreg_index KRstatus /\
    Smallstep.after_external L s (asm_ret (mmio_read_sig MK_i64) busy_reply rs, m) s'.
Proof.
  pose proof (Asm.semantics_determinate asm se) as D. intros REL AT MM NU DU NR ST.
  inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  2: { exfalso. destruct AT1 as (A1 & N1 & _). rewrite (sd_at_external_determ D _ _ _ AT A1) in MM. exact (N1 MM). }
  cbn in ST1. inv ST1.
  - exfalso. eapply (sd_at_external_nostep D); eauto.
  - match goal with O0: ocons 1 zeros O = O |- _ => discriminate O0 end.
  - match goal with A: Smallstep.at_external _ _ ?q0 |- _ => tryif constr_eq q0 q then fail else (assert (q0 = q) by (eapply (sd_at_external_determ D); eauto); subst q0) | _ => idtac end.
    match goal with X: gbusy_asm _ _ _ _ _ |- _ => inv X end. match goal with X: vbusy _ _ _ _ _ |- _ => unfold cview in X; inv X end.
    match goal with E: _ :: _ = asm_args _ _ _ |- _ => rename E into EA end.
    assert (UU: u0 = u). { unfold names_unit, arg1 in NU. cbn [fst snd] in NU. rewrite <- EA in NU. cbn in NU. congruence. } subst u0.
    match goal with F: Smallstep.after_external _ s ?r s' |- _ => rename F into AFT end.
    do 5 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [symmetry; exact EA|]. split; [assumption|].
    exact AFT.
  - exfalso. match goal with A: Smallstep.at_external _ _ ?q0, GA: gans_asm _ _ _ _ _ ?q0 _ ?g' |- _ =>
      assert (q0 = q) by (eapply (sd_at_external_determ D); eauto); subst q0; destruct g' as [d' k'];
      destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ REL GA) as (u1 & i1 & kd1 & f1 & D1 & RDY & _ & CASE) end.
    assert (u1 = u) by (destruct CASE as [[A E] | [(v0 & z0 & A & _) | (ch0 & src0 & n0 & A & _)]]; eapply names_same; eauto; eapply (access_arg p1); eauto).
    subst u1. exact (NR RDY).
Qed.

Lemma moves_from free s d k p b:
  never_stuck base designs tick2 ans2 asm lib p1 (s, (d, k)) -> INV ((s, (d, k)), zeros) -> prel designs p b ->
  (* what is done when the CPU waits for a unit that is, or is not, ready
     behind its port *)
  (forall q u kd f, Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u -> dunit_of designs u = Some (kd, f) -> kready (b u) ->
     exists d1 k1 r d2 k2 s2, catch_up base designs tick2 p1 q (d, k) (d1, k1) /\ k1 u = b u /\ R d1 k1 /\
       gans_asm base designs ans2 se (d1, k1) q r (d2, k2) /\ Smallstep.after_external L s r s2) ->
  (forall u kd f, dunit_of designs u = Some (kd, f) -> ~ kready (b u) -> ~ kready (k u)) -> (free = false -> k = b) ->
  moves base designs free tick2 ans2 asm lib p1 s (d, k) p.
Proof.
  pose proof (Asm.semantics_determinate asm se) as D. intros CD I PR RDY NRDY WAIT.
  assert (ACC: forall q u kd f, Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u -> dunit_of designs u = Some (kd, f) ->
            (~ kready (k u) -> exists g', gtick_asm base designs tick2 se (d, k) q g') -> moves base designs free tick2 ans2 asm lib p1 s (d, k) p).
  { intros q u kd f AT MM NU DU TK. destruct (classic (kready (b u))) as [RB|NB].
    - destruct (RDY _ _ _ _ AT MM NU DU RB) as (d1 & k1 & r & d2 & k2 & s2 & C & E & REL & A & AF).
      eapply mv_answer; eauto; [|rewrite E; exact RB]. eapply eq_holds; eauto.
    - pose proof (NRDY _ _ _ DU NB) as NK.
      destruct (CD (ocons 1 zeros) _ _ (star_refl _ _ _)) as [(r & rr & _ & F & _)|(t & s2 & ST)]; [exfalso; exact (sd_final_noext D _ _ _ F AT)|].
      destruct (poll_busy _ _ _ _ _ _ _ _ _ (proj2 I) AT MM NU DU NK ST) as (rs & m & s' & i & b0 & -> & FS & PC & AR & IX & AF).
      edestruct prel_unit as (e & e' & _ & _ & _ & KR & _); [exact PR | exact DU |].
      eapply mv_busy; eauto; [rewrite KR; exact NB|]. intros FF. split; [|exact (TK NK)].
      eapply eq_holds; eauto. cbn [snd]. rewrite (WAIT FF). reflexivity. }
  destruct (CD zeros _ _ (star_refl _ _ _)) as [(i & r & FI & F & _) | (t & [[s2 g2] o2] & ST)]; [eapply mv_final; eauto|].
  inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  - cbn in ST1. inv ST1.
    + eapply mv_prog; eauto.
    + match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => rename T into TK end.
      assert (X: exists u kd f, names_unit q u /\ dunit_of designs u = Some (kd, f)).
      { pose proof TK as T0. inv T0. unfold cview in *. match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv X end. destruct (read_args kk rs m) as (l & E).
        match goal with A: _ :: _ = asm_args _ _ _ |- _ => rewrite E in A; injection A as A1 A2 end. eexists u, kd, f. split; [unfold names_unit; cbn [fst snd]; congruence | assumption]. }
      destruct X as (u & kd & f & NU & DU). eapply ACC; eauto. inv TK. eapply mmio_asm_read; eauto.
    + match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end.
    + destruct g2 as [d2 k2]. match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
      destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ (proj2 I) GA) as (u & i & kd & f & D0 & RD & _ & CASE).
      assert (NU: names_unit q u) by (destruct CASE as [[A E] | [(v0 & z0 & A & _) | (ch0 & src0 & n0 & A & _)]]; exact (access_arg p1 _ _ _ _ A)).
      eapply ACC; eauto; [inv GA; [eapply mmio_asm_read; eauto | eapply mmio_asm_write; eauto] | contradiction].
  - destruct AT1 as (A1 & N1 & Q1). destruct AF as (B1 & B2 & B3). destruct q1 as [q gq], r as [r gr].
    inversion EN as [q0 g0 t0 r0 E1]; subst. cbn [fst snd] in *. eapply mv_lib; eauto.
Qed.

End MOVES.

(** ** Both systems *)

(** What a clock cycle does to the status and the command.  A unit that
    works has no command, and if it stops with status 0, that is at a store.
    One that has a command takes it. *)
Definition cycle_ok (k k': kunit) : Prop :=
  (kgetu k (kreg_index KRstatus) = Some st_busy -> kgetu k (kreg_index KRcmd) = Some cmd_none ->
     kgetu k' (kreg_index KRcmd) = Some cmd_none /\ (kgetu k' (kreg_index KRstatus) = Some st_idle -> kposted k' <> None)) /\
  (kgetu k (kreg_index KRstatus) <> Some st_busy ->
     kgetu k' (kreg_index KRcmd) = Some cmd_none /\ kgetu k' (kreg_index KRstatus) = Some st_busy).

(** The rule of a unit that works, and that the CPU waits for, does not
    abort, whatever right answers it gets. *)
Definition unit_runs base designs asm p1 (h: hstate asm) : Prop :=
  forall q u i kd f e xt, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (fst (fst h)) q -> access p1 q u i None ->
    dunit_of designs u = Some (kd, f) -> snd (snd (fst h)) u = existT _ kd e -> ~ kready (existT _ kd e) -> adapter_ok base (snd q) xt ->
    (exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None) /\
    cycle_ok (existT _ kd e) (existT _ kd (UrsaNetlist.ncyc kd xt e)).

(** What [FOLLOW] needs of the units [designs] and their device. *)
Record hosted base designs free tick2 ans2 asm lib p1 : Prop := {
  ho_nrep: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd);
  ho_rinj: designs <> nil -> forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2;
  ho_winj: designs <> nil -> forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2;
  ho_rw: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2;
  ho_answ: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
    ans2 (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
    vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31);
  ho_reads: forall d k u i kd f b kk m v m' d', dunit_of designs u = Some (kd, f) -> kdev_rel base designs d k ->
    ans2 (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
    Val.has_type v (proj_xtype (xtype_of_kind kk)) /\ (holds_data i = false -> prov_of v = None) /\
    (v = Vundef \/ exists z, kgetu (k u) (Int.unsigned i) = Some z);
  ho_stores: forall d k u i kd f b kk m v m' d' ch src n, dunit_of designs u = Some (kd, f) -> kdev_rel base designs d k ->
    ans2 (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) (mmio_read_sig kk) (Vint u :: Vint i :: nil) m) (cr v m') d' ->
    Int.unsigned i = kreg_index KRstatus -> kposted (k u) = Some (ch, src, n) ->
    exact_chunk ch /\ encodes (penc base) v st_idle /\
    (exists z, kgetu (k u) (kreg_index KRret) = Some z) /\ (exists z, kgetu (k u) (kreg_index (KRpseudo src)) = Some z);
  ho_inv: exists HINV: hstate asm -> Prop,
    (forall h, Closed.initial_state (hardware base designs free tick2 ans2 asm lib p1) h -> HINV h) /\
    (forall l h t h', HINV h -> hstep base designs free tick2 ans2 asm lib p1 l h t h' -> placed base (h_mem asm h) (h_mem asm h') -> HINV h') /\
    (forall h, HINV h -> exists b, prel designs (snd h) b) /\
    (forall h, HINV h -> moves base designs free tick2 ans2 asm lib p1 (fst (fst h)) (snd (fst h)) (snd h)) /\
    (free = false -> forall h, HINV h -> unit_runs base designs asm p1 h)
}.

(** *** Units that run while the CPU waits *)

(** The fast units do what [cycle_ok] says. *)
Section CYCLEOK.

Variable opts: HWFast.options.

Lemma xtick_cycle f m x x': UrsaXtick.xtick opts f m x x' ->
  (vu_status x = st_busy -> vu_cmd x' = vu_cmd x /\ (vu_status x' = st_idle -> UrsaFastLift.xposted opts f x' <> None)) /\
  (vu_status x <> st_busy -> vu_cmd x <> cmd_none /\ vu_cmd x' = cmd_none /\ vu_status x' = st_busy).
Proof.
  intros T. inv T; cbn [vu_status vu_cmd]; split; intros B; try contradiction; try congruence;
    try (split; [reflexivity | intros X; discriminate X]);
    try (split; [match goal with C: vu_cmd x = _ |- _ => rewrite C; discriminate end | auto]).
  split; [reflexivity|]. intros _. unfold UrsaFastLift.xposted, UrsaFastLift.xinfo. cbn [vu_status vu_pc].
  match goal with C: (fn_code f) ! _ = Some _, X: HWFast.xstore _ _ = Some _ |- _ => rewrite C, X end. discriminate.
Qed.

Definition stops_well f (x: vunit) : Prop := vu_cmd x = cmd_none /\ (vu_status x = st_idle -> UrsaFastLift.xposted opts f x <> None).

Lemma vchain_cycle_ok f m fuel first env cd nb x x': HWFastproof.vchain opts f m fuel first env cd nb x x' -> stops_well f x -> stops_well f x'.
Proof.
  assert (ST: forall y y', UrsaXtick.xtick opts f m y y' -> stops_well f y -> stops_well f y').
  { intros y y' T [C P]. destruct (xtick_cycle _ _ _ _ T) as [A B]. destruct (Z.eq_dec (vu_status y) st_busy) as [E|N].
    - destruct (A E) as [C' P']. split; [congruence | exact P'].
    - destruct (B N) as (X & _). contradiction. }
  induction 1; intros S; eauto.
Qed.

Lemma vfast_cycle f m x x': UrsaFastLift.vfast_of opts f m x x' ->
  (vu_status x = st_busy -> vu_cmd x = cmd_none -> vu_cmd x' = cmd_none /\ (vu_status x' = st_idle -> UrsaFastLift.xposted opts f x' <> None)) /\
  (vu_status x <> st_busy -> vu_cmd x' = cmd_none /\ vu_status x' = st_busy).
Proof.
  intros V. unfold UrsaFastLift.vfast_of in V. inv V; match goal with F: HWFastproof.vfast _ _ _ _ _ _ _ |- _ => inv F end; split; intros B; try contradiction; try congruence.
  - match goal with T: UrsaXtick.xtick _ _ _ _ _ |- _ => destruct (xtick_cycle _ _ _ _ T) as [_ X]; destruct (X B) as (_ & X1 & X2) end. auto.
  - intros C. cbn. split; [exact C|]. intros E. match goal with E1: vu_status _ = st_busy |- _ => rewrite E1 in E end. discriminate.
  - intros C. match goal with VC: HWFastproof.vchain _ _ _ _ _ _ _ _ _ _ |- _ => destruct (vchain_cycle_ok _ _ _ _ _ _ _ _ _ VC) as [X1 X2] end.
    { split; [exact C | intros E; rewrite B in E; discriminate]. }
    split; [exact X1 | exact X2].
Qed.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OKF: UrsaFastLift.designs_ok_fast opts designs.
Notation R := (kdev_rel base designs).

Lemma fast_cycle_ok se0 d d' k k' b sg u i m kd f:
  UrsaFastLift.vtick_qf opts (units_of designs) se0 d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' ->
  R d k -> R d' k' -> dunit_of designs u = Some (kd, f) -> cycle_ok (k u) (k' u).
Proof.
  intros T R1 R2 D. inv T. match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as <- end.
  destruct (OKF _ _ (dunit_of_in _ _ _ _ D)) as (KD & _).
  destruct (R1 _ _ _ D) as (e1 & st1 & K1 & E1 & KR1). destruct (R2 _ _ _ D) as (e2 & st2 & K2 & E2 & KR2).
  unfold vupd in E2. destruct (Int.eq_dec u u) as [_|]; [|congruence].
  match goal with V: UrsaFastLift.vfast_of _ _ _ _ ?y |- _ => destruct (vfast_cycle _ _ _ _ V) as [A B]; rename y into x2 end.
  rewrite K1, K2. unfold cycle_ok. erewrite (UrsaFastLift.kposted_iff) by eassumption. unfold kgetu. cbn [projT1 projT2].
  rewrite (kget_ctl kd st1 e1 KRstatus KR1 eq_refl eq_refl), (kget_ctl kd st1 e1 KRcmd KR1 eq_refl eq_refl),
          (kget_ctl kd st2 e2 KRstatus KR2 eq_refl eq_refl), (kget_ctl kd st2 e2 KRcmd KR2 eq_refl eq_refl).
  rewrite (ue_status _ _ _ _ E1), (ue_cmd _ _ _ _ E1), (ue_status _ _ _ _ E2), (ue_cmd _ _ _ _ E2).
  split.
  - intros S C. injection S as S. injection C as C. destruct (A S C) as [X Y]. split; [congruence|]. intros Z. injection Z as Z. auto.
  - intros S. destruct (B ltac:(congruence)) as [X Y]. split; congruence.
Qed.

End CYCLEOK.

Section WAIT.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation R := (kdev_rel base designs).
Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).
Notation prun := (UrsaRuns.prun base designs tick2 ans2 asm lib p1).
Notation winv := (winv base designs tick2 ans2 asm lib p1).
Notation hstep := (hstep base designs false tick2 ans2 asm lib p1).

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat.
Hypothesis ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
  vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31).
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Hypothesis tick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> realizes base (cq_mem q) ->
  (exists k', ktick_x base designs se k q k') /\ (forall k', ktick_x base designs se k q k' -> R d' k').
Hypothesis ans_keeps: forall d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Hypothesis init_ok: forall k, UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.
Hypothesis tick_runs: forall d d' k b sg u i m kd f e xt, adapter_ok base m xt ->
  tick2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' -> R d k -> realizes base m ->
  dunit_of designs u = Some (kd, f) -> k u = existT _ kd e ->
  exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None.
Hypothesis ans_ok: forall d q r d' k,
  ans2 se d q r d' -> R d k -> exists k', kanswer base designs se k q r k' /\ R d' k'.
Hypothesis tick_cycle: forall d d' k k' b sg u i m kd f,
  tick2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' -> R d k -> R d' k' -> dunit_of designs u = Some (kd, f) -> cycle_ok (k u) (k' u).

Variable src: Closed.semantics.
Hypothesis SRC: forall o, only_source_behaviors src (compiled_whole lib p1 (nbproduct_asm (units_of designs) tick2 ans2 (Asm.semantics asm) o)).
Hypothesis SAFE: forall beh, program_behaves src beh -> not_wrong beh.

Definition reached (h: hstate asm) : Prop := exists g0 t, Closed.initial_state (P zeros) (g0, zeros) /\ prun g0 t (fst h).

Theorem wait_inv: exists HINV: hstate asm -> Prop,
  (forall h, Closed.initial_state (hardware base designs false tick2 ans2 asm lib p1) h -> HINV h) /\
  (forall l h t h', HINV h -> hstep l h t h' -> placed base (h_mem asm h) (h_mem asm h') -> HINV h') /\
  (forall h, HINV h -> exists b, prel designs (snd h) b) /\
  (forall h, HINV h -> moves base designs false tick2 ans2 asm lib p1 (fst (fst h)) (snd (fst h)) (snd h)) /\
  (false = false -> forall h, HINV h -> unit_runs base designs asm p1 h).
Proof.
  pose proof (Asm.semantics_determinate asm se) as D.
  enough (X: exists HINV: hstate asm -> Prop, (forall h, HINV h -> winv h) /\
    (forall h, Closed.initial_state (hardware base designs false tick2 ans2 asm lib p1) h -> HINV h) /\
    (forall l h t h', HINV h -> hstep l h t h' -> placed base (h_mem asm h) (h_mem asm h') -> HINV h') /\
    (forall h, HINV h -> exists b, prel designs (snd h) b) /\
    (forall h, HINV h -> moves base designs false tick2 ans2 asm lib p1 (fst (fst h)) (snd (fst h)) (snd h))).
  { destruct X as (HINV & W & X1 & X2 & X3 & X4). exists HINV. split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|].
    intros _ [[s [d k]] p] HI q u i kd f e xt AT AC DU KU NR AO. cbn [fst snd] in *. destruct (W _ HI) as [I PR]. cbn [fst snd] in PR.
    pose proof (access_arg p1 _ _ _ _ AC) as NU.
    assert (MM: mmio_asm se q) by (inv AC; eapply mmio_asm_read; eauto).
    destruct (X4 _ HI) as [r j F _|t s' ST|q1 t r s' A1 N1 _ _|rs m s' u1 j b kd1 f1 A1 FS PC AR IX D1 NR1 AF TK|q1 r s' u1 kd1 f1 d1 k1 d' k' A1 CU REL NU1 D1 HO RDY GA AF];
      cbn [fst snd] in *.
    - exfalso. exact (sd_final_noext D _ _ _ F AT).
    - exfalso. eapply (sd_at_external_nostep D); eauto.
    - exfalso. rewrite (sd_at_external_determ D _ _ _ AT A1) in MM. exact (N1 MM).
    - destruct (TK eq_refl) as (_ & g' & T). pose proof (sd_at_external_determ D _ _ _ AT A1). subst q.
      destruct (gtick_unit base designs tick2 p1 _ _ _ _ T) as (u2 & i2 & kd2 & f2 & b2 & sg & xt2 & _ & AC2 & _ & D2 & _ & _ & T2).
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) NU). subst u2.
      destruct I as [LAY REL]. cbn [fst snd] in REL.
      pose proof (layout_fits base designs tick2 ans2 asm lib p1 zeros (realizes base) (fun m X => X) _ _ _ _ _ LAY AT) as REAL.
      split; [exact (tick_runs _ _ _ _ _ _ _ _ _ _ _ xt AO T2 REL REAL DU KU)|].
      inv T. unfold cview in *. match goal with X: ktick_x _ _ _ _ _ _ |- _ => inversion X; subst end.
      match goal with E: _ :: _ = asm_args _ _ _, K: tick2 _ _ _ _ |- _ => rewrite <- E in K; rename K into T3; rename E into EA end.
      match goal with N: Genv.find_symbol _ (mmio_read_ident kk) = Some _ |- _ => rename N into FS3 end.
      match goal with N: rs Asm.PC = _ |- _ => rename N into PC3 end.
      match goal with N: ~ kready (k _) |- _ => rename N into NR3 end.
      match type of EA with _ :: Vint ?i3 :: nil = _ => match goal with N: Int.unsigned i3 = _ |- _ => rename N into IX3 end end.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ (access_read p1 kk _ _ _ _ _ FS3 PC3 (eq_sym EA))) NU) as EU. subst u0.
      pose proof (proj2 (tick_ok _ _ _ _ T3 REL REAL) _ (ktick_x_intro base designs se k kk _ _ u _ m kd f xt FS3 DU IX3 NR3 AO)) as R2.
      pose proof (tick_cycle _ _ _ _ _ _ _ _ _ _ _ T3 REL R2 DU) as CY. rewrite kupd_same, KU in CY. exact CY.
    - exfalso. pose proof (sd_at_external_determ D _ _ _ AT A1). subst q1. pose proof (names_same _ _ _ NU1 NU). subst u1.
      rewrite DU in D1. injection D1 as <- <-. rewrite (holds_eq designs NREP _ _ _ _ _ _ PR DU HO), KU in RDY. exact (NR RDY). }
  exists (fun h => winv h /\ reached h). split; [intros h [W _]; exact W|]. split; [|split; [|split]].
  - intros h I. split; [exact (winit base designs tick2 ans2 asm lib p1 PCW init_ok h I)|].
    exists (fst h), E0. split; [exact (proj1 I) | apply prun_refl].
  - intros l h t h' [W (g0 & t0 & I0 & PR)] ST PL.
    destruct (wstep_sim base designs tick2 ans2 asm lib p1 BOK NREP ANSW ans_shrinks tick_ok ans_keeps tick_runs h t h') as [P1 W1]; [split; [exists l; exact ST | exact PL] | exact W|].
    split; [exact W1|]. exists g0, (t0 ** t). split; [exact I0 | eapply prun_trans; eauto].
  - intros h [[_ PR] _]. eauto.
  - intros [[s [d k]] p] [[I PR] (g0 & t0 & I0 & PR0)]. cbn [fst snd] in *.
    pose proof (safe_never_stuck base designs tick2 ans2 asm lib p1 src SRC SAFE (w_inv_star base designs tick2 ans2 asm lib p1 ans_shrinks tick_ok ans_keeps) (w_follows base designs tick2 ans2 asm lib p1 tick_ok ans_ok) g0 t0 _ I0 PR0 I) as CD.
    eapply moves_from with (b := k); eauto.
    intros q u kd f AT MM NU DU RD. exists d, k.
    destruct (CD zeros _ _ (star_refl _ _ _)) as [(i & r & _ & F & _) | (t & [[s2 g2] o2] & ST)]; [exfalso; exact (sd_final_noext D _ _ _ F AT)|].
    inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
    2: { exfalso. destruct AT1 as (A1 & N1 & _). rewrite (sd_at_external_determ D _ _ _ AT A1) in MM. exact (N1 MM). }
    cbn in ST1. inv ST1; try (match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end);
      try (exfalso; eapply (sd_at_external_nostep D); eauto; fail);
      match goal with A: Smallstep.at_external _ _ ?q0 |- _ => assert (q0 = q) by (eapply (sd_at_external_determ D); eauto); subst q0 end.
    + exfalso. match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ =>
        destruct (gtick_unit base designs tick2 p1 _ _ _ _ T) as (u1 & i1 & kd1 & f1 & b1 & sg1 & xt1 & _ & AC & _ & _ & NR & _) end.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC) NU). subst u1. exact (NR RD).
    + destruct g2 as [d2 k2]. do 4 eexists. split; [apply catch_nil|]. split; [reflexivity|]. split; [exact (proj2 I)|]. split; eassumption.
Qed.

End WAIT.

(** *** Default units *)

Section FREE.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Notation H := (units_of designs).
Notation tick2 := (vtick_q H).
Notation ans2 := (vanswer H).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation prun := (UrsaRuns.prun base designs tick2 ans2 asm lib p1).
Notation hstep := (hstep base designs true tick2 ans2 asm lib p1).
Notation hinv := (hinv base designs asm lib p1).
Variable src: Closed.semantics.
Hypothesis SRC: forall o, only_source_behaviors src (compiled_whole lib p1 (nbproduct_asm H tick2 ans2 (Asm.semantics asm) o)).
Hypothesis SAFE: forall beh, program_behaves src beh -> not_wrong beh.

Theorem free_inv: exists HINV: hstate asm -> Prop,
  (forall h, Closed.initial_state (hardware base designs true tick2 ans2 asm lib p1) h -> HINV h) /\
  (forall l h t h', HINV h -> hstep l h t h' -> placed base (h_mem asm h) (h_mem asm h') -> HINV h') /\
  (forall h, HINV h -> exists b, prel designs (snd h) b) /\
  (forall h, HINV h -> moves base designs true tick2 ans2 asm lib p1 (fst (fst h)) (snd (fst h)) (snd h)) /\
  (true = false -> forall h, HINV h -> unit_runs base designs asm p1 h).
Proof.
  exists (fun h => (exists b, hinv h b) /\ exists g0 t, Closed.initial_state (P zeros) (g0, zeros) /\ prun g0 t (fst h)). split; [|split; [|split; [|split; [|discriminate]]]].
  - intros h I. destruct (hinit base designs OK asm lib p1 h I) as (b & _ & HI). split; [eauto|].
    exists (fst h), E0. split; [exact (proj1 I) | apply prun_refl].
  - intros l h t h' [(b & HI) (g0 & t0 & I0 & PR)] ST PL.
    destruct (hstep_sim base designs OK WF BOK asm lib p1 h t h' b) as (b' & ST2 & PR2); [split; [exists l; exact ST | exact PL] | exact HI|].
    pose proof (hinv_star base designs OK WF asm lib p1 _ _ _ _ _ _ _ ST2 eq_refl eq_refl PR2 HI) as HI2. split; [eauto|].
    destruct HI as (I & LAG & _). destruct (fstar_match base designs OK WF asm lib p1 _ _ _ ST2 I LAG) as (P1 & _).
    exists g0, (t0 ** t). split; [exact I0 | eapply prun_trans; eauto].
  - intros h [(b & _ & _ & PR) _]. eauto.
  - intros [[s [d k]] p] [(b & I & LAG & PR) (g0 & t0 & I0 & PR0)]. cbn [fst snd] in *.
    pose proof (safe_never_stuck base designs tick2 ans2 asm lib p1 src SRC SAFE (inv_star base designs OK WF asm lib p1) (d_follows base designs OK WF asm lib p1) g0 t0 _ I0 PR0 I) as NS.
    assert (LAG2: forall u kd f, dunit_of designs u = Some (kd, f) -> ~ kready (b u) -> ~ kready (k u)).
    { intros u kd f DU NB. destruct (LAG _ _ _ DU) as (n & LN). exact (lag_unready _ _ _ LN NB). }
    eapply moves_from with (b := b); eauto; [| |discriminate].
    + apply (d_answ designs OK p1).
    + intros q u kd f AT MM NU DU RB. destruct (LAG _ _ _ DU) as (n & LN).
      destruct (catches base designs OK WF asm lib p1 n s d k b q u kd f NS I AT MM NU DU LN RB) as (d1 & k1 & r & d2 & k2 & s2 & C & E & A & F & _).
      exists d1, k1, r, d2, k2, s2. split; [exact C|]. split; [exact E|]. split; [|split; [exact A | exact F]].
      exact (catch_rel base designs OK WF asm lib p1 _ _ (d1, k1) _ I AT C).
Qed.

End FREE.

(** *** Compiled programs *)

Lemma compiled_hosted fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1, SimplExpr.transl_program p = OK p1 /\
    forall base lib, (forall beh, program_behaves (source_c lib p) beh -> not_wrong beh) ->
      hosted base designs (runs_free fast) (spec_tick fast (units_of designs)) (spec_answer fast (units_of designs)) asm lib p1.
Proof.
  intros PV T BOK. destruct (ursa_timing fast p asm designs PV T) as (p1 & P1 & X). exists p1. split; [exact P1|]. intros base lib SAFE.
  destruct (X lib) as (_ & SRC & _). destruct fast as [opts|]; unfold compile in T; unfold proved in PV; cbn [runs_free spec_tick spec_answer] in *.
  - destruct PV as [NOMEM NOFPU].
    destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    destruct (UrsaFastLift.ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
    assert (DOK: designs <> nil -> mmio_decls_ok tp = true) by (intros NE; exact (ursa_split_fast_mmio opts _ _ _ S NE)).
    assert (NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd)).
    { intros kd f IN. destruct (OKF _ _ IN) as (KD & _). rewrite KD. cbn [kd_regs HWFast.transl_function].
      unfold HWFast.fast_part. rewrite NOMEM, NOFPU. cbn. rewrite !app_nil_r. unfold used_regs. apply PTree.elements_keys_norepet. }
    assert (PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat).
    { intros kd f IN. destruct (OKF _ _ IN) as (KD & _). rewrite KD.
      change (1 <= HWFast.fast_pcw opts f)%nat. unfold HWFast.fast_pcw, HWFast.memo2. pose proof (pc_width_pos f). lia. }
    assert (ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
      UrsaFastLift.vanswer_f opts (units_of designs) false (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
      vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31)).
    { intros d u i b sg l m r d' kd f D AN. pose proof (dunit_of_in _ _ _ _ D) as IN.
      pose proof (fast_on opts designs false kd f i u b sg l m r d d' _ NOMEM NOFPU OKF IN D AN) as ON.
      inv AN; (split; [assumption|]); (split; [exact ON|]); intros NN; try congruence.
      match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as -> end.
      eapply vwrite_small; [exact (proj1 (proj2 (OKF _ _ IN))) | eassumption]. }
    constructor; auto.
    + intros NE k1 k2. exact (UrsaBackward.decls_read_inj tp k1 k2 (DOK NE)).
    + intros NE k1 k2. exact (UrsaBackward.decls_write_inj tp k1 k2 (DOK NE)).
    + intros NE k1 k2. exact (UrsaBackward.decls_read_write tp k1 k2 (DOK NE)).
    + intros. eapply fast_reads; eauto.
    + intros. eapply fast_stores; eauto. exact (fast_exact _ _ _ _ S).
    + eapply wait_inv with (src := source_c lib p); eauto.
      * intros. eapply vanswer_f_shrinks; eauto.
      * intros. eapply tick_ok_f; eauto.
      * intros. eapply ans_keeps_f; eauto.
      * intros. eapply init_ok_f; eauto.
      * intros. eapply fast_tick_runs; eauto.
      * intros. eapply UrsaFastLift.answer_sim_f; eauto.
      * intros. eapply fast_cycle_ok; eauto.
  - destruct (transf_c_program_hw_inv _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
    assert (DOK: designs <> nil -> mmio_decls_ok tp = true) by (intros NE; exact (ursa_split_mmio _ _ _ S NE)).
    constructor.
    + exact (d_norepet designs OKD).
    + intros NE k1 k2. exact (UrsaBackward.decls_read_inj tp k1 k2 (DOK NE)).
    + intros NE k1 k2. exact (UrsaBackward.decls_write_inj tp k1 k2 (DOK NE)).
    + intros NE k1 k2. exact (UrsaBackward.decls_read_write tp k1 k2 (DOK NE)).
    + exact (d_answ designs OKD p1).
    + intros. eapply default_reads; eauto.
    + intros d k u i kd f b kk m v m' d' ch src n D REL _ _ PO. exfalso. exact (no_store base designs OKD _ _ _ _ _ _ REL D PO).
    + eapply free_inv; eauto.
Qed.

(** ** The theorem *)

(** What one can say of a run of [words], after events [t], at [h]. *)
Record faithful_words (src: Closed.semantics) base designs free asm lib p1 (pi: strategy asm) (t: trace) (h: hist asm) : Prop := {
  (** the events so far are the source's *)
  fw_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  fw_end: forall r, nfinal asm p1 (now asm h) r -> program_behaves src (Terminates t r);
  (** if not, the CPU can go on, or needs a block of memory for which there
      is no room *)
  fw_goes_on: (exists r, nfinal asm p1 (now asm h) r) \/ cpu_can base designs free asm lib p1 (pi h) (now asm h) \/
              no_space base designs free asm lib p1 (pi h) (now asm h);
  (** a unit that the CPU waits for can have its clock cycle *)
  fw_clock: can_clock base designs free asm lib p1 (pi h) (now asm h);
  (** the blocks in use have addresses of their own, so an address belongs
      to one block ([UrsaDecode.points_unique]) *)
  fw_memory: realizes base (n_mem asm (now asm h))
}.

Theorem ursa_words fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let free := runs_free fast in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: strategy asm, let W := words base designs free asm lib p1 pi in
        (* finite runs *)
        (forall h0 t h, Closed.initial_state W h0 -> star (Closed.step W) (Closed.globalenv W) h0 t h ->
           faithful_words src base designs free asm lib p1 pi t h) /\
        (* infinite runs, with fair clocks *)
        (forall (y: nat -> hist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state W (y O) ->
           (forall i, wstep base designs free asm lib p1 pi (lb i) (y i) (tr i) (y (Datatypes.S i))) -> fair_run lb ->
           exists beh, program_behaves src beh /\ is_run tr beh).
Proof.
  intros PV T BOK. destruct (compiled_hosted fast p asm designs PV T BOK) as (p1 & P1 & HO).
  destruct (ursa_hardware fast p asm designs PV T BOK) as (p1' & P1' & FIN). rewrite P1 in P1'. injection P1' as <-.
  destruct (ursa_hardware_endless fast p asm designs PV T BOK) as (p1' & P1' & INF). rewrite P1 in P1'. injection P1' as <-.
  exists p1. split; [exact P1|]. intros base lib src free SAFE.
  destruct (HO base lib SAFE) as [NREP RINJ WINJ RW ANSW READS STORES (HINV & I1 & I2 & I3 & I4 & _)].
  specialize (FIN base lib SAFE). specialize (INF base lib SAFE). cbv zeta in FIN, INF. subst src free.
  set (tick2 := spec_tick fast (units_of designs)) in *. set (ans2 := spec_answer fast (units_of designs)) in *.
  exists (from_hardware base designs (runs_free fast) tick2 ans2 asm lib p1 HINV). intros W. split.
  - intros h0 t h I ST.
    edestruct stands_init as (k0 & IK & S0); try eassumption.
    edestruct stands_run as (k & RK & SK); try eassumption.
    destruct (FIN _ _ _ IK RK) as [[A B _] _].
    assert (LAY: layout base (n_mem asm (now asm h))) by exact (proj2 (proj2 (proj1 (proj2 SK)))).
    split; [exact A | | | |].
    + intros r F. apply B. eapply stands_end; eassumption.
    + eapply stands_on; eassumption.
    + apply clocks. exact LAY.
    + apply layout_realizes. exact LAY.
  - intros y tr lb I ST FAIR.
    edestruct stands_forever as (x & IX & SX); try eassumption.
    exact (INF x tr lb IX SX FAIR).
Qed.
