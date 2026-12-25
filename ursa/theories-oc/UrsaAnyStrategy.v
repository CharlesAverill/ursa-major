(** * Ursa Major: every strategy

    [ursa_any_strategy]: a run of the board with bits in the CPU's registers
    ([UrsaBitsBoard]) does what the source does, for _every_ strategy, as
    far as it goes.  A strategy can make the assembly semantics stuck, which
    no processor is; it can't make it do something else.

    The proof: next to the run there is one of the strategy that
    [ursa_board] gives, with the same bits ([sync]).  That one can always go
    on, and where both can, they make the same step ([sync_step]).

    Events are compared up to [same_trace]: a word that is the address of a
    global may be printed as a number or as that global. *)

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
Require Import UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard.
Require Import Conventions Conventions2 PregClass UrsaReadings UrsaReadStep UrsaReadCpu UrsaBitsBoard.
Import ListNotations.

Local Open Scope Z_scope.

Section ANY.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation ge := (Genv.globalenv se asm).
Notation bstate := (bstate asm).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation xstep := (xstep base designs asm lib p1 hold).
Notation asks := (asks asm p1).
Notation wcycle := (wcycle hold).
Notation shows := (shows base).
Notation cregs := (c_regs asm).
Notation cmem := (c_mem asm).
Notation live := (c_live asm).
Notation move := (move asm lib se).
Notation mkb := (mkb asm).
Notation b_cpu := (b_cpu asm).
Notation b_dev := (b_dev asm).
Notation b_pm := (b_pm asm).
Notation b_own := (b_own asm).
Notation bplaced := (bplaced base asm).
Notation brel := (brel base designs asm p1).
Notation facts := (facts base designs asm lib p1).
Notation nstep := (nstep base designs false asm lib p1).
Notation same_trace := (same_trace base se).
Notation alike := (alike base).
Let DT := Asm.semantics_determinate asm se.

(** ** The system *)

(** A run of the board under the strategy [pi], and the registers' bits. *)
Definition bits_board (pi: bstrategy asm) : Closed.semantics :=
  {| Closed.state := (bhist asm * bits)%type;
     Closed.genvtype := unit;
     Closed.step _ x t x' := exists l b, xstep (pi (fst x)) l (bnow asm (fst x)) (snd x) t b (snd x') /\ bplaced (bnow asm (fst x)) b /\ fst x' = BThen asm (fst x) l t b;
     Closed.initial_state x := exists b, fst x = BStart asm b /\ binit base designs asm p1 b /\ shows (cregs (b_cpu b)) (snd x);
     Closed.final_state x i := bfinal asm p1 (bnow asm (fst x)) i;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Hypothesis APART: code_apart base ge.
Hypothesis RESP: forall ef, used ge ef -> respects base se ef.
Hypothesis RLIB: forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg).

(** ** Two runs with the same bits *)

Record sync0 (b1 b2: bstate) (r: bits) : Prop := {
  sy_dev: b_dev b1 = b_dev b2; sy_pm: b_pm b1 = b_pm b2; sy_own: b_own b1 = b_own b2;
  sy_nb: fst (b_cpu b1) = fst (b_cpu b2);
  sy_1: shows (cregs (b_cpu b1)) r; sy_2: shows (cregs (b_cpu b2)) r;
  sy_mem: exists pm0, near (b_own b2) pm0 (b_pm b2) /\ alike pm0 (cmem (b_cpu b1)) (cmem (b_cpu b2))
}.

Definition sync (b1 b2: bstate) (r: bits) : Prop := sync0 b1 b2 r /\ live (b_cpu b1) = live (b_cpu b2).

(** The CPU can't go on, and the program has not ended. *)
Definition over (b: bstate) : Prop :=
  (forall t s, ~ move (b_cpu b) t s) /\ (forall q, ~ Smallstep.at_external L (b_cpu b) q) /\ (forall i, ~ bfinal asm p1 b i).

(** What the CPU can do in a run of the strategy of [ursa_board]. *)
Lemma goes a n b: facts a n -> brel n b ->
  (exists i, bfinal asm p1 b i) \/ (exists t s', move (b_cpu b) t s') \/
  (exists q, Smallstep.at_external L (b_cpu b) q /\ mmio_asm se q).
Proof.
  intros FA [EC _]. destruct (fc_step _ _ _ _ _ _ _ FA) as [(i & r & A & B)|(l & t & n' & NC & ST)].
  - left. exists i, r. rewrite <- EC. auto.
  - right. inv ST; cbn [fst] in *; subst;
      try (exfalso; eapply NC; reflexivity);
      try (right; eexists; split; [eassumption | first [eapply mmio_asm_read; eassumption | eapply mmio_asm_write; eassumption]]).
    + left. exists t, s'. apply move_prog. assumption.
    + left. exists t, s'. eapply move_lib; eassumption.
Qed.

Lemma final_facts b i: bfinal asm p1 b i -> live (b_cpu b) = false /\ cregs (b_cpu b) Asm.PC = Vnullptr /\ cregs (b_cpu b) preg_int_res = Vint i.
Proof.
  intros (r & [A B] & F). destruct (b_cpu b) as [nb s]. unfold c_live, c_regs. cbn [snd]. inv F. cbn in *. auto.
Qed.

Lemma goes_code a n b: facts a n -> brel n b ->
  (exists i, bfinal asm p1 b i) \/ (live (b_cpu b) = true /\ exists bl o, cregs (b_cpu b) Asm.PC = Vptr bl o /\ code_at ge bl (Ptrofs.unsigned o)).
Proof.
  intros FA BR. destruct (goes _ _ _ FA BR) as [F|[(t & s' & M)|(q & AT & _)]]; [auto | right; eapply move_code; exact M | right; eapply ext_code; exact AT].
Qed.

Lemma null_zero r rs: shows rs r -> rs Asm.PC = Vnullptr -> r Asm.PC = 0.
Proof. intros S E. pose proof (S Asm.PC) as X. rewrite E in X. exact X. Qed.

(** If one of them has returned from [main] and the other has not, then the
    other is stuck. *)
Lemma sync_or_over a n b1 b2 r: facts a n -> brel n b1 -> sync0 b1 b2 r -> sync b1 b2 r \/ over b2.
Proof.
  intros FA BR S. destruct (Bool.bool_dec (live (b_cpu b1)) (live (b_cpu b2))) as [E|N]; [left; split; assumption|]. right.
  assert (C2: (live (b_cpu b2) = true /\ exists bl o, cregs (b_cpu b2) Asm.PC = Vptr bl o /\ code_at ge bl (Ptrofs.unsigned o)) -> False).
  { intros (LV & bl & o & P & C). destruct (goes_code _ _ _ FA BR) as [(i & F)|(L1 & _)]; [|congruence].
    apply final_facts in F. destruct F as (_ & PC & _). pose proof (null_zero _ _ (sy_1 _ _ _ S) PC) as Z0.
    pose proof (sy_2 _ _ _ S Asm.PC) as X. rewrite P in X. exact (code_nonzero base asm se APART _ _ _ C X Z0). }
  split; [|split].
  - intros t s M. apply C2. eapply move_code. exact M.
  - intros q AT. apply C2. eapply ext_code. exact AT.
  - intros i F. apply final_facts in F. destruct F as (L2 & PC & _). destruct (goes_code _ _ _ FA BR) as [(i1 & F1)|(L1 & bl & o & P & C)].
    + apply final_facts in F1. destruct F1 as (L1 & _). congruence.
    + pose proof (sy_1 _ _ _ S Asm.PC) as X. rewrite P in X. exact (code_nonzero base asm se APART _ _ _ C X (null_zero _ _ (sy_2 _ _ _ S) PC)).
Qed.

Lemma sync_pc a n b1 b2 r: facts a n -> brel n b1 -> sync b1 b2 r ->
  (live (b_cpu b2) = true /\ exists bl o, cregs (b_cpu b2) Asm.PC = Vptr bl o /\ code_at ge bl (Ptrofs.unsigned o)) ->
  live (b_cpu b1) = true /\ cregs (b_cpu b1) Asm.PC = cregs (b_cpu b2) Asm.PC.
Proof.
  intros FA BR [S LV] (L2 & bl & o & P & C). rewrite LV. split; [exact L2|].
  destruct (goes_code _ _ _ FA BR) as [(i & F)|(L1 & b1' & o1 & P1 & C1)]; [apply final_facts in F; destruct F; congruence|].
  exact (pc_same base asm se APART _ _ _ _ _ _ _ (sy_1 _ _ _ S) (sy_2 _ _ _ S) P1 P C1 C).
Qed.

Lemma mmio_pc rs m rs' m': rs Asm.PC = rs' Asm.PC -> mmio_asm se (rs, m) -> mmio_asm se (rs', m').
Proof. intros E M. inv M; [eapply mmio_asm_read | eapply mmio_asm_write]; try eassumption; congruence. Qed.

(** Both make a step by themselves, or none. *)
Lemma sync_move a n b1 b2 r t2 s2': facts a n -> brel n b1 -> sync b1 b2 r -> move (b_cpu b2) t2 s2' -> exists t1 s1', move (b_cpu b1) t1 s1'.
Proof.
  intros FA BR S M. destruct (sync_pc _ _ _ _ _ FA BR S (move_code asm lib se _ _ _ M)) as (L1 & E).
  destruct (goes _ _ _ FA BR) as [(i & F)|[X|(q & AT & MM)]]; [apply final_facts in F; destruct F; congruence | exact X|]. exfalso.
  destruct (move_code asm lib se _ _ _ M) as (L2 & _). destruct (at_ext_same asm se _ _ _ AT L2 (eq_sym E)) as [AT2 ->].
  destruct M as [ST|q2 r2 A2 N2 _ _]; [eapply (sd_at_external_nostep DT); eauto|].
  rewrite (sd_at_external_determ DT _ _ _ A2 AT2) in N2. apply N2. eapply mmio_pc; [exact E | exact MM].
Qed.

(** The CPU does not wait then: its memory is the flat one. *)
Lemma move_own n b t s: brel n b -> move (b_cpu b) t s -> b_own b = None.
Proof.
  intros [_ [(O & _)|(u & kd & f & w & e2 & e & rs & m & j & _ & _ & _ & _ & AT & AC & _)]] M; [exact O|]. exfalso.
  destruct M as [ST|q r A N _ _]; [eapply (sd_at_external_nostep DT); eauto|]. rewrite (sd_at_external_determ DT _ _ _ A AT) in N. exact (N (access_mmio p1 _ _ _ _ AC)).
Qed.

(** *** Accesses *)

Lemma write_first k1 k2 rs m: firstn 2 (asm_args (mmio_write_sig k1) rs m) = firstn 2 (asm_args (mmio_write_sig k2) rs m).
Proof. unfold asm_args, loc_arguments; loc_arguments_abi; destruct k1, k2; reflexivity. Qed.

Lemma cpu_state s rs m: Smallstep.at_external L s (rs, m) -> rs = cregs s /\ m = cmem s.
Proof. destruct s as [nb s]. intros AT. inv AT. auto. Qed.

(** The CPU is at an access of the other run, too, to the same register. *)
Lemma sync_asks a n b1 b2 r rs m kk bb u j: facts a n -> brel n b1 -> sync b1 b2 r -> designs <> nil ->
  asks (b_cpu b2) rs m kk bb u j -> asks (b_cpu b1) (cregs (b_cpu b1)) (cmem (b_cpu b1)) kk bb u j.
Proof.
  intros FA BR S NE (AT & FS & PC & ARG). destruct (cpu_state _ _ _ AT) as [-> ->].
  destruct (sync_pc _ _ _ _ _ FA BR S (ext_code asm se _ _ AT)) as (L1 & E).
  destruct (at_ext_same asm se _ _ _ AT L1 E) as [AT1 _]. split; [exact AT1|]. split; [exact FS|]. split; [congruence|].
  assert (X: exists u1 j1, asm_args (mmio_read_sig kk) (cregs (b_cpu b1)) (cmem (b_cpu b1)) = Vint u1 :: Vint j1 :: nil).
  { destruct (fc_step _ _ _ _ _ _ _ FA) as [(i & r0 & _ & F)|(l & t & n' & NC & ST)]; rewrite <- (proj1 BR) in *.
    - exfalso. exact (sd_final_noext DT _ _ _ F AT1).
    - inv ST; cbn [fst] in *.
      + exfalso. eapply (sd_at_external_nostep DT); eauto.
      + exfalso. match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT1) in N; apply N; eapply mmio_asm_read; [exact FS | congruence] end.
      + exfalso. eapply NC; reflexivity.
      + exfalso. eapply NC; reflexivity.
      + match goal with A: Smallstep.at_external _ _ (?rs0, ?m0) |- _ => destruct (cpu_state _ _ _ A) as [-> ->] end.
        do 2 eexists. rewrite (read_same kk kk0). eassumption.
      + exfalso. match goal with A: Smallstep.at_external _ _ (?rs0, ?m0), F: Genv.find_symbol _ (mmio_write_ident _) = Some ?b |- _ => destruct (cpu_state _ _ _ A) as [-> ->]; assert (EB: b = bb) by congruence; rewrite EB in F;
          exact (read_not_write designs p1 RW _ _ _ NE FS F) end.
      + match goal with A: Smallstep.at_external _ _ (?rs0, ?m0) |- _ => destruct (cpu_state _ _ _ A) as [-> ->] end.
        do 2 eexists. rewrite (read_same kk kk0). eassumption. }
  destruct X as (u1 & j1 & X). pose proof (mmio_args_regs base false kk _ (cmem (b_cpu b1)) _ (cmem (b_cpu b2)) (shows_same base _ _ _ (sy_1 _ _ _ (proj1 S)) (sy_2 _ _ _ (proj1 S)))) as AS.
  cbv zeta iota in AS. rewrite X, ARG in AS. inv AS. match goal with H: list_forall2 _ (_ :: nil) _ |- _ => inv H end. same_inj. exact X.
Qed.

(** What a return needs of the registers is the stack pointer. *)
Lemma after_sp s rs m rs' s': Smallstep.after_external L s (rs, m) s' -> rs' preg_sp = rs preg_sp -> exists s2, Smallstep.after_external L s (rs', m) s2.
Proof.
  intros A E. destruct s as [nb a1], s' as [nb' a']. cbn in A. destruct A as [A ->]. inv A. eexists (nb, _). split; [|reflexivity].
  econstructor; [assumption|]. match goal with I: Asm.inner_sp _ _ = Some _ |- _ => rewrite <- I end. f_equal. exact E.
Qed.

Lemma after_cpu s rs m s': Smallstep.after_external L s (rs, m) s' -> cregs s' = rs /\ cmem s' = m /\ fst s' = fst s.
Proof. destruct s as [nb a1], s' as [nb' a']. intros [A ->]. inv A. auto. Qed.

Lemma sync_write a n b1 b2 r rs m kk bb u j v: facts a n -> brel n b1 -> sync b1 b2 r -> designs <> nil ->
  Smallstep.at_external L (b_cpu b2) (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some bb -> rs Asm.PC = Vptr bb Ptrofs.zero ->
  asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil ->
  let rs1 := cregs (b_cpu b1) in let m1 := cmem (b_cpu b1) in
  Smallstep.at_external L (b_cpu b1) (rs1, m1) /\ rs1 Asm.PC = Vptr bb Ptrofs.zero /\
  (exists v1, asm_args (mmio_write_sig kk) rs1 m1 = Vint u :: Vint j :: v1 :: nil) /\
  exists s1, Smallstep.after_external L (b_cpu b1) (asm_ret (mmio_write_sig kk) Vundef rs1, m1) s1.
Proof.
  intros FA BR S NE AT FS PC ARG rs1 m1. destruct (cpu_state _ _ _ AT) as [-> ->].
  destruct (sync_pc _ _ _ _ _ FA BR S (ext_code asm se _ _ AT)) as (L1 & E).
  destruct (at_ext_same asm se _ _ _ AT L1 E) as [AT1 _]. fold rs1 m1 in AT1. assert (P1: rs1 Asm.PC = Vptr bb Ptrofs.zero) by (unfold rs1; congruence).
  split; [exact AT1|]. split; [exact P1|].
  assert (X: (exists k1 u1 j1 v1, asm_args (mmio_write_sig k1) rs1 m1 = Vint u1 :: Vint j1 :: v1 :: nil) /\
             exists s1, Smallstep.after_external L (b_cpu b1) (asm_ret (mmio_write_sig kk) Vundef rs1, m1) s1).
  { pose proof (proj1 BR) as EC. destruct (fc_step _ _ _ _ _ _ _ FA) as [(i & r0 & _ & F)|(l & t & n' & NC & ST)]; destruct n as [s0 p]; cbn [fst] in EC, F || cbn [fst] in EC; subst s0.
    - exfalso. exact (sd_final_noext DT _ _ _ F AT1).
    - inv ST; cbn [fst] in *.
      + exfalso. eapply (sd_at_external_nostep DT); eauto.
      + exfalso. match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT1) in N; apply N; eapply mmio_asm_write; [exact FS | exact P1] end.
      + exfalso. eapply NC; reflexivity.
      + exfalso. eapply NC; reflexivity.
      + exfalso. match goal with A: Smallstep.at_external _ _ (?rs0, ?m0), F: Genv.find_symbol _ (mmio_read_ident _) = Some ?b |- _ => destruct (cpu_state _ _ _ A) as [-> ->]; assert (EB: b = bb) by congruence; rewrite EB in F;
          exact (read_not_write designs p1 RW _ _ _ NE F FS) end.
      + match goal with A: Smallstep.at_external _ _ (?rs0, ?m0) |- _ => destruct (cpu_state _ _ _ A) as [-> ->] end.
        split; [do 4 eexists; eassumption|]. match goal with A: Smallstep.after_external _ _ _ _ |- _ => apply (after_sp _ _ _ _ _ A) end. rewrite !asm_ret_sp. reflexivity.
      + exfalso. match goal with A: Smallstep.at_external _ _ (?rs0, ?m0), F: Genv.find_symbol _ (mmio_read_ident _) = Some ?b |- _ => destruct (cpu_state _ _ _ A) as [-> ->]; assert (EB: b = bb) by congruence; rewrite EB in F;
          exact (read_not_write designs p1 RW _ _ _ NE F FS) end. }
  destruct X as ((k1 & u1 & j1 & v1 & X) & AF). split; [|exact AF].
  pose proof (mmio_args_regs base true kk _ m1 _ (cmem (b_cpu b2)) (shows_same base _ _ _ (sy_1 _ _ _ (proj1 S)) (sy_2 _ _ _ (proj1 S)))) as AS. fold rs1 in AS.
  cbv zeta iota in AS. pose proof (write_first k1 kk rs1 m1) as F2. rewrite X in F2. destruct (write_three kk rs1 m1) as (a1 & a2 & a3 & Y). rewrite Y in F2, AS |- *. cbn [firstn] in F2. injection F2 as <- <-.
  rewrite ARG in AS. inv AS. match goal with H: list_forall2 _ (_ :: _ :: nil) _ |- _ => inv H end. same_inj. eauto.
Qed.

(** The CPU can get its answer: the unit's store, if any, is defined. *)
Lemma answer_inv a l b rs m kk bb u j b': bstep a l b E0 b' -> (forall v, l <> Clock v) -> asks (b_cpu b) rs m kk bb u j ->
  exists m', cpu_sees base a (b_own b) m m' /\
    exists s', Smallstep.after_external L (b_cpu b) (asm_ret (mmio_read_sig kk) Vundef rs, m') s'.
Proof.
  intros ST NC ASK. pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC. destruct ASK as (AT & FS & PC & ARG).
  inv ST; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own] in *.
  - exfalso. eapply (sd_at_external_nostep DT); eauto.
  - exfalso. match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N (access_mmio p1 _ _ _ _ AC)) end.
  - exfalso. eapply NC; reflexivity.
  - match goal with A: UrsaBoard.asks _ _ _ _ _ _ _ _ _ |- _ => destruct A as (AT2 & _) end.
    pose proof (sd_at_external_determ DT _ _ _ AT2 AT) as EQ. injection EQ as -> ->.
    eexists. split; [eassumption|]. match goal with A: Smallstep.after_external _ _ _ _ |- _ => apply (after_sp _ _ _ _ _ A) end. rewrite !asm_ret_sp. reflexivity.
  - exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => tryif constr_eq A AT then fail else (pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> ->) end.
    match goal with F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_write_sig ?k) rs m = _, U: is_unit _ _ |- _ =>
      pose proof (access_write p1 _ _ _ _ _ _ _ F P A) as AC2; destruct U as [d D]; exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design designs _ _ D) AC2 AC) end.
Qed.

(** *** One step of both *)

Lemma image_ext m pm pm': image base m pm -> (forall z, pm' z = pm z) -> image base m pm'.
Proof. intros I E b o mv L. rewrite E. exact (I _ _ _ L). Qed.

Lemma alike_layout pm m1 m2 m2': alike pm m1 m2 -> shrinks m2 m2' -> placed base m2 m2' -> layout base m2'.
Proof. intros A SH PL. exact (layout_step base _ _ (al_layout2 _ _ _ _ A) SH PL). Qed.

Lemma sees_shaped a o m m': cpu_sees base a o m m' -> shaped m m'.
Proof.
  destruct o as [[[ch za] zd]|]; cbn.
  - intros (bl & ofs & _ & _ & ST). exact (shaped_store _ _ _ _ _ _ ST).
  - intros ->. exact (shaped_refl base m).
Qed.

(** After the unit's store the CPU's memory is the flat one again. *)
Lemma sees_image a o m m' pm0 pm: layout base m -> image base m pm0 -> near o pm0 pm -> cpu_sees base a o m m' ->
  (forall ch za zd, o = Some (ch, za, zd) -> exists pmx, pm = flat_write pmx za (size_chunk ch) zd) -> image base m' pm.
Proof.
  intros LA IM NR SE FL. destruct o as [[[ch za] zd]|]; cbn in NR, SE.
  - destruct SE as (bl & ofs & PE & V & ST). destruct (FL _ _ _ eq_refl) as (pmx & ->).
    eapply image_ext; [exact (store_image base ch m bl ofs a zd m' pm0 za (layout_realizes _ _ LA) IM PE V ST)|].
    intros z. destruct (classic (za <= z < za + size_chunk ch)) as [IN|OUT].
    + unfold flat_write. destruct (zle za z); [|lia]. destruct (zlt z (za + size_chunk ch)); [reflexivity | lia].
    + rewrite (NR z OUT). unfold flat_write. destruct (zle za z); [|reflexivity]. destruct (zlt z (za + size_chunk ch)); [lia | reflexivity].
  - subst. exact IM.
Qed.

Lemma enc_low kk a' z: 0 <= z < M64 -> encodes (penc base) (decode base kk a' z) (low_word kk z).
Proof. intros R. pose proof (same_bits base kk a' z R) as X. destruct kk; exact X. Qed.

Theorem sync_step a a2 n b1 b2 r l t2 b2' r': facts a n -> brel n b1 -> sync b1 b2 r ->
  xstep a2 l b2 r t2 b2' r' -> bplaced b2 b2' ->
  exists t1 b1', bstep a l b1 t1 b1' /\ bplaced b1 b1' /\ same_trace t1 t2 /\ sync0 b1' b2' r'.
Proof.
  intros FA BR S X PL. pose proof S as [[SD SP SO SN S1 S2 (pm0 & NR & AL)] SL]. destruct b1 as [s1 W1 pm1 o1].
  assert (PLC: forall b1', shaped (cmem (b_cpu b1')) (cmem (b_cpu b2')) -> bplaced (mkb s1 W1 pm1 o1) b1').
  { intros b1' SH. unfold UrsaBoard.bplaced, b_mem. eapply shaped_placed; [apply shaped_sym; exact (al_shape _ _ _ _ AL) | apply shaped_sym; exact SH | exact PL]. }
  inversion X as [s t s' W pm pm' o rx rx' M2 SH2 IM2 BY2 AG|b u b' rx B2|s rs m m' s' W pm o u kd w i kk bb j bts rx ASK2 IU WU CA RD PLT SE2 AF2|s rs m s' W pm o u kd w i kk bb j v rx z AT2 FS2 PC2 ARG2 IU WU WI1 WI2 IW IX IA IDL WD AF2];
    subst; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own] in *; subst.
  - (* the CPU *)
    destruct (sync_move _ _ _ _ _ _ _ FA BR S M2) as (t0 & s0 & M0). cbn [UrsaBoard.b_cpu] in M0.
    pose proof (move_own _ _ _ _ BR M0) as O. cbn [UrsaBoard.b_own] in O. subst o. cbn [near] in NR. subst pm0.
    assert (LA: layout base (cmem s')) by (exact (alike_layout _ _ _ _ AL (move_shrinks asm lib se _ _ _ M2) PL)).
    pose proof (shows_same base _ _ _ S1 S2) as RS.
    destruct (move_same base asm lib se APART RESP RLIB pm s1 t0 s0 s _ s' SN RS AL LA M0 M2) as [(t1 & s1' & M1 & T) _].
    destruct (move_same base asm lib se APART RESP RLIB pm s1 t1 s1' s _ s' SN RS AL LA M1 M2) as [_ AGR]. destruct (AGR T) as (_ & pmx & AX).
    destruct (AG s1 t1 s1' ltac:(constructor; [exact SN | exact SL | exact S1 | exact (al_shape _ _ _ _ AL) | exact (al_1 _ _ _ _ AL)]) M1 T) as (SH' & IM').
    exists t1, (mkb s1' W pm' None). split; [|split; [apply PLC; exact (al_shape _ _ _ _ AX) | split; [exact T|]]].
    + destruct M1 as [ST|q rr A N E F]; [apply b_prog; assumption | eapply b_lib; eauto].
    + assert (NB: fst s1' = fst s').
      { clear -M1 M2 SN. assert (Y: forall x t y, move x t y -> fst y = fst x).
        { intros [n1 a1] t [n2 a2] [ST|q rr _ _ _ F]; [destruct ST as [_ ->] | destruct F as [_ ->]]; reflexivity. }
        rewrite (Y _ _ _ M1), (Y _ _ _ M2). exact SN. }
      constructor; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own]; auto.
      exists pm'. split; [reflexivity|]. constructor; [exact (al_shape _ _ _ _ AX) | exact (al_layout _ _ _ _ AX) | exact IM' | assumption].
  - (* a clock cycle *)
    inv B2; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own] in *;
      try (exfalso; match goal with E: read_label _ _ _ = Clock _ |- _ => unfold read_label in E; destruct (_ && _) in E; discriminate E end).
    exists E0. eexists. split; [eapply b_cycle; try eassumption|split; [apply PLC; exact (al_shape _ _ _ _ AL) | split; [apply same_trace_refl|]]].
    + match goal with G: i_ar i = true -> _ |- _ => intros AR; destruct (G AR) as (rs & m & kk & bb & j & ASK & WI & IX) end.
      match goal with U: is_unit _ _ |- _ => destruct U as [d D] end.
      exists (cregs s1), (cmem s1), kk, bb, j. split; [|auto]. exact (sync_asks _ _ _ _ _ _ _ _ _ _ _ FA BR S (some_design designs _ _ D) ASK).
    + constructor; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own]; auto. exists pm0. split; [|exact AL].
      eapply (cycle_near base designs asm p1 hold _ (mkb s1 W pm o)); eassumption.
  - (* an answer *)
    pose proof IU as [d D]. pose proof (some_design designs _ _ D) as NE.
    pose proof (sync_asks _ _ _ _ _ _ _ _ _ _ _ FA BR S NE ASK2) as ASK1. cbn [UrsaBoard.b_cpu] in ASK1.
    assert (Y: exists m1', cpu_sees base a o (cmem s1) m1' /\ exists s1', Smallstep.after_external L s1 (asm_ret (mmio_read_sig kk) Vundef (cregs s1), m1') s1').
    { destruct (board_clocks base designs asm lib p1 hold RW a n (mkb s1 W pm o) u kd w i FA BR IU WU CA ltac:(intros _ C; cbn in *; congruence)) as (l1 & b1' & ST & LL & _).
      eapply (answer_inv a l1 (mkb s1 W pm o)); [exact ST | | exact ASK1]. intros v EV. subst l1. inv ST.
      - match goal with C1: c_reading (snd (fst ?w1)) = false, W1: W ?v = existT _ _ ?w1, W2: W ?u2 = existT _ _ ?w2, C2: c_reading (snd (fst ?w2)) = true |- _ =>
          destruct LL as [LL|(j1 & bits1 & LL)]; [injection LL as LL; rewrite LL, W2 in W1; pose proof (f_equal (@projT1 _ _) W1) as EK; cbn [projT1] in EK; subst; apply Eqdep.EqdepTheory.inj_pair2 in W1; subst; congruence
          | unfold read_label in LL; destruct (_ && _) in LL; discriminate LL] end.
      - match goal with E: read_label _ _ _ = Clock _ |- _ => unfold read_label in E; destruct (_ && _) in E; discriminate E end. }
    destruct Y as (m1' & SE1 & s0 & AF0).
    destruct (after_sp _ _ _ (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bts) (cregs s1)) _ AF0 ltac:(rewrite !asm_ret_sp; reflexivity)) as (s1' & AF1).
    destruct (cpu_state _ _ _ (proj1 ASK2)) as [-> ->]. destruct (after_cpu _ _ _ _ AF1) as (R1 & C1 & N1). destruct (after_cpu _ _ _ _ AF2) as (R2 & C2 & N2).
    destruct (answer_near base designs asm p1 hold n (mkb s1 W pm o) u kd w i BR IU WU RD) as (PM & FL). cbn [UrsaBoard.b_pm UrsaBoard.b_own] in PM, FL.
    assert (BT: 0 <= bts < M64) by (eapply port_range; eassumption).
    assert (SH: shaped m1' m') by (eapply shaped_trans; [apply shaped_sym; exact (sees_shaped _ _ _ _ SE1)|]; eapply shaped_trans; [exact (al_shape _ _ _ _ AL) | exact (sees_shaped _ _ _ _ SE2)]).
    exists E0. eexists. split; [eapply b_answer; eassumption|]. split; [apply PLC; cbn [UrsaBoard.b_cpu]; rewrite C1, C2; exact SH|]. split; [apply same_trace_refl|].
    constructor; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own]; auto.
    + congruence.
    + rewrite R1. apply shows_returned; [exact S1 | apply enc_low; exact BT].
    + rewrite R2. apply shows_returned; [exact S2 | apply enc_low; exact BT].
    + eexists. split; [reflexivity|]. rewrite C1, C2. change (s_m _ (wcycle kd i (with_mem kd w pm))) with (s_m _ (UrsaBoard.wcycle hold kd i (with_mem kd w pm))). rewrite PM. constructor.
      * exact SH.
      * exact (shaped_layout _ _ _ (sees_shaped _ _ _ _ SE1) (al_layout _ _ _ _ AL)).
      * exact (sees_image _ _ _ _ _ _ (al_layout _ _ _ _ AL) (al_1 _ _ _ _ AL) NR SE1 FL).
      * exact (sees_image _ _ _ _ _ _ (al_layout2 _ _ _ _ AL) (al_2 _ _ _ _ AL) NR SE2 FL).
  - (* a write *)
    pose proof IU as [d D]. pose proof (some_design designs _ _ D) as NE.
    destruct (sync_write _ _ _ _ _ _ _ _ _ _ _ _ FA BR S NE AT2 FS2 PC2 ARG2) as (AT1 & P1 & (v1 & A1) & s1' & AF1). cbn [UrsaBoard.b_cpu] in *.
    destruct (cpu_state _ _ _ AT2) as [-> ->]. destruct (after_cpu _ _ _ _ AF1) as (R1 & C1 & N1). destruct (after_cpu _ _ _ _ AF2) as (R2 & C2 & N2).
    assert (PM: s_m _ (UrsaBoard.wcycle hold kd i (with_mem kd w pm)) = pm).
    { apply (no_write hold kd i (with_mem kd w pm)). cbn [with_mem s_r]. rewrite IDL. discriminate. }
    exists E0. eexists. split; [eapply b_write; try eassumption|].
    { rewrite WD, (write_data _ _ _ _ _ _ A1). apply S1. }
    split; [apply PLC; cbn [UrsaBoard.b_cpu]; rewrite C1, C2; exact (al_shape _ _ _ _ AL)|]. split; [apply same_trace_refl|].
    constructor; cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own]; auto.
    + congruence.
    + rewrite R1. apply shows_returned; [exact S1 | exact I].
    + rewrite R2. apply shows_returned; [exact S2 | exact I].
    + exists pm0. rewrite C1, C2. split; [|exact AL]. change (wcycle kd i (with_mem kd w pm)) with (UrsaBoard.wcycle hold kd i (with_mem kd w pm)). rewrite PM. exact NR.
Qed.

(** The bits don't stop the board: each of its steps has some. *)
Lemma step_has_bits a a2 n b1 b2 r l t b2': facts a n -> brel n b1 -> sync b1 b2 r \/ over b2 ->
  bstep a2 l b2 t b2' -> bplaced b2 b2' -> exists b r', xstep a2 l b2 r t b r' /\ bplaced b2 b /\ b_cpu b = b_cpu b2'.
Proof.
  intros FA BR SO ST PL.
  (* the CPU by itself *)
  assert (CPU: forall s t0 s' W pm pm' o, b2 = mkb s W pm o -> b2' = mkb s' W pm' o -> move s t0 s' ->
            exists b r', xstep a2 Cpu b2 r t0 b r' /\ bplaced b2 b /\ b_cpu b = b_cpu b2').
  { intros s t0 s' W pm pm' o -> -> M. destruct SO as [S|(O & _)]; [|exfalso; exact (O _ _ M)].
    pose proof S as [[SD SP SO SN S1 S2 (pm0 & NR & AL)] SL]. cbn [UrsaBoard.b_cpu UrsaBoard.b_dev UrsaBoard.b_pm UrsaBoard.b_own] in *.
    destruct (sync_move _ _ _ _ _ _ _ FA BR S M) as (t1 & s1 & M1). pose proof (move_own _ _ _ _ BR M1) as OW. rewrite OW in SO. subst o. change (pm = pm0) in NR. rewrite <- NR in AL. clear NR pm0.
    destruct (bits_after base asm lib se APART RESP RLIB r pm s t0 s' S2 (al_2 _ _ _ _ AL) (al_layout2 _ _ _ _ AL) (alike_layout _ _ _ _ AL (move_shrinks asm lib se _ _ _ M) PL) M) as (r' & pm2 & BY & SH & IM & AG).
    exists (mkb s' W pm2 None), r'. split; [apply x_cpu; assumption|]. split; [exact PL | reflexivity]. }
  destruct ST as [s t0 s' W pm pm' o STP IM BY|s q t0 rr s' W pm pm' o AT N E AF IM BY|s W pm o u kd w i IU WU CA NRD AR|s rs m m' s' W pm o u kd w i kk bb j bts ASK IU WU CA RD PLT SE AF
                 |s rs m s' W pm o u kd w i kk bb j v AT FS PC ARG IU WU WI1 WI2 IW IX IA IDL ENC AF].
  - eapply CPU; try reflexivity. apply move_prog. exact STP.
  - eapply CPU; try reflexivity. eapply move_lib; eassumption.
  - eexists _, r. split; [apply x_cycle; eapply b_cycle; eassumption | split; [exact PL | reflexivity]].
  - eexists _, _. split; [eapply x_answer; eassumption | split; [exact PL | reflexivity]].
  - set (i' := mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) (r (data_reg kk)) (i_ar i) (i_aridx i)).
    eexists _, _. split; [eapply x_write with (i := i') (z := 0); try eassumption; reflexivity | split; [exact PL | reflexivity]].
Qed.

(** ** Runs *)

Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B0 := (board base designs asm lib p1 hold pi0).
(** [UrsaBoard.ursa_board_backed]. *)
Hypothesis GOOD: forall h0 t h, Closed.initial_state B0 h0 -> star (Closed.step B0) (Closed.globalenv B0) h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.

(** The run of [pi0] next to a run of [pi]. *)
Definition next_to (h0: bhist asm) (t: trace) (x: bhist asm * bits) : Prop :=
  exists t1 h1, star (Closed.step B0) tt h0 t1 h1 /\ same_trace t1 t /\
    (sync (bnow asm h1) (bnow asm (fst x)) (snd x) \/ over (bnow asm (fst x))).

Lemma next_step pi h0 t x t2 x': Closed.initial_state B0 h0 -> next_to h0 t x -> Closed.step (bits_board pi) tt x t2 x' -> next_to h0 (t ** t2) x'.
Proof.
  intros I0 (t1 & h1 & R & T & S) (l & b & X & PL & E). destruct (GOOD _ _ _ I0 R) as (_ & _ & n & FA & BR). destruct S as [S|O].
  - destruct (sync_step _ _ _ _ _ _ _ _ _ _ FA BR S X PL) as (t3 & b1 & ST & PL1 & T3 & S0).
    assert (R': star (Closed.step B0) tt h0 (t1 ** t3) (BThen asm h1 l t3 b1)) by (eapply star_right; [exact R | constructor; [exact ST | exact PL1] | reflexivity]).
    exists (t1 ** t3), (BThen asm h1 l t3 b1). split; [exact R'|]. split; [exact (same_trace_app base se _ _ _ _ T T3)|].
    destruct (GOOD _ _ _ I0 R') as (_ & _ & n' & FA' & BR'). rewrite E. cbn [bnow] in *. exact (sync_or_over _ _ _ _ _ FA' BR' S0).
  - assert (Z: t2 = E0 /\ b_cpu b = b_cpu (bnow asm (fst x))).
    { destruct O as (O1 & O2 & _). inversion X as [s t' s' W pm pm' o rx rx' M2 SH2 IM2 BY2 AG EL E1 EE|b0 u b' rx B2|s rs m m' s' W pm o u kd w i kk bb j bts rx ASK2 IU WU CA RD PLT SE2 AF2 EL E1 EE|s rs m s' W pm o u kd w i kk bb j v rx z AT2 FS2 PC2 ARG2 IU WU WI1 WI2 IW IX IA IDL WD AF2 EL E1 EE].
      - exfalso. rewrite <- E1 in O1. exact (O1 _ _ M2).
      - subst. split; [reflexivity|]. inv B2; try reflexivity; exfalso; match goal with E: read_label _ _ _ = Clock _ |- _ => unfold read_label in E; destruct (_ && _) in E; discriminate E end.
      - exfalso. rewrite <- E1 in O2. exact (O2 _ (proj1 ASK2)).
      - exfalso. rewrite <- E1 in O2. exact (O2 _ AT2). }
    destruct Z as (-> & EC). rewrite E0_right. exists t1, h1. split; [exact R|]. split; [exact T|]. right. rewrite E. cbn [bnow].
    unfold over, bfinal. rewrite EC. exact O.
Qed.

Lemma next_run pi h0 x t x': Closed.initial_state B0 h0 -> star (Closed.step (bits_board pi)) tt x t x' -> forall t0, next_to h0 t0 x -> next_to h0 (t0 ** t) x'.
Proof.
  intros I0. induction 1 as [x|x1 t1 x2 t2 x3 t ST _ IH E]; intros t0 N; [rewrite E0_right; exact N|]. subst t. rewrite <- Eapp_assoc. apply IH. eapply next_step; eauto.
Qed.

Lemma next_start pi x: Closed.initial_state (bits_board pi) x -> exists h0, Closed.initial_state B0 h0 /\ next_to h0 E0 x.
Proof.
  intros (b & E & I & SH). exists (BStart asm b). assert (I0: Closed.initial_state B0 (BStart asm b)) by (exists b; auto). split; [exact I0|].
  exists E0, (BStart asm b). split; [apply star_refl|]. split; [apply same_trace_refl|]. left. rewrite E. cbn [bnow].
  destruct I as (_ & LAY & _ & IM & _ & OW). split; [|reflexivity]. constructor; auto. exists (b_pm b). rewrite OW. split; [reflexivity|].
  constructor; [exact (shaped_refl base _) | exact LAY | exact IM | exact IM].
Qed.

(** What one can say of a run on the board with bits, after the events [t],
    at [x]. *)
Record as_source (pi: bstrategy asm) (t: trace) (x: bhist asm * bits) : Prop := {
  (** the events so far are the source's *)
  as_events: exists beh t1, program_behaves src beh /\ behavior_prefix t1 beh /\ same_trace t1 t;
  (** if the program has ended, the source ends so *)
  as_end: forall i, bfinal asm p1 (bnow asm (fst x)) i -> exists t1, program_behaves src (Terminates t1 i) /\ same_trace t1 t;
  (** and each step that the board has under this strategy, it has here *)
  as_steps: forall l t' b, bstep (pi (fst x)) l (bnow asm (fst x)) t' b -> bplaced (bnow asm (fst x)) b ->
    exists b' x', Closed.step (bits_board pi) tt x t' x' /\ bnow asm (fst x') = b' /\ b_cpu b' = b_cpu b
}.

Theorem every_strategy pi x0 t x: Closed.initial_state (bits_board pi) x0 -> star (Closed.step (bits_board pi)) tt x0 t x -> as_source pi t x.
Proof.
  intros I ST. destruct (next_start _ _ I) as (h0 & I0 & N0). destruct (next_run _ _ _ _ _ I0 ST _ N0) as (t1 & h1 & R & T & S). change (E0 ** t) with t in T.
  destruct (GOOD _ _ _ I0 R) as (FB & _ & n & FA & BR). constructor.
  - destruct (fb_events _ _ _ _ _ _ _ _ _ _ FB) as (beh & A & B). eauto.
  - intros i F. destruct S as [S|(_ & _ & O)]; [|destruct (O _ F)]. exists t1. split; [|exact T]. apply (fb_end _ _ _ _ _ _ _ _ _ _ FB).
    destruct (final_facts _ _ F) as (L2 & _ & RS2). destruct (goes_code _ _ _ FA BR) as [(i1 & F1)|(L1 & _)]; [|destruct S; congruence].
    destruct (final_facts _ _ F1) as (_ & _ & RS1). pose proof (shows_same base _ _ _ (sy_1 _ _ _ (proj1 S)) (sy_2 _ _ _ (proj1 S)) preg_int_res) as X.
    rewrite RS1, RS2 in X. same_inj. exact F1.
  - intros l t' b B PL. destruct (step_has_bits _ _ _ _ _ (snd x) _ _ _ FA BR S B PL) as (b' & r' & X & PL' & EC).
    exists b', (BThen asm (fst x) l t' b', r'). split; [exists l, b'; auto | auto].
Qed.

End ANY.

(** ** The theorem *)

Theorem ursa_any_strategy opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in let ge := Genv.globalenv se asm in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      (* instructions and functions have different addresses, and not 0 *)
      code_apart base ge ->
      (* what is not in the program goes by the bits: the built-in functions
         that it uses, and the library *)
      (forall ef, used ge ef -> respects base se ef) ->
      (forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg)) ->
      forall pi: bstrategy asm, let B := bits_board base designs asm lib p1 hold pi in
        forall x0 t x, Closed.initial_state B x0 -> star (Closed.step B) (Closed.globalenv B) x0 t x ->
          as_source base designs asm lib p1 hold src pi t x.
Proof.
  intros PV T OKS. destruct (ursa_board_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src se ge SAFE APART RESP RLIB pi B x0 t x I ST.
  destruct (X base lib hold SAFE) as (pi0 & Y). cbv zeta in Y.
  destruct (classic (exists h0, Closed.initial_state (board base designs asm lib p1 hold pi0) h0)) as [(h0 & I0)|N].
  - assert (RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) by (exact (proj1 (proj2 (Y h0 E0 h0 I0 (star_refl _ _ _))))).
    exact (every_strategy base designs asm lib p1 hold RW APART RESP RLIB src pi0 Y pi x0 t x I ST).
  - exfalso. apply N. destruct I as (b & _ & I & _). exists (BStart asm b), b. auto.
Qed.

(** If no event shows an address as that of a global, the events are the
    same. *)
Corollary same_events base se t1 t: Forall no_addr t1 -> Forall no_addr t -> same_trace base se t1 t -> t1 = t.
Proof. apply same_trace_eq. Qed.
