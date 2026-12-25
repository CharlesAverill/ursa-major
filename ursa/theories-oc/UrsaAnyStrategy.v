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

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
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

End ANY.
