(** * Ursa Major: the board, with bits in the CPU's registers

    [UrsaBoard.ursa_board] says: there is a strategy such that every run of
    the board does what the source does.  A strategy says which 64-bit words
    from a unit are addresses.  What of the other strategies?

    As [UrsaBoard] states the board, a wrong strategy can make a wrong run.
    If it says that a number is an address, then a product of that number is
    undefined ([UrsaReadings.lost_product]), and not stuck.  The program can
    write it to a unit, and the rule for a write asks of the word on the bus
    only that it stands for the value, as any word does for an undefined one
    ([lost_write]).  Likewise for a byte of the memory that holds an undefined
    value.  On a real board the word is what the register holds.

    So here the registers hold bits, too ([xstep]):
    - the word that a unit gets is the one in the register;
    - after a step of the CPU the registers and the flat memory hold what
      the assembly semantics says, if it says something, for one reading of
      the bits as integers and pointers or for another ([agreed]);
    - a clock cycle of a unit changes no register, and an answer changes the
      result and the program counter.
    This restricts what stands for an undefined value, and nothing else:
    each step of [UrsaBoard.bstep] has such bits ([UrsaAnyStrategy.v]). *)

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
Require Import Conventions Conventions2 PregClass UrsaReadings UrsaReadStep UrsaReadCpu.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The registers at an access *)

(** The register with the result of a function, and the one with the third
    argument of [mmio_write]: the word for the unit. *)
Definition result_reg (sg: signature) : Asm.preg :=
  match map_rpair Asm.preg_of (loc_result sg) with One p => p | Twolong p _ => p end.
Definition data_reg (kk: mmio_kind) : Asm.preg :=
  match loc_arguments (mmio_write_sig kk) with
  | _ :: _ :: One (Locations.R r) :: nil => Asm.preg_of r
  | _ => Asm.PC
  end.

(** The registers after a call that returns the word [z]. *)
Definition returned (sg: signature) (z: Z) (r: bits) : bits :=
  fun p => if Asm.preg_eq p Asm.PC then r preg_ra else if Asm.preg_eq p (result_reg sg) then z else r p.

(** A 32-bit result is the low half of the word. *)
Definition low_word (kk: mmio_kind) (z: Z) : Z := match kk with MK_i32 | MK_f32 => z mod Int.modulus | _ => z end.

Lemma shows_returned base sg v z rs r: shows base rs r -> encodes (penc base) v z -> shows base (asm_ret sg v rs) (returned sg z r).
Proof.
  intros SH E p. destruct (loc_result_one sg) as (r0 & L & _). unfold asm_ret, returned, result_reg. rewrite L. cbn [map_rpair Asm.set_pair].
  unfold Asm.Pregmap.set at 1. destruct (Asm.PregEq.eq p Asm.PC); destruct (Asm.preg_eq p Asm.PC); try congruence; [apply SH|].
  unfold Asm.Pregmap.set. destruct (Asm.PregEq.eq p (Asm.preg_of r0)); destruct (Asm.preg_eq p (Asm.preg_of r0)); try congruence. apply SH.
Qed.

Lemma write_data kk rs m u j v: asm_args (mmio_write_sig kk) rs m = u :: j :: v :: nil -> v = rs (data_reg kk).
Proof. unfold asm_args, data_reg, loc_arguments; loc_arguments_abi; destruct kk; cbn; intros E; injection E as <- <- <-; reflexivity. Qed.

(** The arguments that say which register, and of which unit, are in registers. *)
Lemma mmio_args_regs base (w: bool) kk rs1 m1 rs2 m2: regs_same base rs1 rs2 ->
  let sg := if w then mmio_write_sig kk else mmio_read_sig kk in list_forall2 (same base) (asm_args sg rs1 m1) (asm_args sg rs2 m2).
Proof.
  intros R. destruct w; cbv zeta iota; unfold asm_args, loc_arguments; loc_arguments_abi; destruct kk; cbn; repeat (constructor; [apply R|]); constructor.
Qed.

(** ** The board *)

Section BITS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation bstate := (bstate asm).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation asks := (asks asm p1).
Notation wcycle := (wcycle hold).
Notation shows := (shows base).
Notation cregs := (c_regs asm).
Notation cmem := (c_mem asm).
Notation move := (move asm lib se).
Notation mkb := (mkb asm).

(** A step of the board, with the bits in the CPU's registers before and
    after. *)
Inductive xstep (a: prov) : label -> bstate -> bits -> trace -> bstate -> bits -> Prop :=
  (* the CPU by itself *)
  | x_cpu s t s' W pm pm' o r r':
      move s t s' -> shows (cregs s') r' -> image base (cmem s') pm' -> bytes pm' ->
      agreed base asm lib se r pm s t r' pm' ->
      xstep a Cpu (mkb s W pm o) r t (mkb s' W pm' o) r'
  (* a clock cycle of a wrapper *)
  | x_cycle b u b' r: bstep a (Clock u) b E0 b' -> xstep a (Clock u) b r E0 b' r
  (* the CPU gets an answer: the word that the port has latched *)
  | x_answer s rs m m' s' W pm o u kd w i kk bb j bits r:
      asks s rs m kk bb u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = true ->
      plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees base a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      xstep a (read_label u j bits) (mkb s W pm o) r E0
        (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') None)
        (returned (mmio_read_sig kk) (low_word kk bits) r)
  (* a write of the CPU: the unit gets the word in the register *)
  | x_write s rs m s' W pm o u kd w i kk bb j v r z:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some bb -> rs Asm.PC = Vptr bb Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false ->
      r_fsm (snd (fst (fst w))) = IDLE -> i_wdata i = r (data_reg kk) ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      xstep a Cpu (mkb s W pm o) r E0
        (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') o)
        (returned (mmio_write_sig kk) z r).

(** The board's steps are among those of [UrsaBoard]. *)
Theorem xstep_board a l b r t b' r': xstep a l b r t b' r' -> shows (cregs (b_cpu asm b)) r -> bstep a l b t b'.
Proof.
  intros X SH. inv X.
  - match goal with M: UrsaReadCpu.move _ _ _ _ _ _ |- _ => inv M end; [apply b_prog; assumption | eapply b_lib; eauto].
  - assumption.
  - eapply b_answer; eauto.
  - eapply b_write; eauto. match goal with E: i_wdata i = _, A: asm_args _ _ _ = _ |- _ => rewrite E, (write_data _ _ _ _ _ _ A) end.
    match goal with AT: Smallstep.at_external _ _ _ |- _ => destruct s as [nb0 s0]; inv AT end. apply SH.
Qed.

(** The rule of [UrsaBoard] doesn't say so.  If the program writes a word
    that a wrong strategy has lost, then the unit can get any word [z]. *)
Theorem lost_write a s rs m s' W pm o u kd w i kk bb j z:
  Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some bb -> rs Asm.PC = Vptr bb Ptrofs.zero ->
  asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: Vundef :: nil -> is_unit designs u -> W u = existT _ kd w ->
  window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false ->
  r_fsm (snd (fst (fst w))) = IDLE -> i_wdata i = z ->
  Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
  bstep a Cpu (mkb s W pm o) E0
    (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') o).
Proof. intros. eapply b_write; eauto. exact I. Qed.

(** ** What a cycle of a wrapper does to the flat memory *)

(** The flat memory [pm] is ahead of the CPU's, which [pm0] holds, by the
    store that a unit makes. *)
Definition near (o: option (memory_chunk * Z * Z)) (pm0 pm: Z -> Z) : Prop :=
  match o with
  | None => pm = pm0
  | Some (ch, za, _) => forall z, ~ (za <= z < za + size_chunk ch) -> pm z = pm0 z
  end.

Lemma no_write kd i (S: wsys kd): r_fsm (s_r _ S) <> WRITE -> s_m _ (wcycle kd i S) = s_m _ S.
Proof.
  intros F. unfold UrsaBoard.wcycle. cbn [step s_m]. unfold mem_next, bdone, isst. destruct (state_eq _ _); [contradiction|]. rewrite andb_false_r. reflexivity.
Qed.

Notation brel := (brel base designs asm p1).

(** What a write to the flat memory leaves alone. *)
Lemma wr_outside pm a x n (sec: bool) z: size_ok n -> 0 <= a -> a + n <= 2 ^ 64 -> (sec = true -> w_two a n = true) -> ~ (a <= z < a + n) ->
  wr_word pm (w_word a sec) (w_wdata a x sec) (w_wstrb a n sec) z = pm z.
Proof.
  intros S A R T O. assert (N: 1 <= n) by (unfold size_ok in S; lia).
  rewrite (transfer pm a n x sec (w_word a sec) z S) by (destruct sec; [rewrite (word_second a n A R S (T eq_refl)); lia | rewrite word_first by lia; lia]).
  destruct (_ && _); [|reflexivity]. unfold flat_write. destruct (zle a z); [|reflexivity]. destruct (zlt z (a + n)); [lia | reflexivity].
Qed.

(** The wrapper [w] of a unit, in a state that belongs to a run. *)
Lemma cycle_near n b u kd w i pm0: brel n b -> is_unit designs u -> b_dev asm b u = existT _ kd w ->
  let S := with_mem kd w (b_pm asm b) in
  near (b_own asm b) pm0 (b_pm asm b) ->
  near (match posting kd S with Some x => Some x | None => b_own asm b end) pm0 (s_m _ (wcycle kd i S)).
Proof.
  intros [EC MODE] [[kd0 f] DU] WU S NR.
  assert (SAME: r_fsm (s_r _ S) <> WRITE -> (posting kd S = None \/ b_own asm b = None) ->
    near (match posting kd S with Some x => Some x | None => b_own asm b end) pm0 (s_m _ (wcycle kd i S))).
  { intros F [P|O]; rewrite (no_write kd i S F).
    - rewrite P. exact NR.
    - rewrite O in NR |- *. cbn [near] in NR. destruct (posting kd S) as [[[ch za] zd]|]; cbn [near]; [intros z _; cbn; congruence | exact NR]. }
  assert (QUIET: forall e, quiet kd e S -> near (match posting kd S with Some x => Some x | None => b_own asm b end) pm0 (s_m _ (wcycle kd i S))).
  { intros e Q. apply SAME; [rewrite (re_fsm _ _ (qu_rest _ _ _ Q)); discriminate|]. left. unfold posting. rewrite (qu_post _ _ _ Q). reflexivity. }
  assert (SAMEKD: forall w0 : parts kd0, b_dev asm b u = existT _ kd0 w0 -> exists E: kd0 = kd, w = eq_rect _ parts w0 _ E).
  { intros w0 E0. rewrite WU in E0. pose proof (f_equal (@projT1 _ _) E0) as EK. cbn [projT1] in EK. subst kd0. apply Eqdep.EqdepTheory.inj_pair2 in E0. exists eq_refl. exact E0. }
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & P0 & PR & AT & AC & WIN & OT & PH)].
  { destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & _ & _ & QQ). destruct (SAMEKD _ A) as (EK & EW). subst kd0. cbn in EW. subst w0. exact (QUIET e (QQ _)). }
  destruct (Int.eq_dec u u0) as [->|NE].
  2: { destruct (OT u kd0 f NE DU) as (w0 & e3 & e4 & A & _ & _ & QQ). destruct (SAMEKD _ A) as (EK & EW). subst kd0. cbn in EW. subst w0. exact (QUIET e4 (QQ _)). }
  rewrite DU in D0. injection D0 as <- <-. destruct (SAMEKD _ W0) as (EK & EW). subst kd0. cbn in EW. subst w1. fold S in PH.
  inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE|O IM BY R P1 WA RE|s1 ch src nx za zd O IM BY P1 ST SI RE NI J PS|O IM BY R PO WA _ X PS JW SH|ch src nx za zd pmx O IM BY MS ST R PO WA _ X J BF PS LT].
  - apply SAME; [|auto]. pose proof (li_fsm _ _ _ _ _ LI) as LF. destruct (r_fsm (s_r _ S)); try contradiction; discriminate.
  - apply SAME; [|auto]. rewrite (re_fsm _ _ R). discriminate.
  - assert (NP: posting kd S = None).
    { unfold posting. destruct (isst (r_fsm (s_r _ S)) IDLE) eqn:E; [apply isst_iff in E; contradiction|]. rewrite andb_false_r. reflexivity. }
    destruct (state_eq (r_fsm (s_r _ S)) WRITE) as [F|F]; [|apply SAME; auto].
    rewrite NP. rewrite O in NR |- *. cbn [near] in *. intros z OUT. rewrite <- (NR z OUT).
    pose proof (si_fsm _ _ _ _ _ _ _ _ SI) as LF. rewrite F in LF. destruct LF as (A & D & SZ & AW & DW & M & TW).
    destruct ST as (_ & _ & RT & _ & G0 & G1). destruct (view_get kd _ _ (kreg_index KRret) KRret _ PS eq_refl RT) as [_ V3].
    change (v_ret (uview_of kd (s_u _ s1)) = za) in V3. rewrite V3 in AW, DW, TW.
    unfold UrsaBoard.wcycle. cbn [step s_m]. unfold mem_next. destruct (bdone _ i S); [|reflexivity].
    destruct AW as [[_ ->]|[_ ->]]; [reflexivity|]. destruct DW as [[_ ->]|[_ ->]]; [reflexivity|].
    apply wr_outside; auto. unfold size_ok. destruct ch; cbn; auto.
  - apply SAME; [|auto]. rewrite (re_fsm _ _ R). discriminate.
  - apply SAME; [rewrite (re_fsm _ _ R); discriminate|]. left. unfold posting. rewrite PO. reflexivity.
Qed.

(** When the CPU gets its answer, the memory is at rest, and the store, if
    there was one, is there. *)
Lemma answer_near n b u kd w i: brel n b -> is_unit designs u -> b_dev asm b u = existT _ kd w -> c_reading (snd (fst w)) = true ->
  s_m _ (wcycle kd i (with_mem kd w (b_pm asm b))) = b_pm asm b /\
  forall ch za zd, b_own asm b = Some (ch, za, zd) -> exists pmx, b_pm asm b = flat_write pmx za (size_chunk ch) zd.
Proof.
  intros [EC MODE] [[kd0 f] DU] WU RD. set (S := with_mem kd w (b_pm asm b)).
  assert (NQ: forall e, ~ quiet kd e S) by (intros e QQ; pose proof (qu_read _ _ _ QQ) as X; change (c_reading (snd (fst w)) = false) in X; congruence).
  assert (SAMEKD: forall w0 : parts kd0, b_dev asm b u = existT _ kd0 w0 -> exists E: kd0 = kd, w = eq_rect _ parts w0 _ E).
  { intros w0 E0. rewrite WU in E0. pose proof (f_equal (@projT1 _ _) E0) as EK. cbn [projT1] in EK. subst kd0. apply Eqdep.EqdepTheory.inj_pair2 in E0. exists eq_refl. exact E0. }
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & P0 & PR & AT & AC & WIN & OT & PH)].
  { exfalso. destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & _ & _ & QQ). destruct (SAMEKD _ A) as (EK & EW). subst kd0. cbn in EW. subst w0. exact (NQ e (QQ _)). }
  destruct (Int.eq_dec u u0) as [->|NE].
  2: { exfalso. destruct (OT u kd0 f NE DU) as (w0 & e3 & e4 & A & _ & _ & QQ). destruct (SAMEKD _ A) as (EK & EW). subst kd0. cbn in EW. subst w0. exact (NQ e4 (QQ _)). }
  rewrite DU in D0. injection D0 as <- <-. destruct (SAMEKD _ W0) as (EK & EW). subst kd0. cbn in EW. subst w1. fold S in PH.
  assert (RD2: c_reading (s_c _ S) = true) by exact RD.
  inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE|O IM BY R P1 WA RE|s1 ch src nx za zd O IM BY P1 ST SI RE|O IM BY R PO WA _ X PS JW SH|ch src nx za zd pmx O IM BY MS ST R PO WA _ X J BF PS LT]; try congruence.
  - split; [apply (no_write kd i S); rewrite (re_fsm _ _ R); discriminate|]. intros ch za zd E. congruence.
  - split; [apply (no_write kd i S); rewrite (re_fsm _ _ R); discriminate|]. intros ch0 za0 zd0 E. rewrite O in E. injection E as <- <- <-. exists pmx. exact MS.
Qed.

End BITS.
