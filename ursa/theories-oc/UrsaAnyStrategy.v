(** * Ursa Major: every strategy

    [ursa_any_strategy]: a run of the board with bits in the CPU's registers
    ([UrsaBitsBoard]) does what the source does, for _every_ strategy, as
    far as it goes.  A strategy can make the assembly semantics stuck, which
    no processor is; it can't make it do something else.

    The proof is that of [UrsaAnyDevice], for any device on bits.  Here is
    what makes the wrappers one ([units]): their runs on [UrsaBoard]'s board
    are runs of that device ([follow]) and back ([step_old]), and the strategy
    that [ursa_board] gives is a good one ([units_good]).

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
Require Import Conventions Conventions2 PregClass UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard.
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

(** ** The units are a device *)

(** The state of the wrappers, and the store that one of them has made for its
    unit since the CPU began to wait.  Their steps are those of
    [UrsaBoard.bstep]. *)
Definition units : device :=
  {| dv_state := (bdev * option (memory_chunk * Z * Z))%type;
     dv_init x := (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, fst x u = existT _ kd w /\ reset_ok kd w) /\ snd x = None;
     dv_act := int;
     dv_run u req x pm x' pm' := exists kd w i,
       is_unit designs u /\ fst x u = existT _ kd w /\ calm i /\ c_reading (snd (fst w)) = false /\
       (i_ar i = true -> exists j, req = Some (u, j) /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) /\
       let S := with_mem kd w pm in let S' := wcycle kd i S in
       x' = (bupd (fst x) u (existT _ kd (parts_of kd S')), match posting kd S with Some y => Some y | None => snd x end) /\ pm' = s_m _ S';
     dv_read r x pm z x' pm' := exists kd w i,
       is_unit designs (fst r) /\ fst x (fst r) = existT _ kd w /\ calm i /\ c_reading (snd (fst w)) = true /\
       plat (existT _ kd (fst (fst (fst w)))) = Some z /\
       let S' := wcycle kd i (with_mem kd w pm) in x' = (bupd (fst x) (fst r) (existT _ kd (parts_of kd S')), None) /\ pm' = s_m _ S';
     dv_write r z x pm x' pm' := exists kd w i,
       is_unit designs (fst r) /\ fst x (fst r) = existT _ kd w /\ window (Int.unsigned (snd r)) /\ window (i_aridx i) /\
       i_wr i = true /\ i_widx i = Int.unsigned (snd r) /\ i_ar i = false /\ r_fsm (snd (fst (fst w))) = IDLE /\ i_wdata i = z /\
       let S' := wcycle kd i (with_mem kd w pm) in x' = (bupd (fst x) (fst r) (existT _ kd (parts_of kd S')), snd x) /\ pm' = s_m _ S' |}.

Notation ghist := (ghist units asm).
Notation gnow := (gnow units asm).
Notation gstep := (gstep units base asm lib (erased p1)).
Notation gets := (gets asm (erased p1)).
Notation puts := (puts asm (erased p1)).
Notation over := (over asm (erased p1)).
Notation D := (device_board units base asm lib (erased p1)).
Notation g_cpu := (g_cpu units asm).
Notation g_regs := (g_regs units asm).
Notation g_dev := (g_dev units asm).
Notation g_pm := (g_pm units asm).
Notation mkg := (mkg units asm).

(** The same states, histories and strategies. *)
Definition ob (g: gstate units asm) : bstate := mkb (g_cpu g) (fst (g_dev g)) (g_pm g) (snd (g_dev g)).
Definition olab (l: glabel units) : label :=
  match l with GCpu _ | GWrite _ _ _ _ => Cpu | GRun _ u => Clock u | GRead _ _ r z => read_label (fst r) (snd r) z end.
Fixpoint oh (h: ghist) : bhist asm :=
  match h with GStart _ _ g => BStart asm (ob g) | GThen _ _ h l t g => BThen asm (oh h) (olab l) t (ob g) end.
Definition lift (pi: bstrategy asm) : strategy units asm := fun h l v m =>
  match l with
  | GCpu _ => m = cmem (g_cpu (gnow h))
  | GRead _ kk r z => v = decode base kk (prov_at (snd r) (pi (oh h))) z /\ cpu_sees base (pi (oh h)) (snd (g_dev (gnow h))) (cmem (g_cpu (gnow h))) m
  | _ => True
  end.

Lemma oh_now h: bnow asm (oh h) = ob (gnow h).
Proof. destruct h; reflexivity. Qed.

Lemma cpu_state s rs m: Smallstep.at_external L s (rs, m) -> rs = cregs s /\ m = cmem s.
Proof. destruct s as [nb s]. intros AT. inv AT. auto. Qed.

Lemma gets_asks s kk r: gets s kk r <-> exists bb, asks s (cregs s) (cmem s) kk bb (fst r) (snd r).
Proof. split; [intros ((AT & bb & FS & PC) & ARG); exists bb; repeat split; assumption | intros (bb & AT & FS & PC & ARG); split; [split; eauto | exact ARG]]. Qed.

Lemma asks_gets s rs m kk bb u j: asks s rs m kk bb u j -> gets s kk (u, j).
Proof. intros A. destruct (cpu_state _ _ _ (proj1 A)) as [-> ->]. apply gets_asks. eauto. Qed.

(** A step of the one is a step of the other. *)
Lemma step_old pi h l t g: gstep (lift pi h) l (gnow h) t g -> xstep (pi (oh h)) (olab l) (ob (gnow h)) (g_regs (gnow h)) t (ob g) (g_regs g).
Proof.
  unfold lift. generalize (pi (oh h)). intros a X. revert X. generalize (gnow h). intros g0 X.
  inversion X as [s r d pm m t0 s' r' pm' A2 RD2 M2 SH2 IM2 BY2 AG|s r d pm x req d' pm' RQ RUN|s r d pm kk i z d' pm' v m s' G2 DR A2 E2 RD2 AF2|s r d pm kk i v z d' pm' s' P2 DW AF2]; subst; cbn [olab ob UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm] in *.
  - try subst m. rewrite wm_same in *. unfold ob; cbn. apply x_cpu; assumption.
  - destruct RUN as (kd & w & i & IU & WU & CA & NRD & AR & -> & ->). unfold ob; cbn. apply x_cycle. apply b_cycle; auto.
    intros E. destruct (AR E) as (j & -> & WI & IX). destruct (RQ _ eq_refl) as (kk & G). apply gets_asks in G. destruct G as (bb & G). eauto 10.
  - destruct DR as (kd & w & i0 & IU & WU & CA & NRD & PLT & -> & ->). destruct A2 as [-> SE]. apply gets_asks in G2. destruct G2 as (bb & G). unfold ob; cbn. eapply x_answer; eassumption.
  - destruct DW as (kd & w & i0 & IU & WU & WI1 & WI2 & IW & IX & IA & IDL & WD & -> & ->). destruct P2 as ((AT & bb & FS & PC) & ARG). unfold ob; cbn. eapply x_write; eassumption.
Qed.

(** ** The strategy of [ursa_board] *)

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

(** The CPU does not wait then: its memory is the flat one. *)
Lemma move_own n b t s: brel n b -> move (b_cpu b) t s -> b_own b = None.
Proof.
  intros [_ [(O & _)|(u & kd & f & w & e2 & e & rs & m & j & _ & _ & _ & _ & AT & AC & _)]] M; [exact O|]. exfalso.
  destruct M as [ST|q r A N _ _]; [eapply (sd_at_external_nostep DT); eauto|]. rewrite (sd_at_external_determ DT _ _ _ A AT) in N. exact (N (access_mmio p1 _ _ _ _ AC)).
Qed.

(** *** Accesses *)

Lemma write_first k1 k2 rs m: firstn 2 (asm_args (mmio_write_sig k1) rs m) = firstn 2 (asm_args (mmio_write_sig k2) rs m).
Proof. unfold asm_args, loc_arguments; loc_arguments_abi; destruct k1, k2; reflexivity. Qed.

(** What a return needs of the registers is the stack pointer. *)
Lemma after_sp s rs m rs' s': Smallstep.after_external L s (rs, m) s' -> rs' preg_sp = rs preg_sp -> exists s2, Smallstep.after_external L s (rs', m) s2.
Proof.
  intros A E. destruct s as [nb a1], s' as [nb' a']. cbn in A. destruct A as [A ->]. inv A. eexists (nb, _). split; [|reflexivity].
  econstructor; [assumption|]. match goal with I: Asm.inner_sp _ _ = Some _ |- _ => rewrite <- I end. f_equal. exact E.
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

Lemma image_ext m pm pm': image base m pm -> (forall z, pm' z = pm z) -> image base m pm'.
Proof. intros I E b o mv L. rewrite E. exact (I _ _ _ L). Qed.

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

(** At an access the next step of [UrsaWords.nstep] is that access. *)
Lemma at_access a n b q: facts a n -> brel n b -> Smallstep.at_external L (b_cpu b) q -> mmio_asm se q ->
  designs <> nil /\
  ((exists kk bb u j, Genv.find_symbol se (mmio_read_ident kk) = Some bb /\ fst q Asm.PC = Vptr bb Ptrofs.zero /\ asm_args (mmio_read_sig kk) (fst q) (snd q) = Vint u :: Vint j :: nil) \/
   (exists kk bb u j v s', Genv.find_symbol se (mmio_write_ident kk) = Some bb /\ fst q Asm.PC = Vptr bb Ptrofs.zero /\ asm_args (mmio_write_sig kk) (fst q) (snd q) = Vint u :: Vint j :: v :: nil /\
      Smallstep.after_external L (b_cpu b) (asm_ret (mmio_write_sig kk) Vundef (fst q), snd q) s')).
Proof.
  intros FA [EC _] AT MM. destruct n as [s0 p]. cbn [fst] in EC. subst s0. destruct (fc_step _ _ _ _ _ _ _ FA) as [(i & r0 & _ & F)|(l & t & n' & NC & ST)]; [exfalso; exact (sd_final_noext DT _ _ _ F AT)|].
  inv ST; [exfalso; eapply (sd_at_external_nostep DT); eauto|..]; try (exfalso; eapply NC; reflexivity);
    match goal with A: Smallstep.at_external _ _ ?q2 |- _ => tryif constr_eq q2 q then fail else pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ | _ => idtac end; try subst q; cbn [fst snd].
  - contradiction.
  - match goal with U: is_unit _ _ |- _ => destruct U as [d DU] end. split; [exact (some_design designs _ _ DU)|]. left. eauto 10.
  - match goal with U: is_unit _ _ |- _ => destruct U as [d DU] end. split; [exact (some_design designs _ _ DU)|]. right. do 6 eexists. eauto.
  - match goal with U: is_unit _ _ |- _ => destruct U as [d DU] end. split; [exact (some_design designs _ _ DU)|]. left. eauto 10.
Qed.

Section RUNS.

Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B0 := (board base designs asm lib p1 hold pi0).
(** [UrsaBoard.ursa_board_backed]. *)
Hypothesis GOOD: forall h0 t h, Closed.initial_state B0 h0 -> star (Closed.step B0) (Closed.globalenv B0) h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.

Lemma run_old h0 t h: star (Closed.step (D (lift pi0))) tt h0 t h -> shows (cregs (g_cpu (gnow h0))) (g_regs (gnow h0)) ->
  star (Closed.step B0) tt (oh h0) t (oh h) /\ shows (cregs (g_cpu (gnow h))) (g_regs (gnow h)).
Proof.
  intros ST. induction ST as [h|h1 t1 h2 t2 h3 t ST _ IH E]; intros SH; [split; [apply star_refl | exact SH]|]. inversion ST as [h l t0 g X PL]; subst.
  pose proof (xstep_board _ _ _ _ _ _ _ _ _ _ _ _ _ (step_old _ _ _ _ _ X) SH) as X2. destruct (IH (step_shows _ _ _ _ _ _ _ _ _ _ X SH)) as (R & S3).
  split; [|exact S3]. eapply star_step; [|exact R | reflexivity]. cbn [oh]. constructor; rewrite oh_now; assumption.
Qed.

Lemma run_backed h0 t h: Closed.initial_state (D (lift pi0)) h0 -> star (Closed.step (D (lift pi0))) tt h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t (oh h) /\ exists n, facts (pi0 (oh h)) n /\ brel n (ob (gnow h)).
Proof.
  intros (g & -> & Q & [DV OW] & LA & IM & BY & SH) ST. destruct (run_old _ _ _ ST SH) as (R & _).
  destruct (GOOD (oh (GStart _ _ g)) t (oh h)) as (FB & _ & n & FA & BR); [|exact R | rewrite oh_now in BR; eauto].
  exists (ob g). split; [reflexivity|]. repeat (split; auto).
Qed.

Theorem units_good h0 t h: Closed.initial_state (D (lift pi0)) h0 -> star (Closed.step (D (lift pi0))) tt h0 t h -> good units base asm lib (erased p1) src (lift pi0) t h.
Proof.
  intros I ST. destruct (run_backed _ _ _ I ST) as (FB & n & FA & BR). destruct FB as [EV EN _ _ _]. rewrite oh_now in *.
  assert (ACC: forall id, calls asm (erased p1) (g_cpu (gnow h)) id -> mmio_asm se (cregs (g_cpu (gnow h)), cmem (g_cpu (gnow h))) -> _) by
    (intros id (AT & _) MM; exact (at_access _ _ _ _ FA BR AT MM)).
  constructor; auto.
  - destruct (goes _ _ _ FA BR) as [F|[(t2 & s' & M)|X]]; [auto | right; left | auto].
    exists (cmem (g_cpu (gnow h))), t2, s'. split; [reflexivity|]. rewrite wm_same. split; [|exact M]. split; [exact (shaped_refl base _)|].
    pose proof (move_own _ _ _ _ BR M) as O. destruct BR as [_ [(_ & IM & _)|(u & kd & f & w & e2 & e & rs & m & j & _ & _ & _ & _ & AT & AC & _)]]; [exact IM|]. exfalso.
    destruct M as [ST1|q r A N _ _]; [eapply (sd_at_external_nostep DT); eauto|]. rewrite (sd_at_external_determ DT _ _ _ A AT) in N. exact (N (access_mmio p1 _ _ _ _ AC)).
  - intros kk C. pose proof C as (_ & bb & FS & PC). destruct (ACC _ C ltac:(eapply mmio_asm_read; eassumption)) as (NE & [(k & b & u & j & _ & _ & A)|(k & b & u & j & v & s' & FS2 & PC2 & _)]); cbn [fst snd] in *.
    + exists (u, j). split; [exact C|]. rewrite (read_same kk k). exact A.
    + exfalso. assert (b = bb) by congruence. subst b. exact (read_not_write designs p1 RW _ _ _ NE FS FS2).
  - intros kk C. pose proof C as (_ & bb & FS & PC). destruct (ACC _ C ltac:(eapply mmio_asm_write; eassumption)) as (NE & [(k & b & u & j & FS2 & PC2 & _)|(k & b & u & j & v & s' & _ & _ & A & AF)]); cbn [fst snd] in *.
    + exfalso. assert (b = bb) by congruence. subst b. exact (read_not_write designs p1 RW _ _ _ NE FS2 FS).
    + split; [|apply (after_sp _ _ _ _ _ AF); rewrite !asm_ret_sp; reflexivity]. pose proof (write_first k kk (cregs (g_cpu (gnow h))) (cmem (g_cpu (gnow h)))) as F2.
      destruct (write_three kk (cregs (g_cpu (gnow h))) (cmem (g_cpu (gnow h)))) as (a1 & a2 & a3 & Y). rewrite A, Y in F2. injection F2 as <- <-. exists (u, j), a3. split; [exact C | exact Y].
  - intros kk [u j] z d' pm' GG (kd & w & i & IU & WU & CA & NRD & PLT & -> & ->). apply gets_asks in GG. destruct GG as (bb & ASK). cbn [fst snd] in *.
    pose proof (answer_near base designs asm p1 hold n _ u kd w i BR IU WU NRD) as (PM & FL & pm0 & NR & IM0).
    destruct (board_clocks base designs asm lib p1 hold RW (pi0 (oh h)) n (ob (gnow h)) u kd w i FA BR IU WU CA ltac:(intros _ C; cbn in *; congruence)) as (l1 & b1' & S1 & LL & _).
    assert (NC: forall v, l1 <> Clock v).
    { intros v ->. inv S1.
      - match goal with C1: c_reading (snd (fst ?w1)) = false, W1: _ ?v = existT _ _ ?w1 |- _ =>
          destruct LL as [LL|(j1 & bits1 & LL)]; [injection LL as LL; subst; change (fst (g_dev (gnow h)) u = existT _ kd w) in WU; rewrite WU in W1; pose proof (f_equal (@projT1 _ _) W1) as EK; cbn [projT1] in EK; subst; apply Eqdep.EqdepTheory.inj_pair2 in W1; subst; congruence
          | unfold read_label in LL; destruct (_ && _) in LL; discriminate LL] end.
      - match goal with E: read_label _ _ _ = Clock _ |- _ => unfold read_label in E; destruct (_ && _) in E; discriminate E end. }
    destruct (answer_inv _ _ _ _ _ _ _ _ _ _ S1 NC ASK) as (m' & SE & s0 & AF0). cbn [ob UrsaBoard.b_own UrsaBoard.b_pm] in *.
    destruct (after_sp _ _ _ (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j (pi0 (oh h))) z) (cregs (g_cpu (gnow h)))) _ AF0 ltac:(rewrite !asm_ret_sp; reflexivity)) as (s' & AF).
    exists (decode base kk (prov_at j (pi0 (oh h))) z), m', s'. split; [split; [reflexivity | exact SE]|]. split; [apply enc_low; eapply port_range; exact PLT|]. split; [|exact AF].
    split; [exact (sees_shaped _ _ _ _ SE)|].
    pose proof (fc_lay _ _ _ _ _ _ _ FA) as LA. unfold n_mem in LA. rewrite (proj1 BR) in LA.
    apply (image_ext _ (g_pm (gnow h))); [|intros x; exact (f_equal (fun f => f x) PM)].
    exact (sees_image _ _ _ _ _ _ LA IM0 NR SE FL).
Qed.

(** ** Every strategy *)

(** The CPU's memory is that of the bytes [pm], but for a store that is on
    its way. *)
Definition behind (g: gstate units asm) : Prop := exists pm0, near (snd (g_dev g)) pm0 (g_pm g) /\ image base (cmem (g_cpu g)) pm0.

(** The history [h] of the units as a device is the history [x] of the
    board. *)
Definition same_run (h: ghist) (x: bhist asm * bits) : Prop :=
  oh h = fst x /\ g_regs (gnow h) = snd x /\ (over (g_cpu (gnow h)) \/ behind (gnow h)).

Notation gsync := (sync units base asm).

(** The run of [pi0] next to it. *)
Lemma beside pi h0 t h: Closed.initial_state (D (lift pi)) h0 -> star (Closed.step (D (lift pi))) tt h0 t h -> over (g_cpu (gnow h)) \/
  exists t1 h1 n, good units base asm lib (erased p1) src (lift pi0) t1 h1 /\ gsync (gnow h1) (gnow h) /\ facts (pi0 (oh h1)) n /\ brel n (ob (gnow h1)).
Proof.
  intros I ST. destruct (runs_next units base asm lib (erased p1) APART RESP RLIB src (lift pi0) units_good _ _ _ _ I ST) as (t1 & h1 & R & _ & [S|O]); [|auto].
  right. destruct (run_backed _ _ _ I R) as (_ & n & FA & BR). exists t1, h1, n. split; [exact (units_good _ _ _ I R) | auto].
Qed.

(** If the CPU goes on by itself, no store is on its way. *)
Lemma move_rest pi h0 t h x t2 s': Closed.initial_state (D (lift pi)) h0 -> star (Closed.step (D (lift pi))) tt h0 t h -> same_run h x ->
  move (g_cpu (gnow h)) t2 s' -> snd (g_dev (gnow h)) = None /\ image base (cmem (g_cpu (gnow h))) (g_pm (gnow h)).
Proof.
  intros I ST (_ & _ & BE) M. rewrite <- (wm_same asm (g_cpu (gnow h))) in M.
  assert (NO: ~ over (g_cpu (gnow h))) by (intros [O _]; exact (O (move_coded _ _ _ _ _ _ _ M))).
  destruct (beside _ _ _ _ I ST) as [O|(t1 & h1 & n & G & S & FA & BR)]; [contradiction|]. destruct BE as [O|(pm0 & NR & IM)]; [contradiction|].
  destruct (sync_move units base asm lib (erased p1) APART src (lift pi0) _ _ _ _ _ _ G S M) as (m1 & t3 & s1 & A & _ & M1). cbn [lift] in A. subst m1. rewrite wm_same in M1.
  pose proof (move_own _ _ _ _ BR M1) as OW. cbn [ob UrsaBoard.b_own] in OW. rewrite (sy_dev _ _ _ _ _ (proj1 S)) in OW. rewrite OW in NR. cbn [near] in NR. subst pm0. auto.
Qed.

Lemma follow pi h0 t0 h x t x': Closed.initial_state (D (lift pi)) h0 -> star (Closed.step (D (lift pi))) tt h0 t0 h -> same_run h x ->
  Closed.step (bits_board pi) tt x t x' -> exists h', Closed.step (D (lift pi)) tt h t h' /\ same_run h' x'.
Proof.
  intros I ST SR (l & b & X & PL & E). pose proof SR as (E1 & E2 & BE). rewrite <- E1, <- E2 in *. rewrite oh_now in *.
  enough (Y: exists l' g', gstep (lift pi h) l' (gnow h) t g' /\ olab l' = l /\ ob g' = b /\ g_regs g' = snd x' /\ (over (g_cpu g') \/ behind g')).
  { destruct Y as (l' & g' & X' & <- & <- & ER & BE'). exists (GThen units asm h l' t g'). split; [constructor; [exact X' | exact PL]|]. split; [cbn [oh]; congruence | auto]. }
  assert (SR0: same_run h (oh h, g_regs (gnow h))) by (split; [reflexivity | auto]).
  pose proof (fun t2 s' => move_rest _ _ _ _ _ t2 s' I ST SR0) as MR. pose proof (beside _ _ _ _ I ST) as BS. clear I ST SR SR0 E PL E1 E2.
  unfold lift. revert X. generalize (pi (oh h)). intros a. destruct (gnow h) as [s r [W o] pm]. unfold ob. cbn [UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm fst snd] in *.
  generalize dependent (snd x'). intros r1 X.
  inversion X as [s0 t2 s' W0 pm0 pm' o0 rx rx' M2 SH2 IM2 BY2 AG|b0 u b' rx B2|s0 rs m m' s' W0 pm0 o0 u kd w i kk bb j bts rx ASK2 IU WU CA RD PLT SE2 AF2|s0 rs m s' W0 pm0 o0 u kd w i kk bb j v rx z AT2 FS2 PC2 ARG2 IU WU WI1 WI2 IW IX IA IDL WD AF2]; subst.
  - (* the CPU *)
    destruct (MR _ _ M2) as (-> & IM). exists (GCpu _), (mkg s' r1 (W, None) pm'). split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    + eapply g_move with (m := cmem s); rewrite ?wm_same; auto. split; [exact (shaped_refl base _) | exact IM].
    + right. exists pm'. split; [reflexivity | exact IM2].
  - (* a clock cycle *)
    inversion B2 as [| |s0 W0 pm0 o0 u0 kd w i IU WU CA NRD AR| |]; subst;
      try (exfalso; match goal with E: read_label _ _ _ = Clock _ |- _ => unfold read_label in E; destruct (_ && _) in E; discriminate E end).
    assert (RQ: exists req, (forall i0, req = Some i0 -> exists kk, gets s kk i0) /\ (i_ar i = true -> exists j, req = Some (u, j) /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j)).
    { destruct (i_ar i); [|exists None; split; discriminate]. destruct (AR eq_refl) as (rs & m & kk & bb & j & ASK & WI & IX). exists (Some (u, j)). split; [|eauto].
      intros i0 EI. injection EI as <-. exists kk. exact (asks_gets _ _ _ _ _ _ _ ASK). }
    destruct RQ as (req & RQ1 & RQ2).
    exists (GRun units u). eexists (mkg s r1 (_, _) _). split; [eapply g_run; [exact RQ1|]; exists kd, w, i; repeat (split; [eassumption|]); split; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [UrsaAnyDevice.g_cpu]. destruct BE as [O|(pm0 & NR & IM)]; [auto|]. destruct BS as [O|(t1 & h1 & n & _ & [S _] & _ & BR)]; [auto|].
    right. exists pm0. split; [|exact IM]. pose proof (sy_dev _ _ _ _ _ S) as SD. pose proof (sy_pm _ _ _ _ _ S) as SP. cbn [UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm] in *.
    pose proof (cycle_near base designs asm p1 hold n _ u kd w i pm0 BR IU) as CN. unfold ob in CN. cbn [UrsaBoard.b_dev UrsaBoard.b_own UrsaBoard.b_pm] in CN. rewrite SD, SP in CN. exact (CN WU NR).
  - (* an answer *)
    destruct (cpu_state _ _ _ (proj1 ASK2)) as [-> ->]. pose proof (asks_gets _ _ _ _ _ _ _ ASK2) as GG.
    assert (NO: ~ over s) by (intros [O _]; apply O; eapply ext_code; exact (proj1 ASK2)).
    destruct BE as [O|(pm0 & NR & IM)]; [contradiction|]. destruct BS as [O|(t1 & h1 & n & _ & [S _] & _ & BR)]; [contradiction|].
    pose proof (sync_layout2 _ _ _ _ _ S) as LA. pose proof (sy_dev _ _ _ _ _ S) as SD. pose proof (sy_pm _ _ _ _ _ S) as SP. cbn [UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm UrsaAnyDevice.g_cpu] in *.
    pose proof (answer_near base designs asm p1 hold n _ u kd w i BR IU) as AN. unfold ob in AN. cbn [UrsaBoard.b_dev UrsaBoard.b_own UrsaBoard.b_pm] in AN. rewrite SD, SP in AN. destruct (AN WU RD) as (PM & FL & _).
    assert (IM': image base m' (s_m _ (wcycle kd i (with_mem kd w pm)))).
    { apply (image_ext _ pm); [exact (sees_image _ _ _ _ _ _ LA IM NR SE2 FL) | intros y; exact (f_equal (fun f => f y) PM)]. }
    exists (GRead units kk (u, j) bts). eexists (mkg s' _ (_, _) _). split; [eapply g_read with (v := decode base kk (prov_at j a) bts); [exact GG | | split; [reflexivity | exact SE2] | apply enc_low; eapply port_range; exact PLT | split; [exact (sees_shaped _ _ _ _ SE2) | exact IM'] | exact AF2]|].
    + exists kd, w, i. repeat (split; [eassumption|]). split; reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. right. eexists. split; [reflexivity|]. cbn [UrsaAnyDevice.g_cpu UrsaAnyDevice.g_pm]. rewrite (proj1 (proj2 (after_cpu _ _ _ _ _ _ AF2))). exact IM'.
  - (* a write *)
    destruct (cpu_state _ _ _ AT2) as [-> ->].
    assert (PM: s_m _ (UrsaBoard.wcycle hold kd i (with_mem kd w pm)) = pm) by (apply (no_write hold kd i (with_mem kd w pm)); cbn [with_mem s_r]; rewrite IDL; discriminate).
    exists (GWrite units kk (u, j) (r (data_reg kk))). eexists (mkg s' _ (_, _) _). split; [eapply g_write with (v := v) (z := z); [split; [split; eauto | exact ARG2] | | exact AF2]|].
    + exists kd, w, i. repeat (split; [eassumption|]). split; reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. right. destruct BE as [[O _]|(pm0 & NR & IM)]; [exfalso; apply O; eapply ext_code; exact AT2|].
      exists pm0. cbn [UrsaAnyDevice.g_cpu UrsaAnyDevice.g_pm UrsaAnyDevice.g_dev snd]. rewrite (proj1 (proj2 (after_cpu _ _ _ _ _ _ AF2))). split; [|exact IM].
      change (near o pm0 (s_m _ (UrsaBoard.wcycle hold kd i (with_mem kd w pm)))). rewrite PM. exact NR.
Qed.

Lemma follow_run pi h0 x t x': Closed.initial_state (D (lift pi)) h0 -> star (Closed.step (bits_board pi)) tt x t x' ->
  forall t0 h, star (Closed.step (D (lift pi))) tt h0 t0 h -> same_run h x -> exists h', star (Closed.step (D (lift pi))) tt h0 (t0 ** t) h' /\ same_run h' x'.
Proof.
  intros I. induction 1 as [x|x1 t1 x2 t2 x3 t ST _ IH E]; intros t0 h R SR; [rewrite E0_right; eauto|]. subst t.
  destruct (follow _ _ _ _ _ _ _ I R SR ST) as (h2 & S2 & SR2). rewrite <- Eapp_assoc. eapply IH; [|exact SR2]. eapply star_right; [exact R | exact S2 | reflexivity].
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
  intros (b & E & (Q & LA & DV & IM & BY & OW) & SH) ST. destruct x0 as [h0 r0], b as [s0 W0 pm0 o0]. cbn in E, OW, SH. subst h0 o0.
  set (h0 := GStart units asm (mkg s0 r0 (W0, None) pm0)).
  assert (I: Closed.initial_state (D (lift pi)) h0) by (eexists; split; [reflexivity|]; repeat (split; auto)).
  destruct (follow_run _ _ _ _ _ I ST E0 h0 (star_refl _ _ _)) as (h & R & SR).
  { split; [reflexivity|]. split; [reflexivity|]. right. exists pm0. split; [reflexivity | exact IM]. }
  change (E0 ** t) with t in R. destruct (any_strategy units base asm lib (erased p1) APART RESP RLIB src (lift pi0) units_good _ _ _ _ I R) as [EV EN MV].
  pose proof (fun t2 s' => move_rest _ _ _ _ _ t2 s' I R SR) as MR. destruct SR as (E1 & E2 & _). constructor.
  - exact EV.
  - rewrite <- E1, oh_now. exact EN.
  - rewrite <- E1, oh_now. intros l t' b B PL.
    assert (CPU: forall s', move (g_cpu (gnow h)) t' s' -> b_cpu b = s' -> l = Cpu -> exists b' x', Closed.step (bits_board pi) tt x t' x' /\ bnow asm (fst x') = b' /\ b_cpu b' = b_cpu b).
    { intros s' M EC ->. destruct (MV (cmem (g_cpu (gnow h))) t' s') as (r' & pm' & X); [reflexivity | split; [exact (shaped_refl base _) | exact (proj2 (MR _ _ M))] | rewrite wm_same; exact M | rewrite <- EC; exact PL|].
      apply step_old in X. rewrite E2 in X. eexists _, (BThen asm (fst x) Cpu t' (ob (mkg s' r' (g_dev (gnow h)) pm')), r'). split; [|split; [reflexivity | symmetry; exact EC]].
      exists Cpu. eexists. rewrite <- E1, oh_now. split; [exact X|]. split; [unfold UrsaBoard.bplaced in PL; rewrite <- EC in *; exact PL | reflexivity]. }
    assert (REST: forall b' r', xstep (pi (oh h)) l (ob (gnow h)) (snd x) t' b' r' -> b_cpu b' = b_cpu b -> exists b1 x', Closed.step (bits_board pi) tt x t' x' /\ bnow asm (fst x') = b1 /\ b_cpu b1 = b_cpu b).
    { intros b' r' X EC. eexists _, (BThen asm (fst x) l t' b', r'). split; [|split; [reflexivity | exact EC]].
      exists l, b'. rewrite <- E1, oh_now. split; [exact X|]. split; [unfold UrsaBoard.bplaced, b_mem in *; rewrite EC; exact PL | reflexivity]. }
    clear MV MR. revert CPU REST. generalize (snd x). intros r. revert B. unfold ob. intros B. inversion B; subst; intros CPU REST; cbn [UrsaBoard.b_cpu] in *.
    + eapply CPU; [apply move_prog; eassumption | reflexivity | reflexivity].
    + eapply CPU; [eapply move_lib; eassumption | reflexivity | reflexivity].
    + eapply REST; [apply x_cycle; eapply b_cycle; eassumption | reflexivity].
    + eapply REST; [eapply x_answer; eassumption | reflexivity].
    + set (i' := mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) (r (data_reg kk)) (i_ar i) (i_aridx i)).
      eapply REST; [eapply x_write with (i := i') (z := 0); try eassumption; reflexivity | reflexivity].
Qed.

End RUNS.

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
