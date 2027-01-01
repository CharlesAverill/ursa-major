(** The addresses of the blocks, chosen by the run.  [Riscv.runs_fixed] is for addresses that are fixed before.  A machine puts a new frame where its stack pointer is.
    Which blocks are made, and when, depends on the machine's run alone; so the run gives the addresses, and the theorem holds for these. *)
From Stdlib Require Import ZArith Lia Zmod Bits List Classical ClassicalEpsilon.
From compcert Require Import Coqlib Errors Integers Values AST Memory Globalenvs Events Asm.
From compcert.ursa Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3 RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard UrsaAdapterLive UrsaBoardEndless UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaOneReq UrsaBoardNet UrsaBoardNetEndless UrsaProcessor.
From compcert.ursa Require Import UrsaBoardEndless UrsaBoardNetEndless UrsaReadStep UrsaAnyDeviceEndless.
Require Smallstep ClosedSmallstep Clight RTL SimplExpr.
Require Import ClosedBehaviors.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Platform.Run riscv.Spec.Decode riscv.Spec.Machine riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest RVP.Equal RVP.Program RVP.View RVP.Board RVP.Follow RVP.Riscv.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.
Import ClosedSmallstep.

Section CHOOSE.
Context {ORD: load_order} {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
#[local] Existing Instance both.

(** Where things are: code where the linker put it, data at the block's address *)
Definition places (is_code: Values.block -> bool) (code_at: Values.block -> ptrofs -> int64) (base: Values.block -> Z) (b: Values.block) (o: ptrofs) : int64 :=
  if is_code b then code_at b o else Int64.repr (base b + Ptrofs.unsigned o).

Section RUN.
Variable designs: list (kdesign * RTL.function).
Variable p1: Clight.program.
Variable asm: Asm.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Variable is_code: Values.block -> bool.
Variable code_at: Values.block -> ptrofs -> int64.
Variable ram: Z -> Prop.
Variable prog: word -> option Z.
Variable lib: ident -> option (String.string * signature).
Variable libc: mach -> trace -> mach -> Prop.
Notation se := (Genv.symboltbl (erased p1)).
Notation ge := (Genv.globalenv se asm).
Notation rv := (rv (ORD := ORD) (Mem := Mem) (Regs := Regs) hold single).
Notation at_ := (places is_code code_at).
Hypothesis FUN: forall b, (exists f, Genv.find_funct_ptr ge b = Some (Internal f)) \/ (exists k, Genv.find_symbol se (mmio_read_ident k) = Some b \/ Genv.find_symbol se (mmio_write_ident k) = Some b) \/ (exists id n sg, Genv.find_symbol se id = Some b /\ lib id = Some (n, sg)) -> is_code b = true.
Variable base0: Values.block -> Z.
Hypothesis FRAMES: forall fb f o i fb' f' o' sz pos (n k: nat), Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i -> quiet i = false ->
  Genv.find_funct_ptr ge fb' = Some (Internal f') -> find_instr (Ptrofs.unsigned o') (fn_code f') = Some (Pallocframe sz pos) ->
  (k = 0 \/ (0 < k < n) /\ (n <= 3))%nat -> (k <> 0%nat -> at_ base0 fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ base0 fb o) (Int64.repr (4 * Z.of_nat n))) ->
  at_ base0 fb' o' = Int64.add (at_ base0 fb o) (Int64.repr (4 * Z.of_nat k)) -> k = 0%nat /\ fb' = fb /\ o' = o.

(** What the system does depends on the addresses of code only. *)
Lemma same_code b1 b2 b o : is_code b = true -> at_ b1 b o = at_ b2 b o. Proof. intros C. unfold places. rewrite C. reflexivity. Qed.
Lemma same_entry b1 b2 id (mc: mach) : (exists k, id = mmio_read_ident k \/ id = mmio_write_ident k) -> entry p1 (at_ b1) id mc -> entry p1 (at_ b2) id mc.
Proof. intros (k & K) (b & FS & P). exists b. split; [exact FS|]. rewrite P. apply same_code. apply FUN. right. left. exists k. destruct K as [->| ->]; auto. Qed.
Lemma same_rd b1 b2 (mc: mach) kk u j : at_rd p1 (at_ b1) mc kk u j -> at_rd p1 (at_ b2) mc kk u j.
Proof. intros (E & R). split; [apply (same_entry b1); eauto | exact R]. Qed.
Lemma same_wr b1 b2 (mc: mach) kk u j z : at_wr p1 (at_ b1) mc kk u j z -> at_wr p1 (at_ b2) mc kk u j z.
Proof. intros (E & R). split; [apply (same_entry b1); eauto | exact R]. Qed.
Lemma same_access b1 b2 (mc: mach) : at_access p1 (at_ b1) mc -> at_access p1 (at_ b2) mc.
Proof. intros (kk & [E|E]); exists kk; [left | right]; apply (same_entry b1); eauto. Qed.
Lemma same_lib b1 b2 (mc: mach) : at_lib lib p1 (at_ b1) mc -> at_lib lib p1 (at_ b2) mc.
Proof.
  intros ((id & b & n & sg & FS & LI & P) & NA). split; [|intros A; exact (NA (same_access b2 b1 _ A))]. exists id, b, n, sg. split; [exact FS|]. split; [exact LI|]. rewrite P. apply same_code. apply FUN. right. right. eauto.
Qed.
Lemma same_step b1 b2 l t (y y': rv) : rv_step designs lib p1 hold single (at_ b1) ram prog libc l y t y' -> rv_step designs lib p1 hold single (at_ b2) ram prog libc l y t y'.
Proof.
  destruct 1 as [mc mc' W pm pm' NA NL NZ RUN [BY SY]|mc mc' W pm pm' t AL LC BK [BY SY]|mc W pm u kd w x w' pm' IU WU FB NCY WI AW RV|mc mc' W pm u kd w x w' pm' kk j AR IU WU FB NCY WI AW R0 R1 BK|mc mc' W pm u kd w x w' pm' kk j z AR IU WU FB NCY XI XD XA AW BK].
  - apply rv_run; [intros A; exact (NA (same_access b2 b1 _ A)) | intros A; exact (NL (same_lib b2 b1 _ A)) | exact NZ | exact RUN | split; [exact BY | intros A; exact (SY (same_access b2 b1 _ A))]].
  - apply rv_lib; [exact (same_lib b1 b2 _ AL) | exact LC | exact BK | split; [exact BY | intros A; exact (SY (same_access b2 b1 _ A))]].
  - eapply rv_clock; try eassumption. intros AV. destruct (WI AV) as (kk & j & A & R). exists kk, j. split; [exact (same_rd b1 b2 _ _ _ _ A) | exact R].
  - eapply rv_answer; try eassumption; [exact (same_rd b1 b2 _ _ _ _ AR)|]. intros AV. destruct (WI AV) as (kk1 & j1 & A & R). exists kk1, j1. split; [exact (same_rd b1 b2 _ _ _ _ A) | exact R].
  - eapply rv_write; try eassumption. exact (same_wr b1 b2 _ _ _ _ _ AR).
Qed.
Lemma same_frame b1 b2 (mc: mach) sz : frame_at asm p1 (at_ b1) mc sz -> frame_at asm p1 (at_ b2) mc sz.
Proof. intros (fb & f & o & pos & FF & FI & P). exists fb, f, o, pos. split; [exact FF|]. split; [exact FI|]. rewrite P. apply same_code. apply FUN. left. eauto. Qed.
Lemma same_bump b1 b2 (mc: mach) S : bump asm p1 (at_ b1) mc S = bump asm p1 (at_ b2) mc S.
Proof.
  unfold bump. destruct (excluded_middle_informative _) as [(sz & F)|N1]; destruct (excluded_middle_informative _) as [(sz2 & F2)|N2]; try reflexivity.
  - elim N2. exists sz. exact (same_frame b1 b2 _ _ F).
  - elim N1. exists sz2. exact (same_frame b2 b1 _ _ F2).
Qed.
Lemma same_blocks b1 b2 (y: nat -> rv) lb B0 i : blocks_at asm p1 hold single (at_ b1) y lb B0 i = blocks_at asm p1 hold single (at_ b2) y lb B0 i.
Proof. induction i as [|i IH]; [reflexivity|]. cbn [blocks_at]. rewrite IH. unfold next_blocks. destruct (lb i); try reflexivity; apply same_bump. Qed.
Lemma same_fair b1 b2 (y: nat -> rv) lb : rv_fair designs p1 hold single (at_ b1) y lb -> rv_fair designs p1 hold single (at_ b2) y lb.
Proof.
  assert (RD: forall c1 c2 i u, reads_ designs p1 hold single (at_ c1) (y i) u -> reads_ designs p1 hold single (at_ c2) (y i) u) by (intros c1 c2 i u (IU & kk & j & A); split; [exact IU | exists kk, j; exact (same_rd c1 c2 _ _ _ _ A)]).
  assert (WR: forall c1 c2 i u, writes_ designs p1 hold single (at_ c1) (y i) u -> writes_ designs p1 hold single (at_ c2) (y i) u) by (intros c1 c2 i u (IU & kk & j & z & A); split; [exact IU | exists kk, j, z; exact (same_wr c1 c2 _ _ _ _ _ A)]).
  intros [F1 F2 F3 F4 F5]. constructor; [| | | exact F4 | exact F5].
  - intros t. destruct (F1 t) as (i & LE & [M|(u & R)]); exists i; split; [exact LE | left; exact M | exact LE | right; exists u; exact (RD b1 b2 _ _ R)].
  - intros u t. destruct (F2 u t) as (i & LE & R). exists i. split; [exact LE|]. intros W. exact (R (WR b2 b1 _ _ W)).
  - intros u t. destruct (F3 u t) as (i & LE & R). exists i. split; [exact LE|]. intros W. exact (R (RD b2 b1 _ _ W)).
Qed.

(** *** The addresses that a run gives *)
Variable y: nat -> rv.
Variable tr: nat -> trace.
Variable lb: nat -> label.
Variable B0: sup.
(** its length, if it has one *)
Variable N: option nat.
Definition before (i: nat) : Prop := match N with Some n => (i < n)%nat | None => True end.
Definition upto (i: nat) : Prop := match N with Some n => (i <= n)%nat | None => True end.
Hypothesis STEPS: forall i, before i -> rv_step designs lib p1 hold single (at_ base0) ram prog libc (lb i) (y i) (tr i) (y (S i)).
Notation blk := (blocks_at asm p1 hold single (at_ base0) y lb B0).

Lemma one_frame (mc: mach) sz sz' : frame_at asm p1 (at_ base0) mc sz -> frame_at asm p1 (at_ base0) mc sz' -> sz = sz'.
Proof.
  intros (fb & f & o & pos & FF & FI & P) (fb' & f' & o' & pos' & FF' & FI' & P').
  destruct (FRAMES _ _ _ _ _ _ _ _ _ 1%nat 0%nat FF FI eq_refl FF' FI' (or_introl eq_refl) ltac:(congruence)) as (_ & -> & ->); [rewrite <- P', P; symmetry; apply Int64.add_zero|]. congruence.
Qed.
Lemma bump_more (mc: mach) S b : Mem.sup_In b S -> Mem.sup_In b (bump asm p1 (at_ base0) mc S).
Proof. intros I. unfold bump. destruct (excluded_middle_informative _); [apply Mem.sup_incr_in2; exact I | exact I]. Qed.
Lemma blk_more i b : Mem.sup_In b B0 -> Mem.sup_In b (blk i).
Proof. intros I. induction i as [|i IH]; [exact I|]. cbn [blocks_at]. unfold next_blocks. destruct (lb i); [apply bump_more | | apply bump_more]; exact IH. Qed.
Lemma clock_keeps u t (y1 y2: rv) : rv_step designs lib p1 hold single (at_ base0) ram prog libc (Clock u) y1 t y2 -> rv_cpu _ _ y2 = rv_cpu _ _ y1.
Proof. intros H. inversion H; subst; [reflexivity|]. exfalso. match goal with E: read_label _ _ _ = Clock _ |- _ => exact (read_moves _ _ _ _ E) | E: Clock _ = read_label _ _ _ |- _ => exact (read_moves _ _ _ _ (eq_sym E)) end. Qed.
(** From a cycle where a frame is made: the machine stands there still, or the block is made. *)
Lemma made i sz : frame_at asm p1 (at_ base0) (rv_cpu _ _ (y i)) sz -> forall k, upto (i + k)%nat -> rv_cpu _ _ (y (i + k)%nat) = rv_cpu _ _ (y i) /\ blk (i + k)%nat = blk i \/ Mem.sup_In (Mem.fresh_block (blk i)) (blk (i + k)%nat).
Proof.
  intros F. induction k as [|k IH]; intros U; [left; rewrite Nat.add_0_r; auto|]. rewrite Nat.add_succ_r in *.
  assert (BF: before (i + k)%nat) by (unfold upto, before in *; destruct N; [lia | exact I]). assert (U2: upto (i + k)%nat) by (unfold upto, before in *; destruct N; [lia | exact I]).
  pose proof (STEPS _ BF) as ST. cbn [blocks_at]. destruct (IH U2) as [[C E]|IN].
  - rewrite E. destruct (lb (i + k)%nat) as [|u|u] eqn:LB; unfold next_blocks.
    + right. rewrite C, (bump_yes asm p1 (at_ base0) _ _ _ F). apply Mem.sup_incr_in1.
    + left. rewrite (clock_keeps _ _ _ _ ST). auto.
    + right. rewrite C, (bump_yes asm p1 (at_ base0) _ _ _ F). apply Mem.sup_incr_in1.
  - right. unfold next_blocks. destruct (lb (i + k)%nat); [apply bump_more | | apply bump_more]; exact IN.
Qed.

(** At the cycle [i] a frame is made: it is the block [b], and is at [a]. *)
Definition gives (i: nat) (b: Values.block) (a: Z) : Prop := upto i /\ exists sz, frame_at asm p1 (at_ base0) (rv_cpu _ _ (y i)) sz /\ b = Mem.fresh_block (blk i) /\ a = Zmod.unsigned (reg (rv_cpu _ _ (y i)) 2) - sz.
Lemma gives_le i j b a a' : (i <= j)%nat -> gives i b a -> gives j b a' -> a = a'.
Proof.
  intros LE (U1 & sz & F & B1 & ->) (U2 & sz' & F' & B2 & ->). destruct (made i sz F (j - i)%nat) as [[C E]|IN]; replace (i + (j - i))%nat with j in * by lia; [exact U2 | |].
  - rewrite C in *. rewrite (one_frame _ _ _ F F'). reflexivity.
  - exfalso. rewrite <- B1, B2 in IN. exact (Mem.freshness _ IN).
Qed.
Lemma gives_one i j b a a' : gives i b a -> gives j b a' -> a = a'.
Proof. intros G G'. destruct (Nat.le_ge_cases i j) as [LE|LE]; [exact (gives_le _ _ _ _ _ LE G G') | symmetry; exact (gives_le _ _ _ _ _ LE G' G)]. Qed.

Definition chosen (b: Values.block) : Z := match excluded_middle_informative (exists a, exists i, gives i b a) with left H => proj1_sig (constructive_indefinite_description _ H) | right _ => base0 b end.
Lemma chosen_ok i b a : gives i b a -> chosen b = a.
Proof.
  intros G. unfold chosen. destruct (excluded_middle_informative _) as [H|H]; [|elim H; eauto]. destruct (constructive_indefinite_description _ H) as (a' & j & G'). cbn. exact (gives_one _ _ _ _ _ G' G).
Qed.
Lemma chosen_old b : Mem.sup_In b B0 -> chosen b = base0 b.
Proof.
  intros IN. unfold chosen. destruct (excluded_middle_informative _) as [H|H]; [|reflexivity]. exfalso. destruct H as (a & i & U & sz & F & -> & _). exact (Mem.freshness _ (blk_more i _ IN)).
Qed.
End RUN.

(** A new frame of the run [h] is where the machine's stack pointer is, less the frame's size. *)
Definition frame_right p1 asm hold single base (nb: sup) (mc: mach) (h: nhist asm hold single) : Prop :=
  forall rs m fb f o sz pos, n_cpu asm hold single (nnow asm hold single h) = (nb, Asm.State rs m true) -> rs PC = Vptr fb o -> Genv.find_funct_ptr (Genv.globalenv (Genv.symboltbl (erased p1)) asm) fb = Some (Internal f) ->
    find_instr (Ptrofs.unsigned o) (fn_code f) = Some (Pallocframe sz pos) -> base (Mem.fresh_block (Mem.support m)) = Zmod.unsigned (reg mc 2) - sz.

(** The theorem.  A run of the machine next to the netlists, with [N] steps or without an end.  The linker's addresses are [base0], for the blocks [B0] that there are at the start.  Then there are addresses for all blocks, with those of [base0]
    at the start, such that: the run is as one of the source, up to a state that is not followed ([stop]); and at that one, too, a new frame is where the stack pointer is. *)
Theorem riscv_runs opts p asm designs :
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1, SimplExpr.transl_program p = OK p1 /\
    forall base0 lib hold single, let src := source_c lib p in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold -> names_apart ->
      forall is_code code_at ram prog nb B0 (y: nat -> rv (ORD := ORD) (Mem := Mem) (Regs := Regs) hold single) (tr: nat -> trace) (lb: nat -> label) (N: option nat) (libc: mach -> trace -> mach -> Prop),
        let at_ := places is_code code_at in
        (* the start, what the linker gives, and what the C library does, whatever the addresses of blocks that are not there yet *)
        (forall base, (forall b, Mem.sup_In b B0 -> base b = base0 b) -> placed_in lib p1 asm base is_code (at_ base) prog nb /\ lib_right (FO := both) base lib p1 is_code (at_ base) ram prog libc /\ rv_start designs p1 asm hold single base is_code (at_ base) ram prog nb B0 (y O)) ->
        (forall i, before N i -> rv_step designs lib p1 hold single (at_ base0) ram prog libc (lb i) (y i) (tr i) (y (S i))) ->
        exists base, (forall b, Mem.sup_In b B0 -> base b = base0 b) /\ exists pi0,
          let stops i h := (exists t, same_trace base (Genv.symboltbl (erased p1)) t (seg tr 0 i) /\ gets_to base designs asm lib p1 hold single pi0 t h) /\ stop base designs asm lib p1 hold single pi0 is_code (at_ base) ram prog nb (y i) h /\ frame_right p1 asm hold single base nb (rv_cpu _ _ (y i)) h in
          (** a finite run *)
          (forall n, N = Some n -> as_source base lib src p1 (at_ base0) (seg tr 0 n) (rv_cpu _ _ (y n)) \/ exists i h, (i <= n)%nat /\ stops i h) /\
          (** one without an end, if it is fair *)
          (N = None -> (forall i h, ~ stops i h) -> rv_fair designs p1 hold single (at_ base0) y lb -> exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base (Genv.symboltbl (erased p1)) beh beh').
Proof.
  intros PV T OKS. destruct (runs_fixed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base0 lib hold single src WOK SAFE HOLD NA is_code code_at ram prog nb B0 y tr lb N libc at_ LINK ST.
  destruct (LINK base0 (fun _ _ => eq_refl)) as [PL0 _]. pose proof (pi_code _ _ _ _ _ _ _ _ PL0) as FUN. pose proof (pi_frames _ _ _ _ _ _ _ _ PL0) as FR. cbv zeta in FUN, FR.
  set (base := chosen p1 asm hold single is_code code_at base0 y lb B0 N).
  assert (OLD: forall b, Mem.sup_In b B0 -> base b = base0 b) by (intros b I; exact (chosen_old _ _ _ _ _ _ _ _ _ _ _ _ I)).
  destruct (LINK base OLD) as (PL & LR & S0). destruct (X base lib hold single WOK SAFE HOLD NA) as (pi0 & Y). exists base. split; [exact OLD|]. exists pi0. cbv zeta in Y.
  specialize (Y is_code (at_ base) ram prog nb B0 libc PL LR y tr lb S0). destruct Y as [FINI INFI]. intros stops.
  assert (UP: forall i h, upto N i -> (exists t, same_trace base (Genv.symboltbl (erased p1)) t (seg tr 0 i) /\ gets_to base designs asm lib p1 hold single pi0 t h) /\ stop base designs asm lib p1 hold single pi0 is_code (at_ base) ram prog nb (y i) h /\ blocks asm hold single h = blocks_at asm p1 hold single (at_ base) y lb B0 i -> stops i h).
  { intros i h U (G & STP & BL). split; [exact G|]. split; [exact STP|]. intros rs m fb f o sz pos NC PCE FF FI. unfold blocks in BL. rewrite NC in BL. cbn [snd UrsaLayout.asm_mem] in BL. rewrite BL.
    rewrite (same_blocks p1 asm hold single is_code code_at lib FUN base base0). apply (chosen_ok designs p1 asm hold single is_code code_at ram prog lib libc base0 FR y tr lb B0 N ST i). split; [exact U|]. exists sz. split; [|split; reflexivity].
    destruct STP as [_ [(rs1 & m1 & E & MS & _)|((t1 & [_ _ _ (rs1 & m1 & E & _)]) & _)]]; rewrite NC in E; [injection E as <- <- | discriminate E].
    destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (fb' & o' & PC2 & P). rewrite PCE in PC2. injection PC2 as <- <-. exists fb, f, o, pos. split; [exact FF|]. split; [exact FI|]. rewrite P. apply same_code. apply FUN. left. eauto. }
  split.
  - intros n ->. destruct (FINI n) as [[A1 A2]|(i & h & LE & Q)].
    + intros i I. exact (same_step designs p1 asm hold single is_code code_at ram prog lib libc FUN base0 base _ _ _ _ (ST i I)).
    + left. split; [exact A1|]. intros NZ. destruct (A2 NZ) as [EV9 [A|[A|A]]]; (split; [exact EV9|]); [left; exact (same_access p1 asm is_code code_at lib FUN base base0 _ A) | right; left; exact (same_lib p1 asm is_code code_at lib FUN base base0 _ A) | right; right; exact A].
    + right. exists i, h. split; [exact LE|]. apply UP; [exact LE | exact Q].
  - intros -> NS FAIR. apply INFI.
    + intros i. exact (same_step designs p1 asm hold single is_code code_at ram prog lib libc FUN base0 base _ _ _ _ (ST i Logic.I)).
    + intros i h Q. exact (NS i h (UP i h Logic.I Q)).
    + exact (same_fair designs p1 asm hold single is_code code_at lib FUN base0 base y lb FAIR).
Qed.
End CHOOSE.
