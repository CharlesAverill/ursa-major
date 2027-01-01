(** A C program, compiled for RISC-V with functions as circuits, on riscv-coq's machine next to the netlists: it returns what the C program returns. *)
From Stdlib Require Import ZArith Lia Zmod Bits List Classical ClassicalEpsilon.
From compcert Require Import Coqlib Errors Integers Values AST Memory Globalenvs Events Asm.
From compcert.ursa Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3 RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard UrsaAdapterLive UrsaBoardEndless UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaOneReq UrsaBoardNet UrsaBoardNetEndless UrsaProcessor.
Require Smallstep ClosedSmallstep Clight RTL SimplExpr.
Require Import ClosedBehaviors.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Platform.Run riscv.Spec.Decode riscv.Spec.Machine riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest RVP.Equal RVP.Program RVP.View RVP.Board RVP.Follow.
From compcert.ursa Require Import UrsaBoardEndless UrsaBoardNetEndless UrsaReadStep UrsaAnyDeviceEndless.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.
Import ClosedSmallstep.

Section RISCV.
Context {ORD: load_order} {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
#[local] Instance both : forms := {| calc := True |}.

(** What the linker gives, for the program [asm], and what the machine has: where code and data are, and the words of the code *)
Record placed_in (lib: ident -> option (String.string * signature)) (p1: Clight.program) (asm: Asm.program) (base: Values.block -> Z) (is_code: Values.block -> bool) (at_: Values.block -> ptrofs -> int64) (prog: word -> option Z) (nb: sup) : Prop := {
  pi_data: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o);
  pi_four: forall b o, is_code b = true -> Int64.unsigned (at_ b o) mod 4 = 0;
  pi_laid: laid_program is_code at_ prog nb (Genv.globalenv (Genv.symboltbl (erased p1)) asm);
  pi_short: forall fb f, Genv.find_funct_ptr (Genv.globalenv (Genv.symboltbl (erased p1)) asm) fb = Some (Internal f) -> Z.of_nat (length (fn_code f)) < Ptrofs.modulus;
  (** the functions for the accesses: apart from each other, and not among the program's code; and nothing is at address 0 *)
  pi_inj: forall k1 k2 b1 b2, let se := Genv.symboltbl (erased p1) in (Genv.find_symbol se (mmio_read_ident k1) = Some b1 \/ Genv.find_symbol se (mmio_write_ident k1) = Some b1) ->
    (Genv.find_symbol se (mmio_read_ident k2) = Some b2 \/ Genv.find_symbol se (mmio_write_ident k2) = Some b2) -> at_ b1 Ptrofs.zero = at_ b2 Ptrofs.zero -> b1 = b2;
  pi_away: forall mc: mach, at_access p1 at_ mc -> prog (getPc mc) = None;
  (** nor are those of the C library *)
  pi_lib: forall mc: mach, at_lib lib p1 at_ mc -> prog (getPc mc) = None;
  pi_zero: forall mc: mach, L (getPc mc) = Int64.zero -> prog (getPc mc) = None /\ ~ at_access p1 at_ mc /\ ~ at_lib lib p1 at_ mc;
  (** functions are code, those for accesses, too *)
  pi_code: forall b, let se := Genv.symboltbl (erased p1) in (exists f, Genv.find_funct_ptr (Genv.globalenv se asm) b = Some (Internal f)) \/ (exists k, Genv.find_symbol se (mmio_read_ident k) = Some b \/ Genv.find_symbol se (mmio_write_ident k) = Some b) \/ (exists id n sg, Genv.find_symbol se id = Some b /\ lib id = Some (n, sg)) -> is_code b = true;
  (** where a frame is made there is no other instruction, and it is not the second or third word of one *)
  pi_frames: forall fb f o i fb' f' o' sz pos (n k: nat), let ge := Genv.globalenv (Genv.symboltbl (erased p1)) asm in
    Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i -> quiet i = false ->
    Genv.find_funct_ptr ge fb' = Some (Internal f') -> find_instr (Ptrofs.unsigned o') (fn_code f') = Some (Pallocframe sz pos) ->
    (k = 0 \/ (0 < k < n) /\ (n <= 3))%nat -> (k <> 0%nat -> at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat n))) ->
    at_ fb' o' = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat k)) -> k = 0%nat /\ fb' = fb /\ o' = o
}.
(** the names of these functions *)
Definition names_apart : Prop := (forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2) /\ (forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2) /\ forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

(** The start: the program is in memory, the machine is at main, and the netlists are after a reset. *)
Definition rv_start (designs: list (kdesign * RTL.function)) p1 asm hold single base is_code at_ ram prog nb (B0: sup) (y: rv (ORD := ORD) (Mem := Mem) (Regs := Regs) hold single) : Prop :=
  bytes (rv_pm _ _ y) /\ (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, rv_dev _ _ y u = existT _ kd w /\ net_reset hold kd (single kd) w) /\
  exists q rs m fb o f, let se := Genv.symboltbl (erased p1) in start_asm (erased p1) q /\ Smallstep.initial_state (Smallstep.activate (Asm.semantics asm) se) q (nb, Asm.State rs m true) /\ layout base m /\
    match_states base is_code at_ ram prog rs m (rv_cpu _ _ y) /\ rs PC = Vptr fb o /\ Genv.find_funct_ptr (Genv.globalenv se asm) fb = Some (Internal f) /\ Mem.support m = B0.

(** The machine is where a run of the source can be, after the events [T]: when main has returned, the source has these events and returns the same; until then it has a behavior that begins with them, and the machine has a next cycle, or is at an
    access, or at a function of the C library.  In the source's events a pointer to a global variable is a symbol, and in the machine's it can be a number ([same_trace]). *)
Definition as_source (base: Values.block -> Z) lib (src: Closed.semantics) p1 at_ (T: trace) (mc: mach) : Prop := let same := same_trace base (Genv.symboltbl (erased p1)) in
  (L (getPc mc) = Int64.zero -> exists t, same t T /\ program_behaves src (Terminates t (lo (L (reg mc 10))))) /\
  (L (getPc mc) <> Int64.zero -> (exists t beh, same t T /\ program_behaves src beh /\ behavior_prefix t beh) /\
    (at_access p1 at_ mc \/ at_lib lib p1 at_ mc \/ exists mc', @Run.run1 64 _ (@MachineWidth_XLEN 64 _) (OState mach) _ _ _ D.RV64IM mc = (Some tt, mc'))).

(** For addresses of the blocks that are fixed before the run *)
Lemma runs_fixed opts p asm designs :
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1, SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold -> names_apart ->
      exists pi0, forall is_code at_ ram prog nb B0 libc, placed_in lib p1 asm base is_code at_ prog nb -> lib_right (FO := both) base lib p1 is_code at_ ram prog libc ->
        forall (y: nat -> rv hold single) (tr: nat -> trace) (lb: nat -> label), rv_start designs p1 asm hold single base is_code at_ ram prog nb B0 (y O) ->
         let stops i h := (exists t, same_trace base (Genv.symboltbl (erased p1)) t (seg tr 0 i) /\ gets_to base designs asm lib p1 hold single pi0 t h) /\ stop base designs asm lib p1 hold single pi0 is_code at_ ram prog nb (y i) h /\ blocks asm hold single h = blocks_at asm p1 hold single at_ y lb B0 i in
         (forall n, (forall i, (i < n)%nat -> rv_step designs lib p1 hold single at_ ram prog libc (lb i) (y i) (tr i) (y (S i))) -> as_source base lib src p1 at_ (seg tr 0 n) (rv_cpu _ _ (y n)) \/ exists i h, (i <= n)%nat /\ stops i h) /\
         ((forall i, rv_step designs lib p1 hold single at_ ram prog libc (lb i) (y i) (tr i) (y (S i))) -> (forall i h, ~ stops i h) -> rv_fair designs p1 hold single at_ y lb -> exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base (Genv.symboltbl (erased p1)) beh beh').
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK SAFE HOLD (N1 & N2 & N3). destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & INF & _). cbv zeta in FIN, INF. exists pi0. intros is_code at_ ram prog nb B0 libc [D1 D2 D3 D4 D5 D6 DL D7 D8 D9] LR y tr lb ST.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  assert (CA: @calc both) by exact Logic.I.
  destruct ST as (BP & DR & q & rs & m & fb & o & f & SA & IS & LA & MS & PCE & FF & SB0).
  destruct (some_image base is_code at_ ram prog rs m (rv_cpu _ _ (y O)) MS) as (npm & BY & IM).
  set (h0 := NStart asm hold single (mkn asm hold single (nb, Asm.State rs m true) (rv_dev _ _ (y O)) npm None)).
  assert (I0: Closed.initial_state (net_board base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0)) h0).
  { eexists. split; [reflexivity|]. split; [exists q; split; [exact SA | exact IS]|]. split; [exact LA|]. split; [exact DR|]. split; [exact IM|]. split; [exact BY | reflexivity]. }
  assert (G0: gets_to base designs asm lib p1 hold single pi0 E0 h0) by (exists h0; split; [exact I0 | apply Smallstep.star_refl]).
  assert (E: mkrv hold single (rv_cpu _ _ (y O)) (rv_dev _ _ (y O)) (rv_pm _ _ (y O)) = y O) by (destruct (y O); reflexivity).
  destruct (settled base designs asm lib p1 hold single CK src pi0 FIN is_code at_ D1 D2 ram prog nb D3 D4 _ _ _ _ _ _ _ _ _ G0 eq_refl MS BP (or_introl (ex_intro _ fb (ex_intro _ o (ex_intro _ f (conj PCE FF)))))) as (h1 & d1 & G1 & CPS & SB1 & NOW). rewrite E in NOW. rewrite SB0 in *.
  assert (TZ: same_trace base (Genv.symboltbl (erased p1)) E0 (seg tr 0 0)) by apply same_trace_refl.
  intros stops. split.
  - intros n SY. destruct NOW as [NE|STP]; [|right; exists 0%nat, h1; split; [lia|]; split; [exists E0; split; [exact TZ | exact G1]|]; split; [exact STP | exact SB1]].
    destruct (rv_goes CA base designs asm lib p1 hold single CK src pi0 FIN is_code at_ D1 D2 ram prog nb D3 D4 D5 N1 N2 N3 D6 libc LR DL D7 D9 y tr lb B0 d1 h1 NE n SY) as [(t & h & TT & AL)|(i & t & h & LE & TT & G & T9 & B9)]; [|right; exists i, h; split; [exact LE | split; [exists t; split; [exact TT | exact G] | split; [exact T9 | exact B9]]]].
    destruct AL as [(dn & Bn & N)|OV].
    + left. destruct (run_facts base designs asm lib p1 hold single CK src pi0 FIN _ _ (ne_gets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N)) as (FN & _). destruct (ne_cpu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N) as (rs1 & m1 & mc0 & NC & MS1 & PH). split.
      * intros Z0. exfalso. destruct (D7 _ Z0) as (PN & NA & NL). destruct PH as [fb1 f1 o1 i rs2 m2 n1 k mc1 _ _ _ _ _ C1 _ LT C2 _ _|fb1 f1 o1 sg _ _ _ _ _ _ PR|r0 E2 _ AT _ _ _ _ _|E2 CL]; [|contradiction | rewrite <- E2 in AT; contradiction|].
        -- destruct (cycles_split prog k n1 mc0 mc1 _ LT C1 C2) as (mc2 & [_ PR] & _). contradiction.
        -- apply NL. rewrite E2. eapply call_at; eassumption.
      * intros _. split; [destruct (fn_events _ _ _ _ _ _ _ _ _ _ _ FN) as (beh & PB & BP9); exists t, beh; auto|]. destruct PH as [fb1 f1 o1 i rs2 m2 n1 k mc1 _ _ _ _ _ C1 _ LT C2 _ _|fb1 f1 o1 sg E1 P1c F1 I1 R1 _ _|r0 E2 _ AT _ _ _ _ _|E2 CL].
        -- right. right. destruct (cycles_split prog k n1 mc0 mc1 _ LT C1 C2) as (mc2 & [RUN _] & _). eauto.
        -- right. right. rewrite E1. destruct (last_cycle base is_code at_ ram prog rs1 m1 mc0 fb1 o1 MS1 P1c (last_word asm p1 is_code at_ prog nb D3 _ _ _ _ F1 I1) R1) as (mc2 & [RUN _] & _). eauto.
        -- left. rewrite E2. exact AT.
        -- right. left. rewrite E2. eapply call_at; eassumption.
    + destruct (over_result base designs asm lib p1 hold single CK src pi0 FIN at_ nb _ _ _ OV) as [NSP|PB].
      * (* no room, after the end: it can't be *)
        exfalso. refine (over_has_room _ _ _ _ _ _ _ _ _ _ _ _ _ OV NSP).
      * left. split; [intros _; exists t; split; [exact TT | exact PB]|]. intros NZ. exfalso. destruct (ov_cpu _ _ _ _ _ _ _ _ _ _ _ _ _ OV) as (rs1 & m1 & _ & _ & PZ & _). contradiction.
  - intros SY NS FAIR. destruct NOW as [NE|STP]; [|exfalso; exact (NS 0%nat h1 (conj (ex_intro _ E0 (conj TZ G1)) (conj STP SB1)))].
    exact (rv_forever CA base designs asm lib p1 hold single CK src pi0 FIN is_code at_ D1 D2 ram prog nb D3 D4 D5 N1 N2 N3 D6 libc LR DL D7 D9 (net_endless base designs asm lib p1 hold single CK pi0 src (fun _ => N3) INF) y tr lb B0 h0 h1 d1 I0 CPS NE SY (fun i t h TT G B9 T9 => NS i h (conj (ex_intro _ t (conj TT G)) (conj T9 B9))) FAIR).
Qed.
End RISCV.
