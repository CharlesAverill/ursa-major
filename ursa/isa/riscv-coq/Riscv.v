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
From compcert.ursa Require Import UrsaBoardEndless UrsaBoardNetEndless.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.
Import ClosedSmallstep.

Section RISCV.
Context {ORD: load_order} {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
#[local] Instance both : forms := {| calc := True |}.

(** What the linker gives, for the program [asm], and what the machine has: where code and data are, and the words of the code *)
Record placed_in (p1: Clight.program) (asm: Asm.program) (base: Values.block -> Z) (is_code: Values.block -> bool) (at_: Values.block -> ptrofs -> int64) (prog: word -> option Z) (nb: sup) : Prop := {
  pi_data: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o);
  pi_four: forall b o, is_code b = true -> Int64.unsigned (at_ b o) mod 4 = 0;
  pi_laid: laid_program is_code at_ prog nb (Genv.globalenv (Genv.symboltbl (erased p1)) asm);
  pi_short: forall fb f, Genv.find_funct_ptr (Genv.globalenv (Genv.symboltbl (erased p1)) asm) fb = Some (Internal f) -> Z.of_nat (length (fn_code f)) < Ptrofs.modulus;
  (** the functions for the accesses: apart from each other, and not among the program's code; and nothing is at address 0 *)
  pi_inj: forall k1 k2 b1 b2, let se := Genv.symboltbl (erased p1) in (Genv.find_symbol se (mmio_read_ident k1) = Some b1 \/ Genv.find_symbol se (mmio_write_ident k1) = Some b1) ->
    (Genv.find_symbol se (mmio_read_ident k2) = Some b2 \/ Genv.find_symbol se (mmio_write_ident k2) = Some b2) -> at_ b1 Ptrofs.zero = at_ b2 Ptrofs.zero -> b1 = b2;
  pi_away: forall mc: mach, at_access p1 at_ mc -> prog (getPc mc) = None;
  pi_zero: forall mc: mach, L (getPc mc) = Int64.zero -> prog (getPc mc) = None /\ ~ at_access p1 at_ mc
}.
(** the names of these functions *)
Definition names_apart : Prop := (forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2) /\ (forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2) /\ forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

(** The start: the program is in memory, the machine is at main, and the netlists are after a reset. *)
Definition rv_start (designs: list (kdesign * RTL.function)) p1 asm hold single base is_code at_ ram prog nb (y: rv (ORD := ORD) (Mem := Mem) (Regs := Regs) hold single) : Prop :=
  bytes (rv_pm _ _ y) /\ (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, rv_dev _ _ y u = existT _ kd w /\ net_reset hold kd (single kd) w) /\
  exists q rs m fb o f, let se := Genv.symboltbl (erased p1) in start_asm (erased p1) q /\ Smallstep.initial_state (Smallstep.activate (Asm.semantics asm) se) q (nb, Asm.State rs m true) /\ layout base m /\
    match_states base is_code at_ ram prog rs m (rv_cpu _ _ y) /\ rs PC = Vptr fb o /\ Genv.find_funct_ptr (Genv.globalenv se asm) fb = Some (Internal f).

Theorem riscv_runs opts p asm designs :
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1, SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold -> names_apart ->
      exists pi0, forall is_code at_ ram prog nb, placed_in p1 asm base is_code at_ prog nb ->
        forall y0, rv_start designs p1 asm hold single base is_code at_ ram prog nb y0 ->
         (** finite runs *)
         (forall y, rv_star designs p1 hold single at_ ram prog y0 y ->
          (* when main has returned, the source returns the same; until then the machine has a next cycle, or is at an access *)
          ((L (getPc (rv_cpu _ _ y)) = Int64.zero -> program_behaves src (Terminates E0 (lo (L (reg (rv_cpu _ _ y) 10))))) /\
           (L (getPc (rv_cpu _ _ y)) <> Int64.zero -> at_access p1 at_ (rv_cpu _ _ y) \/ exists mc', @Run.run1 64 _ (@MachineWidth_XLEN 64 _) (OState mach) _ _ _ D.RV64IM (rv_cpu _ _ y) = (Some tt, mc'))) \/
          (* or on the way the program came to a state that is not followed further *)
          exists y1 h1, rv_star designs p1 hold single at_ ram prog y0 y1 /\ rv_star designs p1 hold single at_ ram prog y1 y /\ gets_to base designs asm lib p1 hold single pi0 E0 h1 /\
            stop base designs asm lib p1 hold single pi0 is_code at_ ram prog nb y1 h1) /\
         (** runs that don't end: if they are fair, and never come to such a state, the source runs for ever, too *)
         (forall (y: nat -> rv hold single) (lb: nat -> label), y O = y0 -> (forall i, rv_step designs p1 hold single at_ ram prog (lb i) (y i) (y (S i))) ->
            (forall i h, gets_to base designs asm lib p1 hold single pi0 E0 h -> ~ stop base designs asm lib p1 hold single pi0 is_code at_ ram prog nb (y i) h) ->
            rv_fair designs p1 hold single at_ y lb -> program_behaves src (Diverges E0)).
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK SAFE HOLD (N1 & N2 & N3). destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & INF & _). cbv zeta in FIN, INF. exists pi0. intros is_code at_ ram prog nb [D1 D2 D3 D4 D5 D6 D7] y0 ST.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  assert (CA: @calc both) by exact Logic.I.
  destruct ST as (BP & DR & q & rs & m & fb & o & f & SA & IS & LA & MS & PCE & FF).
  destruct (some_image base is_code at_ ram prog rs m (rv_cpu _ _ y0) MS) as (npm & BY & IM).
  set (h0 := NStart asm hold single (mkn asm hold single (nb, Asm.State rs m true) (rv_dev _ _ y0) npm None)).
  assert (G0: gets_to base designs asm lib p1 hold single pi0 E0 h0).
  { exists h0. split; [|apply Smallstep.star_refl]. eexists. split; [reflexivity|]. split; [exists q; split; [exact SA | exact IS]|]. split; [exact LA|]. split; [exact DR|]. split; [exact IM|]. split; [exact BY | reflexivity]. }
  assert (E: mkrv hold single (rv_cpu _ _ y0) (rv_dev _ _ y0) (rv_pm _ _ y0) = y0) by (destruct y0; reflexivity).
  destruct (settled base designs asm lib p1 hold single CK src pi0 FIN is_code at_ D1 D2 ram prog nb D3 D4 _ _ _ _ _ _ _ _ _ G0 eq_refl MS BP (or_introl (ex_intro _ fb (ex_intro _ o (ex_intro _ f (conj PCE FF)))))) as (h1 & d1 & G1 & CPS & NOW). rewrite E in NOW. split.
  2: { intros y lb Y0 SY NS FAIR. destruct NOW as [NE|STP]; [|exfalso; rewrite <- Y0 in STP; exact (NS _ _ G1 STP)]. rewrite <- Y0 in NE.
    assert (I0: Closed.initial_state (net_board base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0)) h0).
    { eexists. split; [reflexivity|]. split; [exists q; split; [exact SA | exact IS]|]. split; [exact LA|]. split; [exact DR|]. split; [exact IM|]. split; [exact BY | reflexivity]. }
    exact (rv_forever CA base designs asm lib p1 hold single CK src pi0 FIN is_code at_ D1 D2 ram prog nb D3 D4 D5 N1 N2 N3 D6 D7 (net_endless base designs asm lib p1 hold single CK pi0 src (fun _ => N3) INF) y lb h0 h1 d1 I0 CPS NE SY NS FAIR). }
  intros y RS. destruct NOW as [NE|STP]; [|right; exists y0, h1; split; [apply rs_end|]; split; [exact RS|]; auto].
  destruct (rv_follow CA base designs asm lib p1 hold single CK src pi0 FIN is_code at_ D1 D2 ram prog nb D3 D4 D5 N1 N2 N3 D6 D7 _ _ RS h1 (or_introl (ex_intro _ d1 NE))) as [(h & AL)|STP]; [|right; exact STP].
  destruct AL as [[dn N]|OV].
  - (* it runs *)
    left. destruct (ne_cpu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N) as (rs1 & m1 & mc0 & NC & MS1 & PH). split.
    + intros Z0. exfalso. destruct (D7 _ Z0) as [PN NA]. destruct PH as [fb1 f1 o1 i rs2 m2 n k mc1 _ _ _ _ _ C1 _ LT C2|fb1 f1 o1 sg _ _ _ _ _ _ PR|r0 E2 _ AT _ _ _ _ _]; [|contradiction | rewrite <- E2 in AT; contradiction].
      destruct (cycles_split prog k n mc0 mc1 _ LT C1 C2) as (mc2 & [_ PR] & _). contradiction.
    + intros _. destruct PH as [fb1 f1 o1 i rs2 m2 n k mc1 _ _ _ _ _ C1 _ LT C2|fb1 f1 o1 sg E1 P1c F1 I1 R1 _ _|r0 E2 _ AT _ _ _ _ _].
      * right. destruct (cycles_split prog k n mc0 mc1 _ LT C1 C2) as (mc2 & [RUN _] & _). eauto.
      * right. rewrite E1. destruct (last_cycle base is_code at_ ram prog rs1 m1 mc0 fb1 o1 MS1 P1c (last_word asm p1 is_code at_ prog nb D3 _ _ _ _ F1 I1) R1) as (mc2 & [RUN _] & _). eauto.
      * left. rewrite E2. exact AT.
  - destruct (over_result base designs asm lib p1 hold single CK src pi0 FIN at_ nb _ _ _ OV) as [STP|PB].
    + right. exists y, h. split; [exact RS|]. split; [apply rs_end|]. split; [exact (ov_gets _ _ _ _ _ _ _ _ _ _ _ _ _ OV)|]. split; [exact (ov_dev _ _ _ _ _ _ _ _ _ _ _ _ _ OV) | right; split; [exists E0; exact OV | exact STP]].
    + left. split; [intros _; exact PB|]. intros NZ. exfalso. destruct (ov_cpu _ _ _ _ _ _ _ _ _ _ _ _ _ OV) as (rs1 & m1 & _ & _ & PZ & _). contradiction.
Qed.
End RISCV.
