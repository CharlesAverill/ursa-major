(** riscv-coq's machine next to the units: the netlists of the units and wrappers on the bus, and the machine's own memory behind their port.

    What it does is what a run of the main proof does ([gets_to], UrsaProcessor.v), cycle by cycle. *)
From Stdlib Require Import ZArith Lia Zmod Bits List Classical ClassicalEpsilon.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Events Asm.
From compcert.ursa Require Import KIR HWStub UrsaClosed UrsaCircuit UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaLayout UrsaWords UrsaDecode UrsaKAsm UrsaRuns UrsaBoard UrsaAdapterUnit UrsaWrapperNet UrsaWrapperWires UrsaBoardNet UrsaProcessor UrsaReturn UrsaCloseInit.
From compcert.ursa Require UrsaFromC.
From compcert.ursa Require Import UrsaCloseCC UrsaReadStep.
Require Smallstep ClosedSmallstep Clight RTL.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Platform.Run riscv.Spec.Decode riscv.Spec.Machine riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest RVP.Equal RVP.Program RVP.View.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.
Import ClosedSmallstep.

Section BOARD.
Context {ORD: load_order} {FO: forms} {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Hypothesis CALC: calc.
Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Notation se := (Genv.symboltbl (erased p1)).
Notation ge := (Genv.globalenv se asm).
Notation ndev := (ndev hold single).
Notation nupd := (nupd hold single).
Notation net_cycle kd := (net_cycle hold kd (single kd)).
Notation rvalid kd := (s_rvalid hold kd (single kd)).
Notation awready kd := (s_awready hold kd (single kd)).
Notation rdata kd := (s_rdata hold kd (single kd)).

(** Where the program is in the machine ([Program.v]) *)
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Variable ram: Z -> Prop.
Variable prog: word -> option Z.
Variable nb: sup.
Notation match_states := (match_states base is_code at_ ram prog).
Notation cyc := (cyc prog).
Notation cycles := (cycles prog).

(** *** The machine at an access *)
(** The machine is at the entry of the function for reads, or writes, of this kind. *)
Definition entry (id: ident) (mc: mach) : Prop := exists b, Genv.find_symbol se id = Some b /\ L (getPc mc) = at_ b Ptrofs.zero.
Definition at_rd (mc: mach) (kk: mmio_kind) (u j: int) : Prop := entry (mmio_read_ident kk) mc /\ lo (L (reg mc 10)) = u /\ lo (L (reg mc 11)) = j.
Definition at_wr (mc: mach) (kk: mmio_kind) (u j: int) (z: Z) : Prop := entry (mmio_write_ident kk) mc /\ lo (L (reg mc 10)) = u /\ lo (L (reg mc 11)) = j /\
  z = match kk with MK_i32 => Int.unsigned (lo (L (reg mc 12))) | _ => Int64.unsigned (L (reg mc 12)) end.
Definition at_access (mc: mach) : Prop := exists kk, entry (mmio_read_ident kk) mc \/ entry (mmio_write_ident kk) mc.

(** What the function does: it returns with the word [z] in the result's register, and the memory is that behind the port.  The code is as before, and so are the registers
    that a C function keeps for its caller: the stack pointer and s0 to s11.  Of the others nothing is said. *)
Definition keeps (r: ireg) : bool := match r with X2 | X8 | X9 | X18 | X19 | X20 | X21 | X22 | X23 | X24 | X25 | X26 | X27 => true | _ => false end.
Lemma undef_ireg rs (r: ireg) : undef_caller_save_regs rs (IR r) = if keeps r then rs (IR r) else Vundef.
Proof. destruct r; reflexivity. Qed.
Definition result (kk: mmio_kind) (z: Z) (w: word) : Prop := match kk with MK_i32 => L w = sx (Int.repr z) | MK_i64 => L w = Int64.repr z | _ => False end.
Record back (mc mc': mach) : Prop := {
  bk_pc: getPc mc' = reg mc 1; bk_next: getNextPc mc' = Zmod.add (getPc mc') 4; bk_code: code_ok prog mc -> code_ok prog mc' }.
Definition back_read (mc: mach) kk (z: Z) (pm: Z -> Z) (mc': mach) : Prop := back mc mc' /\ sees ram (getMem mc') pm /\
  result kk z (reg mc' 10) /\ forall r: ireg, keeps r = true -> reg mc' (code r) = reg mc (code r).
Definition back_write (mc mc': mach) : Prop := back mc mc' /\ getMem mc' = getMem mc /\ forall r: ireg, keeps r = true -> reg mc' (code r) = reg mc (code r).

(** *** The machine at a library function *)
(** What a call of a function of the C library does to the machine, as one step: from the entry, with these events, to the return. *)
Variable libc: mach -> trace -> mach -> Prop.
Definition at_lib (mc: mach) : Prop := (exists id b n sg, Genv.find_symbol se id = Some b /\ lib id = Some (n, sg) /\ L (getPc mc) = at_ b Ptrofs.zero) /\ ~ at_access mc.
(** What is assumed of it: where CompCert's semantics has the call, it is one that the semantics has, with the same events, but for pointers, which the machine shows as numbers;
    the registers and the memory are as the semantics says, and there is no new block (so not [malloc]). *)
Definition lib_right : Prop := forall rs m mc t mc', match_states rs m mc -> at_lib mc -> (exists t0 r0, env_asm lib se (rs, m) t0 r0) -> libc mc t mc' ->
  exists t' rs' m', env_asm lib se (rs, m) t' (rs', m') /\ same_trace base se t' t /\ Mem.support m' = Mem.support m /\ agree base at_ rs' mc' /\ (forall b o, is_code b = true -> ~ Mem.perm m' b o Cur Readable) /\ exists p, sees ram (getMem mc') p /\ real_image base at_ m' p.

(** *** The system *)
Record rv : Type := mkrv { rv_cpu: mach; rv_dev: ndev; rv_pm: Z -> Z }.
(** At an access the memory behind the units' port is the machine's. *)
Definition synced (mc: mach) (pm: Z -> Z) : Prop := bytes pm /\ (at_access mc -> sees ram (getMem mc) pm).
Definition rv_wires (mc: mach) (u: int) (x: outside) : Prop := x_arvalid x = true -> exists kk j, at_rd mc kk u j /\ window (Int.unsigned j) /\ x_aridx x = Int.unsigned j.

Inductive rv_step : label -> rv -> trace -> rv -> Prop :=
  (* the machine: one cycle *)
  | rv_run mc mc' W pm pm' : ~ at_access mc -> ~ at_lib mc -> L (getPc mc) <> Int64.zero (* where main returns to *) -> @Run.run1 64 _ (@MachineWidth_XLEN 64 _) (OState mach) _ _ _ D.RV64IM mc = (Some tt, mc') -> synced mc' pm' ->
      rv_step Cpu (mkrv mc W pm) E0 (mkrv mc' W pm')
  (* a library function: the whole call *)
  | rv_lib mc mc' W pm pm' t : at_lib mc -> libc mc t mc' -> back mc mc' -> synced mc' pm' -> rv_step Cpu (mkrv mc W pm) t (mkrv mc' W pm')
  (* a unit and its wrapper: one cycle *)
  | rv_clock mc W pm u kd w x w' pm' :
      is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') -> rv_wires mc u x -> awready kd x w pm = false -> (rvalid kd w' = true -> rvalid kd w = true) ->
      rv_step (Clock u) (mkrv mc W pm) E0 (mkrv mc (nupd W u (existT _ kd w')) pm')
  (* the cycle in which a read is answered *)
  | rv_answer mc mc' W pm u kd w x w' pm' kk j :
      at_rd mc kk u j -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') -> rv_wires mc u x -> awready kd x w pm = false -> rvalid kd w = false -> rvalid kd w' = true ->
      back_read mc kk (rdata kd w') pm' mc' -> rv_step (read_label u j (rdata kd w')) (mkrv mc W pm) E0 (mkrv mc' (nupd W u (existT _ kd w')) pm')
  (* the cycle in which a write is taken *)
  | rv_write mc mc' W pm u kd w x w' pm' kk j z :
      at_wr mc kk u j z -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') -> x_awidx x = Int.unsigned j -> x_wdata x = z -> x_arvalid x = false -> awready kd x w pm = true ->
      back_write mc mc' -> rv_step Cpu (mkrv mc W pm) E0 (mkrv mc' (nupd W u (existT _ kd w')) pm').

End BOARD.
