(** Calls and returns: a saved return address is the address of a byte *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaLayout.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.LeakageOfInstr riscv.Platform.Run riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section CALL.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
(** code is at multiples of 4 *)
Hypothesis CODE4: forall b o, is_code b = true -> Int64.unsigned (at_ b o) mod 4 = 0.
Notation agree := (agree at_).
Notation holds := (holds at_).
Notation W := (@MachineWidth_XLEN 64 _).

Definition trans_call (i: instruction) (d: Z) : option D.Instruction := match i with
  | Pjal_s _ _ => Some (D.IInstruction (D.Jal 1 d)) | Pj_s _ _ => Some (D.IInstruction (D.Jal 0 d))
  | Pjal_r r _ => Some (D.IInstruction (D.Jalr 1 (code r) 0)) | Pj_r r _ => Some (D.IInstruction (D.Jalr 0 (code r) 0))
  | _ => None end.
Definition called (i: instruction) : option ident := match i with Pjal_s s _ | Pj_s s _ => Some s | _ => None end.
Definition by_reg (i: instruction) : option ireg := match i with Pjal_r r _ | Pj_r r _ => Some r | _ => None end.

Lemma even_target x : Zmod.unsigned x mod 4 = 0 -> @and _ W (@add _ W x (@ZToReg _ W 0)) (lnot (@ZToReg _ W 1)) = x.
Proof.
  intros H. rewrite add0. apply Zmod.unsigned_inj. change (Zmod.unsigned (Zmod.and x (@lnot _ W (@ZToReg _ W 1))) = Zmod.unsigned x). rewrite bits.unsigned_and.
  pose proof (ubound x) as B. change Int64.modulus with (2^64) in B.
  assert (N: Zmod.unsigned (@lnot _ W (@ZToReg _ W 1)) = 2^64 - 2) by reflexivity. rewrite N.
  apply Z.bits_inj'. intros k K. rewrite Z.land_spec. destruct (Z.eq_dec k 0) as [->|K0].
  - rewrite (Z.bit0_odd (Zmod.unsigned x)). replace (Z.odd (Zmod.unsigned x)) with false; [reflexivity|]. symmetry. rewrite <- Z.negb_even. apply Bool.negb_false_iff. apply Z.even_spec. exists (2 * (Zmod.unsigned x / 4)). pose proof (Z.div_mod (Zmod.unsigned x) 4 ltac:(lia)). lia.
  - destruct (Z.lt_ge_cases k 64) as [K1|K1].
    + replace (Z.testbit (2^64 - 2) k) with true; [apply andb_true_r|]. replace (2^64 - 2) with (Z.shiftl (Z.ones 63) 1) by reflexivity. rewrite Z.shiftl_spec by lia. symmetry. apply Z.ones_spec_low. lia.
    + replace (Z.testbit (Zmod.unsigned x) k) with false; [reflexivity|]. symmetry. rewrite Z.testbit_eqb by lia. rewrite Z.div_small; [reflexivity|]. split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 B)|]. apply Z.pow_le_mono_r; lia.
Qed.

Lemma agree_set rs (s: mach) p v : agree rs s -> (forall r, p <> IR r) -> agree (Pregmap.set p v rs) s.
Proof. intros A N r. rewrite Pregmap.gso by (intros E; exact (N r (eq_sym E))). apply A. Qed.
Lemma agree_put rs (s: mach) r v w : agree rs s -> holds v w -> agree (Pregmap.set (IR r) v rs) (put (code r) w s).
Proof.
  intros A H q. rewrite reg_put. destruct (Z.eq_dec (code q) (code r)) as [E|N]; [apply code_inj in E; subst; rewrite Pregmap.gss; exact H | rewrite Pregmap.gso by congruence; apply A].
Qed.
Lemma agree_undef rs (s: mach) r : agree rs s -> agree (Pregmap.set (IR r) Vundef rs) s.
Proof. intros A q. destruct (ireg_eq q r) as [->|N]; [rewrite Pregmap.gss; exact I | rewrite Pregmap.gso by congruence; apply A]. Qed.
Lemma agree_jump rs (s: mach) w : agree rs s -> agree rs (jump w s).
Proof. intros A r. destruct s. exact (A r). Qed.

Theorem call_ok sp ge f i rs m rs' m' live (s: mach) d j fb o :
  agree rs s -> rs PC = Vptr fb o -> L (getPc s) = at_ fb o -> trans_call i d = Some j ->
  (** the next instruction is 4 bytes on; the function is [d] bytes away; a register that is called has a pointer to code *)
  at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 4) ->
  (forall id, called i = Some id -> exists b, Genv.symbol_address ge id Ptrofs.zero = Vptr b Ptrofs.zero /\ is_code b = true /\ Int64.add (at_ fb o) (Int64.repr d) = at_ b Ptrofs.zero) ->
  (forall r, by_reg i = Some r -> exists b q, rs (IR r) = Vptr b q /\ is_code b = true) ->
  exec_instr sp ge f i rs m = Next' rs' m' live ->
  exists s', Execute.execute (p := OState mach) j s = (Some tt, s') /\ agree rs' s' /\ (exists b q, rs' PC = Vptr b q /\ L (getNextPc s') = at_ b q) /\ getMem s' = getMem s /\ getXAddrs s' = getXAddrs s /\ m' = m.
Proof.
  intros A PE P1 T N4 SY RG X.
  assert (GP: forall s0: mach, Machine.getPC (M := OState mach) s0 = (Some (getPc s0), s0)) by reflexivity.
  assert (SETPC: forall w (s0: mach), Machine.setPC (M := OState mach) w s0 = (Some tt, jump w s0)) by reflexivity.
  assert (S0: forall w (s0: mach), Machine.setRegister (M := OState mach) 0 w s0 = (Some tt, s0)) by reflexivity.
  assert (S1: forall w (s0: mach), Machine.setRegister (M := OState mach) 1 w s0 = (Some tt, put 1 w s0)) by (intros; exact (set_reg X1 _ _)).
  assert (RT: holds (Val.offset_ptr (rs PC) Ptrofs.one) (@add _ W (getPc s) (@ZToReg _ W 4))) by (rewrite PE; cbn [Val.offset_ptr Instr.holds]; rewrite c_add, imm_L, P1; symmetry; exact N4).
  destruct i; try discriminate T; cbn [trans_call] in T; injection T as <-; cbn [exec_instr] in X; cbn [called by_reg] in *.
  all: cbn [Execute.execute ExecuteI.execute]; unfold Bind; cbn [OState_Monad]; rewrite ?get_reg; cbv beta iota; rewrite GP; cbv beta iota zeta.
  - destruct (SY _ eq_refl) as (b & SE & CB & TA). assert (LW: L (@add _ W (getPc s) (@ZToReg _ W d)) = at_ b Ptrofs.zero) by (rewrite c_add, imm_L, P1; exact TA).
    rewrite (aligned (@add _ W (getPc s) (@ZToReg _ W d))) by (rewrite <- L_unsigned, LW; apply CODE4; exact CB). rewrite S0; cbv beta iota; rewrite SETPC. injection X as <- <- <-. eexists. split; [reflexivity|].
    split; [apply agree_jump; apply agree_undef; apply agree_set; [exact A | discriminate]|]. split; [|destruct s; auto].
    exists b, Ptrofs.zero. split; [rewrite Pregmap.gso by discriminate; rewrite Pregmap.gss; exact SE | destruct s; exact LW].
  - destruct (RG _ eq_refl) as (b & q & RE & CB). pose proof (A r) as AR. rewrite RE in AR. cbn [Instr.holds] in AR.
    assert (AL: Zmod.unsigned (reg s (code r)) mod 4 = 0) by (rewrite <- L_unsigned, AR; apply CODE4; exact CB).
    rewrite (even_target _ AL), (aligned _ AL). rewrite S0; cbv beta iota; rewrite SETPC. eexists. split; [reflexivity|].
    assert (RM: rs' = Pregmap.set PC (rs (IR r)) rs /\ m' = m) by (destruct (ireg_eq r X1); [destruct (inner_sp _ _); [|discriminate X]|]; injection X as <- <- <-; auto). destruct RM as [-> ->].
    split; [apply agree_jump; apply agree_set; [exact A | discriminate]|]. split; [|destruct s; auto].
    exists b, q. split; [rewrite Pregmap.gss; exact RE | destruct s; exact AR].
  - destruct (SY _ eq_refl) as (b & SE & CB & TA). assert (LW: L (@add _ W (getPc s) (@ZToReg _ W d)) = at_ b Ptrofs.zero) by (rewrite c_add, imm_L, P1; exact TA).
    rewrite (aligned (@add _ W (getPc s) (@ZToReg _ W d))) by (rewrite <- L_unsigned, LW; apply CODE4; exact CB). rewrite S1; cbv beta iota; rewrite SETPC. injection X as <- <- <-. eexists. split; [reflexivity|].
    split; [apply agree_jump; apply (agree_put _ _ X1); [apply agree_set; [exact A | discriminate] | exact RT]|]. split; [|destruct s; auto].
    exists b, Ptrofs.zero. split; [rewrite Pregmap.gso by discriminate; rewrite Pregmap.gss; exact SE | destruct s; exact LW].
  - destruct (RG _ eq_refl) as (b & q & RE & CB). pose proof (A r) as AR. rewrite RE in AR. cbn [Instr.holds] in AR.
    assert (AL: Zmod.unsigned (reg s (code r)) mod 4 = 0) by (rewrite <- L_unsigned, AR; apply CODE4; exact CB).
    rewrite (even_target _ AL), (aligned _ AL). rewrite S1; cbv beta iota; rewrite SETPC. injection X as <- <- <-. eexists. split; [reflexivity|].
    split; [apply agree_jump; apply (agree_put _ _ X1); [apply agree_set; [exact A | discriminate] | exact RT]|]. split; [|destruct s; auto].
    exists b, q. split; [rewrite Pregmap.gso by discriminate; rewrite Pregmap.gss; exact RE | destruct s; exact AR].
Qed.
End CALL.
