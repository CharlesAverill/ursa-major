(** Set if equal: no instruction of the machine, but one or two *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaLayout.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.LeakageOfInstr riscv.Platform.Run riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section EQUAL.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Variable ram: Z -> Prop.
Variable prog: word -> option Z.
Notation agree := (agree base at_).
Notation holds := (holds base at_).
Notation W := (@MachineWidth_XLEN 64 _).
Notation cycle := (@Run.run1 64 _ W (OState mach) _ _ _ D.RV64IM).
Notation match_states := (match_states base is_code at_ ram prog).

(** the operands, and whether it asks for equal or for different *)
Definition eq_form (i: instruction) : option (ireg * ireg0 * ireg0 * bool) := match i with
  | Pseqw d a b | Pseql d a b => Some (d, a, b, true) | Psnew d a b | Psnel d a b => Some (d, a, b, false) | _ => None end.
Definition eq_operands (i: instruction) : list ireg0 := match i with Pseql _ a b | Psnel _ a b => a :: b :: nil | _ => nil end.
(** [x] is zero, or it is not *)
Definition last_ (d: ireg) (r: Z) (e: bool) : D.Instruction := if e then D.IInstruction (D.Sltiu (code d) r 1) else D.IInstruction (D.Sltu (code d) 0 r).

Lemma sltu_zero x : @ltu _ W x (@ZToReg _ W 1) = Int64.eq (L x) Int64.zero.
Proof.
  rewrite ltu_L, imm_L. unfold Int64.ltu, Int64.eq. rewrite L_unsigned. pose proof (ubound x) as U. set (u := Zmod.unsigned x) in *. clearbody u. change (Int64.unsigned (Int64.repr 1)) with 1. change (Int64.unsigned Int64.zero) with 0.
  change Int64.modulus with 18446744073709551616 in U. destruct (zlt _ _), (zeq _ _); try reflexivity; exfalso; lia.
Qed.
Lemma zero_sltu x : @ltu _ W Zmod.zero x = negb (Int64.eq (L x) Int64.zero).
Proof.
  rewrite ltu_L. unfold Int64.ltu, Int64.eq. rewrite !L_unsigned. pose proof (ubound x) as U. set (u := Zmod.unsigned x) in *. clearbody u.
  change (Zmod.unsigned (Zmod.zero: word)) with 0. change (Int64.unsigned Int64.zero) with 0.
  change Int64.modulus with 18446744073709551616 in U. destruct (zlt _ _), (zeq _ _); try reflexivity; exfalso; lia.
Qed.
Lemma xor_zero x y : Int64.eq (L (Zmod.xor x y)) Int64.zero = Int64.eq (L x) (L y).
Proof.
  rewrite L_xor. destruct (Int64.eq (L x) (L y)) eqn:E.
  - apply Int64.same_if_eq in E. rewrite E, Int64.xor_idem. reflexivity.
  - apply Int64.eq_false. intros H. apply Int64.xor_zero_equal in H. rewrite H, Int64.eq_true in E. discriminate.
Qed.

(** What the semantics puts in the register is the comparison of the words. *)
Lemma eq_value sp ge f i rs m rs' m' (s: mach) d a b e : realizes base m -> agree rs s -> eq_form i = Some (d, a, b, e) -> (forall r, In r (eq_operands i) -> data is_code (get0l rs r)) ->
  exec_instr sp ge f i rs m = Next rs' m' -> exists v, rs' = nextinstr (rs # d <- v) /\ m' = m /\
    holds v (let c := Int64.eq (L (reg0 s a)) (L (reg0 s b)) in if (if e then c else negb c) then @ZToReg _ W 1 else @ZToReg _ W 0).
Proof.
  intros RL A F NC X. destruct i; try discriminate F; cbn [eq_form] in F; injection F as -> -> -> <-; cbn [exec_instr] in X; injection X as <- <-; eexists; (split; [reflexivity|]; split; [reflexivity|]); cbv zeta; cbn [eq_operands In] in NC.
  - pose proof (holds0w base at_ rs s a A) as H1. pose proof (holds0w base at_ rs s b A) as H2. unfold Val.cmpu, Val.of_optbool. destruct (Val.cmpu_bool _ _ _ _) as [c|] eqn:C; [|exact I].
    rewrite <- eq_L. rewrite (beqw base at_ m _ _ _ _ c H1 H2 C). destruct c; reflexivity.
  - pose proof (holds0w base at_ rs s a A) as H1. pose proof (holds0w base at_ rs s b A) as H2. unfold Val.cmpu, Val.of_optbool. destruct (Val.cmpu_bool _ _ _ _) as [c|] eqn:C; [|exact I].
    rewrite <- eq_L. rewrite (bnew base at_ m _ _ _ _ c H1 H2 C). destruct c; reflexivity.
  - apply (optb base at_). intros c C. rewrite <- eq_L. symmetry. eapply (beql base is_code at_ DATA m); [exact RL | | | apply holds0l; exact A | apply holds0l; exact A | exact C]; apply NC; auto.
  - apply (optb base at_). intros c C. rewrite <- eq_L. symmetry. eapply (bnel base is_code at_ DATA m); [exact RL | | | apply holds0l; exact A | apply holds0l; exact A | exact C]; apply NC; auto.
Qed.

Definition laid_equal (fb: Values.block) (o: ptrofs) (d: ireg) (a b: ireg0) (e: bool) : Prop :=
  (b = X0 /\ laid_word at_ prog fb o (last_ d (code0 a) e)) \/
  exists w z1 z2, L w = at_ fb o /\ prog w = Some z1 /\ prog (Zmod.add w 4) = Some z2 /\ 0 <= z1 < 2^32 /\ 0 <= z2 < 2^32 /\
    D.decode D.RV64IM z1 = D.IInstruction (D.Xor (code d) (code0 a) (code0 b)) /\ D.decode D.RV64IM z2 = last_ d (code d) e /\ at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 8).

Lemma last_ok (s: mach) d r e x : Machine.getRegister (M := OState mach) r s = (Some x, s) ->
  Execute.execute (p := OState mach) (last_ d r e) s = (Some tt, put (code d) (let c := Int64.eq (L x) Int64.zero in if (if e then c else negb c) then @ZToReg _ W 1 else @ZToReg _ W 0) s).
Proof.
  intros G. destruct e; cbn [last_ Execute.execute ExecuteI.execute]; unfold Bind; cbn [OState_Monad].
  - rewrite G. cbv beta iota zeta. rewrite sltu_zero. apply set_reg.
  - change (Machine.getRegister (M := OState mach) 0 s) with (Some (Zmod.zero: word), s). cbv beta iota. rewrite G. cbv beta iota zeta. rewrite zero_sltu. apply set_reg.
Qed.

Lemma leak_last d r e (s1: mach) : exists l, LeakageOfInstr.leakage_of_instr (M := OState mach) (Machine.getRegister (M := OState mach)) (last_ d r e) s1 = (Some l, s1).
Proof. destruct e; eexists; reflexivity. Qed.

Theorem equal_ok sp ge f fb o i d a b e rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> eq_form i = Some (d, a, b, e) -> laid_equal fb o d a b e -> (forall r, In r (eq_operands i) -> data is_code (get0l rs r)) ->
  exec_instr sp ge f i rs m = Next rs' m' -> exists n s', cycles prog n s s' /\ match_states rs' m' s' /\ (n = 1%nat \/ n = 2%nat /\ exists w z1, L w = at_ fb o /\ prog w = Some z1 /\ 0 <= z1 < 2^32 /\ D.decode D.RV64IM z1 = D.IInstruction (D.Xor (code d) (code0 a) (code0 b)) /\ at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 8)).
Proof.
  intros MS PE F LD NC X. assert (RL: realizes base m) by (destruct (ms_mem _ _ _ _ _ _ _ _ MS) as (pm & MO); exact (layout_realizes _ _ (mo_layout _ _ _ _ _ _ _ MO))).
  assert (G0: forall r (q: mach), Machine.getRegister (M := OState mach) (code0 r) q = (Some (reg0 q r), q)) by (intros; apply get_reg0).
  destruct LD as [[-> LD]|(w & z1 & z2 & LW & PZ1 & PZ2 & B1 & B2 & D1 & D2 & N8)].
  - destruct (eq_value sp ge f i rs m rs' m' s d a X0 e RL (ms_regs _ _ _ _ _ _ _ _ MS) F NC X) as (v & -> & -> & _).
    destruct (put_cycle base is_code at_ ram prog fb o rs m s _ d v MS PE LD (leak_last d (code0 a) e)) as (s' & C & M).
    + intros s2 A2. eexists. split; [exact (last_ok s2 d _ e _ (G0 a s2))|]. destruct (eq_value sp ge f i rs m _ _ s2 d a X0 e RL A2 F NC X) as (v2 & E & _ & H).
      assert (v2 = v) by (apply (f_equal (fun q => q (IR d))) in E; unfold nextinstr in E; rewrite !(Pregmap.gso (i := IR d) (j := PC)) in E by discriminate; rewrite !Pregmap.gss in E; congruence). subst v2. exact H.
    + exists 1%nat, s'. split; [exists s'; split; [exact C | reflexivity] | split; [exact M | left; reflexivity]].
  - destruct MS as [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2]. rewrite PE in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
    destruct (eq_value sp ge f i rs m rs' m' s d a b e RL A F NC X) as (v & -> & -> & HV).
    destruct (one_cycle prog s z1 _ CO PZ1 B1 D1) as (s1 & EQ & RUN); [intros q; eexists; reflexivity|]. pose proof (agree_eqv base at_ _ _ _ EQ A) as A1. destruct EQ as (E1 & E2 & E3 & E4 & E5).
    assert (R1: forall r, reg0 s1 r = reg0 s r) by (intros [|r]; [reflexivity | unfold reg0, reg; rewrite E1; reflexivity]).
    set (nw := Zmod.xor (reg0 s a) (reg0 s b)).
    assert (EX: Execute.execute (p := OState mach) (D.IInstruction (D.Xor (code d) (code0 a) (code0 b))) s1 = (Some tt, put (code d) nw s1)).
    { cbn [Execute.execute ExecuteI.execute]. unfold Bind. cbn [OState_Monad]. rewrite G0. cbv beta iota. rewrite G0. cbv beta iota. rewrite !R1. apply set_reg. }
    specialize (RUN _ EX). pose proof (put_fields (code d) nw s1) as (F1 & F2 & F3 & F4).
    assert (RP: forall k, reg (ends (put (code d) nw s1)) k = if Z.eq_dec k (code d) then nw else reg s1 k) by (intros k; rewrite <- reg_put; pose proof (ends_fields (put (code d) nw s1)) as (G1 & _); unfold reg; rewrite G1; reflexivity).
    pose proof (ends_fields (put (code d) nw s1)) as (G1 & G2 & G3 & G4 & G5). set (s2 := ends (put (code d) nw s1)) in *.
    assert (PCq: getPc s2 = Zmod.add (getPc s) 4) by (rewrite G4, F4, E5; exact P2).
    assert (CO2: code_ok prog s2) by (intros q z P; rewrite G2, G3, F1, F2, E2, E3; exact (CO q z P)).
    destruct (one_cycle prog s2 z2 _ CO2 ltac:(rewrite PCq; exact PZ2) B2 D2 (leak_last d (code d) e)) as (s3 & EQ3 & RUN3).
    destruct EQ3 as (H1 & H2 & H3 & H4 & H5). assert (RR: forall k, reg s3 k = reg s2 k) by (intros k; unfold reg; rewrite H1; reflexivity).
    pose proof (last_ok s3 d (code d) e _ (get_reg d s3)) as EX3. cbv zeta in EX3, HV.
    assert (XW: Int64.eq (L (reg s3 (code d))) Int64.zero = Int64.eq (L (reg0 s a)) (L (reg0 s b))) by (rewrite RR, RP; destruct (Z.eq_dec _ _); [apply xor_zero | congruence]).
    rewrite XW in EX3. match type of HV with Instr.holds _ _ _ ?q => set (r3 := q) in EX3, HV end. specialize (RUN3 _ EX3).
    pose proof (put_fields (code d) r3 s3) as (I1 & I2 & I3 & I4).
    assert (R4: forall k, reg (ends (put (code d) r3 s3)) k = if Z.eq_dec k (code d) then r3 else reg s3 k) by (intros k; rewrite <- reg_put; pose proof (ends_fields (put (code d) r3 s3)) as (J1 & _); unfold reg; rewrite J1; reflexivity).
    pose proof (ends_fields (put (code d) r3 s3)) as (J1 & J2 & J3 & J4 & J5). set (s4 := ends (put (code d) r3 s3)) in *.
    exists 2%nat, s4. split; [exists s2; split; [exact RUN|]; exists s4; split; [exact RUN3 | reflexivity]|]. split; [|right; split; [reflexivity|]; exists (getPc s), z1; auto]. constructor.
    + apply agree_pc'. intros r. rewrite R4. destruct (Z.eq_dec (code r) (code d)) as [E|N]; [apply code_inj in E; subst r; rewrite Pregmap.gss; exact HV|].
      rewrite Pregmap.gso by congruence. rewrite RR, RP. destruct (Z.eq_dec _ _); [congruence | exact (A1 r)].
    + exists pm. rewrite J2, I1, H2, G2, F1, E2. exact MO.
    + intros q z P. rewrite J2, J3, I1, I2, H2, H3. exact (CO2 q z P).
    + exact AP.
    + exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite Pregmap.gso by discriminate; rewrite PE; reflexivity|]. rewrite J4, I4, H5, G5, <- G4, PCq, !L_add, P1, N8, Int64.add_assoc. reflexivity.
    + rewrite J4, J5. reflexivity.
Qed.
End EQUAL.
