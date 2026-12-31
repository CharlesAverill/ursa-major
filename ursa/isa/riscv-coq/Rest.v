(** Conversions of width and constants *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaLayout.
Require Import coqutil.Z.BitOps coqutil.Map.Interface coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.LeakageOfInstr riscv.Platform.Run riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section REST.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Variable ram: Z -> Prop.
Variable prog: word -> option Z.
Notation agree := (agree base at_).
Notation holds := (holds base at_).
Notation W := (@MachineWidth_XLEN 64 _).
Notation cycle := (@Run.run1 64 _ W (OState mach) _ _ _ D.RV64IM).
Notation code_ok := (code_ok prog).
Notation match_states := (match_states base is_code at_ ram prog).
Notation laid_word := (laid_word at_ prog).

(** One cycle that sets a register *)
Lemma put_cycle fb o rs m (s: mach) j rd v : match_states rs m s -> rs PC = Vptr fb o -> laid_word fb o j ->
  (forall s1: mach, exists e, LeakageOfInstr.leakage_of_instr (M := OState mach) (Machine.getRegister (M := OState mach)) j s1 = (Some e, s1)) ->
  (forall s2: mach, agree rs s2 -> exists w, Execute.execute (p := OState mach) j s2 = (Some tt, put (code rd) w s2) /\ holds v w) ->
  exists s', cyc prog s s' /\ match_states (nextinstr (rs # rd <- v)) m s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (w & z & LW & PZ & ZB & DE & N4) LK EX.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  destruct (one_cycle prog s z _ CO PZ ZB DE LK) as (s2 & EQ & RUN). pose proof (agree_eqv base at_ _ _ _ EQ A) as A2. destruct EQ as (E1 & E2 & E3 & E4 & E5).
  destruct (EX s2 A2) as (nw & X & H). exists (ends (put (code rd) nw s2)). split; [exact (RUN _ X)|].
  pose proof (put_fields (code rd) nw s2) as (F1 & F2 & F3 & F4). pose proof (agree_put base at_ rs s2 rd v nw A2 H) as A3. set (s3 := put _ _ s2) in *. pose proof (ends_fields s3) as (G1 & G2 & G3 & G4 & G5).
  constructor.
  - apply agree_pc'. intros r. unfold reg. rewrite G1. exact (A3 r).
  - exists pm. rewrite G2, F1, E2. exact MO.
  - intros a z' P. rewrite G2, G3, F1, F2, E2, E3. exact (CO a z' P).
  - exact AP.
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite Pregmap.gso by discriminate; rewrite PCE'; reflexivity|]. rewrite G4, F4, E5, P2, N4, L_add, P1. reflexivity.
  - rewrite G4, G5. reflexivity.
Qed.

(** 64 bits to 32: an addition of zero that extends the sign *)
Theorem cvtl2w_ok sp ge f fb o rd r rs m rs' m' (s: mach) : match_states rs m s -> rs PC = Vptr fb o -> laid_word fb o (D.I64Instruction (D.Addiw (code rd) (code0 r) 0)) ->
  exec_instr sp ge f (Pcvtl2w rd r) rs m = Next rs' m' -> exists s', cyc prog s s' /\ match_states rs' m' s'.
Proof.
  intros MS PE LD X. cbn [exec_instr] in X. injection X as <- <-. eapply put_cycle; [exact MS | exact PE | exact LD | intros q; eexists; reflexivity|].
  intros s2 A2. eexists. split; [cbn [Execute.execute ExecuteI64.execute]; unfold Bind; cbn [OState_Monad]; rewrite get_reg0; cbv beta iota; apply set_reg|].
  rewrite add0. pose proof (holds0w base at_ rs s2 r A2) as H. destruct (get0w rs r); try exact I. cbn [Val.loword]. apply s32_holds. cbn [Instr.holds] in H. rewrite H. unfold lo, Int64.loword. reflexivity.
Qed.

Theorem lui_ok sp ge f fb o rd n rs m rs' m' (s: mach) : match_states rs m s -> rs PC = Vptr fb o ->
  laid_word fb o (D.IInstruction (D.Lui (code rd) (Int64.signed (Int64.sign_ext 32 (Int64.shl n (Int64.repr 12)))))) ->
  exec_instr sp ge f (Pluil rd n) rs m = Next rs' m' -> exists s', cyc prog s s' /\ match_states rs' m' s'.
Proof.
  intros MS PE LD X. cbn [exec_instr] in X. injection X as <- <-. eapply put_cycle; [exact MS | exact PE | exact LD | intros q; eexists; reflexivity|].
  intros s2 A2. eexists. split; [cbn [Execute.execute ExecuteI.execute]; apply set_reg|]. cbn [Instr.holds]. rewrite imm_L. apply Int64.repr_signed.
Qed.

(** 32 bits to 64: nothing to do, since the register has the sign already *)
Theorem cvtw2l_ok sp ge f fb o r rs m rs' m' (s: mach) : match_states rs m s -> rs PC = Vptr fb o -> at_ fb (Ptrofs.add o Ptrofs.one) = at_ fb o ->
  exec_instr sp ge f (Pcvtw2l r) rs m = Next rs' m' -> match_states rs' m' s.
Proof.
  intros [A MO CO AP (fb' & o' & PCE & P1) P2] PCE' SM X. rewrite PCE' in PCE. injection PCE as <- <-. cbn [exec_instr] in X. injection X as <- <-.
  constructor; [| exact MO | exact CO | exact AP | | exact P2].
  - apply agree_pc'. intros q. destruct (ireg_eq q r) as [->|N]; [rewrite Pregmap.gss | rewrite Pregmap.gso by congruence; exact (A q)].
    pose proof (A r) as H. destruct (rs r); try exact I. exact H.
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite Pregmap.gso by discriminate; rewrite PCE'; reflexivity | rewrite SM; exact P1].
Qed.

(** *** A constant of 64 bits, loaded from next to the code *)
Lemma load_two (mm: Mem) a x y : CM.load_Z mm a 4 = Some x -> CM.load_Z mm (Zmod.add a 4) 4 = Some y -> CM.load_Z mm a 8 = Some (Z.lor x (Z.shiftl y 32)).
Proof.
  unfold CM.load_Z, CM.load_bytes, CM.footprint. intros H1 H2.
  assert (SPLIT: List.map (map.get mm) (List.map (fun i => Zmod.add a (bits.of_Z 64 (Z.of_nat i))) (List.seq 0 8)) =
    List.map (map.get mm) (List.map (fun i => Zmod.add a (bits.of_Z 64 (Z.of_nat i))) (List.seq 0 4)) ++ List.map (map.get mm) (List.map (fun i => Zmod.add (Zmod.add a 4) (bits.of_Z 64 (Z.of_nat i))) (List.seq 0 4))).
  { change (List.seq 0 8) with (List.seq 0 4 ++ List.map (fun i => (4 + i)%nat) (List.seq 0 4)). rewrite !List.map_app, !List.map_map. f_equal. apply List.map_ext_in. intros i I. apply List.in_seq in I. f_equal.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !Zmod.unsigned_of_Z. change (4 mod 2^64) with 4. rewrite Zplus_mod_idemp_l, !Zplus_mod_idemp_r. f_equal. lia. }
  rewrite SPLIT. set (l1 := List.map _ (List.map (fun i => Zmod.add a _) (List.seq 0 4))) in *. set (l2 := List.map _ (List.map (fun i => Zmod.add (Zmod.add a 4) _) (List.seq 0 4))) in *.
  assert (LN: length l1 = 4%nat) by reflexivity. clearbody l1 l2.
  destruct (coqutil.Datatypes.List.option_all l1) as [b1|] eqn:O1; [|discriminate H1]. destruct (coqutil.Datatypes.List.option_all l2) as [b2|] eqn:O2; [|discriminate H2]. injection H1 as <-. injection H2 as <-.
  apply coqutil.Datatypes.List.option_all_Some_iff in O1, O2. subst l1 l2. rewrite <- List.map_app. rewrite (proj2 (coqutil.Datatypes.List.option_all_Some_iff _ _) eq_refl).
  rewrite le_combine_app. rewrite List.length_map in LN. rewrite LN. reflexivity.
Qed.

Definition laid_const (fb: Values.block) (o: ptrofs) (rd: ireg) (n: int64) : Prop := exists w z1 z2 hi low c x y,
  L w = at_ fb o /\ prog w = Some z1 /\ prog (Zmod.add w 4) = Some z2 /\ 0 <= z1 < 2^32 /\ 0 <= z2 < 2^32 /\
  D.decode D.RV64IM z1 = D.IInstruction (D.Auipc (code rd) hi) /\ D.decode D.RV64IM z2 = D.I64Instruction (D.Ld (code rd) (code rd) low) /\
  at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 8) /\
  (** the constant, in two halves *)
  L c = Int64.add (Int64.add (at_ fb o) (Int64.repr hi)) (Int64.repr low) /\ prog c = Some x /\ prog (Zmod.add c 4) = Some y /\ Int64.repr (Z.lor x (Z.shiftl y 32)) = n.

(** [rd] gets a value [v] that the word can stand for; [rs0]: the other registers, or less of them. *)
Lemma const_put fb o rd n rs m (s: mach) v (rs0: regset) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_const fb o rd n -> (forall w, L w = n -> Instr.holds base at_ v w) -> (forall q: mach, agree rs q -> agree rs0 q) -> rs0 PC = rs PC ->
  exists s', cycles prog 2 s s' /\ match_states (nextinstr (rs0 # rd <- v)) m s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (w & z1 & z2 & hi & low & c & x & y & LW & PZ1 & PZ2 & B1 & B2 & D1 & D2 & N8 & LC & PX & PY & VN) HV RS0 PC0.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  destruct (one_cycle prog s z1 _ CO PZ1 B1 D1) as (s1 & EQ & RUN); [intros q; eexists; reflexivity|]. pose proof (RS0 _ (agree_eqv base at_ _ _ _ EQ A)) as A1. destruct EQ as (E1 & E2 & E3 & E4 & E5).
  set (nw := @add _ W (@ZToReg _ W hi) (getPc s1)).
  assert (EX: Execute.execute (p := OState mach) (D.IInstruction (D.Auipc (code rd) hi)) s1 = (Some tt, put (code rd) nw s1)).
  { cbn [Execute.execute ExecuteI.execute]. unfold Bind. cbn [OState_Monad]. assert (GP: forall s0: mach, Machine.getPC (M := OState mach) s0 = (Some (getPc s0), s0)) by reflexivity. rewrite GP. cbv beta iota. apply set_reg. }
  specialize (RUN _ EX). pose proof (put_fields (code rd) nw s1) as (F1 & F2 & F3 & F4).
  assert (RQ: reg (ends (put (code rd) nw s1)) (code rd) = nw) by (pose proof (ends_fields (put (code rd) nw s1)) as (G1 & _); unfold reg at 1; rewrite G1; change (reg (put (code rd) nw s1) (code rd) = nw); rewrite reg_put; destruct (Z.eq_dec _ _); congruence).
  assert (RO: forall k, k <> code rd -> reg (ends (put (code rd) nw s1)) k = reg s1 k) by (intros k N; pose proof (ends_fields (put (code rd) nw s1)) as (G1 & _); unfold reg at 1; rewrite G1; change (reg (put (code rd) nw s1) k = reg s1 k); rewrite reg_put; destruct (Z.eq_dec _ _); congruence).
  pose proof (ends_fields (put (code rd) nw s1)) as (G1 & G2 & G3 & G4 & G5). set (s2 := ends (put (code rd) nw s1)) in *.
  assert (PCq: getPc s2 = Zmod.add (getPc s) 4) by (rewrite G4, F4, E5; exact P2).
  assert (CO2: code_ok s2) by (intros a z P; rewrite G2, G3, F1, F2, E2, E3; exact (CO a z P)).
  destruct (one_cycle prog s2 z2 _ CO2 ltac:(rewrite PCq; exact PZ2) B2 D2) as (s3 & EQ3 & RUN3).
  { intros q. eexists. unfold LeakageOfInstr.leakage_of_instr, LeakageOfInstr.instr_leakage, LeakageOfInstr.leakage_of_instr_I64, Bind. cbn [OState_Monad]. rewrite ?get_reg. reflexivity. }
  destruct EQ3 as (H1 & H2 & H3 & H4 & H5). assert (RR: forall k, reg s3 k = reg s2 k) by (intros k; unfold reg; rewrite H1; reflexivity).
  assert (AC: @add _ W (reg s3 (code rd)) (@ZToReg _ W low) = c) by (apply L_inj; rewrite c_add, imm_L, RR, RQ, LC; unfold nw; rewrite c_add, imm_L, E4, P1, (Int64.add_commut (Int64.repr hi)); reflexivity).
  assert (CO3: code_ok s3) by (intros a z P; rewrite H2, H3; exact (CO2 a z P)).
  pose proof (load_two _ _ _ _ (proj1 (CO3 _ _ PX)) (proj1 (CO3 _ _ PY))) as LQ. set (q := Z.lor x (Z.shiftl y 32)) in *.
  assert (EX3: Execute.execute (p := OState mach) (D.I64Instruction (D.Ld (code rd) (code rd) low)) s3 = (Some tt, put (code rd) (@int64ToReg _ W (Zmod.of_Z (2^64) q)) s3)).
  { cbn [Execute.execute ExecuteI64.execute]; unfold Bind; cbn [OState_Monad]; rewrite get_reg; cbn [Machine.translate Machine.DefaultRiscvState]; unfold Return; cbn [OState_Monad]; cbv beta iota. rewrite AC, (do_load8 _ _ _ LQ). apply set_reg. }
  specialize (RUN3 _ EX3). pose proof (put_fields (code rd) (@int64ToReg _ W (Zmod.of_Z (2^64) q)) s3) as (I1 & I2 & I3 & I4). set (s4 := put _ _ s3) in *. pose proof (ends_fields s4) as (J1 & J2 & J3 & J4 & J5).
  exists (ends s4). split; [exists s2; split; [exact RUN|]; exists (ends s4); split; [exact RUN3 | reflexivity]|]. constructor.
  - apply agree_pc'. intros r. assert (R4: reg (ends s4) (code r) = if Z.eq_dec (code r) (code rd) then @int64ToReg _ W (Zmod.of_Z (2^64) q) else reg s3 (code r)) by (rewrite <- reg_put; unfold reg; rewrite J1; reflexivity). rewrite R4.
    destruct (Z.eq_dec (code r) (code rd)) as [E|N].
    + apply code_inj in E. subst r. rewrite Pregmap.gss. apply HV. rewrite <- x6. exact VN.
    + rewrite Pregmap.gso by congruence. rewrite RR, RO by exact N. exact (A1 r).
  - exists pm. rewrite J2, I1, H2, G2, F1, E2. exact MO.
  - intros a z P. rewrite J2, J3, I1, I2. exact (CO3 a z P).
  - exact AP.
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite !Pregmap.gso by discriminate; rewrite PC0, PCE'; reflexivity|]. rewrite J4, I4, H5, G5, <- G4, PCq, !L_add, P1, N8, Int64.add_assoc. reflexivity.
  - rewrite J4, J5. reflexivity.
Qed.

Theorem const_ok sp ge f fb o rd n rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_const fb o rd n -> exec_instr sp ge f (Ploadli rd n) rs m = Next rs' m' ->
  exists s', cycles prog 2 s s' /\ match_states rs' m' s'.
Proof.
  intros MS PE LD X. cbn [exec_instr] in X. injection X as <- <-. apply (const_put fb o rd n rs m s (Vlong n) (rs # X31 <- Vundef) MS PE LD); [intros w E; exact E | | reflexivity].
  intros q A r. destruct (ireg_eq r X31) as [->|N']; [rewrite Pregmap.gss; exact I | rewrite Pregmap.gso by congruence; exact (A r)].
Qed.

(** The address of a symbol, from the linker's table (-fpic) *)
Definition laid_got (ge: Genv.symtbl) (fb: Values.block) (o: ptrofs) (rd: ireg) (id: ident) (ofs: ptrofs) : Prop :=
  exists n, laid_const fb o rd n /\ forall b q, Genv.symbol_address ge id ofs = Vptr b q -> n = at_ b q.
Theorem got_ok sp ge f fb o rd id ofs rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_got ge fb o rd id ofs -> exec_instr sp ge f (Ploadsymbol rd id ofs) rs m = Next rs' m' ->
  exists s', cycles prog 2 s s' /\ match_states rs' m' s'.
Proof.
  intros MS PE (n & LD & AD) X. cbn [exec_instr] in X. injection X as <- <-. apply (const_put fb o rd n rs m s _ rs MS PE LD); [|auto|reflexivity].
  intros w E. destruct (Genv.symbol_address ge id ofs) eqn:SA; try (unfold Genv.symbol_address in SA; destruct (Genv.find_symbol _ _); discriminate SA); [exact I|]. cbn [Instr.holds]. left. rewrite E. exact (AD _ _ eq_refl).
Qed.
End REST.
