(** Calls and stack frames, as cycles of the machine *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Memdata Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaFlat UrsaLayout.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.LeakageOfInstr riscv.Platform.Run riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section FRAME.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Hypothesis CODE4: forall b o, is_code b = true -> Int64.unsigned (at_ b o) mod 4 = 0.
Variable ram: Z -> Prop.
Variable prog: word -> option Z.
Notation agree := (agree base at_).
Notation W := (@MachineWidth_XLEN 64 _).
Notation cycle := (@Run.run1 64 _ W (OState mach) _ _ _ D.RV64IM).
Notation mem_ok := (mem_ok base is_code at_ ram).
Notation code_ok := (code_ok prog).
Notation apart := (apart base is_code prog).
Notation match_states := (match_states base is_code at_ ram prog).

(** [n] cycles *)
Fixpoint cycles (n: nat) (s s': mach) : Prop := match n with O => s' = s | S n => exists s1, cycle s = (Some tt, s1) /\ cycles n s1 s' end.

(** The same state, but for what the model records about timing *)
Definition eqv (s s2: mach) : Prop := getRegs s2 = getRegs s /\ getMem s2 = getMem s /\ getXAddrs s2 = getXAddrs s /\ getPc s2 = getPc s /\ getNextPc s2 = getNextPc s.

(** One cycle, from the word at the pc *)
Lemma one_cycle (s: mach) z j : code_ok s -> prog (getPc s) = Some z -> 0 <= z < 2^32 -> D.decode D.RV64IM z = j ->
  (forall s1: mach, exists e, LeakageOfInstr.leakage_of_instr (M := OState mach) (Machine.getRegister (M := OState mach)) j s1 = (Some e, s1)) ->
  exists s2, eqv s s2 /\ forall s3, Execute.execute (p := OState mach) j s2 = (Some tt, s3) -> cycle s = (Some tt, ends s3).
Proof.
  intros CO PZ ZB DE LK. destruct (CO _ _ PZ) as [LZ XA]. set (s1 := leak (Some (LeakageOfInstr.fetchInstr (getPc s))) s). destruct (LK s1) as (e & LE).
  exists (leak e s1). split; [unfold s1; destruct s; repeat split|]. intros s3 EX. exact (cycle_ok s s3 j z e LZ XA ZB DE LE EX).
Qed.

(** *** A new block *)
Lemma mem_ok_alloc m mm pm sz m1 stk : mem_ok m mm pm -> Mem.alloc m 0 sz = (m1, stk) -> (forall b, is_code b = true -> Mem.valid_block m b) ->
  layout base m1 -> (forall b o, live m1 b o -> ram (base b + o)) -> mem_ok m1 mm pm.
Proof.
  intros MO AL OLD LA RM. assert (FR: is_code stk = false) by (destruct (is_code stk) eqn:C; [exfalso; exact (Mem.fresh_block_alloc _ _ _ _ _ AL (OLD _ C)) | reflexivity]).
  constructor; [exact (mo_sees _ _ _ _ _ _ _ MO) | | exact LA | exact RM |].
  - assert (OLDL: forall b o n vl, 0 < n -> b <> stk -> Mem.loadbytes m1 b o n = Some vl -> Mem.loadbytes m b o n = Some vl).
    { intros b o n vl N NE LB. rewrite <- (Mem.loadbytes_alloc_unchanged _ _ _ _ _ AL); [exact LB|]. eapply Mem.perm_valid_block. eapply (Mem.perm_alloc_4 _ _ _ _ _ AL); [apply (Mem.loadbytes_range_perm _ _ _ _ _ LB o); lia | exact NE]. }
    constructor.
    + intros b o x LB. destruct (eq_block b stk) as [->|N].
      * pose proof (Mem.loadbytes_alloc_same _ _ _ _ _ AL _ _ _ _ LB (or_introl eq_refl)) as X. discriminate X.
      * apply (ri_byte _ _ _ _ (mo_image _ _ _ _ _ _ _ MO)). apply OLDL; [lia | exact N | exact LB].
    + intros b o q v LB. destruct (eq_block b stk) as [->|N].
      * assert (IN: In (Fragment v q (size_quantity_nat q - 1)) (inj_value q v)) by (destruct q; left; reflexivity). pose proof (Mem.loadbytes_alloc_same _ _ _ _ _ AL _ _ _ _ LB IN) as X. discriminate X.
      * apply (ri_saved _ _ _ _ (mo_image _ _ _ _ _ _ _ MO)). apply OLDL; [destruct q; cbn; lia | exact N | exact LB].
  - intros b o C P. apply (mo_code _ _ _ _ _ _ _ MO b o C). eapply (Mem.perm_alloc_4 _ _ _ _ _ AL); [exact P | congruence].
Qed.

Lemma mem_ok_free m mm pm b lo hi m1 : mem_ok m mm pm -> free' m b lo hi = Some m1 -> mem_ok m1 mm pm.
Proof.
  intros MO F. unfold free' in F. destruct (zlt lo hi); [|injection F as <-; exact MO].
  assert (P3: forall b1 o k p, Mem.perm m1 b1 o k p -> Mem.perm m b1 o k p) by (intros b1 o k p; exact (Mem.perm_free_3 _ _ _ _ _ F _ _ _ _)).
  constructor; [exact (mo_sees _ _ _ _ _ _ _ MO) | | | |].
  - constructor; [intros b1 o x LB; apply (ri_byte _ _ _ _ (mo_image _ _ _ _ _ _ _ MO)); exact (Mem.loadbytes_free_2 _ _ _ _ _ F _ _ _ _ LB) | intros b1 o q v LB; apply (ri_saved _ _ _ _ (mo_image _ _ _ _ _ _ _ MO)); exact (Mem.loadbytes_free_2 _ _ _ _ _ F _ _ _ _ LB)].
  - destruct (mo_layout _ _ _ _ _ _ _ MO) as [G1 G2]. constructor; [intros b1 o V; apply G1; exact (P3 _ _ _ _ V) | intros b1 o1 b2 o2 N V1 V2; apply (G2 _ _ _ _ N); [exact (P3 _ _ _ _ V1) | exact (P3 _ _ _ _ V2)]].
  - intros b1 o V. apply (mo_ram _ _ _ _ _ _ _ MO). exact (P3 _ _ _ _ V).
  - intros b1 o C P. exact (mo_code _ _ _ _ _ _ _ MO _ _ C (P3 _ _ _ _ P)).
Qed.

Lemma agree_eqv rs (s s2: mach) : eqv s s2 -> agree rs s -> agree rs s2.
Proof. intros (E & _) A r. unfold reg. rewrite E. exact (A r). Qed.
Lemma code_eqv (s s2: mach) : eqv s s2 -> code_ok s -> code_ok s2.
Proof. intros (_ & E1 & E2 & _) C a z P. rewrite E1, E2. exact (C a z P). Qed.
Lemma put_fields n w (s: mach) : getMem (put n w s) = getMem s /\ getXAddrs (put n w s) = getXAddrs s /\ getPc (put n w s) = getPc s /\ getNextPc (put n w s) = getNextPc s.
Proof. destruct s; repeat split. Qed.
Lemma ends_fields (s: mach) : getRegs (ends s) = getRegs s /\ getMem (ends s) = getMem s /\ getXAddrs (ends s) = getXAddrs s /\ getPc (ends s) = getNextPc s /\ getNextPc (ends s) = Zmod.add (getNextPc s) 4.
Proof. destruct s; repeat split. Qed.

(** An addition of an immediate, as a cycle *)
Lemma addi_cycle (s: mach) z rd r i : code_ok s -> prog (getPc s) = Some z -> 0 <= z < 2^32 -> D.decode D.RV64IM z = D.IInstruction (D.Addi (code rd) (code r) i) -> getNextPc s = Zmod.add (getPc s) 4 ->
  exists s', cycle s = (Some tt, s') /\ (forall n, reg s' n = if Z.eq_dec n (code rd) then @add _ W (reg s (code r)) (@ZToReg _ W i) else reg s n) /\ getMem s' = getMem s /\ getXAddrs s' = getXAddrs s /\
    getPc s' = Zmod.add (getPc s) 4 /\ getNextPc s' = Zmod.add (getPc s') 4.
Proof.
  intros CO PZ ZB DE NX. destruct (one_cycle s z _ CO PZ ZB DE) as (s2 & E & RUN); [intros s1; eexists; reflexivity|]. destruct E as (E1 & E2 & E3 & E4 & E5).
  assert (R2: forall n, reg s2 n = reg s n) by (intros n; unfold reg; rewrite E1; reflexivity).
  exists (ends (put (code rd) (@add _ W (reg s (code r)) (@ZToReg _ W i)) s2)). split.
  - apply RUN. cbn [Execute.execute ExecuteI.execute]. unfold Bind. cbn [OState_Monad]. rewrite get_reg. cbv beta iota. rewrite R2. apply set_reg.
  - pose proof (put_fields (code rd) (@add _ W (reg s (code r)) (@ZToReg _ W i)) s2) as (F1 & F2 & F3 & F4). set (s3 := put _ _ s2) in *. pose proof (ends_fields s3) as (G1 & G2 & G3 & G4 & G5).
    split; [intros n; unfold reg at 1; rewrite G1; change (reg s3 n = if Z.eq_dec n (code rd) then @add _ W (reg s (code r)) (@ZToReg _ W i) else reg s n); unfold s3; rewrite reg_put, R2; reflexivity|].
    rewrite G2, G3, G4, G5, F1, F2, F4, E2, E3, E5, NX. auto.
Qed.

(** What the assembler gives for a new frame: three instructions *)
Definition laid_frame (fb: Values.block) (o: ptrofs) (sz: Z) (pos: ptrofs) : Prop := exists w z1 z2 z3,
  L w = at_ fb o /\ prog w = Some z1 /\ prog (Zmod.add w 4) = Some z2 /\ prog (Zmod.add (Zmod.add w 4) 4) = Some z3 /\ 0 <= z1 < 2^32 /\ 0 <= z2 < 2^32 /\ 0 <= z3 < 2^32 /\
  D.decode D.RV64IM z1 = D.IInstruction (D.Addi (code X30) (code X2) 0) /\ D.decode D.RV64IM z2 = D.IInstruction (D.Addi (code X2) (code X2) (- sz)) /\
  D.decode D.RV64IM z3 = D.I64Instruction (D.Sd (code X2) (code X30) (Ptrofs.signed pos)) /\ at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 12).

(** A new frame: the stack pointer goes down by its size, and that is where the new block is. *)
Theorem frame_ok sp ge f fb o sz pos rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_frame fb o sz pos -> (forall b, is_code b = true -> Mem.valid_block m b) ->
  (forall m1 stk, Mem.alloc m 0 sz = (m1, stk) -> layout base m1 /\ (forall b o, live m1 b o -> ram (base b + o)) /\ apart m1 /\ base stk = Zmod.unsigned (reg s 2) - sz) ->
  exec_instr sp ge f (Pallocframe sz pos) rs m = Next rs' m' ->
  exists s', cycles 3 s s' /\ match_states rs' m' s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (w & z1 & z2 & z3 & LW & PZ1 & PZ2 & PZ3 & B1 & B2 & B3 & D1 & D2 & D3 & N12) OLD NEW X.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  cbn [exec_instr] in X. destruct (Mem.alloc m 0 sz) as [m1 stk] eqn:AL. destruct (NEW _ _ eq_refl) as (LA & RM & AP1 & BS).
  destruct (Mem.storev Mptr m1 (Val.offset_ptr (Vptr stk Ptrofs.zero) pos) (rs X2)) as [m2|] eqn:ST; [|discriminate X]. injection X as <- <-.
  assert (FR: is_code stk = false) by (destruct (is_code stk) eqn:C; [exfalso; exact (Mem.fresh_block_alloc _ _ _ _ _ AL (OLD _ C)) | reflexivity]).
  destruct (addi_cycle s z1 X30 X2 0 CO PZ1 B1 D1 P2) as (s1 & C1 & R1 & M1 & XA1 & PC1 & NP1).
  assert (CO1: code_ok s1) by (intros a z P; rewrite M1, XA1; exact (CO a z P)).
  destruct (addi_cycle s1 z2 X2 X2 (- sz) CO1 ltac:(rewrite PC1; exact PZ2) B2 D2 NP1) as (s2 & C2 & R2 & M2 & XA2 & PC2 & NP2).
  assert (CO2: code_ok s2) by (intros a z P; rewrite M2, XA2; exact (CO1 a z P)).
  destruct (one_cycle s2 z3 _ CO2 ltac:(rewrite PC2, PC1; exact PZ3) B3 D3) as (s3 & EQ & RUN).
  { intros q. eexists. unfold LeakageOfInstr.leakage_of_instr, LeakageOfInstr.instr_leakage, LeakageOfInstr.leakage_of_instr_I64, Bind. cbn [OState_Monad]. rewrite ?get_reg. reflexivity. }
  set (rs1 := (rs # X30 <- (rs X2)) # X2 <- (Vptr stk Ptrofs.zero)).
  assert (A2: agree rs1 s2).
  { intros r. rewrite R2. destruct (Z.eq_dec (code r) (code X2)) as [E|N].
    - apply code_inj in E. subst r. unfold rs1. rewrite Pregmap.gss. cbn [holds]. left. rewrite R1. destruct (Z.eq_dec (code X2) (code X30)) as [E|_]; [discriminate E|]. rewrite DATA by exact FR.
      change (code X2) with 2. rewrite c_add, imm_L. unfold L. rewrite BS, Ptrofs.unsigned_zero. unfold Int64.add. apply Int64.eqm_samerepr.
      replace (Zmod.unsigned (reg s 2) - sz + 0) with (Zmod.unsigned (reg s 2) + - sz) by lia. apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr || idtac.
    - unfold rs1. rewrite Pregmap.gso by congruence. rewrite R1. destruct (Z.eq_dec (code r) (code X30)) as [E|N'].
      + apply code_inj in E. subst r. rewrite Pregmap.gss, add0. apply A.
      + rewrite Pregmap.gso by congruence. apply A. }
  assert (A3: agree rs1 s3) by exact (agree_eqv _ _ _ EQ A2). destruct EQ as (E1 & E2 & E3 & E4 & E5).
  assert (MM: mem_ok m1 (getMem s3) pm) by (rewrite E2, M2, M1; exact (mem_ok_alloc _ _ _ _ _ _ MO AL OLD LA RM)).
  assert (V: holds base at_ (rs X2) (reg s3 (code X30))) by (pose proof (A3 X30) as V; unfold rs1 in V; rewrite Pregmap.gso in V by discriminate; rewrite Pregmap.gss in V; exact V).
  assert (ST1: Mem.storev Mint64 m1 (Val.offset_ptr (rs1 (IR X2)) pos) (rs X2) = Some m2) by (unfold rs1; rewrite Pregmap.gss; exact ST).
  assert (NM1: Mint64 <> Mfloat32) by discriminate. assert (NM2: Mint64 <> Mfloat64) by discriminate.
  destruct (store_ok base is_code at_ DATA ram m1 pm rs1 s3 X2 pos Mint64 (rs X2) m2 (reg s3 (code X30)) 8%nat (Zmod.unsigned (@regToInt64 _ W (reg s3 (code X30)))) NM1 NM2 eq_refl MM A3 ST1 V (cut 64 _ eq_refl)) as (mm & pm' & S1 & S2 & S3).
  set (sq := stored 8 (@add _ W (reg s3 (code X2)) (@ZToReg _ W (Ptrofs.signed pos))) mm s3) in *.
  assert (EX: Execute.execute (p := OState mach) (D.I64Instruction (D.Sd (code X2) (code X30) (Ptrofs.signed pos))) s3 = (Some tt, sq)).
  { cbn [Execute.execute ExecuteI64.execute]; unfold Bind; cbn [OState_Monad]; rewrite get_reg; cbn [Machine.translate Machine.DefaultRiscvState]; unfold Return; cbn [OState_Monad]; cbv beta iota; rewrite get_reg; cbv beta iota. exact (do_store8 _ _ _ _ S1). }
  exists (ends sq). split; [exists s1; split; [exact C1|]; exists s2; split; [exact C2|]; exists (ends sq); split; [exact (RUN _ EX) | reflexivity]|].
  assert (CO3: code_ok s3) by (intros a z P; rewrite E2, E3; exact (CO2 a z P)).
  assert (CQ: code_ok sq) by exact (code_stays base is_code prog m1 s3 sq CO3 AP1 S3).
  pose proof (ends_fields sq) as (G1 & G2 & G3 & G4 & G5).
  assert (SQ: getRegs sq = getRegs s3 /\ getMem sq = mm /\ getNextPc sq = getNextPc s3) by (unfold sq; destruct s3; repeat split). destruct SQ as (Q1 & Q2 & Q3).
  constructor.
  - intros r. unfold nextinstr. rewrite Pregmap.gso by discriminate. assert (RQ: reg (ends sq) (code r) = reg s3 (code r)) by (unfold reg; rewrite G1, Q1; reflexivity). rewrite RQ.
    destruct (ireg_eq r X31) as [->|N]; [rewrite Pregmap.gss; exact I|]. rewrite Pregmap.gso by congruence. exact (A3 r).
  - exists pm'. rewrite G2, Q2. exact S2.
  - intros a z P. rewrite G2, G3. exact (CQ a z P).
  - intros a z P. destruct (AP1 a z P) as [B NU]. split; [exact B|]. intros k K (b1 & o1 & LV & C & E). apply (NU k K). exists b1, o1. split; [|auto].
    unfold Mem.storev in ST. cbn [Val.offset_ptr] in ST. destruct (zle _ _) in ST; [|discriminate ST]. exact (Mem.perm_store_2 _ _ _ _ _ _ ST _ _ _ _ LV).
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; unfold rs1; rewrite !Pregmap.gso by discriminate; rewrite PCE'; reflexivity|].
    rewrite G4, Q3, E5, NP2, PC2, PC1, N12, !L_add, P1, !Int64.add_assoc. reflexivity.
  - rewrite G4, G5. reflexivity.
Qed.

(** *** The end of a frame: the caller's stack pointer is loaded from it, as the semantics says *)
Definition laid_word (fb: Values.block) (o: ptrofs) (j: D.Instruction) : Prop := exists w z,
  L w = at_ fb o /\ prog w = Some z /\ 0 <= z < 2^32 /\ D.decode D.RV64IM z = j /\ at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 4).

Theorem unframe_ok sp ge f fb o sz pos rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_word fb o (D.I64Instruction (D.Ld (code X2) (code X2) (Ptrofs.signed pos))) ->
  exec_instr sp ge f (Pfreeframe sz pos) rs m = Next rs' m' -> exists s', cycle s = (Some tt, s') /\ match_states rs' m' s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (w & z & LW & PZ & ZB & DE & N4) X.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  cbn [exec_instr] in X. destruct (Mem.loadv Mptr m _) as [v|] eqn:LD; [|discriminate X]. destruct (rs X2) as [| | | | |stk ofs] eqn:SPE; try discriminate X.
  destruct (free' _ _ _ _) as [m1|] eqn:FF; [|discriminate X]. injection X as <- <-.
  destruct (one_cycle s z _ CO PZ ZB DE) as (s2 & EQ & RUN).
  { intros q. eexists. unfold LeakageOfInstr.leakage_of_instr, LeakageOfInstr.instr_leakage, LeakageOfInstr.leakage_of_instr_I64, Bind. cbn [OState_Monad]. rewrite ?get_reg. reflexivity. }
  pose proof (agree_eqv _ _ _ EQ A) as A2. destruct EQ as (E1 & E2 & E3 & E4 & E5).
  assert (NB: Mint64 <> Mbool) by discriminate. assert (MO2: mem_ok m (getMem s2) pm) by (rewrite E2; exact MO). rewrite <- SPE in LD.
  destruct (load_ok base is_code at_ DATA ram m pm rs s2 X2 pos Mint64 v NB MO2 A2 LD) as (q & LQ & VQ).
  set (nw := @int64ToReg _ W (Zmod.of_Z (2^64) q)).
  assert (EX: Execute.execute (p := OState mach) (D.I64Instruction (D.Ld (code X2) (code X2) (Ptrofs.signed pos))) s2 = (Some tt, put (code X2) nw s2)).
  { cbn [Execute.execute ExecuteI64.execute]; unfold Bind; cbn [OState_Monad]; rewrite get_reg; cbn [Machine.translate Machine.DefaultRiscvState]; unfold Return; cbn [OState_Monad]; cbv beta iota. rewrite (do_load8 _ _ _ LQ). apply set_reg. }
  exists (ends (put (code X2) nw s2)). split; [exact (RUN _ EX)|]. pose proof (put_fields (code X2) nw s2) as (F1 & F2 & F3 & F4). set (s3 := put _ _ s2) in *. pose proof (ends_fields s3) as (G1 & G2 & G3 & G4 & G5).
  constructor.
  - intros r. unfold nextinstr. rewrite Pregmap.gso by discriminate. change (reg (ends s3) (code r)) with (reg (ends s3) (code r)). assert (RQ: reg (ends s3) (code r) = reg s3 (code r)) by (unfold reg; rewrite G1; reflexivity). rewrite RQ.
    destruct (ireg_eq r X31) as [->|N]; [rewrite Pregmap.gss; exact I|]. rewrite Pregmap.gso by congruence.
    apply (agree_put base at_ rs s2 X2 v nw A2). apply holds_is. eapply unique_word; [exact VQ | exact (x6 q)].
  - exists pm. rewrite G2, F1, E2. exact (mem_ok_free _ _ _ _ _ _ _ MO FF).
  - intros a z' P. rewrite G2, G3, F1, F2, E2, E3. exact (CO a z' P).
  - intros a z' P. destruct (AP a z' P) as [B NU]. split; [exact B|]. intros k K (b1 & o1 & LV & C & E). apply (NU k K). exists b1, o1. split; [|auto].
    unfold free' in FF. destruct (zlt _ _); [exact (Mem.perm_free_3 _ _ _ _ _ FF _ _ _ _ LV) | injection FF as <-; exact LV].
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite !Pregmap.gso by discriminate; rewrite PCE'; reflexivity|]. rewrite G4, F4, E5, P2, N4, L_add, P1. reflexivity.
  - rewrite G4, G5. reflexivity.
Qed.

(** What the compiler prints is an addition.  It is the same if the saved pointer is where the frame ends. *)
Theorem unframe_add_ok sp ge f fb o sz pos rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_word fb o (D.IInstruction (D.Addi (code X2) (code X2) sz)) ->
  (forall v, Mem.loadv Mptr m (Val.offset_ptr (rs (IR X2)) pos) = Some v -> is_word base at_ v (Int64.add (L (reg s (code X2))) (Int64.repr sz))) ->
  exec_instr sp ge f (Pfreeframe sz pos) rs m = Next rs' m' -> exists s', cycle s = (Some tt, s') /\ match_states rs' m' s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (w & z & LW & PZ & ZB & DE & N4) LINK X.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  cbn [exec_instr] in X. destruct (Mem.loadv Mptr m _) as [v|] eqn:LD; [|discriminate X]. specialize (LINK v eq_refl). destruct (rs X2) as [| | | | |stk ofs] eqn:SPE; try discriminate X.
  destruct (free' _ _ _ _) as [m1|] eqn:FF; [|discriminate X]. injection X as <- <-.
  destruct (addi_cycle s z X2 X2 sz CO PZ ZB DE P2) as (s1 & C1 & R1 & M1 & XA1 & PC1 & NP1). exists s1. split; [exact C1|]. constructor.
  - apply agree_pc'. intros r. rewrite R1. destruct (ireg_eq r X31) as [->|N]; [rewrite Pregmap.gss; exact I|]. rewrite Pregmap.gso by congruence. destruct (Z.eq_dec (code r) (code X2)) as [E|N'].
    + apply code_inj in E. subst r. rewrite Pregmap.gss. apply holds_is. rewrite c_add, imm_L. exact LINK.
    + rewrite Pregmap.gso by congruence. exact (A r).
  - exists pm. rewrite M1. exact (mem_ok_free _ _ _ _ _ _ _ MO FF).
  - intros a z' P. rewrite M1, XA1. exact (CO a z' P).
  - intros a z' P. destruct (AP a z' P) as [B NU]. split; [exact B|]. intros k K (b1 & o1 & LV & C & E). apply (NU k K). exists b1, o1. split; [|auto].
    unfold free' in FF. destruct (zlt _ _); [exact (Mem.perm_free_3 _ _ _ _ _ FF _ _ _ _ LV) | injection FF as <-; exact LV].
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite !Pregmap.gso by discriminate; rewrite PCE'; reflexivity|]. rewrite PC1, N4, L_add, P1. reflexivity.
  - exact NP1.
Qed.

(** *** Calls and returns *)
Definition laid_call (sp: sup) (ge: Genv.symtbl) (fb: Values.block) (o: ptrofs) (i: instruction) : Prop := exists d j,
  trans_call i d = Some j /\ laid_word fb o j /\
  forall id, called i = Some id -> exists b, Genv.symbol_address ge id Ptrofs.zero = Vptr b Ptrofs.zero /\ is_code b = true /\ Int64.add (at_ fb o) (Int64.repr d) = at_ b Ptrofs.zero.

Theorem call_cycle sp ge f fb o i rs m rs' m' live (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_call sp ge fb o i -> (forall r, by_reg i = Some r -> exists b q, rs (IR r) = Vptr b q /\ is_code b = true /\ L (reg s (code r)) = at_ b q) ->
  exec_instr sp ge f i rs m = Next' rs' m' live -> exists s', cycle s = (Some tt, s') /\ match_states rs' m' s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (d & j & T & (w & z & LW & PZ & ZB & DE & N4) & SY) RG X.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  destruct (one_cycle s z _ CO PZ ZB DE) as (s2 & EQ & RUN).
  { intros q. destruct i; try discriminate T; cbn [trans_call] in T; injection T as <-; eexists; unfold LeakageOfInstr.leakage_of_instr, LeakageOfInstr.instr_leakage, LeakageOfInstr.leakage_of_instr_I, Bind; cbn [OState_Monad]; rewrite ?get_reg; reflexivity. }
  pose proof (agree_eqv _ _ _ EQ A) as A2. destruct EQ as (E1 & E2 & E3 & E4 & E5). rewrite <- E4 in P1.
  assert (RG2: forall r, by_reg i = Some r -> exists b q, rs (IR r) = Vptr b q /\ is_code b = true /\ L (reg s2 (code r)) = at_ b q) by (intros r BR; unfold reg; rewrite E1; exact (RG r BR)).
  destruct (call_ok base is_code at_ CODE4 sp ge f i rs m rs' m' live s2 d j fb o A2 PCE' P1 T N4 SY RG2 X) as (s3 & EX & A3 & P3 & M3 & X3 & ->).
  exists (ends s3). split; [exact (RUN _ EX)|]. pose proof (ends_fields s3) as (G1 & G2 & G3 & G4 & G5). constructor.
  - intros r. unfold reg. rewrite G1. exact (A3 r).
  - exists pm. rewrite G2, M3, E2. exact MO.
  - intros a z' P. rewrite G2, G3, M3, X3, E2, E3. exact (CO a z' P).
  - exact AP.
  - rewrite G4. exact P3.
  - rewrite G4, G5. reflexivity.
Qed.

(** *** What is no instruction of the machine: labels *)
Definition silent (i: instruction) : bool := match i with Plabel _ | Pcfi_rel_offset _ => true | _ => false end.
Theorem silent_ok sp ge f fb o i rs m rs' m' (s: mach) : match_states rs m s -> rs PC = Vptr fb o -> silent i = true -> at_ fb (Ptrofs.add o Ptrofs.one) = at_ fb o ->
  exec_instr sp ge f i rs m = Next rs' m' -> match_states rs' m' s.
Proof.
  intros [A MO CO AP (fb' & o' & PCE & P1) P2] PCE' SI SM X. rewrite PCE' in PCE. injection PCE as <- <-.
  assert (E: rs' = nextinstr rs /\ m' = m) by (destruct i; try discriminate SI; cbn [exec_instr] in X; injection X as <- <-; auto). destruct E as [-> ->].
  constructor; [apply agree_pc'; exact A | exact MO | exact CO | exact AP | | exact P2]. exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss, PCE'; reflexivity | rewrite SM; exact P1].
Qed.

(** *** The address of a variable: two instructions, relative to the pc *)
Definition laid_symbol (ge: Genv.symtbl) (fb: Values.block) (o: ptrofs) (rd: ireg) (id: ident) (ofs: ptrofs) : Prop := exists w z1 z2 hi low,
  L w = at_ fb o /\ prog w = Some z1 /\ prog (Zmod.add w 4) = Some z2 /\ 0 <= z1 < 2^32 /\ 0 <= z2 < 2^32 /\
  D.decode D.RV64IM z1 = D.IInstruction (D.Auipc (code rd) hi) /\ D.decode D.RV64IM z2 = D.IInstruction (D.Addi (code rd) (code rd) low) /\
  at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 8) /\
  forall b q, Genv.symbol_address ge id ofs = Vptr b q -> Int64.add (Int64.add (at_ fb o) (Int64.repr hi)) (Int64.repr low) = at_ b q.

Theorem symbol_ok sp ge f fb o rd id ofs rs m rs' m' (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_symbol ge fb o rd id ofs -> exec_instr sp ge f (Ploadsymbol rd id ofs) rs m = Next rs' m' ->
  exists s', cycles 2 s s' /\ match_states rs' m' s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] PCE' (w & z1 & z2 & hi & low & LW & PZ1 & PZ2 & B1 & B2 & D1 & D2 & N8 & AD) X.
  rewrite PCE' in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w. cbn [exec_instr] in X. injection X as <- <-.
  destruct (one_cycle s z1 _ CO PZ1 B1 D1) as (s1 & EQ & RUN); [intros q; eexists; reflexivity|]. pose proof (agree_eqv _ _ _ EQ A) as A1. destruct EQ as (E1 & E2 & E3 & E4 & E5).
  set (nw := @add _ W (@ZToReg _ W hi) (getPc s1)).
  assert (EX: Execute.execute (p := OState mach) (D.IInstruction (D.Auipc (code rd) hi)) s1 = (Some tt, put (code rd) nw s1)).
  { cbn [Execute.execute ExecuteI.execute]. unfold Bind. cbn [OState_Monad]. assert (GP: forall s0: mach, Machine.getPC (M := OState mach) s0 = (Some (getPc s0), s0)) by reflexivity. rewrite GP. cbv beta iota. apply set_reg. }
  specialize (RUN _ EX). pose proof (put_fields (code rd) nw s1) as (F1 & F2 & F3 & F4). set (s2 := put _ _ s1) in *. pose proof (ends_fields s2) as (G1 & G2 & G3 & G4 & G5).
  assert (PCq: getPc (ends s2) = Zmod.add (getPc s) 4) by (rewrite G4, F4, E5; exact P2).
  destruct (addi_cycle (ends s2) z2 rd rd low) as (s3 & C3 & R3 & M3 & XA3 & PC3 & NP3); [intros a z P; rewrite G2, G3, F1, F2, E2, E3; exact (CO a z P) | rewrite PCq; exact PZ2 | exact B2 | exact D2 | rewrite G4, G5; reflexivity|].
  exists s3. split; [exists (ends s2); split; [exact RUN|]; exists s3; split; [exact C3 | reflexivity]|]. constructor.
  - apply agree_pc'. intros r. rewrite R3. assert (R2: forall n, reg (ends s2) n = if Z.eq_dec n (code rd) then nw else reg s1 n) by (intros n; rewrite <- reg_put; unfold reg; rewrite G1; reflexivity). rewrite !R2.
    destruct (Z.eq_dec (code r) (code rd)) as [E|N].
    + apply code_inj in E. subst r. rewrite Pregmap.gss. destruct (Z.eq_dec (code rd) (code rd)) as [_|]; [|congruence]. destruct (Genv.symbol_address ge id ofs) eqn:SA; try (unfold Genv.symbol_address in SA; destruct (Genv.find_symbol _ _); discriminate SA); [exact I|].
      cbn [holds]. left. rewrite c_add. unfold nw. rewrite c_add, !imm_L, E4, P1. rewrite (Int64.add_commut (Int64.repr hi)). exact (AD _ _ eq_refl).
    + rewrite Pregmap.gso by congruence. exact (A1 r).
  - exists pm. rewrite M3, G2, F1, E2. exact MO.
  - intros a z P. rewrite M3, XA3, G2, G3, F1, F2, E2, E3. exact (CO a z P).
  - exact AP.
  - exists fb, (Ptrofs.add o Ptrofs.one). split; [unfold nextinstr; rewrite Pregmap.gss; rewrite Pregmap.gso by discriminate; rewrite PCE'; reflexivity|]. rewrite PC3, PCq, !L_add, P1, N8, Int64.add_assoc. reflexivity.
  - exact NP3.
Qed.
End FRAME.
