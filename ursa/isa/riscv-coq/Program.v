(** Runs of a program: what CompCert's semantics does, riscv-coq's machine does *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaLayout.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Platform.Run riscv.Spec.Decode riscv.Spec.Machine riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest RVP.Equal.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section PROGRAM.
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
Variable sp: sup.
Variable ge: Genv.t fundef unit.
Notation match_states := (match_states base is_code at_ ram prog).

(** What an assembler and a linker have to give for the instruction [i] of [f], at [o]: the words in memory, and the addresses that they name.
    False for the instructions without a proof. *)
Definition laid_instr (f: function) (fb: Values.block) (o: ptrofs) (i: instruction) : Prop := match i with
  | Pallocframe sz pos => laid_frame at_ prog fb o sz pos
  | Pfreeframe sz pos => laid_word at_ prog fb o (D.I64Instruction (D.Ld (code X2) (code X2) (Ptrofs.signed pos))) \/ laid_word at_ prog fb o (D.IInstruction (D.Addi (code X2) (code X2) sz))
  | Plabel _ | Pcfi_rel_offset _ | Pcvtw2l _ => at_ fb (Ptrofs.add o Ptrofs.one) = at_ fb o
  | Ploadsymbol rd id ofs => laid_symbol at_ prog ge fb o rd id ofs \/ laid_got at_ prog ge fb o rd id ofs
  | Ploadli rd n => laid_const at_ prog fb o rd n
  | Pluil rd n => laid_word at_ prog fb o (D.IInstruction (D.Lui (code rd) (Int64.signed (Int64.sign_ext 32 (Int64.shl n (Int64.repr 12))))))
  | Pcvtl2w rd r => laid_word at_ prog fb o (D.I64Instruction (D.Addiw (code rd) (code0 r) 0))
  | Pjal_s _ _ | Pjal_r _ _ | Pj_s _ _ | Pj_r _ _ => laid_call is_code at_ prog sp ge fb o i
  | Pseqw d a b | Pseql d a b => laid_equal at_ prog fb o d a b true | Psnew d a b | Psnel d a b => laid_equal at_ prog fb o d a b false
  | _ => laid at_ prog f fb (Ptrofs.unsigned o) i end.

(** What is asked of a state of the run: no arithmetic or comparison with a pointer to code, calls go to code, a new frame is below the stack pointer, where there is memory,
    and the pointer saved in a frame is where the frame ends. *)
Record fair_state (i: instruction) (rs: regset) (m: mem) (s: mach) : Prop := {
  fs_alu: no_code is_code rs i; fs_cmp: no_code_c is_code rs i;
  fs_call: forall r, by_reg i = Some r -> exists b q, rs (IR r) = Vptr b q /\ is_code b = true /\ L (reg s (code r)) = at_ b q;
  fs_old: forall b, is_code b = true -> Mem.valid_block m b;
  fs_frame: forall sz pos m1 stk, i = Pallocframe sz pos -> Mem.alloc m 0 sz = (m1, stk) ->
    layout base m1 /\ (forall b o, live m1 b o -> ram (base b + o)) /\ apart base is_code prog m1 /\ base stk = Zmod.unsigned (reg s 2) - sz;
  fs_link: forall sz pos v, i = Pfreeframe sz pos -> Mem.loadv Mptr m (Val.offset_ptr (rs (IR X2)) pos) = Some v -> is_word base at_ v (Int64.add (L (reg s (code X2))) (Int64.repr sz))
}.

Lemma one s s' : cyc prog s s' -> cycles prog 1 s s'.
Proof. intros H. exists s'. split; [exact H | reflexivity]. Qed.

(** The instructions that are none of the machine *)
Definition quiet (i: instruction) : bool := match i with Plabel _ | Pcfi_rel_offset _ | Pcvtw2l _ => true | _ => false end.

(** Between the words of an instruction, the pc is there. *)
Definition inner (fb: Values.block) (o: ptrofs) (n k: nat) (sk: mach) : Prop :=
  at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat n)) /\ L (getPc sk) = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat k)) /\ (n <= 3)%nat.
Lemma plain_cycle (s: mach) z j (rd r1 r2: ireg0) hi : code_ok prog s -> prog (getPc s) = Some z -> 0 <= z < 2^32 -> D.decode D.RV64IM z = j -> getNextPc s = Zmod.add (getPc s) 4 ->
  j = D.IInstruction (D.Auipc (code0 rd) hi) \/ j = D.IInstruction (D.Xor (code0 rd) (code0 r1) (code0 r2)) \/ j = D.IInstruction (D.Addi (code0 rd) (code0 r1) hi) -> (exists d, rd = X d) ->
  exists s', cyc prog s s' /\ getPc s' = Zmod.add (getPc s) 4 /\ getNextPc s' = Zmod.add (getPc s') 4 /\ code_ok prog s'.
Proof.
  intros CO PZ ZB DE NX J (d & ->). destruct (one_cycle prog s z j CO PZ ZB DE) as (s1 & EQ & RUN); [intros q; destruct J as [->|[->| ->]]; eexists; reflexivity|]. destruct EQ as (E1 & E2 & E3 & E4 & E5).
  assert (G0: forall r (q: mach), Machine.getRegister (M := OState mach) (code0 r) q = (Some (reg0 q r), q)) by (intros; apply get_reg0).
  assert (GP: forall s0: mach, Machine.getPC (M := OState mach) s0 = (Some (getPc s0), s0)) by reflexivity.
  assert (EX: exists v, Execute.execute (p := OState mach) j s1 = (Some tt, put (code d) v s1)).
  { destruct J as [->|[->| ->]]; cbn [Execute.execute ExecuteI.execute code0]; unfold Bind; cbn [OState_Monad]; rewrite ?GP; cbv beta iota; rewrite ?G0; cbv beta iota; rewrite ?G0; cbv beta iota; eexists; apply set_reg. }
  destruct EX as (v & EX). exists (ends (put (code d) v s1)). pose proof (put_fields (code d) v s1) as (F1 & F2 & F3 & F4). pose proof (ends_fields (put (code d) v s1)) as (G1 & G2 & G3 & G4 & G5).
  split; [exact (RUN _ EX)|]. split; [rewrite G4, F4, E5; exact NX|]. split; [rewrite G4, G5; reflexivity|]. intros a z0 P. rewrite G2, G3, F1, F2, E2, E3. exact (CO a z0 P).
Qed.
Lemma one_way (a b c: mach) : cyc prog a b -> cyc prog a c -> b = c. Proof. intros [X _] [Y _]. congruence. Qed.
Lemma pc_add (x: word) k : L (Zmod.add x (Zmod.of_Z (2^64) k)) = Int64.add (L x) (Int64.repr k). Proof. rewrite L_add, L_of_Z. reflexivity. Qed.
Lemma pc_add4 (x: word) : L (Zmod.add x 4) = Int64.add (L x) (Int64.repr 4). Proof. exact (pc_add x 4). Qed.
Lemma two_words rs m (s: mach) fb o w z1 (rd r1 r2: ireg0) hi j : match_states rs m s -> rs PC = Vptr fb o -> L w = at_ fb o -> prog w = Some z1 -> 0 <= z1 < 2^32 -> D.decode D.RV64IM z1 = j ->
  j = D.IInstruction (D.Auipc (code0 rd) hi) \/ j = D.IInstruction (D.Xor (code0 rd) (code0 r1) (code0 r2)) \/ j = D.IInstruction (D.Addi (code0 rd) (code0 r1) hi) -> (exists d, rd = X d) ->
  exists s1, cyc prog s s1 /\ L (getPc s1) = Int64.add (at_ fb o) (Int64.repr 4) /\ getNextPc s1 = Zmod.add (getPc s1) 4 /\ code_ok prog s1 /\ getPc s1 = Zmod.add w 4.
Proof.
  intros MS PE LW PZ B DE J RD. destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (fb' & o' & PCE & P1). rewrite PE in PCE. injection PCE as <- <-. assert (w = getPc s) by (apply L_inj; congruence). subst w.
  destruct (plain_cycle s z1 j rd r1 r2 hi (ms_code _ _ _ _ _ _ _ _ MS) PZ B DE (ms_next _ _ _ _ _ _ _ _ MS) J RD) as (s1 & C & P & N & CO). exists s1. split; [exact C|]. split; [rewrite P, pc_add4, LW; reflexivity | auto].
Qed.
Lemma inner_two rs m (s: mach) fb o w z1 (rd r1 r2: ireg0) hi j : match_states rs m s -> rs PC = Vptr fb o -> L w = at_ fb o -> prog w = Some z1 -> 0 <= z1 < 2^32 -> D.decode D.RV64IM z1 = j ->
  j = D.IInstruction (D.Auipc (code0 rd) hi) \/ j = D.IInstruction (D.Xor (code0 rd) (code0 r1) (code0 r2)) \/ j = D.IInstruction (D.Addi (code0 rd) (code0 r1) hi) -> (exists d, rd = X d) ->
  at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr 8) -> forall k sk, (0 < k < 2)%nat -> cycles prog k s sk -> inner fb o 2 k sk.
Proof.
  intros MS PE LW PZ B DE J RD N8 k sk K C. assert (k = 1%nat) as -> by lia. destruct C as (s2 & C & E). cbn in E. subst s2. destruct (two_words _ _ _ _ _ _ _ _ _ _ _ _ MS PE LW PZ B DE J RD) as (s1 & C1 & P & _).
  rewrite (one_way _ _ _ C C1). split; [exact N8 | split; [exact P | lia]].
Qed.
Lemma inner_frame rs m (s: mach) fb o sz pos : match_states rs m s -> rs PC = Vptr fb o -> laid_frame at_ prog fb o sz pos -> forall k sk, (0 < k < 3)%nat -> cycles prog k s sk -> inner fb o 3 k sk.
Proof.
  intros MS PE (w & z1 & z2 & z3 & LW & PZ1 & PZ2 & PZ3 & B1 & B2 & B3 & D1 & D2 & D3 & N12) k sk K C.
  destruct (two_words _ _ _ _ _ w z1 (X X30) (X X2) X0 0 _ MS PE LW PZ1 B1 D1 ltac:(right; right; reflexivity) ltac:(eauto)) as (s1 & C1 & P & NX & CO & P1).
  assert (KK: k = 1%nat \/ k = 2%nat) by lia. destruct KK as [->| ->].
  - destruct C as (s2 & C & E). cbn in E. subst s2. rewrite (one_way _ _ _ C C1). split; [exact N12 | split; [exact P | lia]].
  - destruct C as (s2 & C & s3 & C' & E). cbn in E. subst s3. rewrite <- (one_way _ _ _ C1 C) in C'.
    destruct (plain_cycle s1 z2 _ (X X2) (X X2) X0 (- sz) CO ltac:(rewrite P1; exact PZ2) B2 D2 NX ltac:(right; right; reflexivity) ltac:(eauto)) as (s4 & C4 & P4 & _). rewrite (one_way _ _ _ C' C4). split; [exact N12|]. split; [|lia].
    rewrite P4, pc_add4, P. change (4 * Z.of_nat 2) with 8. rewrite Int64.add_assoc. f_equal.
Qed.

Theorem instr_count f fb o i rs m rs' m' live (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_instr f fb o i -> fair_state i rs m s -> exec_instr sp ge f i rs m = Next' rs' m' live ->
  exists n s', cycles prog n s s' /\ match_states rs' m' s' /\ (quiet i = true -> n = 0%nat) /\ (quiet i = false -> n <> 0%nat) /\ forall k sk, (0 < k < n)%nat -> cycles prog k s sk -> inner fb o n k sk.
Proof.
  intros MS PE LD [F1 F2 F3 F4 F5 F6] X.
  assert (LV: (exists r sg, i = Pj_r r sg) \/ live = true).
  { destruct i; cbn [exec_instr] in X; try (right; injection X; congruence); try discriminate X; try (left; do 2 eexists; reflexivity); right;
    unfold exec_load, exec_store, eval_branch, goto_label in X; repeat match type of X with (let (_, _) := ?e in _) = _ => destruct e | match ?e with _ => _ end = _ => destruct e end; try discriminate X; injection X; congruence. }
  assert (DFL: laid at_ prog f fb (Ptrofs.unsigned o) i -> live = true -> quiet i = false -> exists n s', cycles prog n s s' /\ match_states rs' m' s' /\ (quiet i = true -> n = 0%nat) /\ (quiet i = false -> n <> 0%nat) /\ forall k sk, (0 < k < n)%nat -> cycles prog k s sk -> inner fb o n k sk).
  { intros L -> QF. destruct (step_ok base is_code at_ DATA ram prog sp ge f fb o i rs m rs' m' s MS L PE F1 F2 X) as (s' & C & M). exists 1%nat, s'. split; [apply one; exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | intros; lia]]]]. }
  destruct i; cbn [laid_instr] in LD;
  try (apply DFL; [exact LD | destruct LV as [(r1 & sg1 & E)|E]; [discriminate E | exact E] | reflexivity]);
  try (destruct (call_cycle base is_code at_ CODE4 ram prog sp ge f fb o _ rs m rs' m' live s MS PE LD F3 X) as (s' & C & M); exists 1%nat, s'; split; [apply one; exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | intros; lia]]]]);
  (destruct LV as [(r1 & sg1 & E)|E]; [discriminate E | subst live]).
  all: match type of X with
    | exec_instr _ _ _ (Pluil _ _) _ _ = _ => destruct (lui_ok base is_code at_ ram prog sp ge f fb o _ _ rs m rs' m' s MS PE LD X) as (s' & C & M); exists 1%nat, s'; split; [apply one; exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | intros; lia]]]]
    | exec_instr _ _ _ (Pcvtl2w _ _) _ _ = _ => destruct (cvtl2w_ok base is_code at_ ram prog sp ge f fb o _ _ rs m rs' m' s MS PE LD X) as (s' & C & M); exists 1%nat, s'; split; [apply one; exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | intros; lia]]]]
    | exec_instr _ _ _ (Pcvtw2l _) _ _ = _ => exists 0%nat, s; split; [reflexivity | split; [exact (cvtw2l_ok base is_code at_ ram prog sp ge f fb o _ rs m rs' m' s MS PE LD X) | split; [reflexivity | split; [cbn [quiet]; discriminate | intros; lia]]]]
    | exec_instr _ _ _ (Pallocframe _ _) _ _ = _ => destruct (frame_ok base is_code at_ DATA ram prog sp ge f fb o _ _ rs m rs' m' s MS PE LD F4 (fun m1 stk => F5 _ _ m1 stk eq_refl) X) as (s' & C & M); exists 3%nat, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | exact (inner_frame _ _ _ _ _ _ _ MS PE LD)]]]]
    | exec_instr _ _ _ (Pfreeframe _ _) _ _ = _ => assert (U: exists s', cyc prog s s' /\ match_states rs' m' s') by (destruct LD as [LD|LD]; [exact (unframe_ok base is_code at_ DATA ram prog sp ge f fb o _ _ rs m rs' m' s MS PE LD X) | exact (unframe_add_ok base is_code at_ ram prog sp ge f fb o _ _ rs m rs' m' s MS PE LD (fun v => F6 _ _ v eq_refl) X)]); destruct U as (s' & C & M); exists 1%nat, s'; split; [apply one; exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | intros; lia]]]]
    | exec_instr _ _ _ (Ploadsymbol _ _ _) _ _ = _ => destruct LD as [LD|LD]; [destruct (symbol_ok base is_code at_ ram prog sp ge f fb o _ _ _ rs m rs' m' s MS PE LD X) as (s' & C & M); exists 2%nat, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | destruct LD as (w & z1 & z2 & hi & low & LW & PZ1 & _ & B1 & _ & D1 & _ & N8 & _); eapply (inner_two _ _ _ _ _ w z1 (Asm.X _) X0 X0 hi); try eassumption; [left; reflexivity | eauto]]]]] | destruct (got_ok base is_code at_ ram prog sp ge f fb o _ _ _ rs m rs' m' s MS PE LD X) as (s' & C & M); exists 2%nat, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | destruct LD as (n0 & (w & z1 & z2 & hi & low & c0 & x0 & y0 & LW & PZ1 & _ & B1 & _ & D1 & _ & N8 & _) & _); eapply (inner_two _ _ _ _ _ w z1 (Asm.X _) X0 X0 hi); try eassumption; [left; reflexivity | eauto]]]]]]
    | exec_instr _ _ _ (Ploadli _ _) _ _ = _ => destruct (const_ok base is_code at_ ram prog sp ge f fb o _ _ rs m rs' m' s MS PE LD X) as (s' & C & M); exists 2%nat, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; congruence | split; [discriminate | destruct LD as (w & z1 & z2 & hi & low & c0 & x0 & y0 & LW & PZ1 & _ & B1 & _ & D1 & _ & N8 & _); eapply (inner_two _ _ _ _ _ w z1 (Asm.X _) X0 X0 hi); try eassumption; [left; reflexivity | eauto]]]]]
    | exec_instr _ _ _ (Pseqw ?d ?a ?b) _ _ = _ => destruct (equal_ok base is_code at_ DATA ram prog sp ge f fb o (Pseqw d a b) d a b true rs m rs' m' s MS PE eq_refl LD (fun r IN => match IN with end) X) as (n & s' & C & M & N0); exists n, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; discriminate | split; [intros _; destruct N0 as [->|[-> _]]; discriminate | destruct N0 as [->|[-> (w & z1 & LW & PZ1 & B1 & D1 & N8)]]; [intros; lia | exact (inner_two _ _ _ _ _ w z1 (Asm.X d) a b 0 _ MS PE LW PZ1 B1 D1 (or_intror (or_introl eq_refl)) (ex_intro _ d (eq_refl (Asm.X d))) N8)]]]]]
    | exec_instr _ _ _ (Psnew ?d ?a ?b) _ _ = _ => destruct (equal_ok base is_code at_ DATA ram prog sp ge f fb o (Psnew d a b) d a b false rs m rs' m' s MS PE eq_refl LD (fun r IN => match IN with end) X) as (n & s' & C & M & N0); exists n, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; discriminate | split; [intros _; destruct N0 as [->|[-> _]]; discriminate | destruct N0 as [->|[-> (w & z1 & LW & PZ1 & B1 & D1 & N8)]]; [intros; lia | exact (inner_two _ _ _ _ _ w z1 (Asm.X d) a b 0 _ MS PE LW PZ1 B1 D1 (or_intror (or_introl eq_refl)) (ex_intro _ d (eq_refl (Asm.X d))) N8)]]]]]
    | exec_instr _ _ _ (Pseql ?d ?a ?b) _ _ = _ => destruct (equal_ok base is_code at_ DATA ram prog sp ge f fb o (Pseql d a b) d a b true rs m rs' m' s MS PE eq_refl LD F2 X) as (n & s' & C & M & N0); exists n, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; discriminate | split; [intros _; destruct N0 as [->|[-> _]]; discriminate | destruct N0 as [->|[-> (w & z1 & LW & PZ1 & B1 & D1 & N8)]]; [intros; lia | exact (inner_two _ _ _ _ _ w z1 (Asm.X d) a b 0 _ MS PE LW PZ1 B1 D1 (or_intror (or_introl eq_refl)) (ex_intro _ d (eq_refl (Asm.X d))) N8)]]]]]
    | exec_instr _ _ _ (Psnel ?d ?a ?b) _ _ = _ => destruct (equal_ok base is_code at_ DATA ram prog sp ge f fb o (Psnel d a b) d a b false rs m rs' m' s MS PE eq_refl LD F2 X) as (n & s' & C & M & N0); exists n, s'; split; [exact C | split; [exact M | split; [cbn [quiet]; discriminate | split; [intros _; destruct N0 as [->|[-> _]]; discriminate | destruct N0 as [->|[-> (w & z1 & LW & PZ1 & B1 & D1 & N8)]]; [intros; lia | exact (inner_two _ _ _ _ _ w z1 (Asm.X d) a b 0 _ MS PE LW PZ1 B1 D1 (or_intror (or_introl eq_refl)) (ex_intro _ d (eq_refl (Asm.X d))) N8)]]]]]
    | exec_instr _ _ _ ?i0 _ _ = _ => exists 0%nat, s; split; [reflexivity | split; [exact (silent_ok base is_code at_ ram prog sp ge f fb o i0 rs m rs' m' s MS PE eq_refl LD X) | split; [reflexivity | split; [cbn [quiet]; discriminate | intros; lia]]]] end.
Qed.

Corollary instr_ok f fb o i rs m rs' m' live (s: mach) :
  match_states rs m s -> rs PC = Vptr fb o -> laid_instr f fb o i -> fair_state i rs m s -> exec_instr sp ge f i rs m = Next' rs' m' live ->
  exists n s', cycles prog n s s' /\ match_states rs' m' s'.
Proof. intros MS PE LD FS X. destruct (instr_count f fb o i rs m rs' m' live s MS PE LD FS X) as (n & s' & C & M & _). eauto. Qed.

(** *** Runs *)
Definition laid_program : Prop := forall fb f o i, Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i -> laid_instr f fb o i.

Lemma cycles_app a b : forall s s1 s2: mach, cycles prog a s s1 -> cycles prog b s1 s2 -> cycles prog (a + b) s s2.
Proof. induction a as [|a IH]; intros s s1 s2 H G; cbn [cycles Nat.add] in *; [subst; exact G | destruct H as (q & Q1 & Q2); exists q; split; [exact Q1 | exact (IH _ _ _ Q2 G)]]. Qed.

(** Instructions of the program, one after another, by CompCert's semantics. [ok] is what is asked of each state. *)
Inductive run (ok: instruction -> regset -> mem -> Prop) : regset -> mem -> regset -> mem -> Prop :=
  | run_end rs m : run ok rs m rs m
  | run_step rs m fb f o i rs1 m1 live rs2 m2 : rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i ->
      ok i rs m -> exec_instr sp ge f i rs m = Next' rs1 m1 live -> run ok rs1 m1 rs2 m2 -> run ok rs m rs2 m2.

(** What is asked, in CompCert's terms only: the stack pointer is a pointer to data where a frame is made *)
Definition ok_state (i: instruction) (rs: regset) (m: mem) : Prop :=
  no_code is_code rs i /\ no_code_c is_code rs i /\ (forall r, by_reg i = Some r -> exists b q, rs (IR r) = Vptr b q /\ is_code b = true) /\
  (forall b, is_code b = true -> Mem.valid_block m b) /\
  (forall sz pos m1 stk, i = Pallocframe sz pos -> Mem.alloc m 0 sz = (m1, stk) ->
    layout base m1 /\ (forall b o, live m1 b o -> ram (base b + o)) /\ apart base is_code prog m1 /\
    exists b q, rs (IR X2) = Vptr b q /\ is_code b = false /\ 0 <= base b + Ptrofs.unsigned q < 2^64 /\ base stk = base b + Ptrofs.unsigned q - sz) /\
  (forall sz pos v, i = Pfreeframe sz pos -> Mem.loadv Mptr m (Val.offset_ptr (rs (IR X2)) pos) = Some v ->
    exists b q b' q', rs (IR X2) = Vptr b q /\ is_code b = false /\ v = Vptr b' q' /\ is_code b' = false /\ base b' + Ptrofs.unsigned q' = base b + Ptrofs.unsigned q + sz).

Theorem run_ok rs m rs' m' : ~ calc -> laid_program -> run ok_state rs m rs' m' -> forall s: mach, match_states rs m s -> exists n s', cycles prog n s s' /\ match_states rs' m' s'.
Proof.
  intros NOC LP R. induction R as [rs m|rs m fb f o i rs1 m1 live rs2 m2 PE FF FI (K1 & K2 & K3 & K4 & K5 & K6) X R IH]; intros s MS; [exists 0%nat, s; split; [reflexivity | exact MS]|].
  assert (FS: fair_state i rs m s).
  { constructor; auto.
    { intros r BR. destruct (K3 r BR) as (b & q & RE & CB). exists b, q. split; [exact RE|]. split; [exact CB|]. pose proof (ms_regs _ _ _ _ _ _ _ _ MS r) as H. rewrite RE in H. destruct H as [H|[H _]]; [exact H | contradiction]. }
    2: { intros sz pos v E LD. destruct (K6 _ _ _ E LD) as (b & q & b' & q' & SQ & NC & -> & NC' & EQ). pose proof (ms_regs _ _ _ _ _ _ _ _ MS X2) as H. rewrite SQ in H. apply (one_form base is_code at_ DATA _ _ _ NC) in H.
      left. rewrite H, !DATA, EQ by assumption. unfold Int64.add. apply Int64.eqm_samerepr. apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. }
    intros sz pos m3 stk E AL. destruct (K5 _ _ _ _ E AL) as (L1 & L2 & L3 & b & q & SQ & NC & RG & BS). split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    pose proof (ms_regs _ _ _ _ _ _ _ _ MS X2) as H. rewrite SQ in H. apply (one_form base is_code at_ DATA _ _ _ NC) in H. rewrite DATA in H by exact NC. change (code X2) with 2 in H. rewrite <- L_unsigned, H, Int64.unsigned_repr_eq. rewrite Z.mod_small by exact RG. exact BS. }
  destruct (instr_ok f fb o i rs m rs1 m1 live s MS PE (LP _ _ _ _ FF FI) FS X) as (n1 & s1 & C1 & M1). destruct (IH s1 M1) as (n2 & s2 & C2 & M2).
  exists (n1 + n2)%nat, s2. split; [exact (cycles_app _ _ _ _ _ C1 C2) | exact M2].
Qed.
End PROGRAM.
