(** One clock cycle of riscv-coq's machine: it fetches, decodes and executes what CompCert's semantics executes *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaLayout.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.LeakageOfInstr riscv.Platform.Run riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section STEP.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Variable ram: Z -> Prop.
(** the words of the program's code, by address *)
Variable prog: word -> option Z.
Notation agree := (agree base at_).
Notation W := (@MachineWidth_XLEN 64 _).
Notation cycle := (@Run.run1 64 _ W (OState mach) _ _ _ D.RV64IM).

Definition code_ok (s: mach) : Prop := forall a z, prog a = Some z -> CM.load_Z (getMem s) a 4 = Some z /\ isXAddr4B a (getXAddrs s) = true.
Definition apart (m: mem) : Prop := forall a z, prog a = Some z -> Zmod.unsigned a + 4 <= 2^64 /\ forall i, 0 <= i < 4 -> ~ used base is_code m (Zmod.unsigned a + i).

Lemma isX_in (a: word) (xs: list word) : isXAddr1B a xs = true <-> List.In a xs.
Proof.
  split; [apply isXAddr1B_holds|]. intros I. unfold isXAddr1B. destruct (List.find _ _) eqn:E; [reflexivity|]. pose proof (List.find_none _ _ E _ I) as N. assert (T: Zmod.eqb a a = true) by (apply Zmod.eqb_eq; reflexivity). exfalso. apply Bool.diff_true_false. rewrite <- T. exact N.
Qed.

Lemma code_stays m s s' : code_ok s -> apart m -> untouched base is_code m s s' -> code_ok s'.
Proof.
  intros C AP U a z P. destruct (C a z P) as [C1 C2]. destruct (AP a z P) as [B NU].
  assert (X: forall i, 0 <= i < 4 -> map.get (getMem s') (Zmod.add a (Zmod.of_Z (2^64) i)) = map.get (getMem s) (Zmod.add a (Zmod.of_Z (2^64) i)) /\ (List.In (Zmod.add a (Zmod.of_Z (2^64) i)) (getXAddrs s) -> List.In (Zmod.add a (Zmod.of_Z (2^64) i)) (getXAddrs s'))).
  { intros i I. apply U. rewrite addr_add by lia. apply NU. exact I. }
  split.
  - rewrite <- C1. unfold CM.load_Z, CM.load_bytes, CM.footprint. match goal with |- context [coqutil.Datatypes.List.option_all ?l] => match goal with |- _ = match coqutil.Datatypes.List.option_all ?l' with _ => _ end => assert (F: l = l') end end;
      [|rewrite F; reflexivity]. rewrite !List.map_map. apply List.map_ext_in. intros i I. apply List.in_seq in I. exact (proj1 (X (Z.of_nat i) ltac:(lia))).
  - unfold isXAddr4B in *. rewrite !andb_true_iff, !isX_in in *. destruct C2 as [[[A0 A1] A2] A3].
    assert (Z0: Zmod.add a (Zmod.of_Z (2^64) 0) = a) by (apply Zmod.unsigned_inj; rewrite addr_add by lia; lia).
    pose proof (proj2 (X 0 ltac:(lia))) as X0'. rewrite Z0 in X0'. repeat split; [exact (X0' A0) | exact (proj2 (X 1 ltac:(lia)) A1) | exact (proj2 (X 2 ltac:(lia)) A2) | exact (proj2 (X 3 ltac:(lia)) A3)].
Qed.

(** *** The parts of a cycle *)
Definition leak (e: option LeakageOfInstr.LeakageEvent) (s: mach) : mach := withLeakageEvent e s.
Definition ends (s: mach) : mach := withPc (getNextPc s) (withNextPc (Zmod.add (getNextPc s) 4) s).

Lemma bind_ok {A B} (c: OState mach A) (f: A -> OState mach B) s a s' r : c s = (Some a, s') -> f a s' = r -> Bind c f s = r.
Proof. intros H G. cbn. rewrite H. exact G. Qed.
Lemma fetch_ok (s: mach) a z : CM.load_Z (getMem s) a 4 = Some z -> isXAddr4B a (getXAddrs s) = true -> Machine.loadWord (M := OState mach) Machine.Fetch a s = (Some (Zmod.of_Z (2^32) z), s).
Proof. intros H X. cbn. rewrite H. cbn. rewrite X. reflexivity. Qed.

Lemma cycle_ok (s s2: mach) j z e : CM.load_Z (getMem s) (getPc s) 4 = Some z -> isXAddr4B (getPc s) (getXAddrs s) = true -> 0 <= z < 2^32 -> D.decode D.RV64IM z = j ->
  let s1 := leak (Some (LeakageOfInstr.fetchInstr (getPc s))) s in
  LeakageOfInstr.leakage_of_instr (M := OState mach) (Machine.getRegister (M := OState mach)) j s1 = (Some e, s1) ->
  Execute.execute (p := OState mach) j (leak e s1) = (Some tt, s2) -> cycle s = (Some tt, ends s2).
Proof.
  intros LZ X B DE s1 LK EX. unfold Run.run1.
  assert (Z1: Zmod.unsigned (Zmod.of_Z (2^32) z) = z) by (rewrite Zmod.unsigned_of_Z; apply Z.mod_small; exact B).
  eapply bind_ok; [reflexivity|]. eapply bind_ok; [reflexivity|]. eapply bind_ok; [apply (fetch_ok s1 (getPc s) z); unfold s1; destruct s; assumption|].
  cbv beta. rewrite Z1, DE. eapply bind_ok; [exact LK|]. eapply bind_ok; [reflexivity|]. eapply bind_ok; [exact EX|]. reflexivity.
Qed.

(** A cycle, with an instruction of the program *)
Definition cyc (s s': mach) : Prop := cycle s = (Some tt, s') /\ prog (getPc s) <> None.

(** All instructions with a proof, as those of riscv-coq *)
Definition trans_any (i: instruction) (d: Z) : option D.Instruction := match trans i with Some j => Some j | None =>
  match trans_mem i with Some j => Some j | None => match trans_cmp i with Some j => Some j | None => trans_branch i d end end end.

Lemma leak_ok i d j (s: mach) : trans_any i d = Some j -> exists e, LeakageOfInstr.leakage_of_instr (M := OState mach) (Machine.getRegister (M := OState mach)) j s = (Some e, s).
Proof.
  intros T. unfold trans_any in T. destruct i; cbn [trans trans_mem trans_cmp trans_branch] in T;
  repeat match type of T with context [match ?o with Ofsimm _ => _ | Ofslow _ _ => _ end] => destruct o | context [if ?c then _ else _] => destruct c end; try discriminate T; injection T as <-;
  cbn [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I LeakageOfInstr.leakage_of_instr_I64 LeakageOfInstr.leakage_of_instr_M LeakageOfInstr.leakage_of_instr_M64].
  all: try (eexists; reflexivity).
  all: eexists; unfold LeakageOfInstr.leakage_of_instr, LeakageOfInstr.instr_leakage, LeakageOfInstr.leakage_of_instr_I, LeakageOfInstr.leakage_of_instr_I64, Bind; cbn [OState_Monad];
    rewrite ?get_reg, ?get_reg0; cbv beta iota; rewrite ?get_reg0; reflexivity.
Qed.

(** After an instruction that is no branch, the pc is at the next one. *)
Lemma next_pc sp ge f i rs m rs' m' : trans i <> None \/ trans_mem i <> None \/ trans_cmp i <> None -> exec_instr sp ge f i rs m = Next rs' m' -> rs' PC = Val.offset_ptr (rs PC) Ptrofs.one.
Proof.
  intros T X. destruct i; cbn [trans trans_mem trans_cmp] in T; try (exfalso; destruct T as [T|[T|T]]; congruence); clear T; cbn [exec_instr] in X; unfold exec_load, exec_store in X;
  repeat match type of X with match ?e with Some _ => _ | None => _ end = _ => destruct e; [|discriminate X] end; injection X as <- <-; unfold nextinstr; rewrite Pregmap.gss; rewrite ?Pregmap.gso by discriminate; reflexivity.
Qed.

Lemma live_after sp ge f i rs m rs' m' : trans_mem i <> None -> exec_instr sp ge f i rs m = Next rs' m' -> forall b o, live m' b o -> live m b o.
Proof.
  intros T X. destruct i; cbn [trans_mem] in T; try (exfalso; congruence); clear T; cbn [exec_instr] in X; unfold exec_load, exec_store in X;
  match type of X with match ?e with Some _ => _ | None => _ end = _ => destruct e as [q|] eqn:Q; [|discriminate X] end; injection X as <- <-; auto;
  unfold Mem.storev in Q; destruct (Val.offset_ptr _ _); try discriminate Q; destruct (zle _ _) in Q; try discriminate Q; intros b1 o1 V; exact (Mem.perm_store_2 _ _ _ _ _ _ Q _ _ _ _ V).
Qed.

(** *** The program in the machine's memory: what an assembler and a linker give *)
Definition laid (f: function) (fb: Values.block) (o: Z) (i: instruction) : Prop :=
  exists d j z w, trans_any i d = Some j /\ L w = at_ fb (Ptrofs.repr o) /\ prog w = Some z /\ 0 <= z < 2^32 /\ D.decode D.RV64IM z = j /\
    at_ fb (Ptrofs.add (Ptrofs.repr o) Ptrofs.one) = Int64.add (at_ fb (Ptrofs.repr o)) (Int64.repr 4) /\
    forall l pos, target i = Some l -> label_pos l 0 (fn_code f) = Some pos -> Int64.add (at_ fb (Ptrofs.repr o)) (Int64.repr d) = at_ fb (Ptrofs.repr pos) /\ Int64.unsigned (at_ fb (Ptrofs.repr pos)) mod 4 = 0.

(** The machine is where CompCert's semantics is. *)
Record match_states (rs: regset) (m: mem) (s: mach) : Prop := {
  ms_regs: agree rs s; ms_mem: exists pm, mem_ok base is_code at_ ram m (getMem s) pm; ms_code: code_ok s; ms_apart: apart m;
  ms_pc: exists fb o, rs PC = Vptr fb o /\ L (getPc s) = at_ fb o; ms_next: getNextPc s = Zmod.add (getPc s) 4
}.

Lemma put_leak n w e (s: mach) : getNextPc (leak e s) = getNextPc s /\ getPc (leak e s) = getPc s /\ getMem (leak e s) = getMem s /\ getXAddrs (leak e s) = getXAddrs s /\ getRegs (put n w s) = map.put (getRegs s) n w.
Proof. destruct s; repeat split. Qed.
Lemma L_inj (a b: word) : L a = L b -> a = b.
Proof. intros H. apply Zmod.unsigned_inj. rewrite <- !L_unsigned, H. reflexivity. Qed.

Theorem step_ok sp ge f fb o i rs m rs' m' (s: mach) :
  match_states rs m s -> laid f fb (Ptrofs.unsigned o) i -> rs PC = Vptr fb o ->
  no_code is_code rs i -> no_code_c is_code rs i ->
  exec_instr sp ge f i rs m = Next rs' m' ->
  exists s', cyc s s' /\ match_states rs' m' s'.
Proof.
  intros [A (pm & MO) CO AP (fb' & o' & PCE & P1) P2] LD PCE' NC NCC X. rewrite PCE' in PCE. injection PCE as <- <-.
  destruct LD as (d & j & z & w & T & LW & PZ & ZB & DE & N4 & TG). rewrite Ptrofs.repr_unsigned in LW, N4, TG.
  assert (w = getPc s) by (apply L_inj; congruence). subst w. destruct (CO _ _ PZ) as [LZ XA].
  set (s1 := leak (Some (LeakageOfInstr.fetchInstr (getPc s))) s). destruct (leak_ok i d j s1 T) as (e & LK). set (s2 := leak e s1).
  assert (E2: getNextPc s2 = getNextPc s /\ getPc s2 = getPc s /\ getMem s2 = getMem s /\ getXAddrs s2 = getXAddrs s /\ getRegs s2 = getRegs s) by (unfold s2, s1; destruct s; repeat split).
  destruct E2 as (E2a & E2b & E2c & E2d & E2e).
  assert (A2: agree rs s2) by (intros r; unfold reg; rewrite E2e; exact (A r)).
  assert (NX: L (getNextPc s) = at_ fb (Ptrofs.add o Ptrofs.one)) by (rewrite P2, L_add, P1, N4; reflexivity).
  assert (RL: realizes base m) by exact (layout_realizes _ _ (mo_layout _ _ _ _ _ _ _ MO)).
  assert (MO2: mem_ok base is_code at_ ram m (getMem s2) pm) by (rewrite E2c; exact MO).
  (* it is enough to execute the instruction *)
  enough (EX: exists s3 pm', Execute.execute (p := OState mach) j s2 = (Some tt, s3) /\ agree rs' s3 /\ mem_ok base is_code at_ ram m' (getMem s3) pm' /\ untouched base is_code m s2 s3 /\ apart m' /\ exists fb o, rs' PC = Vptr fb o /\ L (getNextPc s3) = at_ fb o).
  { destruct EX as (s3 & pm' & EX & A3 & M3 & U3 & AP3 & fb3 & o3 & P3 & N3). exists (ends s3). split; [split; [exact (cycle_ok s s3 j z e LZ XA ZB DE LK EX) | congruence]|].
    assert (C3: code_ok s3) by (apply (code_stays m s2 s3); [intros a z' P; rewrite E2c, E2d; exact (CO a z' P) | exact AP | exact U3]).
    destruct s3. constructor; [exact A3 | exists pm'; exact M3 | exact C3 | exact AP3 | exists fb3, o3; auto | reflexivity]. }
  assert (NP: trans i <> None \/ trans_mem i <> None \/ trans_cmp i <> None -> forall s3: mach, getNextPc s3 = getNextPc s2 -> exists fb o, rs' PC = Vptr fb o /\ L (getNextPc s3) = at_ fb o).
  { intros K s3 E3. exists fb, (Ptrofs.add o Ptrofs.one). split; [rewrite (next_pc _ _ _ _ _ _ _ _ K X), PCE'; reflexivity | rewrite E3, E2a; exact NX]. }
  unfold trans_any in T. destruct (trans i) as [j1|] eqn:T1; [|destruct (trans_mem i) as [j1|] eqn:T2; [|destruct (trans_cmp i) as [j1|] eqn:T3]]; try (injection T as ->).
  - destruct (alu_ok base is_code at_ DATA sp ge f i rs m rs' m' s2 j NC A2 T1 X) as (r & v & EX & A3 & ->).
    exists (put (code r) v s2), pm. split; [exact EX|]. split; [exact A3|]. split; [rewrite mem_put; exact MO2|]. split; [intros x _; destruct s2; auto|]. split; [exact AP|]. apply NP; [left; discriminate | apply npc_put].
  - destruct (mem_instr_ok base is_code at_ DATA ram sp ge f i rs m rs' m' s2 pm j A2 MO2 T2 X) as (s3 & pm' & EX & A3 & M3 & N3 & U3).
    exists s3, pm'. split; [exact EX|]. split; [exact A3|]. split; [exact M3|]. split; [exact U3|]. split; [|apply NP; [right; left; discriminate | exact N3]].
    intros a z0 P. destruct (AP a z0 P) as [B NU]. split; [exact B|]. intros k K (b1 & o1 & V & C & E). apply (NU k K). exists b1, o1. split; [|auto]. eapply live_after; [rewrite T2; discriminate | exact X | exact V].
  - destruct (cmp_ok base is_code at_ DATA sp ge f i rs m rs' m' s2 j RL NCC A2 T3 X) as (r & v & EX & A3 & ->).
    exists (put (code r) v s2), pm. split; [exact EX|]. split; [exact A3|]. split; [rewrite mem_put; exact MO2|]. split; [intros x _; destruct s2; auto|]. split; [exact AP|]. apply NP; [right; right; discriminate | apply npc_put].
  - assert (TT: exists l, target i = Some l) by (destruct i; try discriminate T; eexists; reflexivity). destruct TT as (l & TT).
    destruct (branch_ok base is_code at_ DATA sp ge f i rs m rs' m' s2 d j l RL NCC A2) as (s3 & EX & A3 & (fb3 & o3 & P3 & N3) & M3 & X3 & ->); [|exact T | exact TT | |exact X|].
    + exists fb, o. rewrite E2a, E2b. auto.
    + intros pos fb1 o1 LP PE. rewrite PCE' in PE. injection PE as <- <-. exact (TG l pos TT LP).
    + exists s3, pm. split; [exact EX|]. split; [exact A3|]. split; [rewrite M3; exact MO2|]. split; [|split; [exact AP | exists fb3, o3; auto]].
      intros x _. rewrite M3, X3. auto.
Qed.
End STEP.
