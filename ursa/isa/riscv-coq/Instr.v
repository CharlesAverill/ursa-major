(** CompCert's instructions and the ones of riscv-coq *)
From Stdlib Require Import ZArith Lia Zmod Bits.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real.
Module D := riscv.Spec.Decode.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section INSTR.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
(** the blocks of functions, and where a pointer points: for data, the block's address and the offset *)
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).

Definition code (r: ireg) : Z := match r with
  | X1 => 1 | X2 => 2 | X3 => 3 | X4 => 4 | X5 => 5 | X6 => 6 | X7 => 7 | X8 => 8 | X9 => 9 | X10 => 10 | X11 => 11 | X12 => 12 | X13 => 13 | X14 => 14 | X15 => 15 | X16 => 16
  | X17 => 17 | X18 => 18 | X19 => 19 | X20 => 20 | X21 => 21 | X22 => 22 | X23 => 23 | X24 => 24 | X25 => 25 | X26 => 26 | X27 => 27 | X28 => 28 | X29 => 29 | X30 => 30 | X31 => 31 end.
Definition code0 (r: ireg0) : Z := match r with X0 => 0 | X r => code r end.
Lemma code_range r : 0 < code r < 32. Proof. destruct r; cbn; lia. Qed.
Lemma code_inj r r' : code r = code r' -> r = r'. Proof. destruct r, r'; cbn; intros; congruence || lia. Qed.

(** The word [w] of a register holds the value [v] (Real.v). *)
Definition holds (v: val) (w: word) : Prop := match v with
  | Vint n => L w = sx n | Vlong n => L w = n | Vptr b o => L w = at_ b o \/ calc /\ L w = Int64.repr (base b + Ptrofs.unsigned o) | _ => True end.
Lemma holds_is v w : holds v w <-> is_word base at_ v (L w). Proof. destruct v; cbn; tauto. Qed.
(** Not a pointer to code: with these there is no arithmetic. *)
Definition data (v: val) : Prop := match v with Vptr b _ => is_code b = false | _ => True end.
Lemma one_form b o w : is_code b = false -> holds (Vptr b o) w -> L w = at_ b o.
Proof. intros D [H|[_ H]]; [exact H | rewrite DATA by exact D; exact H]. Qed.
Definition reg (s: mach) (n: Z) : word := match map.get (getRegs s) n with Some w => w | None => Zmod.zero end.
Definition agree (rs: regset) (s: mach) : Prop := forall r: ireg, holds (rs (IR r)) (reg s (code r)).

Definition put (n: Z) (w: word) (s: mach) : mach := withRegs (map.put (getRegs s) n w) s.
Lemma reg_put n w s n' : reg (put n w s) n' = if Z.eq_dec n' n then w else reg s n'.
Proof. unfold reg, put. destruct s; cbn. destruct (Z.eq_dec n' n) as [->|N]; [rewrite map.get_put_same | rewrite map.get_put_diff by exact N]; reflexivity. Qed.

Lemma get_reg r s : Machine.getRegister (M := OState mach) (code r) s = (Some (reg s (code r)), s).
Proof.
  pose proof (code_range r) as B. cbn. destruct (Z.eq_dec (code r) 0); [lia|]. replace ((0 <? code r) && (code r <? 32))%bool with true by (symmetry; apply andb_true_intro; split; apply Z.ltb_lt; lia).
  unfold reg. cbn. destruct (map.get _ _); reflexivity.
Qed.
Definition reg0 (s: mach) (r: ireg0) : word := match r with X0 => Zmod.zero | X r => reg s (code r) end.
Lemma get_reg0 r s : Machine.getRegister (M := OState mach) (code0 r) s = (Some (reg0 s r), s).
Proof. destruct r; [reflexivity | apply get_reg]. Qed.
Lemma set_reg r w s : Machine.setRegister (M := OState mach) (code r) w s = (Some tt, put (code r) w s).
Proof.
  pose proof (code_range r) as B. cbn. destruct (Z.eq_dec (code r) 0); [lia|]. replace ((0 <? code r) && (code r <? 32))%bool with true by (symmetry; apply andb_true_intro; split; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

(** The instructions of riscv-coq, with immediates as its decoder gives them *)
Definition trans (i: instruction) : option D.Instruction := match i with
  | Pmv d s => Some (D.IInstruction (D.Addi (code d) (code s) 0))
  | Paddiw d s i => Some (D.I64Instruction (D.Addiw (code d) (code0 s) (Int.signed i)))
  | Psltiw d s i => Some (D.IInstruction (D.Slti (code d) (code0 s) (Int.signed i)))
  | Psltiuw d s i => Some (D.IInstruction (D.Sltiu (code d) (code0 s) (Int.signed i)))
  | Pandiw d s i => Some (D.IInstruction (D.Andi (code d) (code0 s) (Int.signed i)))
  | Poriw d s i => Some (D.IInstruction (D.Ori (code d) (code0 s) (Int.signed i)))
  | Pxoriw d s i => Some (D.IInstruction (D.Xori (code d) (code0 s) (Int.signed i)))
  | Pslliw d s i => if Int.ltu i Int.iwordsize then Some (D.I64Instruction (D.Slliw (code d) (code0 s) (Int.unsigned i))) else None
  | Psrliw d s i => if Int.ltu i Int.iwordsize then Some (D.I64Instruction (D.Srliw (code d) (code0 s) (Int.unsigned i))) else None
  | Psraiw d s i => if Int.ltu i Int.iwordsize then Some (D.I64Instruction (D.Sraiw (code d) (code0 s) (Int.unsigned i))) else None
  | Pluiw d i => Some (D.IInstruction (D.Lui (code d) (Int.signed (Int.shl i (Int.repr 12)))))
  | Paddw d a b => Some (D.I64Instruction (D.Addw (code d) (code0 a) (code0 b)))
  | Psubw d a b => Some (D.I64Instruction (D.Subw (code d) (code0 a) (code0 b)))
  | Psltw d a b => Some (D.IInstruction (D.Slt (code d) (code0 a) (code0 b)))
  | Psltuw d a b => Some (D.IInstruction (D.Sltu (code d) (code0 a) (code0 b)))
  | Pandw d a b => Some (D.IInstruction (D.And (code d) (code0 a) (code0 b)))
  | Porw d a b => Some (D.IInstruction (D.Or (code d) (code0 a) (code0 b)))
  | Pxorw d a b => Some (D.IInstruction (D.Xor (code d) (code0 a) (code0 b)))
  | Paddil d s i => Some (D.IInstruction (D.Addi (code d) (code0 s) (Int64.signed i)))
  | Pandil d s i => Some (D.IInstruction (D.Andi (code d) (code0 s) (Int64.signed i)))
  | Poril d s i => Some (D.IInstruction (D.Ori (code d) (code0 s) (Int64.signed i)))
  | Pxoril d s i => Some (D.IInstruction (D.Xori (code d) (code0 s) (Int64.signed i)))
  | Paddl d a b => Some (D.IInstruction (D.Add (code d) (code0 a) (code0 b)))
  | Pandl d a b => Some (D.IInstruction (D.And (code d) (code0 a) (code0 b)))
  | Porl d a b => Some (D.IInstruction (D.Or (code d) (code0 a) (code0 b)))
  | Pxorl d a b => Some (D.IInstruction (D.Xor (code d) (code0 a) (code0 b)))
  | Psllw d a b => Some (D.I64Instruction (D.Sllw (code d) (code0 a) (code0 b)))
  | Psrlw d a b => Some (D.I64Instruction (D.Srlw (code d) (code0 a) (code0 b)))
  | Psraw d a b => Some (D.I64Instruction (D.Sraw (code d) (code0 a) (code0 b)))
  | Psllil d s i => if Int.ltu i Int64.iwordsize' then Some (D.IInstruction (D.Slli (code d) (code0 s) (Int.unsigned i))) else None
  | Psrlil d s i => if Int.ltu i Int64.iwordsize' then Some (D.IInstruction (D.Srli (code d) (code0 s) (Int.unsigned i))) else None
  | Psrail d s i => if Int.ltu i Int64.iwordsize' then Some (D.IInstruction (D.Srai (code d) (code0 s) (Int.unsigned i))) else None
  | Pslll d a b => Some (D.IInstruction (D.Sll (code d) (code0 a) (code0 b)))
  | Psrll d a b => Some (D.IInstruction (D.Srl (code d) (code0 a) (code0 b)))
  | Psral d a b => Some (D.IInstruction (D.Sra (code d) (code0 a) (code0 b)))
  | Psubl d a b => Some (D.IInstruction (D.Sub (code d) (code0 a) (code0 b)))
  | Pmulw d a b => Some (D.M64Instruction (D.Mulw (code d) (code0 a) (code0 b)))
  | Pmull d a b => Some (D.MInstruction (D.Mul (code d) (code0 a) (code0 b)))
  | _ => None end.

Lemma holds0w rs s a : agree rs s -> holds (get0w rs a) (reg0 s a).
Proof. intros A. destruct a; [reflexivity | apply A]. Qed.
Lemma holds0l rs s a : agree rs s -> holds (get0l rs a) (reg0 s a).
Proof. intros A. destruct a; [reflexivity | apply A]. Qed.

Lemma agree_next rs s d v w : agree rs s -> holds v w -> agree (nextinstr (Pregmap.set (IR d) v rs)) (put (code d) w s).
Proof.
  intros A H r. unfold nextinstr. rewrite Pregmap.gso by discriminate. rewrite reg_put. destruct (Z.eq_dec (code r) (code d)) as [E|N].
  - apply code_inj in E. subst. rewrite Pregmap.gss. exact H.
  - rewrite Pregmap.gso by congruence. apply A.
Qed.

Lemma s32_holds w n : lo (L w) = n -> holds (Vint n) (s32 w).
Proof. intros H. unfold holds, s32. cbn. change 18446744073709551616 with (2^64). rewrite L_of_Z, signExtend_int. unfold sx. rewrite <- H. unfold lo. rewrite L_unsigned. reflexivity. Qed.
Lemma imm_L z : L (@ZToReg _ (@MachineWidth_XLEN 64 _) z) = Int64.repr z.
Proof. apply L_of_Z. Qed.

Lemma zero_L : L Zmod.zero = Int64.zero. Proof. reflexivity. Qed.
Lemma bool_L (b: bool) : L (if b then @ZToReg _ (@MachineWidth_XLEN 64 _) 1 else @ZToReg _ (@MachineWidth_XLEN 64 _) 0) = if b then sx Int.one else sx Int.zero.
Proof. destruct b; reflexivity. Qed.
Lemma slt_L x y : @signed_less_than _ (@MachineWidth_XLEN 64 _) x y = Int64.lt (L x) (L y).
Proof. unfold Int64.lt. rewrite !L_signed. cbn. destruct (zlt _ _); [apply Z.ltb_lt | apply Z.ltb_ge]; lia. Qed.
Lemma ltu_L x y : @ltu _ (@MachineWidth_XLEN 64 _) x y = Int64.ltu (L x) (L y).
Proof. unfold Int64.ltu. rewrite !L_unsigned. cbn. destruct (zlt _ _); [apply Z.ltb_lt | apply Z.ltb_ge]; lia. Qed.
Lemma u32_L w n : L w = sx n -> L (u32 w) = zx n.
Proof.
  intros H. unfold u32. cbn. change 18446744073709551616 with (2^64). rewrite L_of_Z. unfold zx. f_equal. rewrite <- L_unsigned, H.
  change 4294967296 with Int.modulus. rewrite <- Int.unsigned_repr_eq. change (Int.repr (Int64.unsigned (sx n))) with (lo (sx n)). rewrite lo_sx. reflexivity.
Qed.
Lemma s32_L w n : L w = sx n -> L (s32 w) = sx n.
Proof. intros H. apply (s32_holds w n). rewrite H. apply lo_sx. Qed.

Ltac vals := repeat match goal with H: holds ?v ?w |- _ => first [is_var v; destruct v | fail 1]; cbn [holds] in H; try contradiction end.
Ltac shift K := match type of K with Int.ltu ?i _ = true => apply Int.ltu_inv in K; change (Int.unsigned Int.iwordsize) with 32 in K end.

Lemma add0 w : add w (@ZToReg _ (@MachineWidth_XLEN 64 _) 0) = w.
Proof. cbn. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add. change (Zmod.unsigned (Zmod.of_Z 18446744073709551616 0)) with 0. rewrite Z.add_0_r. apply Z.mod_small. exact (ubound w). Qed.
Lemma ptr_add b o n : is_code b = false -> Int64.add (at_ b o) n = at_ b (Ptrofs.add o (Ptrofs.of_int64 n)).
Proof.
  intros DB. rewrite !DATA by exact DB.
  unfold Int64.add. apply Int64.eqm_samerepr. unfold Ptrofs.add, Ptrofs.of_int64. rewrite !Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with Int64.modulus.
  apply Int64.eqm_trans with (base b + Ptrofs.unsigned o + Int64.unsigned n).
  - apply Int64.eqm_add; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr | apply Int64.eqm_refl].
  - rewrite <- Z.add_assoc. apply Int64.eqm_add; [apply Int64.eqm_refl|]. rewrite Zplus_mod_idemp_r. apply Zbits.eqmod_mod. reflexivity.
Qed.
Lemma repr_s i : Int64.repr (Int64.signed i) = i. Proof. apply Int64.repr_signed. Qed.
Lemma shl_i i : Int.repr (Int.unsigned i) = i. Proof. apply Int.repr_unsigned. Qed.
Lemma of_bool_holds (b c: bool) : b = c -> holds (Val.of_bool b) (if c then @ZToReg _ (@MachineWidth_XLEN 64 _) 1 else @ZToReg _ (@MachineWidth_XLEN 64 _) 0).
Proof. intros ->. destruct c; reflexivity. Qed.

Notation W := (@MachineWidth_XLEN 64 _).
Lemma c_add x y : L (@add _ W x y) = Int64.add (L x) (L y). Proof. exact (L_add x y). Qed.
Lemma c_sub x y : L (@sub _ W x y) = Int64.sub (L x) (L y). Proof. exact (L_sub x y). Qed.
Lemma c_sll x n : 0 <= n < 64 -> L (@sll _ W x n) = Int64.shl (L x) (Int64.repr n). Proof. exact (L_sll x n). Qed.
Lemma c_srl x n : 0 <= n < 64 -> L (@srl _ W x n) = Int64.shru (L x) (Int64.repr n). Proof. exact (L_srl x n). Qed.
Lemma c_sra x n : 0 <= n < 64 -> L (@sra _ W x n) = Int64.shr (L x) (Int64.repr n). Proof. exact (L_sra x n). Qed.
Lemma mul32 v v' x y : holds v x -> holds v' y -> holds (Val.mul v v') (s32 (@mul _ W x y)).
Proof.
  intros X Y. destruct v, v'; try exact I. cbn [holds] in X, Y. cbn [Val.mul]. apply s32_holds. change (L (@mul _ W x y)) with (L (Zmod.mul x y)). rewrite L_mul, X, Y, lo_mul, !lo_sx. reflexivity.
Qed.
Lemma mul64 v v' x y : holds v x -> holds v' y -> holds (Val.mull v v') (@mul _ W x y).
Proof. intros X Y. destruct v, v'; try exact I. cbn [holds] in X, Y. cbn [Val.mull holds]. change (L (@mul _ W x y)) with (L (Zmod.mul x y)). rewrite L_mul, X, Y. reflexivity. Qed.
Lemma add32 a b x y : L x = sx a -> L y = sx b -> holds (Vint (Int.add a b)) (s32 (@add _ W x y)).
Proof. intros X Y. apply s32_holds. rewrite c_add, X, Y, lo_add, !lo_sx. reflexivity. Qed.
Lemma sub32 a b x y : L x = sx a -> L y = sx b -> holds (Vint (Int.sub a b)) (s32 (@sub _ W x y)).
Proof. intros X Y. apply s32_holds. rewrite c_sub, X, Y, lo_sub, !lo_sx. reflexivity. Qed.
Lemma sll32 a x n : L x = sx a -> 0 <= n < 32 -> holds (Vint (Int.shl a (Int.repr n))) (s32 (@sll _ W x n)).
Proof. intros X B. apply s32_holds. rewrite c_sll, X, lo_shl, lo_sx by lia. reflexivity. Qed.
Lemma srl32 a x n : L x = sx a -> 0 <= n < 32 -> holds (Vint (Int.shru a (Int.repr n))) (s32 (@srl _ W (u32 x) n)).
Proof. intros X B. apply s32_holds. rewrite c_srl, (u32_L _ _ X), lo_shru by lia. reflexivity. Qed.
Lemma sra32 a x n : L x = sx a -> 0 <= n < 32 -> holds (Vint (Int.shr a (Int.repr n))) (s32 (@sra _ W (s32 x) n)).
Proof. intros X B. apply s32_holds. rewrite c_sra, (s32_L _ _ X), <- sx_shr, lo_sx by lia. reflexivity. Qed.
Lemma addl_ok v v' x y : data v -> data v' -> holds v x -> holds v' y -> holds (Val.addl v v') (@add _ W x y).
Proof.
  intros DV DV' X Y. destruct v, v'; cbn [data] in *; try (apply (one_form _ _ _ DV) in X); try (apply (one_form _ _ _ DV') in Y); cbn [holds] in X, Y |- *; cbn [Val.addl]; change Archi.ptr64 with true; cbv iota; try exact I; cbn [holds]; rewrite c_add, X, Y.
  - reflexivity.
  - left. rewrite Int64.add_commut. apply ptr_add. assumption.
  - left. apply ptr_add. assumption.
Qed.

Lemma lt32 n : Int.ltu n Int.iwordsize = true -> 0 <= Int.unsigned n < 32.
Proof. intros K. apply Int.ltu_inv in K. exact K. Qed.
Lemma lt64 n : Int.ltu n Int64.iwordsize' = true -> 0 <= Int.unsigned n < 64.
Proof. intros K. apply Int.ltu_inv in K. exact K. Qed.
Lemma amount n y k : L y = sx n -> 0 <= Int.unsigned n < k -> k <= 64 -> Zmod.unsigned y mod k = Int.unsigned n.
Proof. intros Y B K. rewrite <- L_unsigned, Y, sx_u. destruct (zlt _ _); [apply Z.mod_small|]; lia. Qed.
Lemma sh5 n y : L y = sx n -> 0 <= Int.unsigned n < 32 -> @regToShamt5 _ W y = Int.unsigned n.
Proof. intros Y B. exact (amount n y 32 Y B ltac:(lia)). Qed.
Lemma sh6 n y : L y = sx n -> 0 <= Int.unsigned n < 64 -> @regToShamt _ W y = Int.unsigned n.
Proof. intros Y B. exact (amount n y 64 Y B ltac:(lia)). Qed.
Lemma wsll v n x : holds v x -> 0 <= Int.unsigned n < 32 -> holds (Val.shl v (Vint n)) (s32 (@sll _ W x (Int.unsigned n))).
Proof. intros X B. destruct v; cbn [holds] in X; try contradiction; try exact I. cbn [Val.shl]. unfold Int.ltu. rewrite zlt_true by exact (proj2 B). rewrite <- (Int.repr_unsigned n) at 1. apply sll32; assumption. Qed.
Lemma wsrl v n x : holds v x -> 0 <= Int.unsigned n < 32 -> holds (Val.shru v (Vint n)) (s32 (@srl _ W (u32 x) (Int.unsigned n))).
Proof. intros X B. destruct v; cbn [holds] in X; try contradiction; try exact I. cbn [Val.shru]. unfold Int.ltu. rewrite zlt_true by exact (proj2 B). rewrite <- (Int.repr_unsigned n) at 1. apply srl32; assumption. Qed.
Lemma wsra v n x : holds v x -> 0 <= Int.unsigned n < 32 -> holds (Val.shr v (Vint n)) (s32 (@sra _ W (s32 x) (Int.unsigned n))).
Proof. intros X B. destruct v; cbn [holds] in X; try contradiction; try exact I. cbn [Val.shr]. unfold Int.ltu. rewrite zlt_true by exact (proj2 B). rewrite <- (Int.repr_unsigned n) at 1. apply sra32; assumption. Qed.
Lemma lsll v n x : holds v x -> 0 <= Int.unsigned n < 64 -> holds (Val.shll v (Vint n)) (@sll _ W x (Int.unsigned n)).
Proof. intros X B. destruct v; cbn [holds] in X; try contradiction; try exact I. cbn [Val.shll]. unfold Int.ltu. rewrite zlt_true by exact (proj2 B). cbn [holds]. rewrite c_sll, X by exact B. unfold Int64.shl, Int64.shl'. rewrite small64 by exact B. reflexivity. Qed.
Lemma lsrl v n x : holds v x -> 0 <= Int.unsigned n < 64 -> holds (Val.shrlu v (Vint n)) (@srl _ W x (Int.unsigned n)).
Proof. intros X B. destruct v; cbn [holds] in X; try contradiction; try exact I. cbn [Val.shrlu]. unfold Int.ltu. rewrite zlt_true by exact (proj2 B). cbn [holds]. rewrite c_srl, X by exact B. unfold Int64.shru, Int64.shru'. rewrite small64 by exact B. reflexivity. Qed.
Lemma lsra v n x : holds v x -> 0 <= Int.unsigned n < 64 -> holds (Val.shrl v (Vint n)) (@sra _ W x (Int.unsigned n)).
Proof. intros X B. destruct v; cbn [holds] in X; try contradiction; try exact I. cbn [Val.shrl]. unfold Int.ltu. rewrite zlt_true by exact (proj2 B). cbn [holds]. rewrite c_sra, X by exact B. unfold Int64.shr, Int64.shr'. rewrite small64 by exact B. reflexivity. Qed.
(** by a register: where the number is too large, CompCert has no value *)
Lemma rsll v v' x y : holds v x -> holds v' y -> holds (Val.shl v v') (s32 (@sll _ W x (@regToShamt5 _ W y))).
Proof. intros X Y. destruct v'; cbn [holds] in Y; try contradiction; try (destruct v; exact I).
  destruct (Int.ltu i Int.iwordsize) eqn:K; [| destruct v; cbn [Val.shl]; rewrite ?K; exact I]. pose proof (lt32 _ K). rewrite (sh5 _ _ Y) by assumption. apply wsll; assumption. Qed.
Lemma rsrl v v' x y : holds v x -> holds v' y -> holds (Val.shru v v') (s32 (@srl _ W (u32 x) (@regToShamt5 _ W y))).
Proof. intros X Y. destruct v'; cbn [holds] in Y; try contradiction; try (destruct v; exact I).
  destruct (Int.ltu i Int.iwordsize) eqn:K; [| destruct v; cbn [Val.shru]; rewrite ?K; exact I]. pose proof (lt32 _ K). rewrite (sh5 _ _ Y) by assumption. apply wsrl; assumption. Qed.
Lemma rsra v v' x y : holds v x -> holds v' y -> holds (Val.shr v v') (s32 (@sra _ W (s32 x) (@regToShamt5 _ W y))).
Proof. intros X Y. destruct v'; cbn [holds] in Y; try contradiction; try (destruct v; exact I).
  destruct (Int.ltu i Int.iwordsize) eqn:K; [| destruct v; cbn [Val.shr]; rewrite ?K; exact I]. pose proof (lt32 _ K). rewrite (sh5 _ _ Y) by assumption. apply wsra; assumption. Qed.
Lemma rsll' v v' x y : holds v x -> holds v' y -> holds (Val.shll v v') (@sll _ W x (@regToShamt _ W y)).
Proof. intros X Y. destruct v'; cbn [holds] in Y; try contradiction; try (destruct v; exact I).
  destruct (Int.ltu i Int64.iwordsize') eqn:K; [| destruct v; cbn [Val.shll]; rewrite ?K; exact I]. pose proof (lt64 _ K). rewrite (sh6 _ _ Y) by assumption. apply lsll; assumption. Qed.
Lemma rsrl' v v' x y : holds v x -> holds v' y -> holds (Val.shrlu v v') (@srl _ W x (@regToShamt _ W y)).
Proof. intros X Y. destruct v'; cbn [holds] in Y; try contradiction; try (destruct v; exact I).
  destruct (Int.ltu i Int64.iwordsize') eqn:K; [| destruct v; cbn [Val.shrlu]; rewrite ?K; exact I]. pose proof (lt64 _ K). rewrite (sh6 _ _ Y) by assumption. apply lsrl; assumption. Qed.
Lemma rsra' v v' x y : holds v x -> holds v' y -> holds (Val.shrl v v') (@sra _ W x (@regToShamt _ W y)).
Proof. intros X Y. destruct v'; cbn [holds] in Y; try contradiction; try (destruct v; exact I).
  destruct (Int.ltu i Int64.iwordsize') eqn:K; [| destruct v; cbn [Val.shrl]; rewrite ?K; exact I]. pose proof (lt64 _ K). rewrite (sh6 _ _ Y) by assumption. apply lsra; assumption. Qed.
Lemma ptr_sub o n b : is_code b = false -> Int64.sub (at_ b o) n = at_ b (Ptrofs.sub o (Ptrofs.of_int64 n)).
Proof. intros DB. rewrite Int64.sub_add_opp, ptr_add by exact DB. f_equal. rewrite Ptrofs.sub_add_opp. f_equal. symmetry. rewrite <- (Int64.repr_unsigned n) at 1.
  unfold Ptrofs.neg, Ptrofs.of_int64, Int64.neg. apply Ptrofs.eqm_samerepr. change Ptrofs.eqm with Int64.eqm. rewrite Int64.repr_unsigned.
  apply Int64.eqm_trans with (- Int64.unsigned n); [apply Int64.eqm_neg; change Ptrofs.repr with (fun z => Ptrofs.repr z); rewrite Ptrofs.unsigned_repr_eq; apply Zbits.eqmod_sym, Zbits.eqmod_mod; reflexivity | apply Int64.eqm_unsigned_repr].
Qed.
Lemma subl_ok v v' x y : data v -> data v' -> holds v x -> holds v' y -> holds (Val.subl v v') (@sub _ W x y).
Proof.
  intros DV DV' X Y. destruct v, v'; cbn [data] in *; try (apply (one_form _ _ _ DV) in X); try (apply (one_form _ _ _ DV') in Y); cbn [holds] in X, Y |- *; cbn [Val.subl]; change Archi.ptr64 with true; cbn [negb]; cbv iota; try exact I; try (destruct (eq_block _ _); [subst|exact I]); cbn [holds]; rewrite c_sub, X, Y.
  - reflexivity.
  - left. apply ptr_sub. assumption.
  - rewrite !DATA by assumption. unfold Int64.sub, Ptrofs.to_int64, Ptrofs.sub. apply Int64.eqm_samerepr. rewrite !Int64.unsigned_repr_eq, Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with Int64.modulus.
    match goal with |- context [base ?b] => set (z := base b) end. apply Int64.eqm_sym. eapply Int64.eqm_trans; [apply Int64.eqm_sym, Zbits.eqmod_mod; reflexivity|].
    apply Int64.eqm_sym. eapply Int64.eqm_trans; [apply Int64.eqm_sub; apply Int64.eqm_sym, Zbits.eqmod_mod; reflexivity|]. replace (z + Ptrofs.unsigned i - (z + Ptrofs.unsigned i0)) with (Ptrofs.unsigned i - Ptrofs.unsigned i0) by lia. apply Int64.eqm_refl.
Qed.

Ltac ops :=
  repeat match goal with H: holds ?v ?w |- _ => is_var v; destruct v; cbn [holds] in H; try contradiction end;
  cbn [Val.add Val.sub Val.cmp Val.cmpu Val.cmp_bool Val.cmpu_bool Val.and Val.or Val.xor Val.addl Val.andl Val.orl Val.xorl Val.shl Val.shru Val.shr Val.of_optbool option_map];
  change Archi.ptr64 with true; cbn iota;
  try match goal with K: Int.ltu _ _ = true |- _ => rewrite ?K end;
  try exact I;
  first
  [ apply of_bool_holds; rewrite ?slt_L, ?ltu_L, ?imm_L; repeat match goal with H: L _ = _ |- _ => rewrite H end; try (match goal with |- context [Int64.repr (Int.signed ?i)] => fold (sx i) end); cbn [Int.cmp Int.cmpu]; rewrite ?sx_lt, ?sx_ltu; reflexivity
  | apply s32_holds; rewrite ?L_add, ?L_sub, ?imm_L; repeat match goal with H: L _ = _ |- _ => rewrite H end; rewrite ?lo_add, ?lo_sub, ?lo_repr, ?lo_sx, ?Int.repr_signed; reflexivity
  | cbn [holds]; unfold add, and, or, xor; cbn [MachineWidth_XLEN]; rewrite ?L_add, ?L_and, ?L_or, ?L_xor, ?imm_L; repeat match goal with H: L _ = _ |- _ => rewrite H end;
    rewrite ?repr_s; try (match goal with |- context [Int64.repr (Int.signed ?i)] => fold (sx i) end); rewrite ?sx_and, ?sx_or, ?sx_xor; reflexivity ].

Ltac abst := repeat match goal with
    | |- context [reg0 ?s ?r] => let w := fresh "w" in set (w := reg0 s r) in *; clearbody w
    | |- context [get0w ?rs ?r] => let v := fresh "v" in set (v := get0w rs r) in *; clearbody v
    | |- context [get0l ?rs ?r] => let v := fresh "v" in set (v := get0l rs r) in *; clearbody v end.

(** The operands of additions and subtractions of 64 bits *)
Definition added (i: instruction) : list ireg0 := match i with Paddil _ a _ => a :: nil | Paddl _ a b | Psubl _ a b => a :: b :: nil | _ => nil end.
Definition no_code (rs: regset) (i: instruction) : Prop := forall r, In r (added i) -> data (get0l rs r).

Theorem alu_ok sp ge f i rs m rs' m' s j:
  no_code rs i -> agree rs s -> trans i = Some j -> exec_instr sp ge f i rs m = Next rs' m' ->
  exists d w, Execute.execute j s = (Some tt, put (code d) w s) /\ agree rs' (put (code d) w s) /\ m' = m.
Proof.
  intros NC A T X. destruct i; try discriminate T; cbn [trans] in T;
  try (match type of T with (if ?c then _ else _) = _ => destruct c eqn:K; [|discriminate T] end);
  injection T as <-; cbn [exec_instr] in X; injection X as <- <-;
  exists rd; eexists; (split; [
    cbn [Execute.execute ExecuteI.execute ExecuteI64.execute ExecuteM.execute ExecuteM64.execute]; unfold Bind; cbn [OState_Monad];
    rewrite ?get_reg0, ?get_reg; rewrite ?get_reg0; apply set_reg
  | split; [apply agree_next; [exact A|] | reflexivity]]).
  all: try (pose proof (holds0w rs s rs1 A) as H1; pose proof (holds0w rs s rs2 A) as H2).
  all: try (pose proof (holds0l rs s rs1 A) as G1; pose proof (holds0l rs s rs2 A) as G2).
  1: { pose proof (A rs0) as H. rewrite add0. exact H. }
  all: try (pose proof (holds0w rs s rs0 A) as H1); try (pose proof (holds0l rs s rs0 A) as G1).
  all: cbn [added] in NC; unfold no_code in NC; cbn [added In] in NC.
  all: try (apply addl_ok; [apply NC; auto | first [exact Logic.I | apply NC; auto] | assumption | first [assumption | exact (imm_L _) | (cbn [holds]; rewrite imm_L; apply repr_s)]]).
  all: try (apply subl_ok; [apply NC; auto | apply NC; auto | assumption | assumption]).
  all: clear NC.
  all: abst.
  all: try first [simple apply mul32; assumption | simple apply mul64; assumption].
  all: try first [simple apply rsll | simple apply rsrl | simple apply rsra | simple apply rsll' | simple apply rsrl' | simple apply rsra']; try assumption.
  all: try (apply lt32 in K). all: try (apply lt64 in K).
  all: try first [simple apply wsll | simple apply wsrl | simple apply wsra | simple apply lsll | simple apply lsrl | simple apply lsra]; try assumption.
  all: try solve [ops].
  all: try shift K.
  all: destruct v; cbn [holds] in *; try contradiction; try exact I.
  all: try (destruct v0; cbn [holds] in *; try contradiction; try exact I).
  all: try match goal with K: 0 <= Int.unsigned ?i < 32 |- _ => rewrite <- (Int.repr_unsigned i) at 1; cbn [Val.shl Val.shru Val.shr]; rewrite ?Int.repr_unsigned;
      replace (Int.ltu i Int.iwordsize) with true by (symmetry; unfold Int.ltu; change (Int.unsigned Int.iwordsize) with 32; apply zlt_true; lia); rewrite <- (Int.repr_unsigned i) at 1 end.
  all: cbn [Val.add Val.sub].
  all: lazymatch goal with
    | |- holds _ (@s32 _ _ (@add _ _ _ _)) => simple apply add32 | |- holds _ (@s32 _ _ (@sub _ _ _ _)) => simple apply sub32
    | |- holds _ (@s32 _ _ (@sll _ _ _ _)) => simple apply sll32 | |- holds _ (@s32 _ _ (@srl _ _ _ _)) => simple apply srl32 | |- holds _ (@s32 _ _ (@sra _ _ _ _)) => simple apply sra32 end.
  all: first [assumption | apply imm_L].
Qed.
End INSTR.
