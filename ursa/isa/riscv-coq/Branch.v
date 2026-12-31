(** Branches and comparisons: CompCert's and riscv-coq's *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import RTLtoKIRproof UrsaCircuit UrsaReadings.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Instr.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.

Section BRANCH.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Notation agree := (agree base at_).
Notation holds := (holds base at_).
Notation data := (data is_code).
Notation W := (@MachineWidth_XLEN 64 _).

Lemma eq_L x y : @reg_eqb _ W x y = Int64.eq (L x) (L y).
Proof.
  change (Zmod.eqb x y = Int64.eq (L x) (L y)). destruct (Zmod.eqb x y) eqn:E.
  - apply Zmod.eqb_eq in E. subst. symmetry. apply Int64.eq_true.
  - symmetry. apply Int64.eq_false. intros H. apply (f_equal Int64.unsigned) in H. rewrite !L_unsigned in H. apply Zmod.unsigned_inj in H. subst.
    assert (Zmod.eqb y y = true) by (apply Zmod.eqb_eq; reflexivity). congruence.
Qed.

(** Unsigned comparisons of numbers and addresses *)
Lemma cmplu_word m c v v' x y b : realizes base m -> data v -> data v' -> holds v x -> holds v' y ->
  Val.cmplu_bool (Mem.valid_pointer m) c v v' = Some b -> b = Int64.cmpu c (L x) (L y).
Proof.
  intros RL DV DV' X Y C.
  assert (E: forall v x, data v -> holds v x -> (exists n, v = Vlong n) \/ (exists b o, v = Vptr b o) -> encodes (penc base) v (Zmod.unsigned x)).
  { intros u w D H [[n ->]|(b0 & o & ->)]; cbn [encodes]; [cbn [Instr.holds] in H; rewrite <- H; symmetry; apply L_unsigned|]. apply (one_form base is_code at_ DATA _ _ _ D) in H. unfold penc. rewrite <- L_unsigned, H, DATA by exact D. apply Int64.unsigned_repr_eq. }
  assert (K: ((exists n, v = Vlong n) \/ (exists b o, v = Vptr b o)) /\ ((exists n, v' = Vlong n) \/ (exists b o, v' = Vptr b o))) by (destruct v, v'; try discriminate C; split; first [left; eexists; reflexivity | right; do 2 eexists; reflexivity]).
  destruct K as [K1 K2]. rewrite (cmplu_words base m c v v' _ _ b RL (E _ _ DV X K1) (E _ _ DV' Y K2) C). unfold Int64.cmpu, Int64.eq, Int64.ltu. rewrite !L_unsigned. destruct c; cbn;
    repeat match goal with |- context [zeq ?a ?b] => destruct (zeq a b) | |- context [zlt ?a ?b] => destruct (zlt a b) end; repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b) | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b) end; cbn; auto; lia.
Qed.

(** *** Set less than, 64 bits *)
Definition trans_cmp (i: instruction) : option D.Instruction := match i with
  | Psltl d a b => Some (D.IInstruction (D.Slt (code d) (code0 a) (code0 b)))
  | Psltul d a b => Some (D.IInstruction (D.Sltu (code d) (code0 a) (code0 b)))
  | Psltil d a n => Some (D.IInstruction (D.Slti (code d) (code0 a) (Int64.signed n)))
  | Psltiul d a n => Some (D.IInstruction (D.Sltiu (code d) (code0 a) (Int64.signed n)))
  | _ => None end.
Definition compared (i: instruction) : list ireg0 := match i with
  | Psltul _ a b | Pbeql a b _ | Pbnel a b _ | Pbltul a b _ | Pbgeul a b _ | Pseql _ a b | Psnel _ a b => a :: b :: nil | Psltiul _ a _ => a :: nil | _ => nil end.
Definition no_code_c (rs: regset) (i: instruction) : Prop := forall r, In r (compared i) -> data (get0l rs r).

Lemma of_bool_ok b c : b = c -> holds (Val.of_bool b) (if c then @ZToReg _ W 1 else @ZToReg _ W 0).
Proof. intros ->. destruct c; reflexivity. Qed.
Lemma optb o c : (forall b, o = Some b -> b = c) -> holds (Val.maketotal (option_map Val.of_bool o)) (if c then @ZToReg _ W 1 else @ZToReg _ W 0).
Proof. intros H. destruct o as [b|]; [apply of_bool_ok; apply H; reflexivity | exact I]. Qed.
Lemma slt_ok v v' x y : holds v x -> holds v' y -> forall b, Val.cmpl_bool Clt v v' = Some b -> b = @signed_less_than _ W x y.
Proof. intros X Y b C. destruct v, v'; try discriminate C. cbn [Instr.holds] in *. injection C as <-. rewrite slt_L, X, Y. reflexivity. Qed.
Lemma sltu_ok m v v' x y : realizes base m -> data v -> data v' -> holds v x -> holds v' y -> forall b, Val.cmplu_bool (Mem.valid_pointer m) Clt v v' = Some b -> b = @ltu _ W x y.
Proof. intros RL D1 D2 X Y b C. rewrite ltu_L. exact (cmplu_word m Clt v v' x y b RL D1 D2 X Y C). Qed.
Lemma imm_holds n : holds (Vlong n) (@ZToReg _ W (Int64.signed n)).
Proof. cbn [Instr.holds]. rewrite imm_L. apply repr_s. Qed.

Theorem cmp_ok sp ge f i rs m rs' m' (s: mach) j :
  realizes base m -> no_code_c rs i -> agree rs s -> trans_cmp i = Some j -> exec_instr sp ge f i rs m = Next rs' m' ->
  exists d w, Execute.execute j s = (Some tt, put (code d) w s) /\ agree rs' (put (code d) w s) /\ m' = m.
Proof.
  intros RL NC A T X. destruct i; try discriminate T; cbn [trans_cmp] in T; injection T as <-; cbn [exec_instr] in X; injection X as <- <-; exists rd; eexists;
  (split; [cbn [Execute.execute ExecuteI.execute]; unfold Bind; cbn [OState_Monad]; rewrite ?get_reg0; cbv beta iota; rewrite ?get_reg0; cbv beta iota zeta; apply set_reg
  | split; [apply agree_next; [exact A|] | reflexivity]]); unfold no_code_c in NC; cbn [compared In] in NC; apply optb.
  - apply slt_ok; [apply holds0l; exact A | apply imm_holds].
  - apply (sltu_ok m); [exact RL | apply NC; auto | exact I | apply holds0l; exact A | apply imm_holds].
  - apply slt_ok; apply holds0l; exact A.
  - apply (sltu_ok m); [exact RL | apply NC; auto | apply NC; auto | apply holds0l; exact A | apply holds0l; exact A].
Qed.

(** *** Branches in a function *)

(** [d]: from the branch to the label, in bytes *)
Definition trans_branch (i: instruction) (d: Z) : option D.Instruction := match i with
  | Pj_l _ => Some (D.IInstruction (D.Jal 0 d))
  | Pbeqw a b _ | Pbeql a b _ => Some (D.IInstruction (D.Beq (code0 a) (code0 b) d))
  | Pbnew a b _ | Pbnel a b _ => Some (D.IInstruction (D.Bne (code0 a) (code0 b) d))
  | Pbltw a b _ | Pbltl a b _ => Some (D.IInstruction (D.Blt (code0 a) (code0 b) d))
  | Pbltuw a b _ | Pbltul a b _ => Some (D.IInstruction (D.Bltu (code0 a) (code0 b) d))
  | Pbgew a b _ | Pbgel a b _ => Some (D.IInstruction (D.Bge (code0 a) (code0 b) d))
  | Pbgeuw a b _ | Pbgeul a b _ => Some (D.IInstruction (D.Bgeu (code0 a) (code0 b) d))
  | _ => None end.
Definition target (i: instruction) : option label := match i with
  | Pj_l l | Pbeqw _ _ l | Pbeql _ _ l | Pbnew _ _ l | Pbnel _ _ l | Pbltw _ _ l | Pbltl _ _ l | Pbltuw _ _ l | Pbltul _ _ l
  | Pbgew _ _ l | Pbgel _ _ l | Pbgeuw _ _ l | Pbgeul _ _ l => Some l | _ => None end.

Lemma agree_pc' rs (s: mach) : agree rs s -> agree (nextinstr rs) s.
Proof. intros A r. unfold nextinstr. rewrite Pregmap.gso by discriminate. apply A. Qed.

(** The machine is at the instruction [o] of the function [fb], and goes to [next]. *)
Definition at_pc (rs: regset) (s: mach) : Prop := exists fb o, rs PC = Vptr fb o /\ L (getPc s) = at_ fb o /\ L (getNextPc s) = at_ fb (Ptrofs.add o Ptrofs.one).
Definition goes_to (rs: regset) (s: mach) : Prop := exists fb o, rs PC = Vptr fb o /\ L (getNextPc s) = at_ fb o.

Definition jump (pc: word) (s: mach) : mach := withNextPc pc s.
Lemma aligned w : Zmod.unsigned w mod 4 = 0 -> negb (@reg_eqb _ W (@remu _ W w (@ZToReg _ W 4)) (@ZToReg _ W 0)) = false.
Proof.
  intros H. rewrite eq_L. replace (L (@remu _ W w (@ZToReg _ W 4))) with Int64.zero; [reflexivity|]. unfold L.
  change (@remu _ W w (@ZToReg _ W 4)) with (Zmod.umod w (Zmod.of_Z (2^64) 4)). rewrite Zmod.unsigned_umod. change (Zmod.unsigned (Zmod.of_Z (2^64) 4)) with 4. rewrite H. reflexivity.
Qed.

(** What the machine compares is what CompCert compares. *)
Lemma beqw m v v' x y b : holds v x -> holds v' y -> Val.cmpu_bool (Mem.valid_pointer m) Ceq v v' = Some b -> @reg_eqb _ W x y = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite eq_L, X, Y, sx_eqb. reflexivity. Qed.
Lemma bnew m v v' x y b : holds v x -> holds v' y -> Val.cmpu_bool (Mem.valid_pointer m) Cne v v' = Some b -> negb (@reg_eqb _ W x y) = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite eq_L, X, Y, sx_eqb. reflexivity. Qed.
Lemma bltw v v' x y b : holds v x -> holds v' y -> Val.cmp_bool Clt v v' = Some b -> @signed_less_than _ W x y = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite slt_L, X, Y, sx_lt. reflexivity. Qed.
Lemma bgew v v' x y b : holds v x -> holds v' y -> Val.cmp_bool Cge v v' = Some b -> negb (@signed_less_than _ W x y) = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite slt_L, X, Y, sx_lt. reflexivity. Qed.
Lemma bltuw m v v' x y b : holds v x -> holds v' y -> Val.cmpu_bool (Mem.valid_pointer m) Clt v v' = Some b -> @ltu _ W x y = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite ltu_L, X, Y, sx_ltu. reflexivity. Qed.
Lemma bgeuw m v v' x y b : holds v x -> holds v' y -> Val.cmpu_bool (Mem.valid_pointer m) Cge v v' = Some b -> negb (@ltu _ W x y) = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite ltu_L, X, Y, sx_ltu. reflexivity. Qed.
Lemma bltl v v' x y b : holds v x -> holds v' y -> Val.cmpl_bool Clt v v' = Some b -> @signed_less_than _ W x y = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite slt_L, X, Y. reflexivity. Qed.
Lemma bgel v v' x y b : holds v x -> holds v' y -> Val.cmpl_bool Cge v v' = Some b -> negb (@signed_less_than _ W x y) = b.
Proof. intros X Y C. destruct v, v'; try discriminate C. injection C as <-. cbn [Instr.holds] in *. rewrite slt_L, X, Y. reflexivity. Qed.
Lemma beql m v v' x y b : realizes base m -> data v -> data v' -> holds v x -> holds v' y -> Val.cmplu_bool (Mem.valid_pointer m) Ceq v v' = Some b -> @reg_eqb _ W x y = b.
Proof. intros RL D1 D2 X Y C. rewrite eq_L. symmetry. exact (cmplu_word m _ v v' x y b RL D1 D2 X Y C). Qed.
Lemma bnel m v v' x y b : realizes base m -> data v -> data v' -> holds v x -> holds v' y -> Val.cmplu_bool (Mem.valid_pointer m) Cne v v' = Some b -> negb (@reg_eqb _ W x y) = b.
Proof. intros RL D1 D2 X Y C. rewrite eq_L. symmetry. exact (cmplu_word m _ v v' x y b RL D1 D2 X Y C). Qed.
Lemma bltul m v v' x y b : realizes base m -> data v -> data v' -> holds v x -> holds v' y -> Val.cmplu_bool (Mem.valid_pointer m) Clt v v' = Some b -> @ltu _ W x y = b.
Proof. intros RL D1 D2 X Y C. rewrite ltu_L. symmetry. exact (cmplu_word m _ v v' x y b RL D1 D2 X Y C). Qed.
Lemma bgeul m v v' x y b : realizes base m -> data v -> data v' -> holds v x -> holds v' y -> Val.cmplu_bool (Mem.valid_pointer m) Cge v v' = Some b -> negb (@ltu _ W x y) = b.
Proof. intros RL D1 D2 X Y C. rewrite ltu_L. symmetry. exact (cmplu_word m _ v v' x y b RL D1 D2 X Y C). Qed.

Theorem branch_ok sp ge f i rs m rs' m' (s: mach) d j l :
  realizes base m -> no_code_c rs i -> agree rs s -> at_pc rs s -> trans_branch i d = Some j -> target i = Some l ->
  (** the label is [d] bytes away, at an address that is a multiple of 4 *)
  (forall pos fb o, label_pos l 0 (fn_code f) = Some pos -> rs PC = Vptr fb o -> Int64.add (at_ fb o) (Int64.repr d) = at_ fb (Ptrofs.repr pos) /\ Int64.unsigned (at_ fb (Ptrofs.repr pos)) mod 4 = 0) ->
  exec_instr sp ge f i rs m = Next rs' m' ->
  exists s', Execute.execute j s = (Some tt, s') /\ agree rs' s' /\ goes_to rs' s' /\ getMem s' = getMem s /\ getXAddrs s' = getXAddrs s /\ m' = m.
Proof.
  intros RL NC A (fb & o & PCE & P1 & P2) T TG D X.
  assert (TAKEN: goto_label f l rs m = Next rs' m' -> let w := @add _ W (getPc s) (@ZToReg _ W d) in
    Zmod.unsigned w mod 4 = 0 /\ agree rs' (jump w s) /\ goes_to rs' (jump w s) /\ getMem (jump w s) = getMem s /\ getXAddrs (jump w s) = getXAddrs s /\ m' = m).
  { intros G w. unfold goto_label in G. destruct (label_pos l 0 (fn_code f)) as [pos|] eqn:LP; [|discriminate G]. rewrite PCE in G. injection G as <- <-.
    destruct (D pos fb o eq_refl PCE) as [D1 D2]. assert (LW: L w = at_ fb (Ptrofs.repr pos)) by (unfold w; rewrite c_add, imm_L, P1; exact D1).
    split; [rewrite <- L_unsigned, LW; exact D2|]. split; [intros r; rewrite Pregmap.gso by discriminate; destruct s; exact (A r)|]. split; [|destruct s; auto].
    exists fb, (Ptrofs.repr pos). split; [apply Pregmap.gss | destruct s; exact LW]. }
  assert (NOT: Next (nextinstr rs) m = Next rs' m' -> agree rs' s /\ goes_to rs' s /\ getMem s = getMem s /\ getXAddrs s = getXAddrs s /\ m' = m).
  { intros G. injection G as <- <-. split; [apply agree_pc'; exact A|]. split; [|auto]. exists fb, (Ptrofs.add o Ptrofs.one). split; [|exact P2]. unfold nextinstr. rewrite Pregmap.gss, PCE. reflexivity. }
  assert (GP: forall s0: mach, Machine.getPC (M := OState mach) s0 = (Some (getPc s0), s0)) by reflexivity.
  assert (SETPC: forall w (s0: mach), Machine.setPC (M := OState mach) w s0 = (Some tt, jump w s0)) by reflexivity.
  assert (S0: forall w (s0: mach), Machine.setRegister (M := OState mach) 0 w s0 = (Some tt, s0)) by reflexivity.
  destruct (target i) as [l'|] eqn:TE; [|discriminate TG]. injection TG as ->.
  unfold no_code_c in NC.
  destruct i; try discriminate T; cbn [target] in TE; injection TE as ->; cbn [trans_branch] in T; injection T as <-; cbn [exec_instr] in X; cbn [compared In] in NC;
  cbn [Execute.execute ExecuteI.execute]; unfold Bind; cbn [OState_Monad]; rewrite ?get_reg0; cbv beta iota; rewrite ?get_reg0; cbv beta iota; rewrite GP; cbv beta iota zeta.
  1: { destruct (TAKEN X) as (T1 & T2). rewrite aligned by exact T1. rewrite S0. cbv beta iota. rewrite SETPC. eexists. split; [reflexivity | exact T2]. }
  all: match type of X with eval_branch _ _ _ _ ?c = _ => destruct c as [b0|] eqn:C; [|discriminate X];
    match goal with |- context [when ?mc _] => assert (MC: mc = b0);
      [clear X | rewrite MC; destruct b0; cbn [when]; [destruct (TAKEN X) as (T1 & T2); rewrite aligned by exact T1; rewrite SETPC; eexists; split; [reflexivity | exact T2] | eexists; split; [reflexivity | exact (NOT X)]]] end end.
  1: eapply beqw. 4: eapply bnew. 7: eapply bltw. 10: eapply bltuw. 13: eapply bgew. 16: eapply bgeuw.
  all: try (first [apply holds0w; exact A | exact C]).
  - eapply beql; [exact RL | | | apply holds0l; exact A | apply holds0l; exact A | exact C]; apply NC; auto.
  - eapply bnel; [exact RL | | | apply holds0l; exact A | apply holds0l; exact A | exact C]; apply NC; auto.
  - eapply bltl; [apply holds0l; exact A | apply holds0l; exact A | exact C].
  - eapply bltul; [exact RL | | | apply holds0l; exact A | apply holds0l; exact A | exact C]; apply NC; auto.
  - eapply bgel; [apply holds0l; exact A | apply holds0l; exact A | exact C].
  - eapply bgeul; [exact RL | | | apply holds0l; exact A | apply holds0l; exact A | exact C]; apply NC; auto.
Qed.
End BRANCH.
