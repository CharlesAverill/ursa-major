(** Loads and stores: CompCert's and riscv-coq's *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Zbits Integers Values AST Memory Globalenvs Asm.
From compcert.ursa Require Import UrsaCircuit UrsaFlat UrsaAdapterData UrsaLayout.
Require Import coqutil.Z.BitOps coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Platform.Minimal riscv.Platform.RiscvMachine riscv.Platform.Memory.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal riscv.Spec.Primitives.

(** *** What a load makes of its bytes *)
Lemma smod_eq x n y : 0 < n -> eqmod (2^n) x y -> - 2^(n-1) <= y < 2^(n-1) -> Z.smodulo x (2^n) = y.
Proof.
  intros N E B. assert (H: 2^n = 2 * 2^(n-1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). assert (P: 0 < 2^(n-1)) by (apply Z.pow_pos_nonneg; lia).
  set (h := 2^(n-1)) in *. destruct E as (k & E). unfold Z.smodulo, Z.omodulo. rewrite H in *. replace (2 * h ÷ 2) with h by (rewrite Z.mul_comm, Z.quot_mul by lia; reflexivity).
  replace (x - - h) with (y + h + k * (2 * h)) by lia. rewrite Z_mod_plus_full, Z.mod_small by lia. lia.
Qed.
Lemma ext_s n z : 0 < n < 32 -> L (Zmod.of_Z (2^64) (Zmod.signed (Zmod.of_Z (2^n) z))) = sx (Int.sign_ext n (Int.repr z)).
Proof.
  intros N. rewrite L_of_Z. unfold sx. f_equal. rewrite Zmod.signed_of_Z. apply smod_eq; [lia | | rewrite <- two_p_equiv; apply Int.sign_ext_range; exact N].
  apply eqmod_sym. rewrite <- two_p_equiv. eapply eqmod_trans; [apply Int.eqmod_sign_ext; exact N|]. rewrite two_p_equiv. apply eqmod_divides with Int.modulus; [apply Int.eqm_sym, Int.eqm_unsigned_repr|].
  exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. replace (32 - n + n) with 32 by lia. reflexivity.
Qed.
Lemma ext_u n z : 0 < n < 32 -> L (Zmod.of_Z (2^64) (Zmod.unsigned (Zmod.of_Z (2^n) z))) = sx (Int.zero_ext n (Int.repr z)).
Proof.
  intros N. rewrite L_of_Z. unfold sx. f_equal. rewrite Zmod.unsigned_of_Z. pose proof (Int.zero_ext_range n (Int.repr z) ltac:(change Int.zwordsize with 32; lia)) as R. rewrite two_p_equiv in R.
  assert (P: 2^n <= 2^31) by (apply Z.pow_le_mono_r; lia). change (2^31) with Int.half_modulus in P. rewrite Int.signed_eq_unsigned by (change Int.max_signed with (Int.half_modulus - 1); lia).
  apply eqmod_small_eq with (2^n); [| apply Z.mod_pos_bound; lia | exact R]. eapply eqmod_trans; [apply eqmod_sym, eqmod_mod; lia|].
  apply eqmod_sym. rewrite <- two_p_equiv. eapply eqmod_trans; [apply Int.eqmod_zero_ext; change Int.zwordsize with 32; lia|]. rewrite two_p_equiv. apply eqmod_divides with Int.modulus; [apply Int.eqm_sym, Int.eqm_unsigned_repr|].
  exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. replace (32 - n + n) with 32 by lia. reflexivity.
Qed.
Lemma ext_32 z : L (Zmod.of_Z (2^64) (Zmod.signed (Zmod.of_Z (2^32) z))) = sx (Int.repr z).
Proof. rewrite L_of_Z. unfold sx. f_equal. rewrite Zmod.signed_of_Z. exact (signExtend_int z). Qed.
Lemma ext_64 z : L (Zmod.of_Z (2^64) (Zmod.signed (Zmod.of_Z (2^64) z))) = Int64.repr z.
Proof. rewrite Zmod.of_Z_signed. apply L_of_Z. Qed.

Section MEMINSTR.
Context {FO: forms}.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Variable base: Values.block -> Z.
Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Variable ram: Z -> Prop.
Notation agree := (agree base at_).
Notation holds := (holds base at_).
Notation W := (@MachineWidth_XLEN 64 _).

(** The machine's memory is that of the program. *)
Record mem_ok (m: mem) (mm: Mem) (pm: Z -> Z) : Prop := {
  mo_sees: sees ram mm pm; mo_image: real_image base at_ m pm; mo_layout: layout base m;
  (** what is in use has memory; the blocks of functions are not read or written *)
  mo_ram: forall b o, live m b o -> ram (base b + o);
  mo_code: forall b o, is_code b = true -> ~ Mem.perm m b o Cur Readable
}.

Definition trans_mem (i: instruction) : option D.Instruction := match i with
  | Plb d a (Ofsimm o) => Some (D.IInstruction (D.Lb (code d) (code a) (Ptrofs.signed o)))
  | Plbu d a (Ofsimm o) => Some (D.IInstruction (D.Lbu (code d) (code a) (Ptrofs.signed o)))
  | Plh d a (Ofsimm o) => Some (D.IInstruction (D.Lh (code d) (code a) (Ptrofs.signed o)))
  | Plhu d a (Ofsimm o) => Some (D.IInstruction (D.Lhu (code d) (code a) (Ptrofs.signed o)))
  | Plw d a (Ofsimm o) | Plw_a d a (Ofsimm o) => Some (D.IInstruction (D.Lw (code d) (code a) (Ptrofs.signed o)))
  | Pld d a (Ofsimm o) | Pld_a d a (Ofsimm o) => Some (D.I64Instruction (D.Ld (code d) (code a) (Ptrofs.signed o)))
  | Psb s a (Ofsimm o) => Some (D.IInstruction (D.Sb (code a) (code s) (Ptrofs.signed o)))
  | Psh s a (Ofsimm o) => Some (D.IInstruction (D.Sh (code a) (code s) (Ptrofs.signed o)))
  | Psw s a (Ofsimm o) | Psw_a s a (Ofsimm o) => Some (D.IInstruction (D.Sw (code a) (code s) (Ptrofs.signed o)))
  | Psd s a (Ofsimm o) | Psd_a s a (Ofsimm o) => Some (D.I64Instruction (D.Sd (code a) (code s) (Ptrofs.signed o)))
  | _ => None end.

(** The address of an access *)
Lemma address m mm pm rs (s: mach) a o b q p n: mem_ok m mm pm -> agree rs s -> Val.offset_ptr (rs (IR a)) o = Vptr b q -> 0 < n -> perm_order p Readable ->
  Mem.range_perm m b (Ptrofs.unsigned q) (Ptrofs.unsigned q + n) Cur p ->
  let w := @add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o)) in
  Zmod.unsigned w = base b + Ptrofs.unsigned q /\ (forall i, 0 <= i < n -> ram (Zmod.unsigned w + i)) /\ Zmod.unsigned w + n <= 2^64.
Proof.
  intros MO A E N P R w. pose proof (A a) as H. destruct (rs (IR a)) as [| | | | |b0 q0]; try discriminate E. cbn [Val.offset_ptr] in E. injection E as -> <-. 
  assert (RD: Mem.perm m b (Ptrofs.unsigned (Ptrofs.add q0 o)) Cur Readable) by (eapply Mem.perm_implies; [apply R; lia | exact P]).
  assert (NC: is_code b = false) by (destruct (is_code b) eqn:C; [exfalso; exact (mo_code _ _ _ MO _ _ C RD) | reflexivity]).
  apply (one_form base is_code at_ DATA _ _ _ NC) in H.
  assert (LV: forall i, 0 <= i < n -> live m b (Ptrofs.unsigned (Ptrofs.add q0 o) + i)).
  { intros i I. red. apply Mem.perm_cur_max. eapply Mem.perm_implies; [apply R; lia | constructor]. }
  assert (LW: L w = Int64.repr (base b + Ptrofs.unsigned (Ptrofs.add q0 o))).
  { unfold w. rewrite c_add, H, imm_L. rewrite <- (DATA _ _ NC). rewrite (ptr_add base is_code at_ DATA) by exact NC. do 2 f_equal. unfold Ptrofs.of_int64. rewrite <- (Ptrofs.repr_signed o) at 2.
    apply Ptrofs.eqm_samerepr. apply eqmod_sym. exact (Int64.eqm_unsigned_repr _). }
  assert (E: Zmod.unsigned w = base b + Ptrofs.unsigned (Ptrofs.add q0 o)).
  { rewrite <- L_unsigned, LW, Int64.unsigned_repr_eq. apply Z.mod_small. pose proof (lay_range _ _ (mo_layout _ _ _ MO) _ _ (LV 0 ltac:(lia))) as G. rewrite Z.add_0_r in G. change UrsaCircuit.M64 with Int64.modulus in G. lia. }
  split; [exact E|]. rewrite E. split.
  - intros i I. rewrite <- Z.add_assoc. apply (mo_ram _ _ _ MO). apply LV; exact I.
  - pose proof (lay_range _ _ (mo_layout _ _ _ MO) _ _ (LV (n - 1) ltac:(lia))) as G. change UrsaCircuit.M64 with (2^64) in G. lia.
Qed.

Ltac mach_op := intros; cbn; unfold Bind, get, OStateOperations.put, update, fail_if_None, Return; cbn.
Lemma do_load1 w s z : CM.load_Z (getMem s) w 1 = Some z -> Machine.loadByte (M := OState mach) Machine.Execute w s = (Some (Zmod.of_Z (2^8) z), s).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.
Lemma do_load2 w s z : CM.load_Z (getMem s) w 2 = Some z -> Machine.loadHalf (M := OState mach) Machine.Execute w s = (Some (Zmod.of_Z (2^16) z), s).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.
Lemma do_load4 w s z : CM.load_Z (getMem s) w 4 = Some z -> Machine.loadWord (M := OState mach) Machine.Execute w s = (Some (Zmod.of_Z (2^32) z), s).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.
Lemma do_load8 w s z : CM.load_Z (getMem s) w 8 = Some z -> Machine.loadDouble (M := OState mach) Machine.Execute w s = (Some (Zmod.of_Z (2^64) z), s).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Definition stored (n: nat) (w: word) (mm: Mem) (s: mach) : mach := withXAddrs (invalidateWrittenXAddrs n w (getXAddrs s)) (withMem mm s).
Lemma do_store n w v s mm : CM.store_Z (getMem s) w n (Zmod.unsigned v) = Some mm -> storeN n Machine.Execute w v s = (Some tt, stored n w mm s).
Proof. intros H. unfold storeN, riscv.Platform.Memory.store_bytes. cbn -[Z.mul]. rewrite H. reflexivity. Qed.
Lemma do_store1 w v s mm : CM.store_Z (getMem s) w 1 (Zmod.unsigned v) = Some mm -> Machine.storeByte (M := OState mach) Machine.Execute w v s = (Some tt, stored 1 w mm s).
Proof. exact (do_store 1 w v s mm). Qed.
Lemma do_store2 w v s mm : CM.store_Z (getMem s) w 2 (Zmod.unsigned v) = Some mm -> Machine.storeHalf (M := OState mach) Machine.Execute w v s = (Some tt, stored 2 w mm s).
Proof. exact (do_store 2 w v s mm). Qed.
Lemma do_store4 w v s mm : CM.store_Z (getMem s) w 4 (Zmod.unsigned v) = Some mm -> Machine.storeWord (M := OState mach) Machine.Execute w v s = (Some tt, stored 4 w mm s).
Proof. exact (do_store 4 w v s mm). Qed.
Lemma do_store8 w v s mm : CM.store_Z (getMem s) w 8 (Zmod.unsigned v) = Some mm -> Machine.storeDouble (M := OState mach) Machine.Execute w v s = (Some tt, stored 8 w mm s).
Proof. exact (do_store 8 w v s mm). Qed.

(** A load of [ch] by [a + o]: the machine has the bytes, and extended they are the value *)
Lemma load_ok m pm rs (s: mach) a o ch v : ch <> Mbool -> mem_ok m (getMem s) pm -> agree rs s -> Mem.loadv ch m (Val.offset_ptr (rs (IR a)) o) = Some v ->
  exists z, CM.load_Z (getMem s) (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) (Z.to_nat (size_chunk ch)) = Some z /\ is_word base at_ v (ext ch z).
Proof.
  intros NB MO A LD. destruct (Val.offset_ptr (rs (IR a)) o) as [| | | | |b q] eqn:E; try discriminate LD. cbn [Mem.loadv] in LD. destruct (zle _ _) as [_|]; [|discriminate LD]. pose proof (size_chunk_pos ch) as SP.
  destruct (Mem.load_valid_access _ _ _ _ _ LD) as [RP _]. destruct (address _ _ _ _ _ _ _ _ _ _ (size_chunk ch) MO A E ltac:(lia) (perm_refl _) RP) as (U & R & B).
  eexists. split; [apply (load_sees ram); [exact (mo_sees _ _ _ MO) | rewrite Z2Nat.id by lia; exact R | rewrite Z2Nat.id by lia; exact B]|].
  rewrite U. exact (real_load base at_ m pm ch b _ v NB (mo_image _ _ _ MO) LD).
Qed.

(** What the program can't write: what is in no block of data that is in use *)
Definition used (m: mem) (z: Z) : Prop := exists b o, live m b o /\ is_code b = false /\ z = base b + o.
Definition untouched (m: mem) (s s': mach) : Prop := forall x: word, ~ used m (Zmod.unsigned x) ->
  map.get (getMem s') x = map.get (getMem s) x /\ (List.In x (getXAddrs s) -> List.In x (getXAddrs s')).

Lemma still_x n : forall (w: word) xs (x: word), Zmod.unsigned w + Z.of_nat n <= 2^64 -> ~ (Zmod.unsigned w <= Zmod.unsigned x < Zmod.unsigned w + Z.of_nat n) ->
  List.In x xs -> List.In x (invalidateWrittenXAddrs n w xs).
Proof.
  induction n as [|n IH]; intros w xs x B N I; [exact I|]. cbn [invalidateWrittenXAddrs]. unfold removeXAddr. apply List.filter_In. split.
  - destruct n as [|n]; [exact I|]. pose proof (ubound w) as UW. change Int64.modulus with (2^64) in UW.
    assert (E: Zmod.unsigned (Zmod.add w 1) = Zmod.unsigned w + 1) by (apply (addr_add w 1); lia). apply IH; [rewrite E; lia | rewrite E; lia | exact I].
  - apply Bool.negb_true_iff. destruct (Zmod.eqb _ _) eqn:E; [|reflexivity]. apply Zmod.eqb_eq in E. exfalso. apply N. rewrite E || rewrite <- E. lia.
Qed.

Lemma sees_ext mm p q : sees ram mm p -> (forall z, p z = q z) -> sees ram mm q.
Proof. intros H E a X. destruct (H a X) as (b & G & V). exists b. rewrite <- E. auto. Qed.
Lemma unique_word v z z' : is_word base at_ v z -> z = z' -> is_word base at_ v z'. Proof. intros H <-. exact H. Qed.

Lemma store_ok m pm rs (s: mach) a o ch v m' (x: word) n y : ch <> Mfloat32 -> ch <> Mfloat64 -> Z.of_nat n = size_chunk ch -> mem_ok m (getMem s) pm -> agree rs s -> Mem.storev ch m (Val.offset_ptr (rs (IR a)) o) v = Some m' ->
  holds v x -> y mod 256 ^ size_chunk ch = Zmod.unsigned x mod 256 ^ size_chunk ch ->
  exists mm pm', CM.store_Z (getMem s) (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) n y = Some mm /\ mem_ok m' mm pm' /\
    untouched m s (stored n (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) mm s).
Proof.
  intros N1 N2 SZ MO A ST H Y. destruct (Val.offset_ptr (rs (IR a)) o) as [| | | | |b q] eqn:E; try discriminate ST. cbn [Mem.storev] in ST. destruct (zle _ _) as [_|]; [|discriminate ST]. pose proof (size_chunk_pos ch) as SP.
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ ST) as [RP _]. destruct (address _ _ _ _ _ _ _ _ _ Writable (size_chunk ch) MO A E ltac:(lia) ltac:(constructor) RP) as (U & R & B).
  destruct (store_sees ram (getMem s) pm (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) n y (mo_sees _ _ _ MO)) as (mm & S1 & S2 & S3); [rewrite SZ; exact R | rewrite SZ; exact B|].
  assert (UT: untouched m s (stored n (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) mm s)).
  { intros x0 NU. assert (OUT: ~ (base b + Ptrofs.unsigned q <= Zmod.unsigned x0 < base b + Ptrofs.unsigned q + Z.of_nat n)).
    { intros I. apply NU. exists b, (Zmod.unsigned x0 - base b). assert (PM: Mem.perm m b (Zmod.unsigned x0 - base b) Cur Writable) by (apply RP; lia). split; [red; apply Mem.perm_cur_max; eapply Mem.perm_implies; [exact PM | constructor]|].
      split; [|lia]. destruct (is_code b) eqn:C; [exfalso; apply (mo_code _ _ _ MO _ (Zmod.unsigned x0 - base b) C); eapply Mem.perm_implies; [exact PM | constructor] | reflexivity]. }
    split; [replace (getMem (stored _ _ _ _)) with mm by (destruct s; reflexivity); apply S3; rewrite U; exact OUT|].
    intros I. replace (getXAddrs (stored n (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) mm s)) with (invalidateWrittenXAddrs n (@add _ W (reg s (code a)) (@ZToReg _ W (Ptrofs.signed o))) (getXAddrs s)) by (destruct s; reflexivity).
    apply still_x; [rewrite SZ; exact B | rewrite U; exact OUT | exact I]. }
  exists mm. eexists. split; [exact S1|]. split; [|exact UT]. rewrite SZ, U in S2.
  apply holds_is in H. pose proof (real_store base at_ m pm ch b _ v m' (L x) N1 N2 (layout_realizes _ _ (mo_layout _ _ _ MO)) (mo_image _ _ _ MO) ST H) as RI. rewrite L_unsigned in RI.
  constructor.
  - eapply sees_ext; [exact S2|]. intros z. instantiate (1 := flat_write pm (base b + Ptrofs.unsigned q) (size_chunk ch) (Zmod.unsigned x)). unfold flat_write.
    destruct (zle _ z); [|reflexivity]. destruct (zlt z _); [|reflexivity]. cbn. apply digit with (size_chunk ch); [lia | exact Y].
  - exact RI.
  - assert (LV: forall b o, live m' b o -> live m b o) by (intros b1 o1 V; exact (Mem.perm_store_2 _ _ _ _ _ _ ST _ _ _ _ V)).
    destruct (mo_layout _ _ _ MO) as [G1 G2]. constructor; [intros; apply G1; auto | intros; apply G2; auto].
  - intros b1 o1 V. apply (mo_ram _ _ _ MO). exact (Mem.perm_store_2 _ _ _ _ _ _ ST _ _ _ _ V).
  - intros b1 o1 C V. exact (mo_code _ _ _ MO _ _ C (Mem.perm_store_2 _ _ _ _ _ _ ST _ _ _ _ V)).
Qed.

Lemma agree_pc rs (s: mach) : agree rs s -> agree (nextinstr rs) s.
Proof. intros A r. unfold nextinstr. rewrite Pregmap.gso by discriminate. apply A. Qed.

Lemma x1 z : ext Mint8signed z = L (@int8ToReg _ W (Zmod.of_Z (2^8) z)). Proof. symmetry. exact (ext_s 8 z ltac:(lia)). Qed.
Lemma x2 z : ext Mint8unsigned z = L (@uInt8ToReg _ W (Zmod.of_Z (2^8) z)). Proof. symmetry. exact (ext_u 8 z ltac:(lia)). Qed.
Lemma x3 z : ext Mint16signed z = L (@int16ToReg _ W (Zmod.of_Z (2^16) z)). Proof. symmetry. exact (ext_s 16 z ltac:(lia)). Qed.
Lemma x4 z : ext Mint16unsigned z = L (@uInt16ToReg _ W (Zmod.of_Z (2^16) z)). Proof. symmetry. exact (ext_u 16 z ltac:(lia)). Qed.
Lemma x5 z : ext Mint32 z = L (@int32ToReg _ W (Zmod.of_Z (2^32) z)). Proof. symmetry. exact (ext_32 z). Qed.
Lemma x6 z : ext Mint64 z = L (@int64ToReg _ W (Zmod.of_Z (2^64) z)). Proof. symmetry. exact (ext_64 z). Qed.

Lemma mem_put n w s : getMem (put n w s) = getMem s. Proof. destruct s; reflexivity. Qed.
Lemma npc_put n w s : getNextPc (put n w s) = getNextPc s. Proof. destruct s; reflexivity. Qed.
Lemma mem_stored n w mm s : getMem (stored n w mm s) = mm. Proof. destruct s; reflexivity. Qed.
Lemma npc_stored n w mm s : getNextPc (stored n w mm s) = getNextPc s. Proof. destruct s; reflexivity. Qed.
Lemma agree_stored rs n w mm s : agree rs s -> agree (nextinstr rs) (stored n w mm s).
Proof. intros A. apply agree_pc in A. destruct s; exact A. Qed.

Lemma cut n u : 0 < 2^n -> Zmod.unsigned (Zmod.of_Z (2^n) u) mod 2^n = u mod 2^n.
Proof. intros P. rewrite Zmod.unsigned_of_Z. apply Z.mod_mod. lia. Qed.

Theorem mem_instr_ok sp ge f i rs m rs' m' (s: mach) pm j :
  agree rs s -> mem_ok m (getMem s) pm -> trans_mem i = Some j -> exec_instr sp ge f i rs m = Next rs' m' ->
  exists s' pm', Execute.execute j s = (Some tt, s') /\ agree rs' s' /\ mem_ok m' (getMem s') pm' /\ getNextPc s' = getNextPc s /\ untouched m s s'.
Proof.
  intros A MO T X.
  destruct i; try discriminate T; cbn [trans_mem] in T;
  repeat match goal with o: offset |- _ => destruct o; [|discriminate T] end; injection T as <-;
  cbn [exec_instr] in X; unfold exec_load, exec_store in X; cbn [eval_offset] in X.
  all: match type of X with match ?e with Some _ => _ | None => _ end = _ => destruct e as [q|] eqn:Q; [|discriminate X] end.
  all: injection X as <- <-.
  all: match type of Q with
    | Mem.loadv ?ch _ _ = _ => assert (NB: ch <> Mbool) by discriminate; destruct (load_ok _ _ _ _ _ _ ch _ NB MO A Q) as (z & LZ & H)
    | _ => idtac end.
  1-8: eexists; exists pm; split; [cbn [Execute.execute ExecuteI.execute ExecuteI64.execute]; unfold Bind; cbn [OState_Monad]; rewrite get_reg; cbn [Machine.translate Machine.DefaultRiscvState]; unfold Return; cbn [OState_Monad]; cbv beta iota;
      first [rewrite (do_load1 _ _ _ LZ) | rewrite (do_load2 _ _ _ LZ) | rewrite (do_load4 _ _ _ LZ) | rewrite (do_load8 _ _ _ LZ)]; apply set_reg
    | split; [apply agree_next; [exact A | apply holds_is; eapply unique_word; [exact H|]; first [exact (x1 z) | exact (x2 z) | exact (x3 z) | exact (x4 z) | exact (x5 z) | exact (x6 z)]] | split; [rewrite mem_put; exact MO | split; [apply npc_put | intros x _; destruct s; auto]]]].
  all: match type of Q with Mem.storev ?ch _ _ (_ (IR ?r)) = _ => assert (N1: ch <> Mfloat32) by discriminate; assert (N2: ch <> Mfloat64) by discriminate;
    pose proof (fun n y SZ => store_ok _ _ _ _ _ _ ch _ _ (reg s (code r)) n y N1 N2 SZ MO A Q (A r)) as SO end.
  all: cbn [Execute.execute ExecuteI.execute ExecuteI64.execute]; unfold Bind; cbn [OState_Monad]; rewrite get_reg; cbn [Machine.translate Machine.DefaultRiscvState]; unfold Return; cbn [OState_Monad]; cbv beta iota; rewrite get_reg; cbv beta iota.
  all: match goal with
    | |- context [Machine.storeByte _ _ ?v] => destruct (SO 1%nat (Zmod.unsigned v) eq_refl) as (mm & pm' & S1 & S2 & S3); [|rewrite (do_store1 _ _ _ _ S1)]
    | |- context [Machine.storeHalf _ _ ?v] => destruct (SO 2%nat (Zmod.unsigned v) eq_refl) as (mm & pm' & S1 & S2 & S3); [|rewrite (do_store2 _ _ _ _ S1)]
    | |- context [Machine.storeWord _ _ ?v] => destruct (SO 4%nat (Zmod.unsigned v) eq_refl) as (mm & pm' & S1 & S2 & S3); [|rewrite (do_store4 _ _ _ _ S1)]
    | |- context [Machine.storeDouble _ _ ?v] => destruct (SO 8%nat (Zmod.unsigned v) eq_refl) as (mm & pm' & S1 & S2 & S3); [|rewrite (do_store8 _ _ _ _ S1)] end.
  all: try (do 2 eexists; split; [reflexivity|]; split; [apply agree_stored; exact A|]; split; [rewrite mem_stored; exact S2 | split; [apply npc_stored | exact S3]]).
  1: exact (cut 8 _ eq_refl). 1: exact (cut 16 _ eq_refl). 1-2: exact (cut 32 _ eq_refl). 1-2: exact (cut 64 _ eq_refl).
Qed.
End MEMINSTR.
