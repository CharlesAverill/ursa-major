(** Memory: the bytes of riscv-coq and those of the image *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Integers Values AST Memory.
From compcert.ursa Require Import UrsaCircuit UrsaFlat UrsaAdapterData UrsaLayout.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Byte coqutil.Word.Bitwidth.
Require coqutil.Map.Memory riscv.Platform.Memory coqutil.Datatypes.List.
Require Import riscv.Utility.Words64Naive.
Require Import RVP.Words.
Module CM := coqutil.Map.Memory.
Import ListNotations.

Section MEM.
Context {Mem: map.map word Byte.byte} {MemOk: map.ok Mem}.
(** where the machine has memory *)
Variable ram: Z -> Prop.

Definition sees (mm: Mem) (pm: Z -> Z) : Prop := forall a: word, ram (Zmod.unsigned a) -> exists b, map.get mm a = Some b /\ byte.unsigned b = pm (Zmod.unsigned a).

Lemma addr_add (a: word) i : 0 <= i -> Zmod.unsigned a + i < 2^64 -> Zmod.unsigned (Zmod.add a (Zmod.of_Z (2^64) i)) = Zmod.unsigned a + i.
Proof.
  intros P B. pose proof (ubound a) as U. rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z, Zplus_mod_idemp_r. apply Z.mod_small. lia.
Qed.

Lemma or_add h t : 0 <= h < 256 -> 0 <= t -> Z.lor h (Z.shiftl t 8) = h + 256 * t.
Proof.
  intros H T. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256. rewrite Z.lor_comm, Z.add_comm, (Z.mul_comm 256). apply Z.bits_inj'. intros n N.
  replace (t * 256 + h) with (Z.lor (t * 256) h); [reflexivity|]. symmetry. rewrite <- Z.lxor_lor; [apply Z.add_nocarry_lxor|];
  apply Z.bits_inj'; intros k K; rewrite Z.land_spec, Z.bits_0; change 256 with (2^8); (destruct (Z.lt_ge_cases k 8); [rewrite Z.mul_pow2_bits_low by lia; reflexivity|
    rewrite (Z.bits_above_log2 h k), andb_false_r; [reflexivity | lia | destruct (Z.eq_dec h 0) as [->|]; [cbn; lia | apply Z.log2_lt_pow2; [lia|]; apply Z.lt_le_trans with (2^8); [change (2^8) with 256; lia | apply Z.pow_le_mono_r; lia]]]]).
Qed.
Lemma comb_pos l : 0 <= le_combine l. Proof. exact (proj1 (le_combine_bound l)). Qed.

Lemma load_from mm pm a: sees mm pm -> forall n k, (forall i, Z.of_nat k <= i < Z.of_nat (k + n) -> ram (Zmod.unsigned a + i)) -> Zmod.unsigned a + Z.of_nat (k + n) <= 2^64 ->
  exists bs, coqutil.Datatypes.List.option_all (List.map (map.get mm) (List.map (fun i => Zmod.add a (bits.of_Z 64 (Z.of_nat i))) (List.seq k n))) = Some bs /\ le_combine bs = flat pm (Zmod.unsigned a + Z.of_nat k) n.
Proof.
  intros SE. induction n as [|n IH]; intros k R B.
  - exists nil. split; reflexivity.
  - destruct (IH (S k)) as (bs & E1 & E2); [intros i I; apply R; lia | lia |].
    assert (AD: Zmod.unsigned (Zmod.add a (bits.of_Z 64 (Z.of_nat k))) = Zmod.unsigned a + Z.of_nat k) by (apply addr_add; lia).
    destruct (SE (Zmod.add a (bits.of_Z 64 (Z.of_nat k)))) as (b & G & V); [rewrite AD; apply R; lia|]. rewrite AD in V.
    exists (b :: bs). split.
    + cbn [List.seq List.map coqutil.Datatypes.List.option_all]. rewrite G, E1. reflexivity.
    + change (le_combine (b :: bs)) with (Z.lor (byte.unsigned b) (Z.shiftl (le_combine bs) 8)). cbn [flat]. rewrite or_add; [| pose proof (byte.unsigned_range b); lia | apply comb_pos]. rewrite V, E2. do 3 f_equal. lia.
Qed.

Theorem load_sees mm pm (a: word) n: sees mm pm -> (forall i, 0 <= i < Z.of_nat n -> ram (Zmod.unsigned a + i)) -> Zmod.unsigned a + Z.of_nat n <= 2^64 ->
  CM.load_Z mm a n = Some (flat pm (Zmod.unsigned a) n).
Proof.
  intros SE R B. destruct (load_from mm pm a SE n 0) as (bs & E1 & E2); [intros i I; apply R; lia | lia |].
  unfold CM.load_Z, CM.load_bytes, CM.footprint. rewrite E1, E2. do 2 f_equal. lia.
Qed.

Theorem store_sees mm pm (a: word) n v: sees mm pm -> (forall i, 0 <= i < Z.of_nat n -> ram (Zmod.unsigned a + i)) -> Zmod.unsigned a + Z.of_nat n <= 2^64 ->
  exists mm', CM.store_Z mm a n v = Some mm' /\ sees mm' (flat_write pm (Zmod.unsigned a) (Z.of_nat n) v) /\
    (forall x: word, ~ (Zmod.unsigned a <= Zmod.unsigned x < Zmod.unsigned a + Z.of_nat n) -> map.get mm' x = map.get mm x).
Proof.
  intros SE R B. destruct (load_from mm pm a SE n 0) as (bs & E1 & _); [intros i I; apply R; lia | lia |].
  unfold CM.store_Z, CM.store_bytes. rewrite length_le_split. unfold CM.load_bytes, CM.footprint. rewrite E1. eexists. split; [reflexivity|]. split.
  2: { intros x X. unfold CM.unchecked_store_bytes. rewrite map.get_putmany_dec, map.get_of_list_word_at by (exact MemOk || lia).
    pose proof (ubound a) as UA. pose proof (ubound x) as UX. change Int64.modulus with (2^64) in *.
    replace (nth_error _ _) with (@None Byte.byte); [reflexivity|]. symmetry. apply nth_error_None. rewrite length_le_split, Zmod.unsigned_sub.
    destruct (zle (Zmod.unsigned a) (Zmod.unsigned x)); [rewrite Z.mod_small by lia; lia|]. replace ((Zmod.unsigned x - Zmod.unsigned a) mod 2^64) with (Zmod.unsigned x - Zmod.unsigned a + 2^64) by (apply Z.mod_unique with (q := -1); lia). lia. }
  intros x X. unfold CM.unchecked_store_bytes. rewrite map.get_putmany_dec, map.get_of_list_word_at by (exact MemOk || lia). unfold flat_write.
  pose proof (ubound a) as UA. pose proof (ubound x) as UX. change Int64.modulus with (2^64) in *.
  assert (D: Zmod.unsigned (Zmod.sub x a) = if zle (Zmod.unsigned a) (Zmod.unsigned x) then Zmod.unsigned x - Zmod.unsigned a else Zmod.unsigned x - Zmod.unsigned a + 2^64).
  { rewrite Zmod.unsigned_sub. destruct (zle _ _); [apply Z.mod_small; lia|]. symmetry. apply Z.mod_unique with (q := -1); lia. }
  destruct (zle (Zmod.unsigned a) (Zmod.unsigned x)); [destruct (zlt (Zmod.unsigned x) (Zmod.unsigned a + Z.of_nat n))|].
  all: cbn [andb proj_sumbool].
  - rewrite nth_error_le_split by (rewrite D; lia). eexists. split; [reflexivity|]. rewrite D, Z2Nat.id by lia. rewrite byte.unsigned_of_Z. unfold byte.wrap.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.pow_mul_r by lia. reflexivity.
  - destruct (SE x X) as (b & G & V). exists b. split; [|exact V]. replace (nth_error _ _) with (@None Byte.byte); [exact G|]. symmetry. apply nth_error_None. rewrite length_le_split, D. lia.
  - destruct (SE x X) as (b & G & V). exists b. split; [|exact V]. replace (nth_error _ _) with (@None Byte.byte); [exact G|]. symmetry. apply nth_error_None. rewrite length_le_split, D. lia.
Qed.
End MEM.
