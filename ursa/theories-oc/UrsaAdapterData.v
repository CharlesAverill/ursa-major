(** * Ursa Major: the adapter's datapath

    A unit's loads and stores have any address.  The memory's bus moves
    words: 64 bits at a multiple of 8, with one strobe per byte for a
    write.  The adapter (ursa/hwgen/board.ml) makes one or two transfers
    of an access.  Here are its wires, operator by operator as in the
    Verilog, on integers, with the widths of the Verilog:
    - what it gives for a load is the bytes at the address
      ([loaded_first], [loaded_second]);
    - what it writes for a store is [UrsaFlat.flat_write]
      ([stored_one], [stored_two]). *)

Require Import Coqlib Axioms.
Require Import KIR UrsaFlat.

Local Open Scope Z_scope.

(** ** The bus *)

(** A word of the flat memory, and a write of the bytes with a strobe. *)
Definition rd_word (pm: Z -> Z) (w: Z) : Z := flat pm w 8.
Definition wr_word (pm: Z -> Z) (w data strb: Z) : Z -> Z :=
  fun z => if zle w z && zlt z (w + 8) && Z.testbit strb (z - w) then (data / 256 ^ (z - w)) mod 256 else pm z.

(** Each cell is a byte. *)
Definition bytes (pm: Z -> Z) : Prop := forall z, 0 <= pm z < 256.

(** ** The wires *)

(** [mask]: the width of the wire. *)
Definition w_off (addr: Z) : Z := addr mod 8.                              (* addr[2:0] *)
Definition w_two (addr size: Z) : bool := Z.gtb ((w_off addr + size) mod 16) 8.   (* {1'b0, off} + size > 4'd8 *)
Definition w_word (addr: Z) (second: bool) : Z :=                          (* {addr[63:3], 3'b000} + (second ? 8 : 0) *)
  mask 64 (Z.shiftl (Z.shiftr addr 3) 3 + if second then 8 else 0).
Definition w_wshift (addr wdat: Z) : Z := mask 128 (Z.shiftl wdat (8 * w_off addr)).
Definition w_strb (addr size: Z) : Z := mask 16 (Z.shiftl (mask 16 (mask 16 (Z.shiftl 1 size) - 1)) (w_off addr)).
Definition w_wdata (addr wdat: Z) (second: bool) : Z :=
  mask 64 (if second then Z.shiftr (w_wshift addr wdat) 64 else w_wshift addr wdat).
Definition w_wstrb (addr size: Z) (second: bool) : Z :=
  mask 8 (if second then Z.shiftr (w_strb addr size) 8 else w_strb addr size).
Definition w_both (rdata low: Z) (second: bool) : Z := if second then rdata * 2 ^ 64 + low else rdata.   (* {m_rdata, low} *)
Definition w_loaded (addr size rdata low: Z) (second: bool) : Z :=
  let shifted := mask 64 (Z.shiftr (w_both rdata low second) (8 * w_off addr)) in
  if Z.eqb size 8 then shifted else Z.land shifted (mask 64 (mask 64 (Z.shiftl 1 (8 * size)) - 1)).

(** The sizes of accesses. *)
Definition size_ok (n: Z) : Prop := n = 1 \/ n = 2 \/ n = 4 \/ n = 8.

(** ** Loads *)

Lemma flat_range pm n: bytes pm -> forall a, 0 <= flat pm a n < 256 ^ Z.of_nat n.
Proof.
  intros B. induction n as [|n IH]; intros a; [cbn; lia|].
  cbn [flat]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. specialize (IH (a + 1)). specialize (B a). lia.
Qed.

Lemma flat_app pm n m: forall a, flat pm a (n + m) = flat pm a n + 256 ^ Z.of_nat n * flat pm (a + Z.of_nat n) m.
Proof.
  induction n as [|n IH]; intros a.
  - cbn [Nat.add flat]. change (256 ^ Z.of_nat 0) with 1. replace (a + Z.of_nat 0) with a by lia. lia.
  - cbn [Nat.add flat]. rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (a + Z.succ (Z.of_nat n)) with (a + 1 + Z.of_nat n) by lia. ring.
Qed.

(** Bytes in the middle. *)
Lemma flat_slice pm N o n a: bytes pm -> (o + n <= N)%nat ->
  (flat pm a N / 256 ^ Z.of_nat o) mod 256 ^ Z.of_nat n = flat pm (a + Z.of_nat o) n.
Proof.
  intros B L. replace N with (o + (n + (N - o - n)))%nat by lia. rewrite !flat_app.
  pose proof (flat_range pm o B a). pose proof (flat_range pm n B (a + Z.of_nat o)).
  assert (0 < 256 ^ Z.of_nat o) by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.mul_comm, Z.div_add, (Z.div_small (flat pm a o)) by lia. rewrite Z.add_0_l, (Z.mul_comm (256 ^ Z.of_nat n)), Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

Lemma off_range a: 0 <= w_off a < 8.
Proof. apply Z.mod_pos_bound. lia. Qed.

Lemma two_iff a n: size_ok n -> w_two a n = true <-> 8 < w_off a + n.
Proof.
  intros S. pose proof (off_range a). unfold w_two. rewrite Z.mod_small by (unfold size_ok in S; lia).
  rewrite Z.gtb_ltb. apply Z.ltb_lt.
Qed.

Lemma word_eq a: a = 8 * (a / 8) + w_off a.
Proof. apply Z.div_mod. lia. Qed.

Lemma word_first a: 0 <= a < 2 ^ 64 -> w_word a false = a - w_off a.
Proof.
  intros R. unfold w_word. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (word_eq a). pose proof (off_range a). pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)).
  unfold mask. change (two_power_nat 64) with (2 ^ 64). rewrite Z.mod_small by lia. lia.
Qed.

Lemma word_second a n: 0 <= a -> a + n <= 2 ^ 64 -> size_ok n -> w_two a n = true -> w_word a true = a - w_off a + 8.
Proof.
  intros A R S T. apply two_iff in T; auto. unfold w_word. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (word_eq a). pose proof (off_range a). pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)).
  unfold mask. change (two_power_nat 64) with (2 ^ 64). rewrite Z.mod_small by (unfold size_ok in S; lia). lia.
Qed.

(** The shift and the mask take [n] bytes. *)
Lemma loaded_slice pm a N n o rdata low second: bytes pm -> size_ok n -> o = Z.to_nat (w_off a) -> (o + Z.to_nat n <= N)%nat ->
  w_both rdata low second = flat pm (a - w_off a) N ->
  w_loaded a n rdata low second = flat pm a (Z.to_nat n).
Proof.
  intros B S O L E. unfold w_loaded. rewrite E. pose proof (off_range a).
  assert (X: Z.shiftr (flat pm (a - w_off a) N) (8 * w_off a) = flat pm (a - w_off a) N / 256 ^ Z.of_nat o).
  { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.pow_mul_r by lia. rewrite O, Z2Nat.id by lia. reflexivity. }
  rewrite X. unfold mask. change (two_power_nat 64) with (2 ^ 64).
  assert (F: (flat pm (a - w_off a) N / 256 ^ Z.of_nat o) mod 256 ^ n = flat pm a (Z.to_nat n)).
  { replace n with (Z.of_nat (Z.to_nat n)) at 1 by (unfold size_ok in S; lia). rewrite flat_slice by auto. f_equal. lia. }
  destruct (Z.eqb_spec n 8) as [->|NE]; [exact F|].
  assert (C: (((Z.shiftl 1 (8 * n)) mod 2 ^ 64 - 1) mod 2 ^ 64) = Z.ones (8 * n)) by (destruct S as [->|[->|[->| ->]]]; [reflexivity .. | lia]).
  rewrite C, Z.land_ones by (unfold size_ok in S; lia).
  rewrite <- F. replace (256 ^ n) with (2 ^ (8 * n)) by (rewrite Z.pow_mul_r by (unfold size_ok in S; lia); reflexivity).
  generalize (flat pm (a - w_off a) N / 256 ^ Z.of_nat o). intros x.
  replace (2 ^ 64) with (2 ^ (8 * n) * 2 ^ (64 - 8 * n)) by (rewrite <- Z.pow_add_r by (unfold size_ok in S; lia); f_equal; lia).
  rewrite mod_mul by (apply Z.pow_pos_nonneg; unfold size_ok in S; lia).
  rewrite (Z.mul_comm (2 ^ (8 * n))), Z.mod_add by (apply Z.pow_nonzero; unfold size_ok in S; lia). apply Zmod_mod.
Qed.

(** The bus has 2^64 addresses: an access past the last goes on at 0.  The
    flat memory, read like this: *)
Definition wrap (pm: Z -> Z) : Z -> Z := fun z => pm (z mod 2 ^ 64).

Lemma flat_ext p q n: forall a b, (forall i, 0 <= i < Z.of_nat n -> p (a + i) = q (b + i)) -> flat p a n = flat q b n.
Proof.
  induction n as [|n IH]; intros a b E; [reflexivity|]. cbn [flat].
  pose proof (E 0 ltac:(lia)) as E0. rewrite !Z.add_0_r in E0. rewrite E0. do 2 f_equal. apply IH.
  intros i I. replace (a + 1 + i) with (a + (i + 1)) by lia. replace (b + 1 + i) with (b + (i + 1)) by lia. apply E. lia.
Qed.

Lemma flat_wrap pm a n: 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> flat (wrap pm) a n = flat pm a n.
Proof. intros A R. apply flat_ext. intros i I. unfold wrap. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma wrap_bytes pm: bytes pm -> bytes (wrap pm).
Proof. intros B z. apply B. Qed.

(** One or two reads, of any address: *)
Lemma rd_first pm a: 0 <= a < 2 ^ 64 -> rd_word pm (w_word a false) = flat (wrap pm) (a - w_off a) 8.
Proof.
  intros A. pose proof (off_range a). pose proof (word_eq a). rewrite word_first by auto. unfold rd_word. symmetry.
  apply flat_wrap; [lia|]. change (2 ^ 64) with (8 * 2 ^ 61) in *. change (Z.of_nat 8) with 8. lia.
Qed.

Lemma rd_second pm a: 0 <= a < 2 ^ 64 -> rd_word pm (w_word a true) = flat (wrap pm) (a - w_off a + 8) 8.
Proof.
  intros A. pose proof (off_range a). pose proof (word_eq a). unfold rd_word, w_word.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold mask. change (two_power_nat 64) with (2 ^ 64).
  replace (a / 8 * 8 + 8) with (a - w_off a + 8) by lia. symmetry. set (w := a - w_off a + 8).
  assert (w = 2 ^ 64 \/ 0 <= w <= 2 ^ 64 - 8) as [E|E] by (unfold w; change (2 ^ 64) with (8 * 2 ^ 61) in *; lia).
  - rewrite E, Z_mod_same_full. apply flat_ext. intros i I. unfold wrap. rewrite <- (Z.mod_add (2 ^ 64 + i) (-1) (2 ^ 64)) by lia.
    replace (2 ^ 64 + i + -1 * 2 ^ 64) with (0 + i) by lia. rewrite Z.mod_small by lia. reflexivity.
  - rewrite Z.mod_small by lia. apply flat_wrap; lia.
Qed.

Theorem loaded_first pm a n low: bytes pm -> size_ok n -> 0 <= a < 2 ^ 64 -> w_two a n = false ->
  w_loaded a n (rd_word pm (w_word a false)) low false = flat (wrap pm) a (Z.to_nat n).
Proof.
  intros B S A T. pose proof (off_range a).
  assert (~ 8 < w_off a + n) by (intros X; apply two_iff in X; auto; congruence).
  apply (loaded_slice (wrap pm) a 8 n (Z.to_nat (w_off a))); auto using wrap_bytes; [unfold size_ok in S; lia|].
  apply rd_first. exact A.
Qed.

Theorem loaded_second pm a n: bytes pm -> size_ok n -> 0 <= a < 2 ^ 64 -> w_two a n = true ->
  w_loaded a n (rd_word pm (w_word a true)) (rd_word pm (w_word a false)) true = flat (wrap pm) a (Z.to_nat n).
Proof.
  intros B S A T. pose proof (off_range a).
  apply (loaded_slice (wrap pm) a 16 n (Z.to_nat (w_off a))); auto using wrap_bytes; [unfold size_ok in S; lia|].
  unfold w_both. rewrite rd_first, rd_second by auto. change 16%nat with (8 + 8)%nat. rewrite flat_app.
  change (Z.of_nat 8) with 8. change (256 ^ 8) with (2 ^ 64). lia.
Qed.

(** ** Stores *)

(** The strobes are those of the bytes of the access. *)
Lemma strb_bit a n i: size_ok n -> 0 <= i < 16 -> Z.testbit (w_strb a n) i = zle (w_off a) i && zlt i (w_off a + n).
Proof.
  intros S I. pose proof (off_range a) as O. unfold w_strb. set (o := w_off a) in *. clearbody o.
  assert (C: o = 0 \/ o = 1 \/ o = 2 \/ o = 3 \/ o = 4 \/ o = 5 \/ o = 6 \/ o = 7) by lia.
  assert (D: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/
             i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) by lia.
  destruct S as [->|[->|[->| ->]]]; repeat (destruct C as [->|C]; [|]); try subst o;
    repeat (destruct D as [->|D]; [reflexivity|]); subst i; reflexivity.
Qed.

Lemma wstrb_bit a n i (second: bool): size_ok n -> 0 <= i < 8 ->
  Z.testbit (w_wstrb a n second) i = Z.testbit (w_strb a n) (i + if second then 8 else 0).
Proof.
  intros S I. unfold w_wstrb, mask. change (two_power_nat 8) with (2 ^ 8). rewrite Z.mod_pow2_bits_low by lia.
  destruct second; [rewrite Z.shiftr_spec by lia; reflexivity | rewrite Z.add_0_r; reflexivity].
Qed.

(** Byte [i] of the shifted data. *)
Lemma byte_mod x N i: 0 <= i < N -> ((x mod 256 ^ N) / 256 ^ i) mod 256 = (x / 256 ^ i) mod 256.
Proof.
  intros I. replace N with (i + (1 + (N - i - 1))) by lia. rewrite !Z.pow_add_r by lia. change (256 ^ 1) with 256.
  assert (0 < 256 ^ i) by (apply Z.pow_pos_nonneg; lia). assert (0 < 256 ^ (N - i - 1)) by (apply Z.pow_pos_nonneg; lia).
  rewrite mod_mul by lia. rewrite (Z.mul_comm (256 ^ i)), Z.div_add by lia. rewrite Z.div_small by (apply Z.mod_pos_bound; lia).
  rewrite Z.add_0_l, mod_mul by lia. rewrite (Z.mul_comm 256), Z.mod_add by lia. apply Zmod_mod.
Qed.

Lemma wdata_byte a x i (second: bool): 0 <= i < 8 -> w_off a <= i + (if second then 8 else 0) ->
  (w_wdata a x second / 256 ^ i) mod 256 = (x / 256 ^ (i + (if second then 8 else 0) - w_off a)) mod 256.
Proof.
  intros I L. pose proof (off_range a) as O. unfold w_wdata, mask. change (two_power_nat 64) with (256 ^ 8). rewrite byte_mod by lia.
  assert (E: (if second then Z.shiftr (w_wshift a x) 64 else w_wshift a x) = w_wshift a x / 256 ^ (if second then 8 else 0)).
  { destruct second; [apply Z.shiftr_div_pow2; lia | symmetry; apply Z.div_1_r]. }
  rewrite E. rewrite Z.div_div by (try apply Z.pow_nonzero; try apply Z.pow_pos_nonneg; destruct second; lia).
  rewrite <- Z.pow_add_r by (destruct second; lia). rewrite (Z.add_comm (if second then 8 else 0) i).
  set (j := i + (if second then 8 else 0)) in *. assert (0 <= j < 16) by (unfold j; destruct second; lia). clearbody j.
  unfold w_wshift, mask. change (two_power_nat 128) with (256 ^ 16). rewrite byte_mod by lia.
  rewrite Z.shiftl_mul_pow2, Z.pow_mul_r by lia. change (2 ^ 8) with 256.
  replace j with (w_off a + (j - w_off a)) at 1 by lia. rewrite Z.pow_add_r by lia.
  rewrite <- Z.div_div by (try apply Z.pow_nonzero; try apply Z.pow_pos_nonneg; lia).
  rewrite Z.div_mul by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

(** One transfer writes the bytes of the access that are in its word. *)
Lemma transfer pm a n x (second: bool) w z: size_ok n -> w = a - w_off a + (if second then 8 else 0) ->
  wr_word pm w (w_wdata a x second) (w_wstrb a n second) z =
  if zle w z && zlt z (w + 8) then flat_write pm a n x z else pm z.
Proof.
  intros S W. pose proof (off_range a) as O. unfold wr_word.
  destruct (zle w z); [|reflexivity]. destruct (zlt z (w + 8)); [|reflexivity]. cbn [andb proj_sumbool].
  rewrite wstrb_bit, strb_bit by (auto; destruct second; lia). unfold flat_write.
  destruct (zle (w_off a) (z - w + (if second then 8 else 0))), (zle a z); try lia; [|reflexivity].
  destruct (zlt (z - w + (if second then 8 else 0)) (w_off a + n)), (zlt z (a + n)); try lia; [|reflexivity].
  cbn [andb proj_sumbool]. rewrite wdata_byte by lia. do 3 f_equal. lia.
Qed.

Theorem stored_one pm a n x: size_ok n -> 0 <= a -> a + n <= 2 ^ 64 -> w_two a n = false ->
  wr_word pm (w_word a false) (w_wdata a x false) (w_wstrb a n false) = flat_write pm a n x.
Proof.
  intros S A R T. pose proof (off_range a).
  assert (~ 8 < w_off a + n) by (intros X; apply two_iff in X; auto; congruence).
  apply functional_extensionality. intros z. rewrite word_first by (unfold size_ok in S; lia).
  rewrite (transfer pm a n x false (a - w_off a)) by (auto; lia).
  destruct (zle (a - w_off a) z && zlt z (a - w_off a + 8)) eqn:E; [reflexivity|]. unfold flat_write.
  destruct (zle a z); [|reflexivity]. destruct (zlt z (a + n)); [|reflexivity].
  destruct (zle (a - w_off a) z), (zlt z (a - w_off a + 8)); try discriminate; lia.
Qed.

Theorem stored_two pm a n x: size_ok n -> 0 <= a -> a + n <= 2 ^ 64 -> w_two a n = true ->
  wr_word (wr_word pm (w_word a false) (w_wdata a x false) (w_wstrb a n false))
    (w_word a true) (w_wdata a x true) (w_wstrb a n true) = flat_write pm a n x.
Proof.
  intros S A R T. pose proof (off_range a). apply functional_extensionality. intros z.
  rewrite (word_second _ _ A R S T), word_first by (unfold size_ok in S; lia).
  rewrite (transfer _ a n x true (a - w_off a + 8)) by (auto; lia).
  unfold flat_write at 1. rewrite (transfer pm a n x false (a - w_off a)) by (auto; lia). unfold flat_write.
  destruct (zle (a - w_off a + 8) z), (zlt z (a - w_off a + 8 + 8)), (zle a z), (zlt z (a + n)),
    (zle (a - w_off a) z), (zlt z (a - w_off a + 8)); cbn [andb proj_sumbool]; try reflexivity; unfold size_ok in S; lia.
Qed.

Lemma wr_word_bytes pm w x s: bytes pm -> bytes (wr_word pm w x s).
Proof. intros B z. unfold wr_word. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply B]. Qed.
