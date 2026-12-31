(** The machine's memory next to the abstract one.

    UrsaBoardNet has the memory as [image] says: in it, a saved number of 32 bits has zeros above, and a saved return address is the function's address and a number.
    The machine's bytes are those of [real_image].  They differ only where a function has saved a register, or in what is left of such a value. *)
From Stdlib Require Import ZArith Lia List Classical ClassicalEpsilon.
From compcert Require Import Coqlib Integers Values AST Memory Memdata Floats.
From compcert.ursa Require Import UrsaLayer2 UrsaCircuit UrsaFlat UrsaAdapterData UrsaTheorem UrsaLayout UrsaDecode UrsaWords UrsaBoard UrsaReturn.
Require Import RVP.Words RVP.Real.
Import ListNotations.
Local Transparent Archi.ptr64.

Section VIEW.
Context {FO: forms}.
Hypothesis CALC: calc.
Variable base: Values.block -> Z.
Variable at_: Values.block -> ptrofs -> int64.
Notation real_image := (real_image base at_).
Notation image := (image base).

(** The machine has these as [image] says: 64-bit numbers, 32-bit numbers in four bytes, and pointers to data.  So an array of pointers is nothing special. *)
Definition plain (v: val) (q: quantity) : Prop := match v with
  | Vlong _ => True | Vint _ => q = Q32 | Vptr b o => at_ b o = Int64.repr (base b + Ptrofs.unsigned o) | _ => False end.
Definition whole (m: mem) b o v q (n: nat) : Prop := (n < size_quantity_nat q)%nat /\
  Mem.loadbytes m b (o - (Z.of_nat (size_quantity_nat q) - 1 - Z.of_nat n)) (Z.of_nat (size_quantity_nat q)) = Some (inj_value q v).
(** A byte of a saved register is at [a]: of a value that is stored as a whole and is not of these, or of what is left of a value. *)
Definition saved (m: mem) (a: Z) : Prop := exists b o v q n, Mem.loadbytes m b o 1 = Some [Fragment v q n] /\ a = base b + o /\ ~ (plain v q /\ whole m b o v q n).
Definition sv (m: mem) (a: Z) : bool := if excluded_middle_informative (saved m a) then true else false.
Lemma sv_true m a : sv m a = true <-> saved m a.
Proof. unfold sv. destruct (excluded_middle_informative _); split; intros; congruence || auto. Qed.
Lemma sv_false m a : sv m a = false <-> ~ saved m a.
Proof. unfold sv. destruct (excluded_middle_informative _); split; intros; congruence || tauto. Qed.

(** An address in use is in one place. *)
Lemma one_place m b1 o1 v1 b2 o2 v2 : realizes base m -> Mem.loadbytes m b1 o1 1 = Some v1 -> Mem.loadbytes m b2 o2 1 = Some v2 -> base b1 + o1 = base b2 + o2 -> b1 = b2 /\ o1 = o2.
Proof.
  intros [_ DJ] L1 L2 E. assert (V: forall b o v, Mem.loadbytes m b o 1 = Some v -> Mem.valid_pointer m b o = true).
  { intros b o v L. apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [apply (Mem.loadbytes_range_perm _ _ _ _ _ L); lia | constructor]. }
  destruct (eq_block b1 b2) as [->|N]; [split; [reflexivity | lia]|]. exfalso. exact (DJ _ _ _ _ N (V _ _ _ L1) (V _ _ _ L2) E).
Qed.
Lemma plain_place m b o x : realizes base m -> Mem.loadbytes m b o 1 = Some [Byte x] -> sv m (base b + o) = false.
Proof. intros RL L. apply sv_false. intros (b1 & o1 & v & q & n & L1 & E & _). destruct (one_place _ _ _ _ _ _ _ RL L L1 E) as [<- <-]. congruence. Qed.

Lemma whole_sv m b o q v i : realizes base m -> plain v q -> Mem.loadbytes m b o (Z.of_nat (size_quantity_nat q)) = Some (inj_value q v) -> 0 <= i < Z.of_nat (size_quantity_nat q) -> sv m (base b + (o + i)) = false.
Proof.
  intros RL PV L I. apply sv_false. intros (b1 & o1 & v1 & q1 & n1 & L1 & E & N). destruct (loadbytes_nth _ _ _ _ _ i L) as (mv & L2 & N2); [lia|]. destruct (inj_nth _ _ _ _ _ N2) as [-> K].
  destruct (one_place _ _ _ _ _ _ _ RL L2 L1 E) as [<- <-]. rewrite L2 in L1. injection L1 as <- <- <-. apply N. split; [exact PV|]. unfold whole. split; [lia|].
  replace (o + i - (Z.of_nat (size_quantity_nat q) - 1 - Z.of_nat (size_quantity_nat q - 1 - Z.to_nat i))) with o by lia. exact L.
Qed.
Lemma odd_sv m b o q v i : ~ plain v q -> Mem.loadbytes m b o (Z.of_nat (size_quantity_nat q)) = Some (inj_value q v) -> 0 <= i < Z.of_nat (size_quantity_nat q) -> sv m (base b + (o + i)) = true.
Proof.
  intros PV L I. apply sv_true. destruct (loadbytes_nth _ _ _ _ _ i L) as (mv & L2 & N2); [lia|]. destruct (inj_nth _ _ _ _ _ N2) as [-> K]. exists b, (o + i). do 3 eexists. split; [exact L2|]. split; [reflexivity|]. tauto.
Qed.

(** Numbers and their bytes *)
Lemma flat_digit p : bytes p -> forall n a i, 0 <= i < Z.of_nat n -> (flat p a n / 256 ^ i) mod 256 = p (a + i).
Proof.
  intros B. induction n as [|n IH]; intros a i I; [cbn in I; lia|]. cbn [flat]. pose proof (B a) as BA. destruct (Z.eq_dec i 0) as [->|N].
  - change (256 ^ 0) with 1. rewrite Z.div_1_r, Z.add_0_r. rewrite (Z.mul_comm 256), Z_mod_plus_full. apply Z.mod_small. exact BA.
  - replace (256 ^ i) with (256 * 256 ^ (i - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). rewrite <- Z.div_div by (try apply Z.pow_pos_nonneg; lia).
    rewrite (Z.mul_comm 256 (flat _ _ _)), Z.div_add, (Z.div_small (p a)), Z.add_0_l by lia. rewrite IH by lia. f_equal. lia.
Qed.
Lemma digits_flat p : forall n a x, (forall i, 0 <= i < Z.of_nat n -> p (a + i) = (x / 256 ^ i) mod 256) -> flat p a n = x mod 256 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intros a x H; [cbn; rewrite Z.mod_1_r; reflexivity|]. cbn [flat]. rewrite (IH (a + 1) (x / 256)).
  - pose proof (H 0 ltac:(lia)) as H0. rewrite Z.add_0_r in H0. change (256 ^ 0) with 1 in H0. rewrite Z.div_1_r in H0. rewrite H0, Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite mod_mul by (try apply pow256_pos; lia). reflexivity.
  - intros i I. replace (a + 1 + i) with (a + (i + 1)) by lia. rewrite H by lia. rewrite Z.div_div by (try apply pow256_pos; lia). do 2 f_equal. rewrite Z.pow_add_r by lia. change (256 ^ 1) with 256. lia.
Qed.
Lemma digit_mod x n i : 0 <= i < n -> ((x mod 256 ^ n) / 256 ^ i) mod 256 = (x / 256 ^ i) mod 256.
Proof. intros B. apply digit with n; [exact B|]. apply Z.mod_mod. apply Z.pow_nonzero; lia. Qed.

(** The word of such a value *)
Lemma plain_word v q : plain v q -> exists z, is_word base at_ v z /\ Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q) = bits_of base v mod 256 ^ Z.of_nat (size_quantity_nat q).
Proof.
  destruct v as [|n|n|f|f|b o]; cbn [plain]; try contradiction.
  - intros ->. exists (sx n). split; [reflexivity|]. exact (sx_low n 4 ltac:(lia)).
  - intros _. exists n. split; reflexivity.
  - intros E. exists (at_ b o). split; [left; reflexivity|]. rewrite E, Int64.unsigned_repr_eq. reflexivity.
Qed.
Lemma plain_word_unique v q z : plain v q -> is_word base at_ v z -> Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q) = bits_of base v mod 256 ^ Z.of_nat (size_quantity_nat q).
Proof.
  destruct v as [|n|n|f|f|b o]; cbn [plain is_word]; try contradiction.
  - intros -> ->. exact (sx_low n 4 ltac:(lia)).
  - intros _ ->. reflexivity.
  - intros E [->|[_ ->]]; rewrite ?E, Int64.unsigned_repr_eq; reflexivity.
Qed.
Lemma plain_defined v q : plain v q -> v <> Vundef. Proof. intros P ->. exact P. Qed.
(** If the abstract memory has it, the machine's is right. *)
Lemma plain_real m p b o q v : plain v q -> image m p -> Mem.loadbytes m b o (Z.of_nat (size_quantity_nat q)) = Some (inj_value q v) ->
  exists z, is_word base at_ v z /\ flat p (base b + o) (size_quantity_nat q) = Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q).
Proof.
  intros PV IM L. destruct (plain_word v q PV) as (z & W & E). exists z. split; [exact W|]. rewrite E. apply digits_flat. intros i I.
  destruct (loadbytes_nth _ _ _ _ _ i L) as (mv & L1 & N); [lia|]. destruct (inj_nth _ _ _ _ _ N) as [-> K]. pose proof (IM _ _ _ L1) as H. cbn [byte_ok] in H. destruct H as [H|H]; [elim (plain_defined _ _ PV H)|].
  replace (base b + o + i) with (base b + (o + i)) by lia. rewrite H. do 3 f_equal. lia.
Qed.

(** For each real memory there is an abstract one that is the same but for the saved registers. *)
Lemma view_exists m r : bytes r -> realizes base m -> real_image m r -> exists v, bytes v /\ image m (patch (sv m) v r).
Proof.
  intros BR RL RI. destruct (image_exists base m RL) as (p0 & I0). exists (fun a => p0 a mod 256). split; [intros a; apply Z.mod_pos_bound; lia|].
  intros b o mv L. unfold patch. destruct mv as [|x|v q n]; [exact Logic.I | |].
  - rewrite (plain_place _ _ _ _ RL L). exact (ri_byte _ _ _ _ RI _ _ _ L).
  - destruct (classic (plain v q /\ whole m b o v q n)) as [[PV WH]|NP].
    { destruct WH as [LN WH]. set (sz := Z.of_nat (size_quantity_nat q)) in *. set (o0 := o - (sz - 1 - Z.of_nat n)) in *.
      assert (I: 0 <= sz - 1 - Z.of_nat n < sz) by (unfold sz; lia).
      pose proof (whole_sv m b o0 q v (sz - 1 - Z.of_nat n) RL PV WH I) as SV. replace (o0 + (sz - 1 - Z.of_nat n)) with o in SV by (unfold o0; lia). rewrite SV. right.
      destruct (ri_saved _ _ _ _ RI _ _ _ _ WH) as (z & W & F). rewrite (plain_word_unique v q z PV W) in F. fold sz in F.
      rewrite <- (digit_mod _ sz) by exact I. rewrite <- F. rewrite (flat_digit r BR) by exact I. f_equal. unfold o0. lia. }
    replace (sv m (base b + o)) with true by (symmetry; apply sv_true; exists b, o, v, q, n; auto). pose proof (I0 _ _ _ L) as H. cbn in H |- *. destruct H as [H|H]; [left; exact H | right; rewrite H, Z.mod_mod by lia; reflexivity].
Qed.

(** [r1] is as good as [r0]: the same at saved registers, and the abstract memory is that of [m] *)
Lemma real_again m r0 r1 v : realizes base m -> real_image m r0 -> image m (patch (sv m) v r1) -> (forall a, sv m a = true -> r1 a = r0 a) -> real_image m r1.
Proof.
  intros RL RI IM SM. constructor.
  - intros b o x L. pose proof (IM _ _ _ L) as H. unfold patch in H. rewrite (plain_place _ _ _ _ RL L) in H. exact H.
  - intros b o q w L. destruct (classic (plain w q)) as [PV|NP].
    + destruct (plain_real m _ b o q w PV IM L) as (z & W & F). exists z. split; [exact W|]. rewrite <- F. apply flat_ext. intros i I. replace (base b + o + i) with (base b + (o + i)) by lia. unfold patch.
      rewrite (whole_sv m b o q w i RL PV L I). reflexivity.
    + destruct (ri_saved _ _ _ _ RI _ _ _ _ L) as (z & W & F). exists z. split; [exact W|]. rewrite <- F. apply flat_ext. intros i I. replace (base b + o + i) with (base b + (o + i)) by lia. apply SM. exact (odd_sv m b o q w i NP L I).
Qed.

(** A word of a unit, as a value, and as it is in the machine *)
Lemma unit_word ch a zd : ch <> Mfloat32 -> ch <> Mfloat64 -> exists z, is_word base at_ (decode_mem base ch a zd) z /\
  forall q k, encode_val ch (decode_mem base ch a zd) = inj_value q (decode_mem base ch a zd) -> 0 <= k < Z.of_nat (size_quantity_nat q) ->
    (bits_of base (decode_mem base ch a zd) / 256 ^ k) mod 256 = (Int64.unsigned z / 256 ^ k) mod 256.
Proof.
  intros N1 N2. assert (LG: forall z q k, 0 <= k < Z.of_nat (size_quantity_nat q) -> (bits_of base (Vlong z) / 256 ^ k) mod 256 = (Int64.unsigned z / 256 ^ k) mod 256) by reflexivity.
  assert (WO: exists z, is_word base at_ (UrsaDecode.word base a zd) z /\ forall k, (bits_of base (UrsaDecode.word base a zd) / 256 ^ k) mod 256 = (Int64.unsigned z / 256 ^ k) mod 256).
  { destruct a as [b|]; cbn [UrsaDecode.word].
    - exists (Int64.repr (base b + Ptrofs.unsigned (Ptrofs.repr (zd - base b)))). split; [right; split; [exact CALC | reflexivity]|]. intros k. cbn [bits_of]. rewrite Int64.unsigned_repr_eq. reflexivity.
    - exists (Int64.repr zd). split; reflexivity. }
  assert (IN: forall n q k, encode_val ch (Vint n) = inj_value q (Vint n) -> 0 <= k < Z.of_nat (size_quantity_nat q) -> ch <> Many64 -> (bits_of base (Vint n) / 256 ^ k) mod 256 = (Int64.unsigned (sx n) / 256 ^ k) mod 256).
  { intros n q k E K N. assert (Q: q = Q32) by (destruct ch, q; try reflexivity; try congruence; cbn in E; try discriminate E). subst q. cbn [bits_of size_quantity_nat] in *. apply digit with 4; [cbn in K; lia|]. symmetry. apply sx_low. lia. }
  destruct ch; try congruence; cbn [decode_mem]; try (eexists; split; [reflexivity|]; intros q k E K; apply IN with q; auto; discriminate);
  destruct WO as (z & W & D); exists z; (split; [exact W | intros q k _ _; apply D]).
Qed.

(** One store of a unit, that touches no saved register *)
Theorem unit_store m m' a o r0 r1 v : realizes base m -> realizes base m' -> real_image m r0 -> cpu_sees base a o m m' -> image m' (patch (sv m) v r1) ->
  (forall x, sv m x = true -> r1 x = r0 x) ->
  (forall ch za zd, o = Some (ch, za, zd) -> ch <> Mfloat32 /\ ch <> Mfloat64 /\ forall i, 0 <= i < size_chunk ch -> sv m ((za + i) mod M64) = false) -> real_image m' r1.
Proof.
  intros RL RL' RI CS IM SM CL. destruct o as [[[ch za] zd]|]; cbn [cpu_sees] in CS; [|subst m'; eapply real_again; eauto].
  destruct CS as (bl & ofs & PE & VP & ST). destruct (CL _ _ _ eq_refl) as (NF1 & NF2 & C). destruct (unit_word ch a zd NF1 NF2) as (z & W & DG). set (w := decode_mem base ch a zd) in *.
  pose proof (real_store base at_ m r0 ch bl _ w m' z NF1 NF2 RL RI ST W) as RS. set (A := base bl + Ptrofs.unsigned ofs) in *. pose proof (size_chunk_pos ch) as SP.
  assert (ZA: forall i, 0 <= i < size_chunk ch -> sv m (A + i) = false).
  { intros i I. rewrite <- (C i I). f_equal. unfold penc in PE. subst za. fold A. rewrite Zplus_mod_idemp_l. symmetry. apply Z.mod_small.
    destruct (Mem.store_valid_access_3 _ _ _ _ _ _ ST) as [RP _]. assert (VP2: Mem.valid_pointer m bl (Ptrofs.unsigned ofs + i) = true) by (apply Mem.valid_pointer_nonempty_perm; eapply Mem.perm_implies; [apply RP; lia | constructor]).
    destruct RL as [RG _]. specialize (RG bl (Ptrofs.unsigned ofs + i)). rewrite VP2 in RG. specialize (RG eq_refl). unfold A. lia. }
  assert (OUT: forall b o n vl, 0 <= n -> (forall i, 0 <= i < n -> ~ (A <= base b + o + i < A + size_chunk ch)) -> Mem.loadbytes m' b o n = Some vl -> Mem.loadbytes m b o n = Some vl).
  { intros b o n vl N D L. rewrite <- L. symmetry. apply (Mem.loadbytes_store_other _ _ _ _ _ _ ST). destruct (eq_block b bl) as [->|]; [right | auto]. destruct (zle n 0); [auto|]. right.
    destruct (zle (o + n) (Ptrofs.unsigned ofs)) as [|G1]; [auto|]. destruct (zle (Ptrofs.unsigned ofs + size_chunk ch) o) as [|G2]; [auto|]. exfalso.
    apply (D (Z.max o (Ptrofs.unsigned ofs) - o)); unfold A; lia. }
  constructor.
  - intros b o x L. pose proof (IM _ _ _ L) as H. unfold patch in H. destruct (sv m (base b + o)) eqn:SV; [|exact H]. exfalso.
    assert (L0: Mem.loadbytes m b o 1 = Some [Byte x]).
    { apply OUT; [lia | | exact L]. intros i I R. assert (i = 0) as -> by lia. pose proof (ZA (base b + o - A) ltac:(lia)) as F. replace (A + (base b + o - A)) with (base b + o) in F by lia. congruence. }
    rewrite (plain_place _ _ _ _ RL L0) in SV. discriminate SV.
  - intros b o q w1 L. destruct (classic (plain w1 q)) as [PV|NP].
    { destruct (plain_real m' _ b o q w1 PV IM L) as (z1 & W1 & F). exists z1. split; [exact W1|]. rewrite <- F. apply flat_ext. intros i I. replace (base b + o + i) with (base b + (o + i)) by lia. unfold patch.
      replace (sv m (base b + (o + i))) with false; [reflexivity|]. symmetry. set (n := size_quantity_nat q) in *.
      destruct (classic (exists k, 0 <= k < Z.of_nat n /\ A <= base b + o + k < A + size_chunk ch)) as [(k & K & R)|NO].
      - (* the unit wrote all of it *)
        destruct (loadbytes_nth _ _ _ _ _ k L) as (mv & L1 & N); [lia|]. destruct (inj_nth _ _ _ _ _ N) as [-> K1]. fold n in L1, N, K1.
        pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ ST) as LS. destruct (loadbytes_nth _ _ _ _ _ (base b + (o + k) - A) LS) as (mv2 & L2 & N2); [lia|].
        destruct (one_place m' _ _ _ _ _ _ RL' L1 L2) as [E1 E2]; [unfold A; lia|]. subst bl. rewrite <- E2 in L2. rewrite L1 in L2. injection L2 as <-.
        destruct (encoded base at_ ch w z NF1 NF2 W) as [(k0 & x & E & _)|[(k0 & E)|(q0 & E & K0)]]; rewrite E in N2.
        + destruct (bytes_nth _ _ _ N2) as (c & EC & _). discriminate EC.
        + apply undef_nth in N2. discriminate N2.
        + destruct (inj_nth _ _ _ _ _ N2) as [EF K2]. injection EF as _ <- IX. fold n in IX, K2, K0. replace (base b + (o + i)) with (A + (base b + (o + i) - A)) by lia. apply ZA. lia.
      - assert (L0: Mem.loadbytes m b o (Z.of_nat n) = Some (inj_value q w1)) by (apply OUT; [lia | intros k K R; apply NO; exists k; auto | exact L]). exact (whole_sv m b o q w1 i RL PV L0 I). }
    destruct (ri_saved _ _ _ _ RS _ _ _ _ L) as (z1 & W1 & F). exists z1. split; [exact W1|]. rewrite <- F. apply flat_ext. intros i I. replace (base b + o + i) with (base b + (o + i)) by lia. set (n := size_quantity_nat q) in *.
    destruct (loadbytes_nth _ _ _ _ _ i L) as (mv & L1 & N); [lia|]. destruct (inj_nth _ _ _ _ _ N) as [-> K1]. fold n in L1, N, K1.
    unfold flat_write. destruct (zle A (base b + (o + i))); [destruct (zlt (base b + (o + i)) (A + size_chunk ch))|]; cbn [andb proj_sumbool].
    2-3: apply SM; apply sv_true; exists b, (o + i); do 3 eexists; (split; [apply OUT; [lia | intros j J; lia | exact L1] | split; [reflexivity | tauto]]).
    (* a byte that the unit wrote, of a value that is saved as a whole *)
    pose proof (IM _ _ _ L1) as H. unfold patch in H. pose proof (ZA (base b + (o + i) - A) ltac:(lia)) as S0. replace (A + (base b + (o + i) - A)) with (base b + (o + i)) in S0 by lia. rewrite S0 in H.
    assert (BL: b = bl /\ o + i = Ptrofs.unsigned ofs + (base b + (o + i) - A)).
    { pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ ST) as LS. destruct (loadbytes_nth _ _ _ _ _ (base b + (o + i) - A) LS) as (mv2 & L2 & _); [lia|].
      destruct (one_place m' _ _ _ _ _ _ RL' L1 L2) as [E1 E2]; [unfold A; lia|]. split; [exact E1 | exact E2]. }
    destruct BL as [-> OE]. set (j := base bl + (o + i) - A) in *. pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ ST) as LS. destruct (loadbytes_nth _ _ _ _ _ j LS) as (mv2 & L2 & N2); [lia|]. rewrite <- OE in L2. rewrite L1 in L2. injection L2 as <-.
    destruct (encoded base at_ ch w z NF1 NF2 W) as [(k & x & E & _)|[(k & E)|(q0 & E & K0)]]; rewrite E in N2.
    + destruct (bytes_nth _ _ _ N2) as (c & EC & _). discriminate EC.
    + apply undef_nth in N2. discriminate N2.
    + destruct (inj_nth _ _ _ _ _ N2) as [EF K2]. injection EF as -> -> IX. cbn [byte_ok] in H. destruct H as [H|H]; [exfalso; revert H; unfold w; destruct ch, a; discriminate|].
      rewrite H. rewrite <- (DG q0 j E ltac:(lia)). fold n. do 3 f_equal. fold n in IX, K2. lia.
Qed.
End VIEW.
