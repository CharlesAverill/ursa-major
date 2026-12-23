(** * Ursa Major: the memory that the hardware reads

    The CPU's memory is CompCert's: blocks of bytes, where a stored
    pointer is kept as a pointer.  The hardware reads a flat array of
    bytes at addresses.  [image base m pm] says that the bytes [pm] hold
    the memory [m], with its blocks at the addresses [base]:
    - an adapter that reads [pm], and computes floating point as CompCert
      does, is right ([flat_adapter_ok]);
    - the bytes that the CPU writes keep [pm] an image of its memory
      ([image_store], [image_storebytes]), and so do the allocation and
      the release of blocks ([image_alloc], [image_free]).

    So what is assumed of the memory system is one thing: when the
    hardware loads, it reads the bytes that the CPU's stores have
    written.  A cache that is not coherent, a store that is still on its
    way, or an address that means something else to the hardware than to
    the CPU break it. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Memdata Globalenvs Op Registers RTL.
Require Import KIR RTLtoKIR RTLtoKIRproof HWFast UrsaCircuit UrsaLayer2 UrsaAdapter UrsaAdapterRef.
Require UrsaLayer3.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Section FLAT.

Variable base: Values.block -> Z.

(** ** The bytes of a memory *)

(** The byte [z] stands for [mv]: a byte is itself; the [n]th fragment of
    a pointer (from the top) is a byte of its address.  An undefined value
    can have any bytes. *)
Definition byte_ok (mv: memval) (z: Z) : Prop :=
  match mv with
  | Undef => True
  | Byte b => z = Byte.unsigned b
  | Fragment v q n => v = Vundef \/ z = (bits_of base v / 256 ^ (Z.of_nat (size_quantity_nat q) - 1 - Z.of_nat n)) mod 256
  end.

Definition image (m: mem) (pm: Z -> Z) : Prop :=
  forall b o mv, Mem.loadbytes m b o 1 = Some (mv :: nil) -> byte_ok mv (pm (base b + o)).

(** [n] bytes at address [a], the lowest first. *)
Fixpoint flat (pm: Z -> Z) (a: Z) (n: nat) : Z :=
  match n with O => 0 | S n => pm a + 256 * flat pm (a + 1) n end.

Fixpoint bytes_match (vl: list memval) (pm: Z -> Z) (a: Z) : Prop :=
  match vl with nil => True | mv :: vl => byte_ok mv (pm a) /\ bytes_match vl pm (a + 1) end.

Lemma image_bytes m pm b vl: image m pm -> forall o,
  Mem.loadbytes m b o (Z.of_nat (length vl)) = Some vl -> bytes_match vl pm (base b + o).
Proof.
  intros I. induction vl as [|mv vl IH]; intros o L; [exact Logic.I|].
  cbn [length] in L. rewrite Nat2Z.inj_succ in L.
  replace (Z.succ (Z.of_nat (length vl))) with (1 + Z.of_nat (length vl)) in L by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ L) as (l1 & l2 & L1 & L2 & E); [lia | lia |].
  pose proof (Mem.loadbytes_length _ _ _ _ _ L1) as N1. change (Z.to_nat 1) with 1%nat in N1.
  destruct l1 as [|mv' [|? ?]]; try discriminate. inversion E; subst. split.
  - exact (I _ _ _ L1).
  - replace (base b + o + 1) with (base b + (o + 1)) by lia. apply IH. exact L2.
Qed.

(** ** What the bytes of a value read as *)

Lemma flat_bytes pm vl: forall bl a,
  proj_bytes vl = Some bl -> bytes_match vl pm a -> flat pm a (length vl) = int_of_bytes bl.
Proof.
  induction vl as [|mv vl IH]; intros bl a PB M; cbn in PB.
  - inv PB. reflexivity.
  - destruct mv as [|x|]; try discriminate. destruct (proj_bytes vl) as [bl'|] eqn:P; [|discriminate]. inv PB.
    destruct M as [M1 M2]. cbn in M1. cbn [length flat int_of_bytes]. rewrite M1, (IH bl' _ eq_refl M2). lia.
Qed.

Lemma mod_mul x b c: 0 < b -> 0 < c -> x mod (b * c) = x mod b + b * ((x / b) mod c).
Proof. intros. rewrite !Z.mod_eq by lia. rewrite <- Z.div_div by lia. ring. Qed.

Lemma pow256_pos n: 0 <= n -> 0 < 256 ^ n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

Lemma flat_fragments pm v q n: v <> Vundef -> forall vl a,
  (n <= size_quantity_nat q)%nat -> check_value n v q vl = true -> bytes_match vl pm a ->
  length vl = n /\
  flat pm a n = (bits_of base v / 256 ^ (Z.of_nat (size_quantity_nat q) - Z.of_nat n)) mod 256 ^ Z.of_nat n.
Proof.
  intros NV. induction n as [|n IH]; intros vl a LE CK M.
  - destruct vl; [|discriminate]. split; [reflexivity|]. cbn. rewrite Z.mod_1_r. reflexivity.
  - cbn [check_value] in CK. destruct vl as [|mv vl]; [discriminate|]. destruct mv as [| |v' q' n']; try discriminate.
    apply andb_prop in CK. destruct CK as [CK C4]. apply andb_prop in CK. destruct CK as [CK C3].
    apply andb_prop in CK. destruct CK as [C1 C2].
    destruct (Val.eq v v'); [|discriminate]. destruct (quantity_eq q q'); [|discriminate].
    apply Nat.eqb_eq in C3. subst v' q' n'. destruct M as [M1 M2]. cbn in M1. destruct M1 as [M1|M1]; [contradiction|].
    destruct (IH vl (a + 1) ltac:(lia) C4 M2) as [LN F]. split; [cbn; congruence|].
    cbn [flat]. rewrite M1, F.
    set (s := Z.of_nat (size_quantity_nat q)) in *. set (x := bits_of base v) in *.
    assert (LS: Z.of_nat (S n) <= s) by (unfold s; lia).
    replace (s - 1 - Z.of_nat n) with (s - Z.of_nat (S n)) by lia.
    replace (s - Z.of_nat n) with ((s - Z.of_nat (S n)) + 1) by lia.
    rewrite Z.pow_add_r by lia. change (256 ^ 1) with 256.
    rewrite <- Z.div_div by (try apply Z.pow_nonzero; lia).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (pow256_pos (Z.of_nat n)). rewrite mod_mul by lia. reflexivity.
Qed.

Lemma bits_range v: 0 <= bits_of base v < 256 ^ 8.
Proof. change (256 ^ 8) with (2 ^ 64). apply UrsaLayer3.bits_of_range. Qed.

(** The bytes that decode to a value are its bits. *)
Lemma flat_value pm ch vl a:
  Z.of_nat (length vl) = size_chunk ch -> bytes_match vl pm a -> decode_val ch vl <> Vundef ->
  flat pm a (length vl) = bytes_bits base (size_chunk ch) vl.
Proof.
  intros LEN M D. unfold bytes_bits. destruct (proj_bytes vl) as [bl|] eqn:PB.
  - rewrite (flat_bytes _ _ _ _ PB M). reflexivity.
  - unfold decode_val in D. rewrite PB in D.
    assert (FR: forall q, size_chunk ch = Z.of_nat (size_quantity_nat q) -> proj_value q vl <> Vundef ->
              flat pm a (length vl) = bits_of base (proj_value q vl) mod 256 ^ size_chunk ch).
    { intros q SQ NU. unfold proj_value in *. destruct vl as [|mv vl']; [congruence|].
      destruct mv as [| |v q' n]; try congruence.
      destruct (check_value (size_quantity_nat q) v q (Fragment v q' n :: vl')) eqn:CK; [|congruence].
      destruct (flat_fragments pm v q (size_quantity_nat q) NU _ a (Nat.le_refl _) CK M) as [LN F].
      rewrite LN, F, Z.sub_diag, SQ. change (256 ^ 0) with 1. rewrite Z.div_1_r. reflexivity. }
    destruct ch; try congruence; cbn [size_chunk] in *; try (exfalso; apply D; reflexivity).
    + (* Mint64 *)
      change (if Archi.ptr64 then Val.load_result Mint64 (proj_value Q64 vl) else Vundef)
        with (Val.load_result Mint64 (proj_value Q64 vl)) in D.
      rewrite (FR Q64 eq_refl) by (intros E; rewrite E in D; apply D; reflexivity).
      apply Z.mod_small. apply bits_range.
    + (* Many32 *)
      rewrite (FR Q32 eq_refl) by (intros E; rewrite E in D; apply D; reflexivity).
      change (if zeq 4 4 then _ else _) with (bits_of base (Val.load_result Many32 (proj_value Q32 vl))).
      destruct (proj_value Q32 vl); cbn in D |- *; try congruence; apply Z.mod_small.
      * apply Int.unsigned_range.
      * apply Int.unsigned_range.
    + (* Many64 *)
      rewrite (FR Q64 eq_refl) by exact D.
      apply Z.mod_small. apply bits_range.
Qed.

(** ** The adapter on flat memory *)

Definition flat_adapter (pm: Z -> Z) (code za zb: Z) : Z :=
  if zlt code 256 then fpu_ref base code za zb else flat pm za (Z.to_nat (code - 256)).

Theorem flat_adapter_ok m pm: realizes base m -> image m pm -> adapter_ok base m (flat_adapter pm).
Proof.
  intros REAL IM. constructor.
  - intros ch b o v z L P. cbn [Mem.loadv] in L. destruct (zle _ _) as [_|]; [|discriminate].
    destruct (Val.eq v Vundef) as [->|NU]; [exact Logic.I|].
    unfold flat_adapter, load_code. pose proof (size_chunk_pos ch) as SZ.
    destruct (zlt (256 + size_chunk ch) 256); [lia|].
    replace (256 + size_chunk ch - 256) with (size_chunk ch) by lia.
    destruct (Mem.load_valid_access _ _ _ _ _ L) as [RP _].
    assert (AD: base b + Ptrofs.unsigned o = z).
    { assert (VP: Mem.valid_pointer m b (Ptrofs.unsigned o) = true).
      { apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [apply RP; lia | constructor]. }
      pose proof (real_range _ _ REAL b (Ptrofs.unsigned o)) as RG. rewrite VP in RG. specialize (RG eq_refl).
      unfold penc in P. rewrite Z.mod_small in P by lia. auto. }
    destruct (Mem.load_loadbytes _ _ _ _ _ L) as (vl & LB & E).
    assert (LN: Z.of_nat (length vl) = size_chunk ch).
    { rewrite (Mem.loadbytes_length _ _ _ _ _ LB). rewrite Z2Nat.id by lia. auto. }
    rewrite <- LN in LB. pose proof (image_bytes _ _ _ _ IM _ LB) as M. rewrite AD in M.
    replace (Z.to_nat (size_chunk ch)) with (length vl) by lia.
    rewrite (flat_value pm ch vl z LN M) by congruence.
    apply load_val_bits; auto.
  - intros op args code a b rs v za zb F EV A B.
    unfold flat_adapter. pose proof (fpu_code_small _ _ _ _ _ F). destruct (zlt code 256); [|lia].
    eapply fpu_ref_ok; eauto.
Qed.

(** ** The CPU's writes keep the image *)

(** [n] bytes of [x] written at [a]. *)
Definition flat_write (pm: Z -> Z) (a n x: Z) : Z -> Z :=
  fun z => if zle a z && zlt z (a + n) then (x / 256 ^ (z - a)) mod 256 else pm z.

Lemma match_nth pm vl: forall a k mv, bytes_match vl pm a -> nth_error vl k = Some mv -> byte_ok mv (pm (a + Z.of_nat k)).
Proof.
  induction vl as [|mv' vl IH]; intros a k mv M N; [destruct k; discriminate|].
  destruct M as [M1 M2]. destruct k as [|k].
  - inv N. rewrite Z.add_0_r. exact M1.
  - cbn in N. rewrite Nat2Z.inj_succ. replace (a + Z.succ (Z.of_nat k)) with ((a + 1) + Z.of_nat k) by lia.
    apply IH; auto.
Qed.

Lemma loadbytes_nth m b o n vl k:
  Mem.loadbytes m b o n = Some vl -> 0 <= k < n ->
  exists mv, Mem.loadbytes m b (o + k) 1 = Some (mv :: nil) /\ nth_error vl (Z.to_nat k) = Some mv.
Proof.
  intros L R. replace n with (k + (1 + (n - k - 1))) in L by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ L) as (l1 & l2 & L1 & L2 & E); [lia | lia |].
  destruct (Mem.loadbytes_split _ _ _ _ _ _ L2) as (l3 & l4 & L3 & L4 & E2); [lia | lia |].
  pose proof (Mem.loadbytes_length _ _ _ _ _ L1) as N1. pose proof (Mem.loadbytes_length _ _ _ _ _ L3) as N3.
  change (Z.to_nat 1) with 1%nat in N3. destruct l3 as [|mv [|? ?]]; try discriminate.
  exists mv. split; [exact L3|]. subst. rewrite nth_error_app2 by lia. rewrite N1, Nat.sub_diag. reflexivity.
Qed.

Theorem image_storebytes m b o vl m' pm pm':
  realizes base m -> image m pm -> Mem.storebytes m b o vl = Some m' ->
  (forall z, ~ (base b + o <= z < base b + o + Z.of_nat (length vl)) -> pm' z = pm z) ->
  bytes_match vl pm' (base b + o) ->
  image m' pm'.
Proof.
  intros REAL IM ST OUT IN b' o' mv L.
  destruct (eq_block b' b) as [->|NE].
  - destruct (zle o o'); [destruct (zlt o' (o + Z.of_nat (length vl)))|].
    + pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ ST) as SM.
      destruct (loadbytes_nth _ _ _ _ _ (o' - o) SM) as (mv' & L' & N); [lia|].
      replace (o + (o' - o)) with o' in L' by lia. rewrite L in L'. inv L'.
      pose proof (match_nth _ _ _ _ _ IN N) as B. rewrite Z2Nat.id in B by lia.
      replace (base b + o + (o' - o)) with (base b + o') in B by lia. exact B.
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST) in L by lia. rewrite OUT by lia. exact (IM _ _ _ L).
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST) in L by lia. rewrite OUT by lia. exact (IM _ _ _ L).
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST) in L by (auto; lia).
    rewrite OUT; [exact (IM _ _ _ L)|]. intros R.
    assert (V1: Mem.valid_pointer m b' o' = true).
    { apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Readable; [|constructor].
      apply (Mem.loadbytes_range_perm _ _ _ _ _ L). lia. }
    assert (V2: Mem.valid_pointer m b (base b' + o' - base b) = true).
    { apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Writable; [|constructor].
      apply (Mem.storebytes_range_perm _ _ _ _ _ ST). lia. }
    apply (real_disjoint _ _ REAL b' o' b _ NE V1 V2). lia.
Qed.

Lemma match_bytes_of_int pm n: forall x a,
  (forall k, 0 <= k < Z.of_nat n -> pm (a + k) = (x / 256 ^ k) mod 256) ->
  bytes_match (inj_bytes (bytes_of_int n x)) pm a.
Proof.
  induction n as [|n IH]; intros x a P; [exact Logic.I|]. cbn. split.
  - specialize (P 0 ltac:(lia)). rewrite Z.add_0_r in P. rewrite P. change (256 ^ 0) with 1. rewrite Z.div_1_r.
    rewrite Byte.unsigned_repr_eq. reflexivity.
  - apply IH. intros k K. replace (a + 1 + k) with (a + (k + 1)) by lia. rewrite P by lia.
    rewrite Z.pow_add_r by lia. change (256 ^ 1) with 256. rewrite (Z.mul_comm (256 ^ k)).
    rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia). reflexivity.
Qed.

Lemma match_inj_value pm v q n: forall a,
  (n <= size_quantity_nat q)%nat ->
  (forall k, 0 <= k < Z.of_nat n ->
     pm (a + k) = (bits_of base v / 256 ^ (Z.of_nat (size_quantity_nat q) - Z.of_nat n + k)) mod 256) ->
  bytes_match (inj_value_rec n v q) pm a.
Proof.
  induction n as [|n IH]; intros a LE P; [exact Logic.I|]. cbn [inj_value_rec bytes_match byte_ok]. split.
  - right. specialize (P 0 ltac:(lia)). rewrite Z.add_0_r in P. rewrite P. do 3 f_equal. lia.
  - apply IH; [lia|]. intros k K. replace (a + 1 + k) with (a + (k + 1)) by lia. rewrite P by lia. do 3 f_equal. lia.
Qed.

Lemma match_undef pm n: forall a, bytes_match (List.repeat Undef n) pm a.
Proof. induction n; intros a; cbn; auto. Qed.

(** The bytes of a value that is stored. *)
Lemma match_encode pm a ch v:
  bytes_match (encode_val ch v) (flat_write pm a (size_chunk ch) (bits_of base v)) a.
Proof.
  assert (W: forall k, 0 <= k < size_chunk ch ->
            flat_write pm a (size_chunk ch) (bits_of base v) (a + k) = (bits_of base v / 256 ^ k) mod 256).
  { intros k K. unfold flat_write. destruct (zle a (a + k)); [|lia]. destruct (zlt (a + k) (a + size_chunk ch)); [|lia].
    cbn. replace (a + k - a) with k by lia. reflexivity. }
  assert (I: forall n, Z.of_nat n = size_chunk ch ->
            bytes_match (inj_bytes (bytes_of_int n (bits_of base v))) (flat_write pm a (size_chunk ch) (bits_of base v)) a).
  { intros n N. apply match_bytes_of_int. intros k K. apply W. lia. }
  assert (F: forall q, Z.of_nat (size_quantity_nat q) = size_chunk ch ->
            bytes_match (inj_value q v) (flat_write pm a (size_chunk ch) (bits_of base v)) a).
  { intros q Q. apply match_inj_value; [lia|]. intros k K. rewrite Z.sub_diag, Z.add_0_l. apply W. lia. }
  destruct v, ch; cbn [encode_val];
    first [ apply match_undef
          | apply (I 1%nat eq_refl) | apply (I 2%nat eq_refl) | apply (I 4%nat eq_refl) | apply (I 8%nat eq_refl)
          | apply (F Q32 eq_refl) | apply (F Q64 eq_refl) ].
Qed.

(** A store writes the low bytes of the value. *)
Theorem image_store m ch b o v m' pm:
  realizes base m -> image m pm -> Mem.store ch m b o v = Some m' ->
  image m' (flat_write pm (base b + o) (size_chunk ch) (bits_of base v)).
Proof.
  intros REAL IM ST. apply Mem.store_storebytes in ST.
  eapply image_storebytes; [exact REAL | exact IM | exact ST | | apply match_encode].
  intros z OUT. rewrite encode_val_length, <- size_chunk_conv in OUT. unfold flat_write.
  destruct (zle (base b + o) z); [|reflexivity]. destruct (zlt z (base b + o + size_chunk ch)); [lia | reflexivity].
Qed.

Theorem image_alloc m lo hi m' b pm: image m pm -> Mem.alloc m lo hi = (m', b) -> image m' pm.
Proof.
  intros IM AL b' o mv L. destruct (eq_block b' b) as [->|NE].
  - rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ AL _ _ _ mv L) by (left; reflexivity). exact Logic.I.
  - apply (IM b' o). rewrite <- (Mem.loadbytes_alloc_unchanged _ _ _ _ _ AL); auto.
    assert (P: Mem.perm m' b' o Cur Readable) by (apply (Mem.loadbytes_range_perm _ _ _ _ _ L); lia).
    eapply Mem.perm_valid_block. eapply Mem.perm_alloc_4; eauto.
Qed.

Theorem image_free m b lo hi m' pm: image m pm -> Mem.free m b lo hi = Some m' -> image m' pm.
Proof.
  intros IM FR b' o mv L. apply (IM b' o). eapply Mem.loadbytes_free_2; eauto.
Qed.

End FLAT.
