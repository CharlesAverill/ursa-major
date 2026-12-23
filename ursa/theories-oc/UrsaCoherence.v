(** * Ursa Major: one flat memory for the CPU and the units

    A unit of [-fhw-fast] that stops at a store leaves an address and a
    word in its registers, and its adapter writes the low bytes of the word
    there.  In the systems of the theorems this is a store into CompCert's
    memory ([UrsaLayer3.kanswer_store]).  Here is why: if the flat memory
    [pm] holds the CPU's memory before, then after the adapter's write,
    whose address and data are the registers' bits, it holds the CPU's
    memory after ([unit_store]).  So the CPU's later loads find in the
    flat memory what the unit wrote, and a unit's loads what the CPU wrote
    ([flat_load]): both directions, over one array of bytes. *)

Require Import Coqlib AST Integers Values Memory.
Require Import KIR RTLtoKIRproof UrsaCircuit UrsaLayer2 UrsaAdapter UrsaAdapterRef UrsaFlat.
Require HWFast.

Local Open Scope Z_scope.

Section COHERENCE.

Variable base: Values.block -> Z.

Lemma encodes_bits v z: encodes (penc base) v z -> v = Vundef \/ z = bits_of base v.
Proof. intros E. destruct v; cbn in *; auto. Qed.

(** The low bytes of a word that stands for [v] are the bytes of [v]. *)
Lemma word_bytes ch v z pm a:
  encodes (penc base) v z -> bytes_match base (encode_val ch v) (flat_write pm a (size_chunk ch) z) a.
Proof.
  intros E. destruct (encodes_bits _ _ E) as [-> | ->]; [|apply match_encode].
  assert (F: forall q n b0, bytes_match base (inj_value_rec n Vundef q) (flat_write pm a (size_chunk ch) z) b0) by (induction n as [|n IH]; intros b0; cbn; auto).
  destruct ch; cbn [encode_val]; first [apply match_undef | apply F].
Qed.

(** An address that may be used is not wrapped around. *)
Lemma address m b o z: realizes base m -> Mem.valid_pointer m b (Ptrofs.unsigned o) = true ->
  penc base b o z -> z = base b + Ptrofs.unsigned o.
Proof.
  intros REAL V P. unfold penc in P. rewrite P. apply Z.mod_small.
  assert (R: 0 < base b + Ptrofs.unsigned o < M64) by (apply (real_range _ _ REAL); rewrite V; reflexivity). lia.
Qed.

(** What the adapter does for a unit: [za] and [zd] are the bits in the
    unit's registers. *)
Theorem unit_store ch m va vd m' pm za zd:
  realizes base m -> image base m pm -> Mem.storev ch m va vd = Some m' ->
  encodes (penc base) va za -> encodes (penc base) vd zd ->
  image base m' (flat_write pm za (size_chunk ch) zd).
Proof.
  intros REAL IM ST EA ED. destruct va as [| | | | |b o]; try discriminate. cbn [Mem.storev encodes] in *.
  destruct (zle _ _) as [_|]; [|discriminate].
  assert (V: Mem.valid_pointer m b (Ptrofs.unsigned o) = true).
  { apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Writable; [|constructor].
    destruct (Mem.store_valid_access_3 _ _ _ _ _ _ ST) as [RP _]. apply RP. pose proof (size_chunk_pos ch). lia. }
  rewrite (address _ _ _ _ REAL V EA). apply Mem.store_storebytes in ST.
  eapply image_storebytes; [exact REAL | exact IM | exact ST | | apply word_bytes; exact ED].
  intros z OUT. rewrite encode_val_length, <- size_chunk_conv in OUT. unfold flat_write.
  destruct (zle (base b + Ptrofs.unsigned o) z); [|reflexivity]. destruct (zlt z (base b + Ptrofs.unsigned o + size_chunk ch)); [lia | reflexivity].
Qed.

(** What anyone who loads finds, the CPU or a unit: the bytes of the value
    that CompCert's memory has there. *)
Theorem flat_load ch m va v pm za:
  realizes base m -> image base m pm -> Mem.loadv ch m va = Some v -> encodes (penc base) va za ->
  encodes (penc base) v (load_val ch (mask 64 (flat_adapter base pm (HWFast.load_code ch) za 0))).
Proof.
  intros REAL IM L EA. destruct va as [| | | | |b o]; try discriminate.
  exact (ao_load _ _ _ (flat_adapter_ok base m pm REAL IM) ch b o v za L EA).
Qed.

End COHERENCE.
