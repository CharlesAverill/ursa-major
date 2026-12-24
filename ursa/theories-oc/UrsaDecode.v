(** * Ursa Major: from the bits on the bus to the values of the assembly

    A register of a unit holds 64 bits.  The registers of CompCert's
    assembly semantics hold values: an integer of one size, a float, or a
    pointer, which is a block and an offset.  [decode] is the value that a
    read gives the CPU.  It is a function of
    - the bits,
    - the function that the CPU calls to read them (its type),
    - for a 64-bit read only, a _provenance_ ([prov]): [None] if the word is
      a number, and [Some b] if it is an address that comes from block [b].

    [decode_correct]: it gives every value that the bits encode, for one
    provenance.  So the provenance is all that the bits lack, and an
    integer of 32 bits or a float needs none ([decode_number]).

    The provenance itself is not free.  An address of a block's byte
    belongs to that block only ([points_unique]), and so does the address
    one past the end ([ends_unique]).  So a word is one of three things: a
    number, the pointer to the byte that is there, or the pointer to the end
    of the block that ends there ([word_cases]); or it is a pointer that
    points to nothing (freed, or out of bounds), which the program can't
    dereference, but may still compute with. *)

Require Import Coqlib AST Integers Floats Values Memory.
Require Import KIR RTLtoKIR RTLtoKIRproof HWStub UrsaCircuit UrsaDevice.

Local Open Scope Z_scope.

Definition prov : Type := option block.

(** The part of a value that its bits don't show. *)
Definition prov_of (v: val) : prov := match v with Vptr b _ => Some b | _ => None end.

Section DECODE.

Variable base: block -> Z.
Notation enc := (encodes (penc base)).

Definition word (a: prov) (z: Z) : val :=
  match a with
  | None => Vlong (Int64.repr z)
  | Some b => Vptr b (Ptrofs.repr (z - base b))
  end.

Definition decode (k: mmio_kind) (a: prov) (z: Z) : val :=
  match k with
  | MK_i32 => Vint (Int.repr z)
  | MK_i64 => word a z
  | MK_f32 => Vsingle (Float32.of_bits (Int.repr z))
  | MK_f64 => Vfloat (Float.of_bits (Int64.repr z))
  end.

(** Only a 64-bit integer read uses the provenance. *)
Theorem decode_number k a1 a2 z: k <> MK_i64 -> decode k a1 z = decode k a2 z.
Proof. destruct k; auto. congruence. Qed.

Lemma penc_ofs b o z: penc base b o z -> Ptrofs.repr (z - base b) = o.
Proof.
  unfold penc. intros ->. rewrite <- (Ptrofs.repr_unsigned o) at 2. apply Ptrofs.eqm_samerepr.
  change (Ptrofs.eqm ((base b + Ptrofs.unsigned o) mod Ptrofs.modulus - base b) (Ptrofs.unsigned o)).
  replace (Ptrofs.unsigned o) with (base b + Ptrofs.unsigned o - base b) at 2 by lia.
  apply Ptrofs.eqm_sub; [|apply Ptrofs.eqm_refl]. apply Ptrofs.eqm_sym. apply Zbits.eqmod_mod. apply Ptrofs.modulus_pos.
Qed.

Lemma word_encodes a z: 0 <= z < M64 -> enc (word a z) z.
Proof.
  intros R. destruct a as [b|]; cbn [word encodes].
  - unfold penc. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with M64.
    rewrite Zplus_mod_idemp_r. replace (base b + (z - base b)) with z by lia. symmetry. apply Z.mod_small. exact R.
  - symmetry. apply Int64.unsigned_repr. unfold Int64.max_unsigned. change Int64.modulus with M64. lia.
Qed.

(** What the CPU gets is right about the bits. *)
Theorem decode_encodes k a z: 0 <= z < (match k with MK_i32 | MK_f32 => Int.modulus | _ => M64 end) -> enc (decode k a z) z.
Proof.
  intros R. destruct k; cbn [decode].
  - cbn. symmetry. apply Int.unsigned_repr. unfold Int.max_unsigned. lia.
  - apply word_encodes. exact R.
  - cbn. rewrite Float32.to_of_bits. symmetry. apply Int.unsigned_repr. unfold Int.max_unsigned. lia.
  - cbn. rewrite Float.to_of_bits. symmetry. apply Int64.unsigned_repr. unfold Int64.max_unsigned. change Int64.modulus with M64. lia.
Qed.

(** The provenance adds to the bits and never changes them: whatever it is,
    the value stands for the bits on the port, or for the low 32 of them if
    the type has 32. *)
Theorem same_bits k a z: 0 <= z < M64 -> enc (decode k a z) (match k with MK_i32 | MK_f32 => z mod Int.modulus | _ => z end).
Proof.
  intros R. destruct k; [| exact (decode_encodes MK_i64 a z R) | | exact (decode_encodes MK_f64 a z R)]; cbn [decode encodes].
  - rewrite Int.unsigned_repr_eq. reflexivity.
  - rewrite Float32.to_of_bits, Int.unsigned_repr_eq. reflexivity.
Qed.

(** And any value of the type of the read that the bits encode is the
    decoder's, for its own provenance. *)
Theorem decode_correct k v z:
  Val.has_type v (proj_xtype (xtype_of_kind k)) -> enc v z -> Val.lessdef v (decode k (prov_of v) z).
Proof.
  intros T E. destruct v; [constructor | | | | |]; destruct k; try contradiction; try discriminate; cbn in E; cbn [decode word prov_of].
  - rewrite E, Int.repr_unsigned. constructor.
  - rewrite E, Int64.repr_unsigned. constructor.
  - rewrite E, Int64.repr_unsigned, Float.of_to_bits. constructor.
  - rewrite E, Int.repr_unsigned, Float32.of_to_bits. constructor.
  - rewrite (penc_ofs _ _ _ E). constructor.
Qed.

(** ** The provenance of an address *)

(** Block [b] has a byte at address [z], or ends there. *)
Definition points (m: mem) (z: Z) (b: block) : Prop := Mem.valid_pointer m b (z - base b) = true.
Definition ends (m: mem) (z: Z) (b: block) : Prop := Mem.valid_pointer m b (z - base b - 1) = true.

Theorem points_unique m z b1 b2: realizes base m -> points m z b1 -> points m z b2 -> b1 = b2.
Proof.
  intros R P1 P2. destruct (eq_block b1 b2) as [|NE]; [assumption|]. exfalso.
  apply (real_disjoint _ _ R b1 (z - base b1) b2 (z - base b2) NE P1 P2). lia.
Qed.

Theorem ends_unique m z b1 b2: realizes base m -> ends m z b1 -> ends m z b2 -> b1 = b2.
Proof.
  intros R P1 P2. destruct (eq_block b1 b2) as [|NE]; [assumption|]. exfalso.
  apply (real_disjoint _ _ R b1 (z - base b1 - 1) b2 (z - base b2 - 1) NE P1 P2). lia.
Qed.

(** A pointer that the program can use is at the address in its bits. *)
Lemma weak_points m b o z:
  realizes base m -> penc base b o z -> Mem.weak_valid_pointer m b (Ptrofs.unsigned o) = true ->
  (Mem.valid_pointer m b (Ptrofs.unsigned o) = true -> points m z b) /\
  (Mem.valid_pointer m b (Ptrofs.unsigned o - 1) = true -> ends m z b) /\ Ptrofs.unsigned o = z - base b.
Proof.
  intros R E V. pose proof (real_range _ _ R b (Ptrofs.unsigned o) V) as RG.
  assert (Z: Ptrofs.unsigned o = z - base b) by (unfold penc in E; rewrite Z.mod_small in E by lia; lia).
  unfold points, ends. rewrite <- Z. auto.
Qed.

(** What a 64-bit word can be, in memory [m]. *)
Theorem word_cases m v z:
  realizes base m -> enc v z -> Val.has_type v Tlong ->
  v = Vundef \/
  v = word None z \/
  (exists b, v = word (Some b) z /\ points m z b /\ forall b', points m z b' -> b' = b) \/
  (exists b, v = word (Some b) z /\ ends m z b /\ forall b', ends m z b' -> b' = b) \/
  (exists b o, v = Vptr b o /\ v = word (Some b) z /\ Mem.weak_valid_pointer m b (Ptrofs.unsigned o) = false).
Proof.
  intros R E T. pose proof (decode_correct MK_i64 v z T E) as D. destruct v; try contradiction; [auto | |]; inv D; cbn [prov_of] in *.
  - right. left. reflexivity.
  - right. right. rename b into bl. set (o := Ptrofs.repr (z - base bl)) in *.
    assert (X0: Vptr bl o = word (Some bl) z) by reflexivity.
    destruct (Mem.weak_valid_pointer m bl (Ptrofs.unsigned o)) eqn:W; [|right; right; exists bl, o; auto].
    destruct (weak_points m bl o z R E W) as (P & Q & _).
    unfold Mem.weak_valid_pointer in W. apply orb_true_iff in W. destruct W as [W|W].
    + left. exists bl. split; [exact X0|]. split; [exact (P W)|]. intros b' P'. exact (points_unique m z b' bl R P' (P W)).
    + right. left. exists bl. split; [exact X0|]. split; [exact (Q W)|]. intros b' P'. exact (ends_unique m z b' bl R P' (Q W)).
Qed.

End DECODE.
