(** * Ursa Major: an adapter that is always right

    [UrsaAdapter.adapter_ok] says what the circuits of [-fhw-fast] need
    from the memory and the floating-point unit that answer them.  Here is
    an adapter that satisfies it in every realized memory
    ([adapter_ref_ok]), so the assumption is not empty:
    - a load looks up its address among the placed blocks and answers the
      bytes there, whatever their type: a request only has a size;
    - a floating-point operation computes on the bits what CompCert
      computes on floats. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Memdata Globalenvs Op Registers RTL.
Require Import KIR RTLtoKIR RTLtoKIRproof HWFast UrsaCircuit UrsaLayer2 UrsaAdapter.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Section REF.

Variable base: Values.block -> Z.

(** ** Loads *)

(** The bits of [n] bytes of memory. *)
Definition bytes_bits (n: Z) (vl: list memval) : Z :=
  match proj_bytes vl with
  | Some bl => decode_int bl
  | None =>
      if zeq n 4 then bits_of base (Val.load_result Many32 (proj_value Q32 vl))
      else if zeq n 8 then bits_of base (proj_value Q64 vl)
      else 0
  end.

(** The offset in block [b] of the address [z]. *)
Definition off (b: Values.block) (z: Z) : Z := (z - base b) mod M64.

Definition holds (m: mem) (n z: Z) (b: Values.block) : bool :=
  if Mem.range_perm_dec m b (off b z) (off b z + n) Cur Readable then true else false.

Definition load_ref (m: mem) (n z: Z) : Z :=
  match List.find (holds m n z) (Mem.sup_list (Mem.support m)) with
  | Some b => match Mem.loadbytes m b (off b z) n with Some vl => bytes_bits n vl | None => 0 end
  | None => 0
  end.

(** In a realized memory, an address is in one block. *)
Lemma find_block m n b o z:
  realizes base m -> 0 < n -> penc base b o z ->
  Mem.range_perm m b (Ptrofs.unsigned o) (Ptrofs.unsigned o + n) Cur Readable ->
  List.find (holds m n z) (Mem.sup_list (Mem.support m)) = Some b /\ off b z = Ptrofs.unsigned o.
Proof.
  intros REAL N P RP.
  assert (VP: forall b' o', Mem.range_perm m b' o' (o' + n) Cur Readable -> Mem.valid_pointer m b' o' = true).
  { intros b' o' R'. apply Mem.valid_pointer_nonempty_perm.
    eapply Mem.perm_implies; [apply R'; lia | constructor]. }
  assert (AD: base b + Ptrofs.unsigned o = z).
  { pose proof (real_range _ _ REAL b (Ptrofs.unsigned o)) as RG. rewrite (VP _ _ RP) in RG. specialize (RG eq_refl).
    unfold penc in P. rewrite Z.mod_small in P by lia. auto. }
  assert (OFF: off b z = Ptrofs.unsigned o).
  { unfold off. rewrite <- AD. replace (base b + Ptrofs.unsigned o - base b) with (Ptrofs.unsigned o) by lia.
    apply Z.mod_small. exact (Ptrofs.unsigned_range o). }
  split; auto.
  assert (IN: In b (Mem.sup_list (Mem.support m))).
  { apply Mem.sup_list_in. eapply Mem.perm_valid_block. apply (RP (Ptrofs.unsigned o)). lia. }
  assert (HB: holds m n z b = true).
  { unfold holds. rewrite OFF. destruct Mem.range_perm_dec; auto. }
  destruct (List.find (holds m n z) _) as [b'|] eqn:F.
  2: { rewrite (List.find_none _ _ F b IN) in HB. discriminate. }
  apply List.find_some in F. destruct F as [_ HB']. unfold holds in HB'.
  destruct Mem.range_perm_dec as [RP'|]; [|discriminate].
  destruct (eq_block b' b) as [->|NE]; auto. exfalso.
  apply (real_disjoint _ _ REAL b' (off b' z) b (Ptrofs.unsigned o) NE (VP _ _ RP') (VP _ _ RP)).
  pose proof (real_range _ _ REAL b' (off b' z)) as RG. rewrite (VP _ _ RP') in RG. specialize (RG eq_refl).
  pose proof (real_range _ _ REAL b (Ptrofs.unsigned o)) as RG2. rewrite (VP _ _ RP) in RG2. specialize (RG2 eq_refl).
  rewrite AD in *. unfold off in *.
  assert (E: (base b' + (z - base b') mod M64) mod M64 = z mod M64).
  { rewrite Zplus_mod_idemp_r. f_equal. lia. }
  rewrite (Z.mod_small (base b' + _)) in E by lia. rewrite (Z.mod_small z) in E by lia. exact E.
Qed.

(** The bytes, extended as the chunk says, encode the value. *)
Lemma load_val_bits ch vl v:
  Z.of_nat (length vl) = size_chunk ch -> decode_val ch vl = v ->
  encodes (penc base) v (load_val ch (mask 64 (bytes_bits (size_chunk ch) vl))).
Proof.
  intros LEN <-. unfold decode_val, bytes_bits.
  destruct (proj_bytes vl) as [bl|] eqn:PB.
  - assert (R: 0 <= decode_int bl < two_p (8 * size_chunk ch)).
    { rewrite <- LEN, <- (length_proj_bytes _ _ PB). unfold decode_int.
      rewrite <- (rev_if_be_length bl), Z.mul_comm. apply int_of_bytes_range. }
    assert (R64: 0 <= decode_int bl < Int64.modulus).
    { change Int64.modulus with (two_p 64). split; [lia|].
      eapply Z.lt_le_trans; [apply R|]. apply two_p_monotone. destruct ch; cbn; lia. }
    assert (R32: size_chunk ch <= 4 -> 0 <= decode_int bl <= Int.max_unsigned).
    { intros LE. change Int.max_unsigned with (two_p 32 - 1).
      assert (two_p (8 * size_chunk ch) <= two_p 32) by (apply two_p_monotone; destruct ch; cbn in *; lia). lia. }
    set (x := decode_int bl) in *.
    assert (M: mask 64 x = x) by (apply mask_small; exact R64). rewrite M.
    unfold load_val.
    destruct ch; cbn [load_ext size_chunk] in *; try exact I.
    all: cbn [eval_kexpr snd].
    (* sign extensions *)
    2, 4: unfold z64; cbn [eval_kexpr eval_unop snd Z.of_nat]; rewrite Z.shiftr_0_r;
          rewrite <- (Int.unsigned_repr x) by (apply R32; lia);
          cbn [encodes]; rewrite ?Int.repr_unsigned;
          first [rewrite (sext32 8%nat) by lia | rewrite (sext32 16%nat) by lia]; rewrite mask64_int; reflexivity.
    + (* Mbool *)
      assert (X: Int.unsigned (Int.zero_ext 8 (Int.repr x)) = x).
      { rewrite Int.zero_ext_mod by (cbn; lia). rewrite Int.unsigned_repr by (apply R32; lia).
        apply Z.mod_small. exact R. }
      unfold Val.norm_bool. destruct (Val.is_bool _); [exact (eq_sym X) | exact I].
    + cbn [encodes]. rewrite Int.zero_ext_mod by (cbn; lia).
      rewrite Int.unsigned_repr by (apply R32; lia).
      symmetry. apply Z.mod_small. exact R.
    + cbn [encodes]. rewrite Int.zero_ext_mod by (cbn; lia).
      rewrite Int.unsigned_repr by (apply R32; lia).
      symmetry. apply Z.mod_small. exact R.
    + cbn [encodes]. symmetry. apply Int.unsigned_repr. apply R32; lia.
    + cbn [encodes]. symmetry. apply Int64.unsigned_repr. change Int64.max_unsigned with (Int64.modulus - 1). lia.
    + cbn [encodes]. rewrite Float32.to_of_bits. symmetry. apply Int.unsigned_repr. apply R32; lia.
    + cbn [encodes]. rewrite Float.to_of_bits. symmetry. apply Int64.unsigned_repr. change Int64.max_unsigned with (Int64.modulus - 1). lia.
  - unfold load_val. destruct ch; cbn [load_ext size_chunk eval_kexpr snd]; try exact I.
    + (* Mint64 *)
      change (if zeq 8 4 then _ else _) with (bits_of base (proj_value Q64 vl)).
      destruct (proj_value Q64 vl); try exact I; apply enc_mask; apply bits_of_enc.
    + change (if zeq 4 4 then _ else _) with (bits_of base (Val.load_result Many32 (proj_value Q32 vl))).
      apply enc_mask; apply bits_of_enc.
    + change (if zeq 8 4 then _ else _) with (bits_of base (proj_value Q64 vl)).
      apply enc_mask; apply bits_of_enc.
Qed.

(** ** Floating point *)

Definition cmp_of (n: Z) : comparison :=
  match n with 0 => Ceq | 1 => Cne | 2 => Clt | 3 => Cle | 4 => Cgt | _ => Cge end.

(** The operation of a code ([HWArch.fpu_op]). *)
Definition fpu_decode (code: Z) : operation :=
  match code with
  | 1 => Oaddf | 2 => Osubf | 3 => Omulf | 4 => Odivf
  | 5 => Oaddfs | 6 => Osubfs | 7 => Omulfs | 8 => Odivfs
  | 9 => Osingleoffloat | 10 => Ofloatofsingle
  | 11 => Ointoffloat | 12 => Ofloatofint | 13 => Ointofsingle | 14 => Osingleofint
  | 15 => Olongoffloat | 16 => Ofloatoflong | 17 => Olongofsingle | 18 => Osingleoflong
  | 19 => Onegf | 20 => Oabsf | 21 => Onegfs | 22 => Oabsfs | 23 => Omaxf | 24 => Ominf
  | _ => if zlt code 40 then Ocmp (Ccompf (cmp_of (code - 32)))
         else if zlt code 48 then Ocmp (Cnotcompf (cmp_of (code - 40)))
         else if zlt code 56 then Ocmp (Ccompfs (cmp_of (code - 48)))
         else Ocmp (Cnotcompfs (cmp_of (code - 56)))
  end.

(** The value of a type that some bits stand for. *)
Definition val_of (t: typ) (z: Z) : val :=
  match t with
  | Tint => Vint (Int.repr z)
  | Tlong => Vlong (Int64.repr z)
  | Tfloat => Vfloat (Float.of_bits (Int64.repr z))
  | Tsingle => Vsingle (Float32.of_bits (Int.repr z))
  | _ => Vundef
  end.

Lemma val_of_float f: val_of Tfloat (Int64.unsigned (Float.to_bits f)) = Vfloat f.
Proof. unfold val_of. rewrite Int64.repr_unsigned, Float.of_to_bits. auto. Qed.
Lemma val_of_single f: val_of Tsingle (Int.unsigned (Float32.to_bits f)) = Vsingle f.
Proof. unfold val_of. rewrite Int.repr_unsigned, Float32.of_to_bits. auto. Qed.
Lemma val_of_int n: val_of Tint (Int.unsigned n) = Vint n.
Proof. unfold val_of. rewrite Int.repr_unsigned. auto. Qed.
Lemma val_of_long n: val_of Tlong (Int64.unsigned n) = Vlong n.
Proof. unfold val_of. rewrite Int64.repr_unsigned. auto. Qed.

Definition fpu_ref (code za zb: Z) : Z :=
  let op := fpu_decode code in
  let args := match fst (type_of_operation op) with
              | t :: nil => val_of t za :: nil
              | t1 :: t2 :: nil => val_of t1 za :: val_of t2 zb :: nil
              | _ => nil
              end in
  match eval_operation empty_ge Vundef op args Mem.empty with
  | Some v => bits_of base v
  | None => 0
  end.

Lemma fpu_ref_ok op args code a b rs m v za zb:
  fpu_op op args = Some (code, a, b) ->
  eval_operation empty_ge Vundef op rs##args m = Some v ->
  encodes (penc base) rs#a za -> encodes (penc base) rs#b zb ->
  encodes (penc base) v (mask 64 (fpu_ref code za zb)).
Proof.
  intros F EV A B.
  assert (FIN: forall w, encodes (penc base) w (mask 64 (bits_of base w))) by (intros; apply enc_mask; apply bits_of_enc).
  destruct op; try discriminate; cbn [fpu_op] in F;
    try (match type of F with match ?c with _ => _ end = _ => destruct c end; try discriminate);
    (destruct args as [|x [|y [|t args]]]; try discriminate);
    try (match type of F with context [cmp_code ?c] => destruct c end);
    injection F; clear F; intros; subst;
    cbn [map] in EV;
    unfold fpu_ref; cbn -[eval_operation Mem.empty bits_of val_of Z.modulo];
    (destruct (rs#a); try (cbn in EV; discriminate); try (cbn in EV; injection EV; intros <-; exact I));
    try (destruct (rs#b); try (cbn in EV; injection EV; intros <-; exact I));
    cbn [encodes] in A, B; subst;
    rewrite ?val_of_float, ?val_of_single, ?val_of_int, ?val_of_long;
    match goal with |- context [eval_operation ?g ?s ?o ?l Mem.empty] =>
      change (eval_operation g s o l Mem.empty) with (eval_operation empty_ge s o l m) end;
    rewrite EV; apply FIN.
Qed.

(** ** The adapter *)

Definition adapter_ref (m: mem) (code za zb: Z) : Z :=
  if zlt code 256 then fpu_ref code za zb else load_ref m (code - 256) za.

Lemma fpu_code_small op args code a b: fpu_op op args = Some (code, a, b) -> code < 256.
Proof.
  intros F. destruct op; try discriminate; cbn [fpu_op] in F;
    try (match type of F with match ?c with _ => _ end = _ => destruct c end; try discriminate);
    (destruct args as [|x [|y [|t args]]]; try discriminate);
    try (match type of F with context [cmp_code ?c] => destruct c end);
    injection F; intros; subst; cbn; lia.
Qed.

Theorem adapter_ref_ok m: realizes base m -> adapter_ok base m (adapter_ref m).
Proof.
  intros REAL. constructor.
  - intros ch b o v z L P. cbn [Mem.loadv] in L.
    unfold adapter_ref, load_code. pose proof (size_chunk_pos ch) as SZ.
    destruct (zlt (256 + size_chunk ch) 256); [lia|].
    replace (256 + size_chunk ch - 256) with (size_chunk ch) by lia.
    destruct (zle _ _) as [_|]; [|discriminate].
    destruct (Mem.load_valid_access _ _ _ _ _ L) as [RP _].
    destruct (find_block m (size_chunk ch) b o z REAL ltac:(lia) P RP) as [F OFF].
    unfold load_ref. rewrite F, OFF.
    destruct (Mem.load_loadbytes _ _ _ _ _ L) as (vl & LB & ->). rewrite LB.
    apply load_val_bits; auto. rewrite (Mem.loadbytes_length _ _ _ _ _ LB). rewrite Z2Nat.id by lia. auto.
  - intros op args code a b rs v za zb F EV A B.
    unfold adapter_ref. pose proof (fpu_code_small _ _ _ _ _ F). destruct (zlt code 256); [|lia].
    eapply fpu_ref_ok; eauto.
Qed.

End REF.
