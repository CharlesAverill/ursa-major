(** * The Kôika register file of a hardware unit

    For a KIR design: its Kôika registers (the four control registers,
    then one per pseudo-register of [kd_regs]), their widths, the converted
    rule and one clock cycle of it ([kcyc]), bus reads and writes, the
    reset state, and the relation [krel] between a KIR state and a Kôika
    register file, preserved by cycles ([krel_cycle]), bus writes and
    reset. *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Coqlib.
From compcert.ursa Require Import KIR KIRwf KIRopt UrsaUnit.
From compcert.ursa Require Import UrsaBits KIRtoKoika.
Import ListNotations.
Local Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(** * The Kôika register file of a design *)

Fixpoint pos_of (p: positive) (l: list positive) : option nat :=
  match l with
  | nil => None
  | q :: l' => if Pos.eqb p q then Some O else option_map S (pos_of p l')
  end.

Lemma pos_of_nth p l k: pos_of p l = Some k -> nth_error l k = Some p.
Proof.
  revert k; induction l as [|q l IH]; intros k; cbn; [discriminate|].
  destruct (Pos.eqb_spec p q) as [->|]; intros E.
  - inv E. reflexivity.
  - destruct (pos_of p l) as [k'|] eqn:P; inv E. cbn. auto.
Qed.

Lemma pos_of_some p l: existsb (Pos.eqb p) l = true -> exists k, pos_of p l = Some k /\ (k < List.length l)%nat.
Proof.
  induction l as [|q l IH]; cbn; [discriminate|].
  destruct (Pos.eqb_spec p q) as [->|]; intros E.
  - exists O. split; [reflexivity|lia].
  - destruct (IH E) as (k & -> & L). exists (S k). split; [reflexivity|]. cbn. lia.
Qed.

Section DESIGN.
Local Open Scope nat_scope.

Variable d: kdesign.

Definition kn : nat := 4 + List.length (kd_regs d).

Definition kpos (r: kreg) : nat :=
  match r with
  | KRcmd => 0 | KRstatus => 1 | KRpc => 2 | KRret => 3
  | KRpseudo p => match pos_of p (kd_regs d) with Some k => 4 + k | None => kn end
  | KRext _ _ _ => kn
  end.

Definition kmap (r: kreg) : option (index kn) := index_of_nat kn (kpos r).

Definition krw (i: index kn) : nat :=
  match index_to_nat i with
  | 0 | 1 => ctl_width
  | 2 => kd_pc_width d
  | _ => data_width
  end.

Lemma kmap_pos r i: kmap r = Some i -> index_to_nat i = kpos r.
Proof. apply index_to_nat_of_nat. Qed.

Lemma kmap_rw r i: kmap r = Some i -> krw i = kreg_width d r.
Proof.
  intros M. unfold krw. rewrite (kmap_pos _ _ M).
  destruct r; cbn; auto. destruct (pos_of r (kd_regs d)); reflexivity.
Qed.

Lemma kmap_inj r1 r2 i: kmap r1 = Some i -> kmap r2 = Some i -> r1 = r2.
Proof.
  intros M1 M2. pose proof (kmap_pos _ _ M1) as P1. pose proof (kmap_pos _ _ M2) as P2.
  pose proof (index_to_nat_bounded i) as B.
  rewrite P1 in P2. rewrite P1 in B. clear P1 M1 M2.
  destruct r1 as [| | | |p1|], r2 as [| | | |p2|]; cbn in *; unfold kn in *; try lia;
  try destruct (pos_of p1 (kd_regs d)) as [k1|] eqn:E1; try destruct (pos_of p2 (kd_regs d)) as [k2|] eqn:E2; try lia.
  all: try reflexivity.
  apply pos_of_nth in E1. apply pos_of_nth in E2. assert (k1 = k2) by lia. subst. congruence.
Qed.

Lemma kmap_mapped r: kd_mapped d r = true -> kmap r <> None.
Proof.
  intros MP. unfold kmap.
  assert (L: (kpos r < kn)%nat).
  { destruct r; cbn; unfold kn; try lia; try discriminate.
    destruct (pos_of_some _ _ MP) as (k & -> & L). lia. }
  destruct (index_of_nat_bounded L) as [i ->]. discriminate.
Qed.

Definition kenv := Environments.env_t (REnv kn) (R kn krw).

(** The circuit: the design's rule with 64-bit products built from
    32-bit multipliers and its requests gated (KIRopt), converted to
    Kôika. *)
Definition krule := conva kn kmap krw (orule (kreg_width d) (kd_rule d)).

(** One clock cycle of the converted rule (the register file is unchanged
    if the conversion failed, which the compiler excludes). *)
Definition kcyc (xt: Z -> Z -> Z -> Z) (e: kenv) : kenv :=
  match krule with
  | Some b => interp_cycle (sigma xt) (krules kn krw b) ksched e
  | None => e
  end.

Definition krel (st: kstate) (e: kenv) : Prop :=
  forall r i, kmap r = Some i -> bz (getenv (REnv kn) e i) = st r.

(** The state [st], where the adapter's answers are [xt]. *)
Definition with_ext (xt: Z -> Z -> Z -> Z) (st: kstate) : kstate :=
  fun r => match r with KRext f a b => xt f a b | _ => st r end.

Theorem krel_cycle xt st st' e:
  kd_wf d = true -> kcycle (kreg_width d) (kd_rule d) st = Some st' ->
  (forall f a b, st (KRext f a b) = xt f a b) ->
  krel st e -> krel st' (kcyc xt e).
Proof.
  intros WF K XT REL. unfold kcyc.
  pose proof (orule_wf _ _ _ WF) as WF'.
  rewrite <- (orule_kcycle _ _ _ _ WF) in K.
  destruct (conva_wf kn kmap krw (kreg_width d) kmap_rw (kd_mapped d) kmap_mapped _ WF') as [b B].
  unfold krule. rewrite B. intros r i M.
  eapply cycle_ok; eauto. apply kmap_rw. apply kmap_inj.
Qed.

(** The register a bus index names, as in [UrsaUnit.kread]/[kwrite]. *)
Local Open Scope Z_scope.
Definition kreg_of_idx (idx: Z) : option kreg :=
  if Z.eq_dec idx 0 then Some KRcmd
  else if Z.eq_dec idx 1 then Some KRstatus
  else if Z.eq_dec idx 2 then Some KRpc
  else if Z.eq_dec idx 3 then Some KRret
  else if Z_lt_dec 16 idx then Some (KRpseudo (Z.to_pos (idx - 16)))
  else None.

Definition kreg_of_widx (idx: Z) : option kreg :=
  match kreg_of_idx idx with
  | Some KRstatus | Some KRret => None
  | o => o
  end.

Definition kget (e: kenv) (idx: Z) : option Z :=
  match kreg_of_idx idx with
  | Some r => match kmap r with Some i => Some (bz (getenv (REnv kn) e i)) | None => None end
  | None => None
  end.

Definition kbits (i: index kn) (z: Z) : bits (krw i) :=
  Bits.of_N (krw i) (Z.to_N (z mod 2 ^ Z.of_nat (krw i))).

Definition kput (e: kenv) (idx: Z) (z: Z) : kenv :=
  match kreg_of_widx idx with
  | Some r => match kmap r with Some i => putenv (REnv kn) e i (kbits i z) | None => e end
  | None => e
  end.

Lemma bz_kbits i z: bz (kbits i z) = z mod 2 ^ Z.of_nat (krw i).
Proof.
  unfold kbits. rewrite bz_of_N, Z2N.id. apply Z.mod_mod. apply Z.pow_nonzero; lia.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma kread_idx st idx:
  kread st idx = match kreg_of_idx idx with Some r => st r | None => 0 end.
Proof.
  unfold kread, kreg_of_idx. cbn [kreg_index].
  repeat match goal with |- context [Coqlib.zeq ?a ?b] => destruct (Coqlib.zeq a b) end;
  repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end;
  repeat match goal with |- context [Coqlib.zlt ?a ?b] => destruct (Coqlib.zlt a b) end;
  repeat match goal with |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b) end;
  subst; try lia; reflexivity.
Qed.

Lemma kwrite_idx W st idx z:
  kwrite W st idx z =
  match kreg_of_widx idx with Some r => kset st r (mask (W r) z) | None => st end.
Proof.
  unfold kwrite, kreg_of_widx, kreg_of_idx. cbn [kreg_index].
  repeat match goal with |- context [Coqlib.zeq ?a ?b] => destruct (Coqlib.zeq a b) end;
  repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end;
  repeat match goal with |- context [Coqlib.zlt ?a ?b] => destruct (Coqlib.zlt a b) end;
  repeat match goal with |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b) end;
  subst; try lia; reflexivity.
Qed.

Lemma krel_get st e idx z: krel st e -> kget e idx = Some z -> z = kread st idx.
Proof.
  intros REL G. rewrite kread_idx. unfold kget in G.
  destruct (kreg_of_idx idx) as [r|]; [|discriminate].
  destruct (kmap r) as [i|] eqn:M; inv G. auto.
Qed.

Lemma kget_ctl st e r: krel st e -> kd_mapped d r = true ->
  kreg_of_idx (kreg_index r) = Some r -> kget e (kreg_index r) = Some (st r).
Proof.
  intros REL MP K. unfold kget. rewrite K.
  destruct (kmap r) as [i|] eqn:M; [|elim (kmap_mapped r); auto].
  f_equal. auto.
Qed.

Lemma krel_put st e idx z: krel st e -> krel (kwrite (kreg_width d) st idx z) (kput e idx z).
Proof.
  intros REL r i M. rewrite kwrite_idx. unfold kput.
  destruct (kreg_of_widx idx) as [r'|]; [|auto].
  destruct (kmap r') as [i'|] eqn:M'.
  - unfold kset. destruct (Nat.eq_dec (index_to_nat i') (index_to_nat i)) as [EQ|NE'].
    + apply index_to_nat_injective in EQ. subst i'.
      rewrite get_put_eq. assert (r' = r) by (eapply kmap_inj; eauto). subst r'.
      destruct (kreg_eq r r); [|congruence].
      rewrite bz_kbits, (kmap_rw _ _ M). unfold mask. rewrite two_power_nat_equiv. reflexivity.
    + assert (NE: i' <> i) by (intros ->; auto).
      rewrite get_put_neq by auto. destruct (kreg_eq r r') as [->|]; [congruence|]. auto.
  - unfold kset. destruct (kreg_eq r r') as [->|]; [congruence|]. auto.
Qed.

(** An encoding of any in-range KIR state. *)
Local Open Scope nat_scope.
Definition kreg_at (i: index kn) : kreg :=
  match index_to_nat i with
  | 0 => KRcmd | 1 => KRstatus | 2 => KRpc | 3 => KRret
  | S (S (S (S k))) => KRpseudo (nth k (kd_regs d) xH)
  end.

Lemma kmap_ext f a b: kmap (KRext f a b) = None.
Proof.
  destruct (kmap (KRext f a b)) as [i|] eqn:M; auto. exfalso.
  pose proof (kmap_pos _ _ M) as E. pose proof (index_to_nat_bounded i) as B. rewrite E in B.
  exact (Nat.lt_irrefl _ B).
Qed.

Lemma kreg_at_map r i: kmap r = Some i -> kreg_at i = r.
Proof.
  intros M. unfold kreg_at. rewrite (kmap_pos _ _ M).
  destruct r; cbn; auto.
  2: { rewrite kmap_ext in M. discriminate. }
  destruct (pos_of r (kd_regs d)) as [k|] eqn:P.
  - apply pos_of_nth in P. f_equal. apply nth_error_nth; auto.
  - exfalso. pose proof (index_to_nat_bounded i). rewrite (kmap_pos _ _ M) in H. cbn in H. rewrite P in H. lia.
Qed.

Definition kenc (st: kstate) : kenv :=
  create (REnv kn) (fun i => kbits i (st (kreg_at i))).

Local Open Scope Z_scope.
Lemma krel_kenc st:
  (forall r, 0 <= st r < 2 ^ Z.of_nat (kreg_width d r)) -> krel st (kenc st).
Proof.
  intros RNG r i M. unfold kenc. rewrite getenv_create, bz_kbits, (kreg_at_map _ _ M), (kmap_rw _ _ M).
  apply Z.mod_small. auto.
Qed.

Definition kreset : kenv := kenc kinit.

Lemma krel_reset: (1 <= kd_pc_width d)%nat -> krel kinit kreset.
Proof.
  intros P. apply krel_kenc. intros r.
  assert (2 ^ 0 < 2 ^ Z.of_nat (kd_pc_width d)) by (apply Z.pow_lt_mono_r; lia).
  destruct r; cbn [kinit kreg_width]; (split; [lia|]); try (apply Z.pow_pos_nonneg; lia).
  change (2 ^ 0) with 1 in H. exact H.
Qed.

End DESIGN.
