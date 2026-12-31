(** A checker for the assembler and the linker: if it says yes for the words of a binary and the addresses of the instructions, the program is laid out as run_ok asks. *)
From Stdlib Require Import ZArith Lia Zmod Bits List.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Asm.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth.
Require riscv.Spec.Decode.
Require Import RVP.Words RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest RVP.Equal RVP.Program.
Import ListNotations.

Definition instr_dec: forall a b: D.Instruction, {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.

Section CHECK.
Variable sp: sup.
Variable ge: Genv.t fundef unit.
Variable base: Values.block -> Z.
(** each function, with the address of each of its instructions and of its end *)
Variable funcs: list (Values.block * (function * list Z)).
(** the words of the binary, by address *)
Variable words: Z -> option Z.

Fixpoint lookup (b: Values.block) (l: list (Values.block * (function * list Z))) : option (function * list Z) := match l with
  | nil => None | (b', x) :: l => if eq_block b b' then Some x else lookup b l end.
Definition is_code (b: Values.block) : bool := match lookup b funcs with Some _ => true | None => false end.
Definition at_ (b: Values.block) (o: ptrofs) : int64 := match lookup b funcs with
  | Some (_, l) => Int64.repr (nth (Z.to_nat (Ptrofs.unsigned o)) l 0) | None => Int64.repr (base b + Ptrofs.unsigned o) end.
Definition prog (w: word) : option Z := words (Zmod.unsigned w).

Lemma at_data b o : is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Proof. unfold is_code, at_. destruct (lookup b funcs) as [[? ?]|]; [discriminate | reflexivity]. Qed.

(** The word at [a] is there, and it decodes to [j] *)
Definition word_at (a: Z) : option D.Instruction := match words (a mod 2^64) with Some z => if (0 <=? z) && (z <? 2^32) then Some (D.decode D.RV64IM z) else None | None => None end.
Definition is_at (a: Z) (j: D.Instruction) : bool := match word_at a with Some j' => if instr_dec j' j then true else false | None => false end.
Definition here (fb: Values.block) (o: ptrofs) : Z := Int64.unsigned (at_ fb o).
Definition next_ (fb: Values.block) (o: ptrofs) (n: Z) : bool := Int64.eq (at_ fb (Ptrofs.add o Ptrofs.one)) (Int64.add (at_ fb o) (Int64.repr n)).
Definition far (x y: int64) : Z := Int64.signed (Int64.sub y x).

Lemma word_at_ok (w: word) a j : L w = Int64.repr a -> word_at a = Some j -> exists z, prog w = Some z /\ 0 <= z < 2^32 /\ D.decode D.RV64IM z = j.
Proof.
  intros E H. unfold word_at in H. assert (U: Zmod.unsigned w = a mod 2^64) by (rewrite <- L_unsigned, E, Int64.unsigned_repr_eq; reflexivity).
  unfold prog. rewrite U. destruct (words _) as [z|]; [|discriminate H]. destruct (_ && _) eqn:B; [|discriminate H]. injection H as <-. apply andb_prop in B. destruct B as [B1 B2]. apply Z.leb_le in B1. apply Z.ltb_lt in B2. exists z. auto.
Qed.
Lemma is_at_ok (w: word) a j : L w = Int64.repr a -> is_at a j = true -> exists z, prog w = Some z /\ 0 <= z < 2^32 /\ D.decode D.RV64IM z = j.
Proof. intros E H. unfold is_at in H. destruct (word_at a) as [j'|] eqn:W; [|discriminate H]. destruct (instr_dec j' j) as [<-|]; [|discriminate H]. exact (word_at_ok w a j' E W). Qed.
Definition the (x: int64) : word := Zmod.of_Z (2^64) (Int64.unsigned x).
Lemma the_L x : L (the x) = x. Proof. unfold the. rewrite L_of_Z. apply Int64.repr_unsigned. Qed.
Lemma the_add x k : L (Zmod.add (the x) (Zmod.of_Z (2^64) k)) = Int64.repr (Int64.unsigned x + k).
Proof. rewrite L_add, the_L, L_of_Z. rewrite <- (Int64.repr_unsigned x) at 1. unfold Int64.add. apply Int64.eqm_samerepr. apply Int64.eqm_add; [rewrite Int64.repr_unsigned; apply Int64.eqm_refl | apply Int64.eqm_sym, Int64.eqm_unsigned_repr]. Qed.
Lemma far_ok x y : Int64.add x (Int64.repr (far x y)) = y.
Proof. unfold far. rewrite Int64.repr_signed, Int64.sub_add_opp, Int64.add_commut, Int64.add_assoc, (Int64.add_commut (Int64.neg x)), Int64.add_neg_zero. apply Int64.add_zero. Qed.

Definition word_ok (fb: Values.block) (o: ptrofs) (j: D.Instruction) : bool := is_at (here fb o) j && next_ fb o 4.
Lemma word_ok_ok fb o j : word_ok fb o j = true -> laid_word at_ prog fb o j.
Proof.
  intros H. apply andb_prop in H. destruct H as [H N]. destruct (is_at_ok (the (at_ fb o)) _ _ ltac:(rewrite the_L; symmetry; apply Int64.repr_unsigned) H) as (z & P & B & E).
  exists (the (at_ fb o)), z. split; [apply the_L|]. split; [exact P|]. split; [exact B|]. split; [exact E|]. apply Int64.same_if_eq. exact N.
Qed.

(** all addresses are multiples of 4 *)
Definition fours : bool := forallb (fun x => forallb (fun a => (0 <=? a) && (a <? 2^64) && (a mod 4 =? 0)) (snd (snd x))) funcs.
Lemma fours_ok : fours = true -> forall b o, is_code b = true -> Int64.unsigned (at_ b o) mod 4 = 0.
Proof.
  intros F b o C. unfold is_code, at_ in *. destruct (lookup b funcs) as [[f l]|] eqn:E; [|discriminate C].
  assert (I: In (b, (f, l)) funcs) by (clear -E; induction funcs as [ | p0 t IH]; [discriminate E|]; destruct p0 as [b' x]; cbn in E; destruct (eq_block b b') as [->|]; [injection E as ->; left; reflexivity | right; auto]).
  unfold fours in F. rewrite forallb_forall in F. specialize (F _ I). cbn in F. rewrite forallb_forall in F.
  destruct (nth_in_or_default (Z.to_nat (Ptrofs.unsigned o)) l 0) as [J | -> ]; [|reflexivity]. specialize (F _ J). apply andb_prop in F. destruct F as [F F3]. apply andb_prop in F. destruct F as [F1 F2]. apply Z.leb_le in F1. apply Z.ltb_lt in F2. apply Z.eqb_eq in F3.
  rewrite Int64.unsigned_repr_eq. rewrite (Z.mod_small _ Int64.modulus) by exact (conj F1 F2). exact F3.
Qed.

(** *** One instruction *)
Definition plain_ok (f: function) (fb: Values.block) (o: ptrofs) (i: instruction) : bool :=
  match target i with
  | None => match trans_any i 0 with Some j => word_ok fb o j | None => false end
  | Some l => match label_pos l 0 (fn_code f) with
    | Some pos => match trans_any i (far (at_ fb o) (at_ fb (Ptrofs.repr pos))) with Some j => word_ok fb o j && is_code fb | None => false end
    | None => false end end.
Definition call_ok_ (fb: Values.block) (o: ptrofs) (i: instruction) : bool := match called i with
  | None => match trans_call i 0 with Some j => word_ok fb o j | None => false end
  | Some id => match Genv.find_symbol ge id with
    | Some b => is_code b && match trans_call i (far (at_ fb o) (at_ b Ptrofs.zero)) with Some j => word_ok fb o j | None => false end
    | None => false end end.
Definition frame_ok_ (fb: Values.block) (o: ptrofs) (sz: Z) (pos: ptrofs) : bool :=
  is_at (here fb o) (D.IInstruction (D.Addi (code X30) (code X2) 0)) && is_at (here fb o + 4) (D.IInstruction (D.Addi (code X2) (code X2) (- sz))) &&
  is_at (here fb o + 4 + 4) (D.I64Instruction (D.Sd (code X2) (code X30) (Ptrofs.signed pos))) && next_ fb o 12.
Definition as_auipc (j: option D.Instruction) : option (Z * Z) := match j with Some (D.IInstruction (D.Auipc r hi)) => Some (r, hi) | _ => None end.
Definition as_addi (j: option D.Instruction) : option (Z * Z * Z) := match j with Some (D.IInstruction (D.Addi r r1 low)) => Some (r, r1, low) | _ => None end.
Definition as_ld (j: option D.Instruction) : option (Z * Z * Z) := match j with Some (D.I64Instruction (D.Ld r r1 low)) => Some (r, r1, low) | _ => None end.
Lemma as_auipc_ok j r hi : as_auipc j = Some (r, hi) -> j = Some (D.IInstruction (D.Auipc r hi)).
Proof. destruct j as [[i| | | | | | | | |]|]; try discriminate. destruct i; try discriminate. cbn. congruence. Qed.
Lemma as_addi_ok j r r1 low : as_addi j = Some (r, r1, low) -> j = Some (D.IInstruction (D.Addi r r1 low)).
Proof. destruct j as [[i| | | | | | | | |]|]; try discriminate. destruct i; try discriminate. cbn. congruence. Qed.
Lemma as_ld_ok j r r1 low : as_ld j = Some (r, r1, low) -> j = Some (D.I64Instruction (D.Ld r r1 low)).
Proof. destruct j as [[ | | | |i| | | | |]|]; try discriminate. destruct i; try discriminate. cbn. congruence. Qed.
Definition symbol_ok_ (fb: Values.block) (o: ptrofs) (rd: ireg) (id: ident) (ofs: ptrofs) : bool :=
  match as_auipc (word_at (here fb o)), as_addi (word_at (here fb o + 4)) with
  | Some (r, hi), Some (r1, r2, low) => (r =? code rd) && (r1 =? code rd) && (r2 =? code rd) && next_ fb o 8 &&
      match Genv.find_symbol ge id with Some b => Int64.eq (Int64.add (Int64.add (at_ fb o) (Int64.repr hi)) (Int64.repr low)) (at_ b ofs) | None => true end
  | _, _ => false end.
Definition const_ok_ (fb: Values.block) (o: ptrofs) (rd: ireg) (n: int64) : bool :=
  match as_auipc (word_at (here fb o)), as_ld (word_at (here fb o + 4)) with
  | Some (r, hi), Some (r1, r2, low) => (r =? code rd) && (r1 =? code rd) && (r2 =? code rd) && next_ fb o 8 &&
      (let c := Int64.unsigned (Int64.add (Int64.add (at_ fb o) (Int64.repr hi)) (Int64.repr low)) in
       match words (c mod 2^64), words ((c + 4) mod 2^64) with Some x, Some y => Int64.eq (Int64.repr (Z.lor x (Z.shiftl y 32))) n | _, _ => false end)
  | _, _ => false end.
(** from the linker's table *)
Definition got_ok_ (fb: Values.block) (o: ptrofs) (rd: ireg) (id: ident) (ofs: ptrofs) : bool :=
  match Genv.find_symbol ge id with Some b => const_ok_ fb o rd (at_ b ofs) | None => false end.
Definition equal_ok_ (fb: Values.block) (o: ptrofs) (d: ireg) (a b: ireg0) (e: bool) : bool :=
  (match b with X0 => word_ok fb o (last_ d (code0 a) e) | _ => false end) ||
  (is_at (here fb o) (D.IInstruction (D.Xor (code d) (code0 a) (code0 b))) && is_at (here fb o + 4) (last_ d (code d) e) && next_ fb o 8).

Definition check_instr (f: function) (fb: Values.block) (o: ptrofs) (i: instruction) : bool := match i with
  | Pallocframe sz pos => frame_ok_ fb o sz pos
  | Pfreeframe sz pos => word_ok fb o (D.I64Instruction (D.Ld (code X2) (code X2) (Ptrofs.signed pos))) || word_ok fb o (D.IInstruction (D.Addi (code X2) (code X2) sz))
  | Plabel _ | Pcfi_rel_offset _ | Pcvtw2l _ => Int64.eq (at_ fb (Ptrofs.add o Ptrofs.one)) (at_ fb o)
  | Ploadsymbol rd id ofs => symbol_ok_ fb o rd id ofs || got_ok_ fb o rd id ofs
  | Ploadli rd n => const_ok_ fb o rd n
  | Pluil rd n => word_ok fb o (D.IInstruction (D.Lui (code rd) (Int64.signed (Int64.sign_ext 32 (Int64.shl n (Int64.repr 12))))))
  | Pcvtl2w rd r => word_ok fb o (D.I64Instruction (D.Addiw (code rd) (code0 r) 0))
  | Pjal_s _ _ | Pjal_r _ _ | Pj_s _ _ | Pj_r _ _ => call_ok_ fb o i
  | Pseqw d a b | Pseql d a b => equal_ok_ fb o d a b true | Psnew d a b | Psnel d a b => equal_ok_ fb o d a b false
  | _ => plain_ok f fb o i end.

Hypothesis FOURS: fours = true.
Ltac split_and := repeat match goal with H: _ && _ = true |- _ => apply andb_prop in H; destruct H end.
Lemma here_L fb o : L (the (at_ fb o)) = Int64.repr (here fb o). Proof. rewrite the_L. symmetry. apply Int64.repr_unsigned. Qed.

Lemma plain_ok_ok f fb o i : plain_ok f fb o i = true -> laid at_ prog f fb (Ptrofs.unsigned o) i.
Proof.
  intros H. unfold plain_ok in H. unfold laid. rewrite Ptrofs.repr_unsigned. destruct (target i) as [l|] eqn:T.
  - destruct (label_pos l 0 (fn_code f)) as [pos|] eqn:P; [|discriminate H]. destruct (trans_any i _) as [j|] eqn:TA; [|discriminate H]. split_and.
    destruct (word_ok_ok _ _ _ H) as (w & z & LW & PZ & B & DE & N). exists (far (at_ fb o) (at_ fb (Ptrofs.repr pos))), j, z, w. repeat (split; [assumption|]).
    intros l0 pos0 E P0. injection E as <-. rewrite P in P0. injection P0 as <-. split; [apply far_ok | apply fours_ok; assumption].
  - destruct (trans_any i 0) as [j|] eqn:TA; [|discriminate H]. destruct (word_ok_ok _ _ _ H) as (w & z & LW & PZ & B & DE & N). exists 0, j, z, w. repeat (split; [assumption|]). intros l0 pos0 E. discriminate E.
Qed.

Lemma call_ok_ok fb o i : call_ok_ fb o i = true -> laid_call is_code at_ prog sp ge fb o i.
Proof.
  intros H. unfold call_ok_ in H. unfold laid_call. destruct (called i) as [id|] eqn:C.
  - destruct (Genv.find_symbol ge id) as [b|] eqn:FS; [|discriminate H]. split_and. destruct (trans_call i _) as [j|] eqn:T; [|discriminate]. eexists; exists j. split; [exact T|]. split; [apply word_ok_ok; assumption|].
    intros id0 E. injection E as <-. exists b. unfold Genv.symbol_address. rewrite FS. split; [reflexivity|]. split; [assumption | apply far_ok].
  - destruct (trans_call i 0) as [j|] eqn:T; [|discriminate H]. exists 0, j. split; [exact T|]. split; [apply word_ok_ok; exact H|]. intros id0 E. discriminate E.
Qed.

Lemma next_ok fb o n : next_ fb o n = true -> at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr n).
Proof. apply Int64.same_if_eq. Qed.
Lemma here4 fb o : L (Zmod.add (the (at_ fb o)) 4) = Int64.repr (here fb o + 4). Proof. exact (the_add (at_ fb o) 4). Qed.
Lemma here8 fb o : L (Zmod.add (Zmod.add (the (at_ fb o)) 4) 4) = Int64.repr (here fb o + 4 + 4).
Proof. rewrite L_add, here4. change (L 4) with (Int64.repr 4). unfold Int64.add. apply Int64.eqm_samerepr. apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.

Lemma frame_ok_ok fb o sz pos : frame_ok_ fb o sz pos = true -> laid_frame at_ prog fb o sz pos.
Proof.
  intros H. unfold frame_ok_ in H. split_and.
  match goal with A: is_at (here fb o) _ = true, B: is_at (here fb o + 4) _ = true, C: is_at (here fb o + 4 + 4) _ = true, N: next_ _ _ _ = true |- _ =>
    destruct (is_at_ok _ _ _ (here_L fb o) A) as (z1 & P1 & B1 & D1); destruct (is_at_ok _ _ _ (here4 fb o) B) as (z2 & P2 & B2 & D2); destruct (is_at_ok _ _ _ (here8 fb o) C) as (z3 & P3 & B3 & D3); apply next_ok in N end.
  exists (the (at_ fb o)), z1, z2, z3. split; [apply the_L|]. auto 12.
Qed.

Lemma equal_ok_ok fb o d a b e : equal_ok_ fb o d a b e = true -> laid_equal at_ prog fb o d a b e.
Proof.
  intros H. unfold equal_ok_ in H. apply orb_prop in H. destruct H as [H|H].
  - left. destruct b; [|discriminate H]. split; [reflexivity | apply word_ok_ok; exact H].
  - right. split_and. match goal with A: is_at (here fb o) _ = true, B: is_at (here fb o + 4) _ = true, N: next_ _ _ _ = true |- _ =>
      destruct (is_at_ok _ _ _ (here_L fb o) A) as (z1 & P1 & B1 & D1); destruct (is_at_ok _ _ _ (here4 fb o) B) as (z2 & P2 & B2 & D2); apply next_ok in N end.
    exists (the (at_ fb o)), z1, z2. split; [apply the_L|]. auto 12.
Qed.

Lemma symbol_ok_ok fb o rd id ofs : symbol_ok_ fb o rd id ofs = true -> laid_symbol at_ prog ge fb o rd id ofs.
Proof.
  intros H. unfold symbol_ok_ in H. destruct (as_auipc _) as [[r hi]|] eqn:W1; [|discriminate H]. destruct (as_addi _) as [[[r1 r2] low]|] eqn:W2; [|discriminate H]. split_and.
  repeat match goal with E: (_ =? _) = true |- _ => apply Z.eqb_eq in E; subst end. apply as_auipc_ok in W1. apply as_addi_ok in W2. match goal with N: next_ _ _ _ = true |- _ => apply next_ok in N end.
  destruct (word_at_ok _ _ _ (here_L fb o) W1) as (z1 & P1 & B1 & D1). destruct (word_at_ok _ _ _ (here4 fb o) W2) as (z2 & P2 & B2 & D2).
  exists (the (at_ fb o)), z1, z2, hi, low. split; [apply the_L|]. repeat (split; [assumption|]). intros b q SA. unfold Genv.symbol_address in SA.
  match goal with K: match Genv.find_symbol _ _ with _ => _ end = true |- _ => destruct (Genv.find_symbol ge id); [injection SA as -> ->; apply Int64.same_if_eq; exact K | discriminate SA] end.
Qed.

Lemma const_ok_ok fb o rd n : const_ok_ fb o rd n = true -> laid_const at_ prog fb o rd n.
Proof.
  intros H. unfold const_ok_ in H. destruct (as_auipc _) as [[r hi]|] eqn:W1; [|discriminate H]. destruct (as_ld _) as [[[r1 r2] low]|] eqn:W2; [|discriminate H]. cbv zeta in H. split_and.
  repeat match goal with E: (_ =? _) = true |- _ => apply Z.eqb_eq in E; subst end. apply as_auipc_ok in W1. apply as_ld_ok in W2. match goal with N: next_ _ _ _ = true |- _ => apply next_ok in N end.
  destruct (word_at_ok _ _ _ (here_L fb o) W1) as (z1 & P1 & B1 & D1). destruct (word_at_ok _ _ _ (here4 fb o) W2) as (z2 & P2 & B2 & D2).
  set (c := Int64.add (Int64.add (at_ fb o) (Int64.repr hi)) (Int64.repr low)) in *.
  assert (U1: Zmod.unsigned (the c) = Int64.unsigned c mod 2^64) by (rewrite <- L_unsigned, the_L; symmetry; apply Z.mod_small; exact (Int64.unsigned_range c)).
  assert (U2: Zmod.unsigned (Zmod.add (the c) 4) = (Int64.unsigned c + 4) mod 2^64) by (rewrite <- L_unsigned; rewrite (the_add c 4); apply Int64.unsigned_repr_eq).
  match goal with K: match words _ with _ => _ end = true |- _ => destruct (words (Int64.unsigned c mod _)) as [x|] eqn:X1; [|discriminate K]; destruct (words ((Int64.unsigned c + 4) mod _)) as [y|] eqn:X2; [|discriminate K]; apply Int64.same_if_eq in K end.
  exists (the (at_ fb o)), z1, z2, hi, low, (the c), x, y. split; [apply the_L|]. repeat (split; [assumption|]). split; [apply the_L|].
  split; [unfold prog; rewrite U1; exact X1|]. split; [unfold prog; rewrite U2; exact X2 | assumption].
Qed.
Lemma got_ok_ok fb o rd id ofs : got_ok_ fb o rd id ofs = true -> laid_got at_ prog ge fb o rd id ofs.
Proof.
  unfold got_ok_. destruct (Genv.find_symbol ge id) as [b|] eqn:FS; [|discriminate]. intros H. exists (at_ b ofs). split; [exact (const_ok_ok _ _ _ _ H)|]. unfold Genv.symbol_address. rewrite FS. intros b1 q E. injection E as <- <-. reflexivity.
Qed.

Theorem check_instr_ok f fb o i : check_instr f fb o i = true -> laid_instr is_code at_ prog sp ge f fb o i.
Proof.
  intros H. destruct i; cbn [check_instr laid_instr] in *;
  first [ exact (plain_ok_ok _ _ _ _ H) | exact (word_ok_ok _ _ _ H) | exact (call_ok_ok _ _ _ H) | exact (frame_ok_ok _ _ _ _ H) | exact (equal_ok_ok _ _ _ _ _ _ H)
        | apply orb_prop in H; destruct H as [H|H]; [left; exact (symbol_ok_ok _ _ _ _ _ H) | right; exact (got_ok_ok _ _ _ _ _ H)] | exact (const_ok_ok _ _ _ _ H) | apply Int64.same_if_eq; exact H
        | apply orb_prop in H; destruct H as [H|H]; [left | right]; exact (word_ok_ok _ _ _ H) ].
Qed.

(** *** The whole program *)
Fixpoint check_code (f: function) (fb: Values.block) (o: Z) (c: Asm.code) : bool := match c with nil => true | i :: c => check_instr f fb (Ptrofs.repr o) i && check_code f fb (o + 1) c end.
Definition check_all : bool := forallb (fun x => check_code (fst (snd x)) (fst x) 0 (fn_code (fst (snd x)))) funcs.

Lemma check_code_ok f fb : forall c k, 0 <= k -> check_code f fb k c = true -> forall o i, k <= Ptrofs.unsigned o -> find_instr (Ptrofs.unsigned o - k) c = Some i -> check_instr f fb o i = true.
Proof.
  induction c as [|i0 c IH]; intros k K C o i O F; [discriminate F|]. cbn [check_code] in C. apply andb_prop in C. destruct C as [C1 C2]. cbn [find_instr] in F. destruct (zeq _ 0) as [Z0|N].
  - injection F as <-. replace o with (Ptrofs.repr k); [exact C1|]. replace k with (Ptrofs.unsigned o) by lia. apply Ptrofs.repr_unsigned.
  - apply (IH (k + 1)); [lia | exact C2 | | replace (Ptrofs.unsigned o - (k + 1)) with (Ptrofs.unsigned o - k - 1) by lia; exact F].
    destruct (zlt (Ptrofs.unsigned o) (k + 1)); [|lia]. exfalso. lia.
Qed.

(** [funcs] has all functions of the program *)
Theorem check_ok : (forall fb f, Genv.find_funct_ptr ge fb = Some (Internal f) -> exists l, lookup fb funcs = Some (f, l)) -> check_all = true -> laid_program is_code at_ prog sp ge.
Proof.
  intros ALL C fb f o i FF FI. destruct (ALL _ _ FF) as (l & E). apply check_instr_ok.
  assert (I: In (fb, (f, l)) funcs) by (clear -E; induction funcs as [|p0 t IH]; [discriminate E|]; destruct p0 as [b' x]; cbn in E; destruct (eq_block fb b') as [->|]; [injection E as ->; left; reflexivity | right; auto]).
  unfold check_all in C. rewrite forallb_forall in C. specialize (C _ I). cbn in C. apply (check_code_ok f fb _ 0 ltac:(lia) C o i); [apply Ptrofs.unsigned_range | rewrite Z.sub_0_r; exact FI].
Qed.
End CHECK.
