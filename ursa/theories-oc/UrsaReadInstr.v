(** * Ursa Major: an x86-64 instruction, on two readings of the same bits

    [exec_same]: if the registers and the memory of two states stand for the
    same bits, and an instruction is defined in both, then they do so after
    it.  So where the semantics of the instruction is defined it depends on
    the bits only, not on which words it takes for pointers. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs.
Require Import UrsaCircuit UrsaFlat UrsaLayout UrsaReadings.
Require Import Asm.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Section INSTR.

Variable base: Values.block -> Z.
Variable nb: sup.
Variable ge: Genv.symtbl.
Notation same := (same base).
Notation regs_same := (regs_same base).
Notation alike := (alike base).
Notation after := (after base).

Lemma same_maxf a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Op.maxf a1 b1) (Op.maxf a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_minf a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Op.minf a1 b1) (Op.minf a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.

Section PAIR.

Variables rs1 rs2: regset.
Hypothesis R: regs_same rs1 rs2.

Lemma testcond_same c b1 b2: eval_testcond c rs1 = Some b1 -> eval_testcond c rs2 = Some b2 -> b1 = b2.
Proof.
  intros A B. destruct c; cbn in A, B;
    repeat match type of A with context [rs1 (CR ?f)] => pose proof (R (CR f)); destruct (rs1 (CR f)); try discriminate end;
    repeat match type of B with context [rs2 (CR ?f)] => destruct (rs2 (CR f)); try discriminate end;
    same_inj; congruence.
Qed.

Lemma same_addr32 a: same (eval_addrmode32 ge a rs1) (eval_addrmode32 ge a rs2).
Proof.
  destruct a as [b o c]. cbn. repeat apply same_add; try (destruct c as [|[]]; apply same_refl).
  - destruct b; [apply R | apply same_refl].
  - destruct o as [[r s]|]; [|apply same_refl]. destruct (zeq s 1); [apply R|]. apply same_mul; [apply R | apply same_refl].
Qed.

Lemma same_addr64 a: same (eval_addrmode64 ge a rs1) (eval_addrmode64 ge a rs2).
Proof.
  destruct a as [b o c]. cbn. repeat apply same_addl; try (destruct c as [|[]]; apply same_refl).
  - destruct b; [apply R | apply same_refl].
  - destruct o as [[r s]|]; [|apply same_refl]. destruct (zeq s 1); [apply R|]. apply same_mull; [apply R | apply same_refl].
Qed.

Lemma rs_nf rs1' rs2': regs_same rs1' rs2' -> regs_same (nextinstr_nf rs1') (nextinstr_nf rs2').
Proof. intros. unfold nextinstr_nf. auto with same. Qed.

Lemma rs_cmov c v1 v2 w1 w2: same v1 v2 -> same w1 w2 ->
  same (match eval_testcond c rs1 with Some b => if b then v1 else w1 | None => Vundef end)
       (match eval_testcond c rs2 with Some b => if b then v2 else w2 | None => Vundef end).
Proof.
  intros V X. destruct (eval_testcond c rs1) as [b1|] eqn:E1; [|apply same_undef_l]. destruct (eval_testcond c rs2) as [b2|] eqn:E2; [|apply same_undef_r].
  rewrite (testcond_same _ _ _ E1 E2). destruct b2; assumption.
Qed.

Lemma rs_setcc c: same (Val.of_optbool (eval_testcond c rs1)) (Val.of_optbool (eval_testcond c rs2)).
Proof.
  destruct (eval_testcond c rs1) as [b1|] eqn:E1; [|apply same_undef_l]. destruct (eval_testcond c rs2) as [b2|] eqn:E2; [|apply same_undef_r].
  rewrite (testcond_same _ _ _ E1 E2). apply same_refl.
Qed.

Variables m1 m2: mem.
Variable pm: Z -> Z.
Hypothesis A: alike pm m1 m2.
Hypothesis EPC: rs1 PC = rs2 PC.

Lemma rs_ints a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_ints a1 b1 rs1 m1) (compare_ints a2 b2 rs2 m2).
Proof. intros X Y. unfold compare_ints. repeat apply rs_set; auto with same; apply same_cmpu; auto with same. Qed.

Lemma rs_longs a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_longs a1 b1 rs1 m1) (compare_longs a2 b2 rs2 m2).
Proof.
  intros X Y. unfold compare_longs. pose proof (al_real1 _ _ _ _ A). pose proof (al_real2 _ _ _ _ A).
  repeat apply rs_set; auto with same; apply same_cmplu; auto.
Qed.

Lemma rs_floats a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_floats a1 b1 rs1) (compare_floats a2 b2 rs2).
Proof.
  intros X Y. pose proof (rs_undef base (CR ZF :: CR CF :: CR PF :: CR SF :: CR OF :: nil) _ _ R) as U. cbn [undef_regs] in U.
  destruct a1, b1; try (destruct a2, b2); cbn; same_inj; repeat apply rs_set; auto with same.
Qed.

Lemma rs_singles a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_floats32 a1 b1 rs1) (compare_floats32 a2 b2 rs2).
Proof.
  intros X Y. destruct a1, b1; try (destruct a2, b2); cbn; same_inj; repeat apply rs_set; auto with same.
Qed.

Lemma after_load ch a p: after (exec_load ge ch m1 a rs1 p) (exec_load ge ch m2 a rs2 p).
Proof.
  unfold exec_load. destruct (Mem.loadv ch m1 _) eqn:L1; [|apply after_stuck1]. destruct (Mem.loadv ch m2 _) eqn:L2; [|apply after_stuck2].
  apply (after_regs _ _ _ _ A). apply rs_nf. apply rs_set; [exact R|]. eapply same_load; [exact A | exact (same_addr64 a) | exact L1 | exact L2].
Qed.

Lemma after_store ch a p l: after (exec_store ge ch m1 a rs1 p l) (exec_store ge ch m2 a rs2 p l).
Proof.
  unfold exec_store. destruct (Mem.storev ch m1 _ _) eqn:S1; [|apply after_stuck1]. destruct (Mem.storev ch m2 _ _) eqn:S2; [|apply after_stuck2].
  intros a1 b c d e f E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. split; [apply rs_nf; auto with same|].
  eapply alike_store; [exact A | exact (same_addr64 a) | exact (R p) | exact S1 | exact S2].
Qed.

Lemma after_alloc f sz ra lk: after (exec_instr nb ge f (Pallocframe sz ra lk) rs1 m1) (exec_instr nb ge f (Pallocframe sz ra lk) rs2 m2).
Proof.
  cbn [exec_instr]. destruct (Mem.alloc m1 0 sz) as [n1 b1] eqn:A1. destruct (Mem.alloc m2 0 sz) as [n2 b2] eqn:A2.
  destruct (Mem.storev Mptr n1 _ _) as [k1|] eqn:S1; [|apply after_stuck1]. destruct (Mem.storev Mptr k1 _ _) as [j1|] eqn:T1; [|apply after_stuck1].
  destruct (Mem.storev Mptr n2 _ _) as [k2|] eqn:S2; [|apply after_stuck2]. destruct (Mem.storev Mptr k2 _ _) as [j2|] eqn:T2; [|apply after_stuck2].
  intros a b c d e g E1 E2 LA. injection E1 as <- <- <-. injection E2 as <- <- <-.
  destruct (frame_same _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R RSP) (R RA) A1 A2 S1 T1 S2 T2 LA) as (<- & X). split; [auto 10 with same | exact X].
Qed.

Lemma after_free f sz ra lk: after (exec_instr nb ge f (Pfreeframe sz ra lk) rs1 m1) (exec_instr nb ge f (Pfreeframe sz ra lk) rs2 m2).
Proof.
  cbn [exec_instr]. pose proof (fun o => same_offset_ptr base o _ _ (R RSP)) as RO.
  destruct (Mem.loadv Mptr m1 (Val.offset_ptr (rs1 RSP) ra)) as [v1|] eqn:L1; [|apply after_stuck1]. destruct (Mem.loadv Mptr m1 (Val.offset_ptr (rs1 RSP) lk)) as [w1|] eqn:K1; [|apply after_stuck1].
  destruct (Mem.loadv Mptr m2 (Val.offset_ptr (rs2 RSP) ra)) as [v2|] eqn:L2; [|apply after_stuck2]. destruct (Mem.loadv Mptr m2 (Val.offset_ptr (rs2 RSP) lk)) as [w2|] eqn:K2; [|apply after_stuck2].
  pose proof (same_load _ _ _ _ _ _ _ _ _ A (RO ra) L1 L2) as V. pose proof (same_load _ _ _ _ _ _ _ _ _ A (RO lk) K1 K2) as W.
  pose proof (R RSP) as SP. destruct (rs1 RSP) as [| | | | |b1 o1]; try apply after_stuck1. destruct (rs2 RSP) as [| | | | |b2 o2]; try apply after_stuck2.
  destruct (free' m1 _ _ _) eqn:F1; [|apply after_stuck1]. destruct (free' m2 _ _ _) eqn:F2; [|apply after_stuck2].
  intros a b c d e g E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. split; [auto 10 with same|].
  exists pm. exact (free_same _ _ _ _ A _ _ _ _ _ _ _ SP F1 F2).
Qed.

End PAIR.

Theorem exec_same f i rs1 m1 rs2 m2 pm: regs_same rs1 rs2 -> alike pm m1 m2 -> rs1 PC = rs2 PC ->
  after (exec_instr nb ge f i rs1 m1) (exec_instr nb ge f i rs2 m2).
Proof.
  intros R A E.
  assert (R32: forall a, same (eval_addrmode32 ge a rs1) (eval_addrmode32 ge a rs2)) by (exact (same_addr32 _ _ R)).
  assert (R64: forall a, same (eval_addrmode64 ge a rs1) (eval_addrmode64 ge a rs2)) by (exact (same_addr64 _ _ R)).
  assert (R': forall p, same (rs1 p) (rs2 p)) by exact R.
  assert (NF: forall rs1' rs2', regs_same rs1' rs2' -> regs_same (nextinstr_nf rs1') (nextinstr_nf rs2')) by exact rs_nf.
  pose proof same_maxf. pose proof same_minf.
  destruct i;
    try (apply (after_regs _ _ _ _ A); solve
      [ auto 10 with same
      | apply NF, rs_set; [exact R | first [apply same_mulhs | apply same_and]; auto with same]
      | apply rs_next; first [eapply rs_ints | eapply rs_longs | eapply rs_floats | eapply rs_singles]; eauto with same
      | apply rs_next, rs_set; [exact R | first
          [ apply same_intoffloat | apply same_floatofint | apply same_intofsingle | apply same_singleofint
          | apply same_longoffloat | apply same_floatoflong | apply same_longofsingle | apply same_singleoflong
          | apply rs_cmov | apply rs_setcc ]; auto with same ] ]);
    try exact (after_load _ _ R _ _ _ A _ _ _); try exact (after_store _ _ R _ _ _ A _ _ _ _);
    try exact (after_stuck1 _ _); try exact (after_alloc _ _ R _ _ _ A _ _ _ _); try exact (after_free _ _ R _ _ _ A _ _ _ _);
    try exact (after_goto _ _ _ _ A _ _ _ _ R E).
  all: cbn [exec_instr]; by_regs R rs1 rs2;
    try (destruct (_ _ _ _) as [[q r]|]; [apply (after_regs _ _ _ _ A); auto 10 with same | apply after_stuck1]).
  - destruct (eval_testcond c rs1) as [b1|] eqn:E1; [|apply after_stuck1]. destruct (eval_testcond c rs2) as [b2|] eqn:E2; [|destruct b1; apply after_stuck2].
    rewrite (testcond_same _ _ R _ _ _ E1 E2). destruct b2; [exact (after_goto _ _ _ _ A _ _ _ _ R E) | apply (after_regs _ _ _ _ A); auto with same].
  - destruct (eval_testcond c1 rs1) as [b1|] eqn:E1; [|apply after_stuck1]. destruct (eval_testcond c1 rs2) as [b2|] eqn:E2; [|apply after_stuck2].
    destruct (eval_testcond c2 rs1) as [d1|] eqn:F1; [|destruct b1; apply after_stuck1]. destruct (eval_testcond c2 rs2) as [d2|] eqn:F2; [|destruct b2; apply after_stuck2].
    rewrite (testcond_same _ _ R _ _ _ E1 E2), (testcond_same _ _ R _ _ _ F1 F2).
    destruct b2, d2; first [exact (after_goto _ _ _ _ A _ _ _ _ R E) | apply (after_regs _ _ _ _ A); auto with same].
  - destruct (list_nth_z _ _); [|apply after_stuck1]. apply (after_goto _ _ _ _ A); [auto with same | exact E].
  - destruct (inner_sp nb (rs1 RSP)); [|apply after_stuck1]. destruct (inner_sp nb (rs2 RSP)); [|apply after_stuck2]. apply (after_regs _ _ _ _ A). auto with same.
Qed.

End INSTR.

#[export] Hint Resolve rs_nf: same.
