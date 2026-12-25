(** * Ursa Major: an AArch64 instruction, on two readings of the same bits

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

Lemma same_ir0w r: same (ir0w rs1 r) (ir0w rs2 r).
Proof. destruct r; [apply R | apply same_refl]. Qed.
Lemma same_ir0x r: same (ir0x rs1 r) (ir0x rs2 r).
Proof. destruct r; [apply R | apply same_refl]. Qed.

Lemma same_shift_int v1 v2 s: same v1 v2 -> same (eval_shift_op_int v1 s) (eval_shift_op_int v2 s).
Proof. intros V. destruct s; cbn; auto with same. Qed.
Lemma same_shift_long v1 v2 s: same v1 v2 -> same (eval_shift_op_long v1 s) (eval_shift_op_long v2 s).
Proof. intros V. destruct s; cbn; auto with same. Qed.
Lemma same_extend v1 v2 x: same v1 v2 -> same (eval_extend v1 x) (eval_extend v2 x).
Proof. intros V. destruct x; cbn; auto with same. Qed.
Lemma same_insert_int v1 v2 y p l: same v1 v2 -> same (insert_in_int v1 y p l) (insert_in_int v2 y p l).
Proof. revert v1 v2. same1. Qed.
Lemma same_insert_long v1 v2 y p l: same v1 v2 -> same (insert_in_long v1 y p l) (insert_in_long v2 y p l).
Proof. revert v1 v2. same1. Qed.
Lemma same_f32 v1 v2: same v1 v2 -> same (float32_of_bits v1) (float32_of_bits v2).
Proof. revert v1 v2. same1. Qed.
Lemma same_f64 v1 v2: same v1 v2 -> same (float64_of_bits v1) (float64_of_bits v2).
Proof. revert v1 v2. same1. Qed.
Lemma same_add_overflow a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.add_overflow a1 b1) (Val.add_overflow a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_addl_overflow a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.addl_overflow a1 b1) (Val.addl_overflow a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_add_carry a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.add_carry a1 b1 Vzero) (Val.add_carry a2 b2 Vzero).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_addl_carry a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.addl_carry a1 b1 (Vlong Int64.zero)) (Val.addl_carry a2 b2 (Vlong Int64.zero)).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_cmp c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.cmp c a1 b1) (Val.cmp c a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_cmpl c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.maketotal (Val.cmpl c a1 b1)) (Val.maketotal (Val.cmpl c a2 b2)).
Proof. revert a1 a2 b1 b2. same2. Qed.

Lemma same_addressing a: same (eval_addressing ge a rs1) (eval_addressing ge a rs2).
Proof. pose proof R as R'. unfold UrsaReadings.regs_same in R'. destruct a; cbn [eval_addressing]; auto 10 with same. Qed.

Lemma same_select c v1 v2 w1 w2: same v1 v2 -> same w1 w2 ->
  same (match eval_testcond c rs1 with Some true => v1 | Some false => w1 | None => Vundef end)
       (match eval_testcond c rs2 with Some true => v2 | Some false => w2 | None => Vundef end).
Proof.
  intros V X. destruct (eval_testcond c rs1) as [b1|] eqn:E1; [|apply same_undef_l]. destruct (eval_testcond c rs2) as [b2|] eqn:E2; [|destruct b1; apply same_undef_r].
  rewrite (testcond_same _ _ _ E1 E2). destruct b2; assumption.
Qed.

Variables m1 m2: mem.
Variable pm: Z -> Z.
Hypothesis A: alike pm m1 m2.

Lemma testzero_same sz v1 v2 b1 b2: same v1 v2 -> eval_testzero sz v1 m1 = Some b1 -> eval_testzero sz v2 m2 = Some b2 -> b1 = b2.
Proof.
  intros V E1 E2. destruct sz; cbn [eval_testzero] in *.
  - eapply cmpu_same; [exact V | apply same_refl | exact E1 | exact E2].
  - eapply cmplu_same; [exact (al_real1 _ _ _ _ A) | exact (al_real2 _ _ _ _ A) | exact V | apply same_refl | exact E1 | exact E2].
Qed.

Lemma testbit_same sz v1 v2 n b1 b2: same v1 v2 -> eval_testbit sz v1 n = Some b1 -> eval_testbit sz v2 n = Some b2 -> b1 = b2.
Proof. intros V E1 E2. destruct sz, v1; try discriminate; destruct v2; try discriminate; same_inj; congruence. Qed.

Lemma rs_int a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_int rs1 a1 b1 m1) (compare_int rs2 a2 b2 m2).
Proof. intros X Y. unfold compare_int. repeat apply rs_set; auto with same; apply same_cmpu; auto with same. Qed.

Lemma rs_long a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_long rs1 a1 b1 m1) (compare_long rs2 a2 b2 m2).
Proof.
  intros X Y. unfold compare_long. pose proof (al_real1 _ _ _ _ A). pose proof (al_real2 _ _ _ _ A).
  repeat apply rs_set; auto with same; apply same_cmplu; auto.
Qed.

Lemma rs_neg_int a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_neg_int rs1 a1 b1 m1) (compare_neg_int rs2 a2 b2 m2).
Proof. intros X Y. unfold compare_neg_int. pose proof same_add_overflow. pose proof same_add_carry. pose proof same_cmp. repeat apply rs_set; auto with same. Qed.

Lemma rs_neg_long a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_neg_long rs1 a1 b1 m1) (compare_neg_long rs2 a2 b2 m2).
Proof. intros X Y. unfold compare_neg_long. pose proof same_addl_overflow. pose proof same_addl_carry. pose proof same_cmpl. repeat apply rs_set; auto with same. Qed.

Lemma rs_float a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_float rs1 a1 b1) (compare_float rs2 a2 b2).
Proof. intros X Y. destruct a1, b1; try (destruct a2, b2); cbn; same_inj; repeat apply rs_set; auto with same. Qed.

Lemma rs_single a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> regs_same (compare_single rs1 a1 b1) (compare_single rs2 a2 b2).
Proof. intros X Y. destruct a1, b1; try (destruct a2, b2); cbn; same_inj; repeat apply rs_set; auto with same. Qed.

Lemma after_load ch f a p: (forall v1 v2, same v1 v2 -> same (f v1) (f v2)) -> after (exec_load ge ch f a p rs1 m1) (exec_load ge ch f a p rs2 m2).
Proof.
  intros F. unfold exec_load. destruct (Mem.loadv ch m1 _) eqn:L1; [|apply after_stuck1]. destruct (Mem.loadv ch m2 _) eqn:L2; [|apply after_stuck2].
  apply (after_regs _ _ _ _ A). apply rs_next. apply rs_set; [exact R|]. apply F. eapply same_load; [exact A | exact (same_addressing a) | exact L1 | exact L2].
Qed.

Lemma after_store ch a p: after (exec_store ge ch a (rs1 p) rs1 m1) (exec_store ge ch a (rs2 p) rs2 m2).
Proof.
  unfold exec_store. destruct (Mem.storev ch m1 _ _) eqn:S1; [|apply after_stuck1]. destruct (Mem.storev ch m2 _ _) eqn:S2; [|apply after_stuck2].
  intros a1 b c d e f E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. split; [auto with same|].
  eapply alike_store; [exact A | exact (same_addressing a) | exact (R p) | exact S1 | exact S2].
Qed.

Lemma after_alloc f sz lk ra: after (exec_instr nb ge f (Pallocframe sz lk ra) rs1 m1) (exec_instr nb ge f (Pallocframe sz lk ra) rs2 m2).
Proof.
  cbn [exec_instr]. destruct (Mem.alloc m1 0 sz) as [n1 b1] eqn:A1. destruct (Mem.alloc m2 0 sz) as [n2 b2] eqn:A2.
  destruct (Mem.storev Mint64 n1 _ _) as [k1|] eqn:S1; [|apply after_stuck1]. destruct (Mem.storev Mint64 k1 _ _) as [j1|] eqn:T1; [|apply after_stuck1].
  destruct (Mem.storev Mint64 n2 _ _) as [k2|] eqn:S2; [|apply after_stuck2]. destruct (Mem.storev Mint64 k2 _ _) as [j2|] eqn:T2; [|apply after_stuck2].
  intros a b c d e g E1 E2 LA. injection E1 as <- <- <-. injection E2 as <- <- <-.
  destruct (frame_same _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R SP) (R X30) A1 A2 S1 T1 S2 T2 LA) as (<- & X). split; [auto 10 with same | exact X].
Qed.

Lemma after_free f sz pos: after (exec_instr nb ge f (Pfreeframe sz pos) rs1 m1) (exec_instr nb ge f (Pfreeframe sz pos) rs2 m2).
Proof.
  cbn [exec_instr]. pose proof (fun o => same_offset_ptr base o _ _ (R SP)) as RO.
  destruct (Mem.loadv Mint64 m1 (Val.offset_ptr (rs1 SP) pos)) as [v1|] eqn:L1; [|apply after_stuck1].
  destruct (Mem.loadv Mint64 m2 (Val.offset_ptr (rs2 SP) pos)) as [v2|] eqn:L2; [|apply after_stuck2].
  pose proof (same_load _ _ _ _ _ _ _ _ _ A (RO pos) L1 L2) as V.
  pose proof (R SP) as SPS. destruct (rs1 SP) as [| | | | |b1 o1]; try apply after_stuck1. destruct (rs2 SP) as [| | | | |b2 o2]; try apply after_stuck2.
  destruct (free' m1 _ _ _) eqn:F1; [|apply after_stuck1]. destruct (free' m2 _ _ _) eqn:F2; [|apply after_stuck2].
  intros a b c d e g E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. split; [auto 10 with same|].
  exists pm. exact (free_same _ _ _ _ A _ _ _ _ _ _ _ SPS F1 F2).
Qed.

(** A branch on a test: both take it, or neither. *)
Lemma after_test (o1 o2: option bool) (t1 t2 e1 e2: outcome): (forall b1 b2, o1 = Some b1 -> o2 = Some b2 -> b1 = b2) -> after t1 t2 -> after e1 e2 ->
  after (match o1 with Some true => t1 | Some false => e1 | None => Stuck end) (match o2 with Some true => t2 | Some false => e2 | None => Stuck end).
Proof.
  intros S T E. destruct o1 as [b1|]; [|apply after_stuck1]. destruct o2 as [b2|]; [|destruct b1; apply after_stuck2].
  rewrite (S _ _ eq_refl eq_refl). destruct b2; assumption.
Qed.

End PAIR.

Theorem exec_same f i rs1 m1 rs2 m2 pm: regs_same rs1 rs2 -> alike pm m1 m2 -> rs1 PC = rs2 PC ->
  after (exec_instr nb ge f i rs1 m1) (exec_instr nb ge f i rs2 m2).
Proof.
  intros R A E.
  assert (R': forall p, same (rs1 p) (rs2 p)) by exact R.
  pose proof (same_ir0w _ _ R). pose proof (same_ir0x _ _ R). pose proof same_shift_int. pose proof same_shift_long. pose proof same_extend.
  pose proof same_insert_int. pose proof same_insert_long. pose proof same_f32. pose proof same_f64.
  assert (NX: after (Next (nextinstr rs1) m1) (Next (nextinstr rs2) m2)) by (apply (after_regs _ _ _ _ A); auto with same).
  assert (GO: forall lbl, after (goto_label f lbl rs1 m1) (goto_label f lbl rs2 m2)) by (intros lbl; exact (after_goto _ _ _ _ A _ _ _ _ R E)).
  destruct i; try match goal with s: isize |- _ => destruct s end; try match goal with s: fsize |- _ => destruct s end;
    try (apply (after_regs _ _ _ _ A); solve
      [ auto 10 with same
      | apply rs_next; first [eapply rs_int | eapply rs_long | eapply rs_neg_int | eapply rs_neg_long | eapply rs_float | eapply rs_single]; eauto with same
      | apply rs_next, rs_set; [exact R | first
          [ apply same_select | apply same_divs | apply same_divls | apply same_divu | apply same_divlu
          | apply same_intoffloat | apply same_floatofint | apply same_intofsingle | apply same_singleofint
          | apply same_longoffloat | apply same_floatoflong | apply same_longofsingle | apply same_singleoflong
          | apply same_intuoffloat | apply same_floatofintu | apply same_intuofsingle | apply same_singleofintu
          | apply same_longuoffloat | apply same_floatoflongu | apply same_longuofsingle | apply same_singleoflongu ]; auto with same ] ]);
    try exact (after_stuck1 _ _);
    try (apply (after_load _ _ R _ _ _ A); auto with same; fail); try exact (after_store _ _ R _ _ _ A _ _ _);
    try exact (after_alloc _ _ R _ _ _ A _ _ _ _); try exact (after_free _ _ R _ _ _ A _ _ _);
    cbn [exec_instr]; try apply GO;
    try (apply after_test; [| solve [apply GO | exact NX] ..]; intros b1 b2;
         first [exact (testcond_same _ _ R _ _ _) | exact (testzero_same _ _ _ A _ _ _ _ _ (R' _)) | exact (testbit_same _ _ _ _ _ _ (R' _))]).
  - (* return *) destruct (inner_sp nb (rs1 SP)); [|apply after_stuck1]. destruct (inner_sp nb (rs2 SP)); [|apply after_stuck2]. apply (after_regs _ _ _ _ A). auto with same.
  - (* jump table *) pose proof (rs_set _ _ _ X16 _ _ R (same_refl _ Vundef)) as RX. pose proof (RX (IR r1)) as V.
    destruct ((rs1 # X16 <- Vundef) (IR r1)); try apply after_stuck1. destruct ((rs2 # X16 <- Vundef) (IR r1)); try apply after_stuck2. same_inj.
    destruct (list_nth_z _ _); [|apply after_stuck1]. apply (after_goto _ _ _ _ A); [auto with same | exact E].
Qed.

End INSTR.
