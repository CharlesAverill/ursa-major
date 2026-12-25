(** * Ursa Major: a RISC-V instruction, on two readings of the same bits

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

Lemma same_get0w r: same (get0w rs1 r) (get0w rs2 r).
Proof. destruct r; [apply same_refl | apply R]. Qed.
Lemma same_get0l r: same (get0l rs1 r) (get0l rs2 r).
Proof. destruct r; [apply same_refl | apply R]. Qed.

Lemma same_cmp c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.cmp c a1 b1) (Val.cmp c a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_cmpl c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.maketotal (Val.cmpl c a1 b1)) (Val.maketotal (Val.cmpl c a2 b2)).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_cmpf c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.cmpf c a1 b1) (Val.cmpf c a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_cmpfs c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.cmpfs c a1 b1) (Val.cmpfs c a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_mods a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.maketotal (Val.mods a1 b1)) (Val.maketotal (Val.mods a2 b2)).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_modu a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.maketotal (Val.modu a1 b1)) (Val.maketotal (Val.modu a2 b2)).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_modls a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.maketotal (Val.modls a1 b1)) (Val.maketotal (Val.modls a2 b2)).
Proof. revert a1 a2 b1 b2. same2. Qed.
Lemma same_modlu a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.maketotal (Val.modlu a1 b1)) (Val.maketotal (Val.modlu a2 b2)).
Proof. revert a1 a2 b1 b2. same2. Qed.

(** The conditional move ([Pcsel]) tests a register for the numbers 1 and 0. *)
Lemma same_csel c1 c2 v1 v2 w1 w2: same c1 c2 -> same v1 v2 -> same w1 w2 ->
  same (if Val.eq c1 Vone then v1 else if Val.eq c1 Vzero then w1 else Vundef)
       (if Val.eq c2 Vone then v2 else if Val.eq c2 Vzero then w2 else Vundef).
Proof.
  intros C V W. destruct (Val.eq c1 Vone) as [->|N1]; destruct (Val.eq c2 Vone) as [->|N2]; auto.
  - destruct (Val.eq c2 Vzero) as [->|]; [|apply same_undef_r]. unfold Vone, Vzero in C. same_inj. discriminate.
  - destruct (Val.eq c1 Vzero) as [->|]; [|apply same_undef_l]. unfold Vone, Vzero in C. same_inj. discriminate.
  - destruct (Val.eq c1 Vzero); [|apply same_undef_l]. destruct (Val.eq c2 Vzero); [assumption | apply same_undef_r].
Qed.

Lemma cmp_bool_same c a1 a2 b1 b2 r1 r2: same a1 a2 -> same b1 b2 -> Val.cmp_bool c a1 b1 = Some r1 -> Val.cmp_bool c a2 b2 = Some r2 -> r1 = r2.
Proof. intros V W E1 E2. destruct a1, b1; try discriminate; destruct a2, b2; try discriminate; same_inj; cbn in *; congruence. Qed.

Lemma cmpl_bool_same c a1 a2 b1 b2 r1 r2: same a1 a2 -> same b1 b2 -> Val.cmpl_bool c a1 b1 = Some r1 -> Val.cmpl_bool c a2 b2 = Some r2 -> r1 = r2.
Proof. intros V W E1 E2. destruct a1, b1; try discriminate; destruct a2, b2; try discriminate; same_inj; cbn in *; congruence. Qed.

Variables m1 m2: mem.
Variable pm: Z -> Z.
Hypothesis A: alike pm m1 m2.

Lemma after_load ch d a o: after (exec_load ge ch rs1 m1 d a o) (exec_load ge ch rs2 m2 d a o).
Proof.
  unfold exec_load. destruct (Mem.loadv ch m1 _) eqn:L1; [|apply after_stuck1]. destruct (Mem.loadv ch m2 _) eqn:L2; [|apply after_stuck2].
  apply (after_regs _ _ _ _ A). apply rs_next. apply rs_set; [exact R|]. eapply same_load; [exact A | exact (same_offset_ptr base (eval_offset ge o) _ _ (R a)) | exact L1 | exact L2].
Qed.

Lemma after_store ch s a o: after (exec_store ge ch rs1 m1 s a o) (exec_store ge ch rs2 m2 s a o).
Proof.
  unfold exec_store. destruct (Mem.storev ch m1 _ _) eqn:S1; [|apply after_stuck1]. destruct (Mem.storev ch m2 _ _) eqn:S2; [|apply after_stuck2].
  intros a1 b c d e f E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. split; [auto with same|].
  eapply alike_store; [exact A | exact (same_offset_ptr base (eval_offset ge o) _ _ (R a)) | exact (R s) | exact S1 | exact S2].
Qed.

(** The prologue stores one word, the link to the caller's frame; the return
    address is stored by an instruction of its own. *)
Lemma after_alloc f sz lk: after (exec_instr nb ge f (Pallocframe sz lk) rs1 m1) (exec_instr nb ge f (Pallocframe sz lk) rs2 m2).
Proof.
  cbn [exec_instr]. destruct (Mem.alloc m1 0 sz) as [n1 b1] eqn:A1. destruct (Mem.alloc m2 0 sz) as [n2 b2] eqn:A2.
  destruct (Mem.storev Mptr n1 _ _) as [k1|] eqn:S1; [|apply after_stuck1].
  destruct (Mem.storev Mptr n2 _ _) as [k2|] eqn:S2; [|apply after_stuck2].
  intros a b c d e g E1 E2 LA. injection E1 as <- <- <-. injection E2 as <- <- <-.
  destruct (shaped_alloc _ _ _ _ _ _ _ _ (al_shape _ _ _ _ A) A1 A2) as (<- & SH).
  assert (LN: layout base n1) by (eapply shaped_layout; [|exact LA]; apply shaped_sym; exact (shaped_storev _ _ _ _ _ S1)).
  assert (AN: alike pm n1 n2).
  { constructor; [exact SH | exact LN | eapply image_alloc; [exact (al_1 _ _ _ _ A) | exact A1] | eapply image_alloc; [exact (al_2 _ _ _ _ A) | exact A2]]. }
  split; [pose proof (R SP); auto 10 with same|].
  exact (alike_store _ _ _ _ _ _ _ _ _ _ _ AN (same_refl _ _) (R SP) S1 S2).
Qed.

Lemma after_free f sz pos: after (exec_instr nb ge f (Pfreeframe sz pos) rs1 m1) (exec_instr nb ge f (Pfreeframe sz pos) rs2 m2).
Proof.
  cbn [exec_instr]. pose proof (fun o => same_offset_ptr base o _ _ (R SP)) as RO.
  destruct (Mem.loadv Mptr m1 (Val.offset_ptr (rs1 SP) pos)) as [v1|] eqn:L1; [|apply after_stuck1].
  destruct (Mem.loadv Mptr m2 (Val.offset_ptr (rs2 SP) pos)) as [v2|] eqn:L2; [|apply after_stuck2].
  pose proof (same_load _ _ _ _ _ _ _ _ _ A (RO pos) L1 L2) as V.
  pose proof (R SP) as SPS. destruct (rs1 SP) as [| | | | |b1 o1]; try apply after_stuck1. destruct (rs2 SP) as [| | | | |b2 o2]; try apply after_stuck2.
  destruct (free' m1 _ _ _) eqn:F1; [|apply after_stuck1]. destruct (free' m2 _ _ _) eqn:F2; [|apply after_stuck2].
  intros a b c d e g E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. split; [auto 10 with same|].
  exists pm. exact (free_same _ _ _ _ A _ _ _ _ _ _ _ SPS F1 F2).
Qed.

Lemma after_branch f lbl o1 o2: (forall b1 b2, o1 = Some b1 -> o2 = Some b2 -> b1 = b2) -> rs1 PC = rs2 PC ->
  after (eval_branch f lbl rs1 m1 o1) (eval_branch f lbl rs2 m2 o2).
Proof.
  intros S E. unfold eval_branch. destruct o1 as [b1|]; [|apply after_stuck1]. destruct o2 as [b2|]; [|destruct b1; apply after_stuck2].
  rewrite (S _ _ eq_refl eq_refl). destruct b2.
  - exact (after_goto _ _ _ _ A _ _ _ _ R E).
  - apply (after_regs _ _ _ _ A). auto with same.
Qed.

End PAIR.

Theorem exec_same f i rs1 m1 rs2 m2 pm: regs_same rs1 rs2 -> alike pm m1 m2 -> rs1 PC = rs2 PC ->
  after (exec_instr nb ge f i rs1 m1) (exec_instr nb ge f i rs2 m2).
Proof.
  intros R A E.
  assert (R': forall p, same (rs1 p) (rs2 p)) by exact R.
  pose proof (same_get0w _ _ R). pose proof (same_get0l _ _ R).
  pose proof (al_real1 _ _ _ _ A) as RE1. pose proof (al_real2 _ _ _ _ A) as RE2.
  assert (GO: forall lbl, after (goto_label f lbl rs1 m1) (goto_label f lbl rs2 m2)) by (intros lbl; exact (after_goto _ _ _ _ A _ _ _ _ R E)).
  destruct i;
    try exact (after_stuck1 _ _);
    try exact (after_load _ _ R _ _ _ A _ _ _ _); try exact (after_store _ _ R _ _ _ A _ _ _ _);
    try exact (after_alloc _ _ R _ _ _ A _ _ _); try exact (after_free _ _ R _ _ _ A _ _ _);
    try exact (GO _);
    try (apply (after_branch _ _ R _ _ _ A); [intros b1 b2 E1 E2; first
         [ eapply cmpu_same; [| | exact E1 | exact E2] | eapply cmplu_same; [exact RE1 | exact RE2 | | | exact E1 | exact E2]
         | eapply cmp_bool_same; [| | exact E1 | exact E2] | eapply cmpl_bool_same; [| | exact E1 | exact E2] ]; auto | exact E]);
    try (apply (after_regs _ _ _ _ A); solve
      [ auto 10 with same
      | apply rs_next; repeat (apply rs_set; [| solve [auto with same | apply same_csel; auto]]); exact R
      | apply rs_next, rs_set; [solve [auto with same] | first
          [ apply same_cmpu | apply same_cmplu; [exact RE1 | exact RE2 | |]
          | apply same_cmp | apply same_cmpl | apply same_cmpf | apply same_cmpfs | apply same_mods | apply same_modu | apply same_modls | apply same_modlu
          | apply same_divs | apply same_divls | apply same_divu | apply same_divlu
          | apply same_intoffloat | apply same_floatofint | apply same_intofsingle | apply same_singleofint
          | apply same_longoffloat | apply same_floatoflong | apply same_longofsingle | apply same_singleoflong
          | apply same_intuoffloat | apply same_floatofintu | apply same_intuofsingle | apply same_singleofintu
          | apply same_longuoffloat | apply same_floatoflongu | apply same_longuofsingle | apply same_singleoflongu ]; auto with same ] ]);
    cbn [exec_instr].
  - (* jump to a register *) destruct (ireg_eq r RA); [|apply (after_regs _ _ _ _ A); auto with same].
    destruct (inner_sp nb (rs1 SP)); [|apply after_stuck1]. destruct (inner_sp nb (rs2 SP)); [|apply after_stuck2]. apply (after_regs _ _ _ _ A). auto with same.
  - (* jump table *) pose proof (R (IR r)) as V.
    destruct (rs1 (IR r)); try apply after_stuck1. destruct (rs2 (IR r)); try apply after_stuck2. same_inj.
    destruct (list_nth_z _ _); [|apply after_stuck1]. apply (after_goto _ _ _ _ A); [auto with same | exact E].
Qed.

End INSTR.
