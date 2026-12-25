(** * Ursa Major: a driver for the DMA engine, on x86-64

    [dma_any_strategy]: a program that calls [copy_next]
    ([UrsaDmaCopy.copy_next]) and doesn't go wrong; the same program with this
    driver in the place of that function, next to the engine ([UrsaDma.dma]).
    With every strategy a finite run does only what the first program does.
    The program is any assembly program.

    The driver writes the source, the target and the length to the engine,
    and the command, and reads [COMPLETE] until it is not 0.  It returns that
    word, which the program uses as a pointer.

    The proof is that the strategy [UrsaDmaCopy.reads_as] is good
    ([dma_good]), and [UrsaAnyDevice.any_strategy].  Next to a run of the
    program with the driver there is one of the source.  Outside the driver
    both are in the same state; while the CPU is in the driver, the source
    is at the call ([matched]).

    For the ABI of Linux ([Archi.win64 = false]). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Memdata Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Conventions Conventions1 Conventions2 PregClass Machregs.
Require Import HWStub RTLtoKIRproof UrsaCircuit UrsaFlat UrsaLayout UrsaDecode UrsaKAsm UrsaKAsmProof UrsaClose UrsaCloseCC UrsaCloseInit UrsaAdapterData.
Require Import ClosedSmallstep ClosedBehaviors UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaDma UrsaDmaCopy.
Require Import Asm.
From Stdlib Require Import Classical.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope asm.

(** Words in the frame. *)
Lemma slot_store ch m sp o v: size_chunk ch = 8 -> 0 <= o <= 24 -> Mem.storev ch m (Vptr sp (Ptrofs.repr o)) v = Mem.store ch m sp o v.
Proof.
  intros SZ R. assert (M: Ptrofs.modulus = 2 ^ 64) by reflexivity. cbn [Mem.storev]. rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; rewrite M; lia).
  rewrite SZ, M. destruct (zle _ _); [reflexivity | lia].
Qed.
Lemma slot_load ch m sp o: size_chunk ch = 8 -> 0 <= o <= 24 -> Mem.loadv ch m (Vptr sp (Ptrofs.repr o)) = Mem.load ch m sp o.
Proof.
  intros SZ R. assert (M: Ptrofs.modulus = 2 ^ 64) by reflexivity. cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; rewrite M; lia).
  rewrite SZ, M. destruct (zle _ _); [reflexivity | lia].
Qed.

(** ** The driver *)

Section DRIVER.

(** The number of the engine. *)
Variable me: int.

Definition write_reg (idx: Z) : code :=
  [ Pmovl_ri RDI me; Pmovl_ri RSI (Int.repr idx); Pcall_s (mmio_write_ident MK_i64) (mmio_write_sig MK_i64) ].
Definition slot (o: Z) : addrmode := Addrmode (Some RSP) None (inl o).

(** The arguments are in [RDI], [RSI] and [RDX], and so are those of
    [mmio_write].  The target and the length are kept in the frame. *)
Definition driver_code : code :=
  [ Pallocframe 32 (Ptrofs.repr 8) (Ptrofs.repr 0);
    Pmovq_mr (slot 16) RSI;
    Pmovq_mr (slot 24) RDX;
    Pmov_rr RDX RDI ] ++ write_reg SRC ++
  [ Pmovq_rm RDX (slot 16) ] ++ write_reg DST ++
  [ Pmovq_rm RDX (slot 24) ] ++ write_reg LEN ++
  write_reg SUBMIT ++
  [ Plabel 1%positive;
    Pmovl_ri RDI me; Pmovl_ri RSI (Int.repr COMPLETE); Pcall_s (mmio_read_ident MK_i64) (mmio_read_sig MK_i64);
    Pcmpq_ri RAX Int64.zero;
    Pjcc Cond_e 1%positive;
    Pfreeframe 32 (Ptrofs.repr 8) (Ptrofs.repr 0);
    Pret ].
Definition driver_fn : function := mkfunction copy_sig driver_code.

(** ** What it does *)

Section CODE.

Variable ge: Genv.symtbl.
Variable nb: sup.
(** The blocks of the driver and of the two functions that it calls. *)
Variables bc bw br: Values.block.
Hypothesis BW: Genv.find_symbol ge (mmio_write_ident MK_i64) = Some bw.
Hypothesis BR: Genv.find_symbol ge (mmio_read_ident MK_i64) = Some br.
Hypothesis W64: Archi.win64 = false.

(** The call. *)
Variables (rs0: regset) (m0: mem).
Variables (bs: Values.block) (os: ptrofs) (bd: Values.block) (od: ptrofs) (n: int64) (vl: list memval).
Notation S := (Vptr bs os).
Notation D := (Vptr bd od).
Notation N := (Vlong n).

Record called : Prop := {
  ca_pc: rs0 PC = Vptr bc Ptrofs.zero;
  ca_src: rs0 RDI = S; ca_dst: rs0 RSI = D; ca_len: rs0 RDX = N;
  ca_ra: Val.load_result Mptr (rs0 RA) = rs0 RA;
  ca_sp: inner_sp nb (rs0 RSP) <> None;
  ca_nb: Mem.sup_include nb (Mem.support m0);
  ca_pos: 0 < Int64.unsigned n;
  ca_read: Mem.loadbytes m0 bs (Ptrofs.unsigned os) (Int64.unsigned n) = Some vl;
  ca_write: Mem.range_perm m0 bd (Ptrofs.unsigned od) (Ptrofs.unsigned od + Int64.unsigned n) Cur Writable;
  ca_apart: apart bs (Ptrofs.unsigned os) bd (Ptrofs.unsigned od) (Int64.unsigned n)
}.
Hypothesis CA: called.

(** The frame [sp], with the stack pointer and the return address, and then
    the target and the length. *)
Variable sp: Values.block.
Definition frame1 (m: mem) : Prop :=
  framed m0 sp 32 m /\ Mem.load Mptr m sp 0 = Some (rs0 RSP) /\ Mem.load Mptr m sp 8 = Some (rs0 RA).
Definition frame2 (m: mem) : Prop := frame1 m /\ Mem.load Mint64 m sp 16 = Some D.
Definition frame (m: mem) : Prop := frame2 m /\ Mem.load Mint64 m sp 24 = Some N.

(** The engine: nothing to do, and what its registers hold. *)
Definition quiet (e: engine val) : Prop := e_queue e = [] /\ e_complete e = [].
Definition told (i: Z) (e: engine val) : Prop := quiet e /\ (1 <= i -> e_src e = S) /\ (2 <= i -> e_dst e = D) /\ (3 <= i -> e_len e = N).
(** It copies; the CPU has its answer. *)
Definition copying (e: engine val) (m: mem) : Prop := exists mf, frame mf /\ busy mf bs os bd od n vl e m.
Definition copied_all (e: engine val) (m: mem) : Prop := quiet e /\ exists mf, frame mf /\ part mf bd od n vl (Int64.unsigned n) m.

(** What is true before the instruction [k], but for the program counter. *)
Definition holds (k: Z) (rs: regset) (e: engine val) (m: mem) : Prop :=
  match k with
  | 1 => told 0 e /\ frame1 m /\ rs RDI = S /\ rs RSI = D /\ rs RDX = N
  | 2 => told 0 e /\ frame2 m /\ rs RDI = S /\ rs RDX = N
  | 3 => told 0 e /\ frame m /\ rs RDI = S
  | 4 => told 0 e /\ frame m /\ rs RDX = S
  | 5 => told 0 e /\ frame m /\ rs RDX = S /\ rs RDI = Vint me
  | 6 => told 0 e /\ frame m /\ rs RDX = S /\ rs RDI = Vint me /\ rs RSI = Vint (Int.repr SRC)
  | 7 => told 1 e /\ frame m
  | 8 => told 1 e /\ frame m /\ rs RDX = D
  | 9 => told 1 e /\ frame m /\ rs RDX = D /\ rs RDI = Vint me
  | 10 => told 1 e /\ frame m /\ rs RDX = D /\ rs RDI = Vint me /\ rs RSI = Vint (Int.repr DST)
  | 11 => told 2 e /\ frame m
  | 12 => told 2 e /\ frame m /\ rs RDX = N
  | 13 => told 2 e /\ frame m /\ rs RDX = N /\ rs RDI = Vint me
  | 14 => told 2 e /\ frame m /\ rs RDX = N /\ rs RDI = Vint me /\ rs RSI = Vint (Int.repr LEN)
  | 15 => told 3 e /\ frame m
  | 16 => told 3 e /\ frame m /\ rs RDI = Vint me
  | 17 => told 3 e /\ frame m /\ rs RDI = Vint me /\ rs RSI = Vint (Int.repr SUBMIT)
  | 18 | 19 => copying e m
  | 20 => copying e m /\ rs RDI = Vint me
  | 21 => copying e m /\ rs RDI = Vint me /\ rs RSI = Vint (Int.repr COMPLETE)
  | 22 => (rs RAX = Vlong Int64.zero /\ copying e m) \/ (rs RAX = D /\ copied_all e m)
  | 23 => (rs ZF = Vtrue /\ copying e m) \/ (rs ZF = Vfalse /\ rs RAX = D /\ copied_all e m)
  | 24 => rs RAX = D /\ copied_all e m
  | _ => False
  end.

Definition saved (rs: regset) : Prop := forall r, is_callee_save r = true -> rs (preg_of r) = rs0 (preg_of r).
Definition keeps (rs: regset) : Prop := rs RSP = Vptr sp Ptrofs.zero /\ saved rs.

(** Before the instruction [k]; at the call [k]; before the last one. *)
Definition at_point (k: Z) (rs: regset) (e: engine val) (m: mem) : Prop := rs PC = Vptr bc (Ptrofs.repr k) /\ keeps rs /\ holds k rs e m.
Definition is_write (k: Z) : Prop := k = 6 \/ k = 10 \/ k = 14 \/ k = 17.
Definition at_call (k: Z) (rs: regset) (e: engine val) (m: mem) : Prop :=
  ((is_write k /\ rs PC = Vptr bw Ptrofs.zero) \/ (k = 21 /\ rs PC = Vptr br Ptrofs.zero)) /\
  rs RA = Vptr bc (Ptrofs.repr (k + 1)) /\ keeps rs /\ holds k rs e m.
Definition leaving (rs: regset) (e: engine val) (m: mem) : Prop :=
  rs PC = Vptr bc (Ptrofs.repr 25) /\ rs RSP = rs0 RSP /\ rs RA = rs0 RA /\ saved rs /\ rs RAX = D /\ quiet e /\
  exists m1, Mem.storebytes m0 bd (Ptrofs.unsigned od) vl = Some m1 /\ only_frames m1 m.
Definition inside (rs: regset) (e: engine val) (m: mem) : Prop :=
  (exists k, 1 <= k <= 24 /\ at_point k rs e m) \/ (exists k, at_call k rs e m) \/ leaving rs e m.

(** A step to it. *)
Definition runs (rs: regset) (e: engine val) (m: mem) : Prop :=
  exists i rs' m', (exists k, 0 <= k <= 24 /\ rs PC = Vptr bc (Ptrofs.repr k) /\ find_instr k driver_code = Some i) /\
    exec_instr nb ge driver_fn i rs m = Next rs' m' /\ inside rs' e m'.

Lemma saved_same rs rs': saved rs -> (forall r, is_callee_save r = true -> rs' (preg_of r) = rs (preg_of r)) -> saved rs'.
Proof. intros A B r C. rewrite (B r C). exact (A r C). Qed.

(** The registers of the ABI that a change leaves alone. *)
Ltac callee :=
  let r := fresh "r" in let C := fresh "C" in
  intros r C; destruct r; cbn in C; rewrite ?W64 in C; try discriminate C; reflexivity.
Ltac regs K := split; [first [exact (proj1 K) | cbn; reflexivity] | eapply saved_same; [exact (proj2 K) | callee]].
Ltac next_pc P := exact (eq_trans (f_equal (fun v => Val.offset_ptr v Ptrofs.one) P) eq_refl).
(** The instruction [k] is the next one, and after it comes [k + 1]. *)
Ltac step_from P := eexists _, _, _; split; [eexists; split; [|split; [exact P | reflexivity]]; lia |].
Ltac tauto_regs H := cbn [holds]; repeat match type of H with _ /\ _ => let A := fresh in destruct H as [A H] end;
  repeat (split; [first [assumption | reflexivity]|]); first [assumption | reflexivity].
Ltac to_call P K k := right; left; exists k; split; [first [left; split; [unfold is_write; lia | reflexivity] | right; split; reflexivity]|];
  split; [next_pc P|]; split; [regs K | assumption].
Ltac to_next P K k' := left; exists k'; split; [lia|]; split; [next_pc P | split; [regs K |]].

Lemma slot_at rs: keeps rs -> eval_addrmode ge (slot 16) rs = Vptr sp (Ptrofs.repr 16) /\ eval_addrmode ge (slot 24) rs = Vptr sp (Ptrofs.repr 24).
Proof. intros [E _]. unfold eval_addrmode, eval_addrmode64, slot. change Archi.ptr64 with true. cbn iota. rewrite E. split; reflexivity. Qed.

(** The start: the frame is allocated. *)
Lemma frame_store m ch o v: framed m0 sp 32 m -> 0 <= o -> o + size_chunk ch <= 32 -> (align_chunk ch | o) -> exists m', Mem.store ch m sp o v = Some m'.
Proof.
  intros F A B C. destruct (Mem.valid_access_store m ch sp o v) as (m' & ST); [|eauto].
  split; [|exact C]. intros x R. eapply Mem.perm_implies; [apply (fr_free _ _ _ _ F); lia | constructor].
Qed.

Lemma frame1_store m ch o v m': frame1 m -> 16 <= o -> Mem.store ch m sp o v = Some m' -> frame1 m'.
Proof.
  intros (F & L0 & L8) R ST. split; [exact (framed_store _ _ _ _ _ _ _ _ F ST)|].
  split; [rewrite <- L0 | rewrite <- L8]; apply (Mem.load_store_other _ _ _ _ _ _ ST); right; left; change (size_chunk Mptr) with 8; lia.
Qed.

(** The memory when the engine starts has the source and the target. *)
Lemma block_old b: Mem.valid_block m0 b -> forall m, framed m0 sp 32 m -> b <> sp.
Proof. intros V m F ->. exact (fr_new _ _ _ _ F V). Qed.
Lemma src_valid: Mem.valid_block m0 bs.
Proof. eapply Mem.perm_valid_block. apply (Mem.loadbytes_range_perm _ _ _ _ _ (ca_read CA)). pose proof (ca_pos CA). instantiate (1 := Ptrofs.unsigned os). lia. Qed.
Lemma dst_valid: Mem.valid_block m0 bd.
Proof. eapply Mem.perm_valid_block. apply (ca_write CA). pose proof (ca_pos CA). instantiate (1 := Ptrofs.unsigned od). lia. Qed.
Lemma frame_src mf: frame mf -> Mem.loadbytes mf bs (Ptrofs.unsigned os) (Int64.unsigned n) = Some vl.
Proof. intros [[[F _] _] _]. rewrite (framed_loadbytes _ _ _ _ _ _ _ F (block_old _ src_valid _ F)). exact (ca_read CA). Qed.
Lemma frame_dst mf: frame mf -> Mem.range_perm mf bd (Ptrofs.unsigned od) (Ptrofs.unsigned od + Int64.unsigned n) Cur Writable.
Proof. intros [[[F _] _] _] o R. apply (fr_perm _ _ _ _ F); [exact (block_old _ dst_valid _ F) | exact (ca_write CA o R)]. Qed.

(** After the copy the driver frees its frame. *)
Lemma frees e m: copied_all e m -> Mem.load Mptr m sp 0 = Some (rs0 RSP) /\ Mem.load Mptr m sp 8 = Some (rs0 RA) /\
  exists m', Mem.free m sp 0 32 = Some m' /\ exists m1, Mem.storebytes m0 bd (Ptrofs.unsigned od) vl = Some m1 /\ only_frames m1 m'.
Proof.
  intros (_ & mf & FR & P). pose proof (part_all _ _ _ _ _ _ _ (frame_src _ FR) _ P) as ST. pose proof (frame_dst _ FR) as DST. pose proof FR as [[(F & L0 & L8) _] _].
  assert (NE: sp <> bd) by (intros E; exact (block_old _ dst_valid _ F (eq_sym E))).
  rewrite !(Mem.load_storebytes_other _ _ _ _ _ ST) by auto. split; [exact L0|]. split; [exact L8|].
  destruct (Mem.range_perm_storebytes m0 bd (Ptrofs.unsigned od) vl) as (m1 & ST0).
  { rewrite (Mem.loadbytes_length _ _ _ _ _ (ca_read CA)), Z2Nat.id by (pose proof (ca_pos CA); lia). exact (ca_write CA). }
  pose proof (framed_storebytes _ _ _ _ _ _ _ _ _ F (not_eq_sym NE) ST0 ST) as F1.
  destruct (Mem.range_perm_free m sp 0 32 (fr_free _ _ _ _ F1)) as (m' & FF). exists m'. split; [exact FF|]. exists m1. split; [exact ST0 | exact (framed_free _ _ _ _ _ F1 FF)].
Qed.

(** The target is a place in the memory: it is not 0 for [cmp]. *)
Lemma target_set e m: copied_all e m -> Val.maketotal (Val.cmplu (Mem.valid_pointer m) Ceq D (Vlong Int64.zero)) = Vfalse.
Proof.
  intros (_ & mf & FR & P). pose proof (part_shaped _ _ _ _ _ _ _ P) as [_ SH].
  assert (V: Mem.valid_pointer m bd (Ptrofs.unsigned od) = true).
  { apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [apply SH; apply (frame_dst _ FR); pose proof (ca_pos CA); lia | constructor]. }
  unfold Val.cmplu, Val.cmplu_bool. change Archi.ptr64 with true. cbn iota. rewrite Int64.eq_true, V. reflexivity.
Qed.

Theorem point_runs k rs e m: 1 <= k <= 24 -> at_point k rs e m -> runs rs e m.
Proof.
  intros R (P & K & H). pose proof (slot_at _ K) as [A16 A24].
  assert (C: k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/
             k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24) by lia.
  clear R. repeat (destruct C as [->|C]); [..|subst k]; cbn [holds] in H.
  - (* the target to the frame *)
    destruct H as (T & F & R1 & R2 & R3). destruct (frame_store m Mint64 16 D (proj1 F)) as (m' & ST); [lia | cbn; lia | exists 2; reflexivity |].
    step_from P. split; [cbn [exec_instr]; unfold exec_store; rewrite A16, slot_store, R2, ST by (reflexivity || lia); reflexivity|].
    to_next P K 2. split; [exact T|]. split; [split; [exact (frame1_store _ Mint64 16 _ _ F ltac:(lia) ST) | exact (Mem.load_store_same _ _ _ _ _ _ ST)]|]. split; [exact R1 | exact R3].
  - (* the length *)
    destruct H as (T & [F L16] & R1 & R3). destruct (frame_store m Mint64 24 N (proj1 F)) as (m' & ST); [lia | cbn; lia | exists 3; reflexivity |].
    step_from P. split; [cbn [exec_instr]; unfold exec_store; rewrite A24, slot_store, R3, ST by (reflexivity || lia); reflexivity|].
    to_next P K 3. split; [exact T|]. split; [split; [split; [exact (frame1_store _ Mint64 24 _ _ F ltac:(lia) ST)|] | exact (Mem.load_store_same _ _ _ _ _ _ ST)] | exact R1].
    rewrite (Mem.load_store_other _ _ _ _ _ _ ST) by (right; left; cbn; lia). exact L16.
  - step_from P. split; [reflexivity|]. to_next P K 4. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 5. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 6. tauto_regs H.
  - step_from P. split; [cbn [exec_instr]; unfold Genv.symbol_address; rewrite BW; reflexivity|]. to_call P K 6.
  - step_from P. pose proof (proj2 (proj1 (proj2 H))) as L. split; [cbn [exec_instr]; unfold exec_load; rewrite A16, slot_load, L by (reflexivity || lia); reflexivity|]. to_next P K 8. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 9. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 10. tauto_regs H.
  - step_from P. split; [cbn [exec_instr]; unfold Genv.symbol_address; rewrite BW; reflexivity|]. to_call P K 10.
  - step_from P. pose proof (proj2 (proj2 H)) as L. split; [cbn [exec_instr]; unfold exec_load; rewrite A24, slot_load, L by (reflexivity || lia); reflexivity|]. to_next P K 12. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 13. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 14. tauto_regs H.
  - step_from P. split; [cbn [exec_instr]; unfold Genv.symbol_address; rewrite BW; reflexivity|]. to_call P K 14.
  - step_from P. split; [reflexivity|]. to_next P K 16. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 17. tauto_regs H.
  - step_from P. split; [cbn [exec_instr]; unfold Genv.symbol_address; rewrite BW; reflexivity|]. to_call P K 17.
  - step_from P. split; [reflexivity|]. to_next P K 19. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 20. tauto_regs H.
  - step_from P. split; [reflexivity|]. to_next P K 21. tauto_regs H.
  - step_from P. split; [cbn [exec_instr]; unfold Genv.symbol_address; rewrite BR; reflexivity|]. to_call P K 21.
  - (* the word is compared with 0 *)
    step_from P. split; [reflexivity|]. to_next P K 23. destruct H as [(A & B)|(A & B)]; [left | right].
    + split; [|exact B]. change (Val.maketotal (Val.cmplu (Mem.valid_pointer m) Ceq (rs RAX) (Vlong Int64.zero)) = Vtrue). rewrite A. reflexivity.
    + split; [|split; [exact A | exact B]]. change (Val.maketotal (Val.cmplu (Mem.valid_pointer m) Ceq (rs RAX) (Vlong Int64.zero)) = Vfalse). rewrite A. exact (target_set _ _ B).
  - (* back to the loop, or not *)
    destruct H as [(A & B)|(A & A2 & B)].
    + step_from P. split; [cbn [exec_instr]; unfold eval_testcond; rewrite A; cbn; unfold goto_label; cbn; rewrite P; reflexivity|].
      left. exists 19. split; [lia|]. split; [reflexivity|]. split; [regs K | exact B].
    + step_from P. split; [cbn [exec_instr]; unfold eval_testcond; rewrite A; reflexivity|]. to_next P K 24. split; [exact A2 | exact B].
  - (* the frame is freed *)
    destruct H as (A & B). destruct (frees _ _ B) as (L0 & L8 & m' & FF & X). destruct K as [K1 K2]. step_from P. split.
    + cbn [exec_instr]. rewrite K1. change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 0)) with (Vptr sp (Ptrofs.repr 0)). change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 8)) with (Vptr sp (Ptrofs.repr 8)).
      rewrite slot_load, L8 by (reflexivity || lia). rewrite slot_load, L0 by (reflexivity || lia). change (Ptrofs.unsigned Ptrofs.zero) with 0. change (free' m sp 0 (0 + 32)) with (Mem.free m sp 0 32). rewrite FF. reflexivity.
    + right. right. split; [next_pc P|]. split; [reflexivity|]. split; [reflexivity|]. split; [eapply saved_same; [exact K2 | callee]|]. split; [exact A|]. split; [exact (proj1 B) | exact X].
Qed.

(** *** The accesses *)

Definition index (k: Z) : Z := if Z.eqb k 6 then SRC else if Z.eqb k 10 then DST else if Z.eqb k 14 then LEN else if Z.eqb k 17 then SUBMIT else COMPLETE.

Lemma call_regs k rs e m: at_call k rs e m -> rs RDI = Vint me /\ rs RSI = Vint (Int.repr (index k)) /\ keeps rs /\ 0 <= index k <= 4.
Proof.
  intros (C & _ & K & H). destruct C as [[[->|[->|[->| ->]]] _]|[-> _]]; cbn [holds] in H; (split; [apply H|]; split; [apply H|]; split; [exact K | cbn; unfold SRC, DST, LEN, SUBMIT, COMPLETE; lia]).
Qed.

Lemma args_write rs m: asm_args (mmio_write_sig MK_i64) rs m = rs RDI :: rs RSI :: rs RDX :: nil.
Proof. unfold asm_args, loc_arguments. change Archi.ptr64 with true. rewrite W64. reflexivity. Qed.
Lemma args_read rs m: asm_args (mmio_read_sig MK_i64) rs m = rs RDI :: rs RSI :: nil.
Proof. unfold asm_args, loc_arguments. change Archi.ptr64 with true. rewrite W64. reflexivity. Qed.
Lemma data_is: data_reg MK_i64 = RDX.
Proof. unfold data_reg, loc_arguments. change Archi.ptr64 with true. rewrite W64. reflexivity. Qed.

Lemma ret_keeps rs v sg: map_rpair preg_of (loc_result sg) = One (IR RAX) -> keeps rs -> keeps (asm_ret sg v rs) /\ asm_ret sg v rs PC = rs RA /\ asm_ret sg v rs RAX = v.
Proof.
  intros L K. unfold asm_ret. rewrite L. cbn [set_pair]. split; [split; [exact (proj1 K)|]|split; reflexivity]. eapply saved_same; [exact (proj2 K)|]. callee.
Qed.

(** The engine takes a word: the next instruction.  After the command it
    copies. *)
Lemma after_write depth k rs e m e': at_call k rs e m -> is_write k -> engine_write depth (index k) (rs RDX) e = Some e' ->
  at_point (k + 1) (asm_ret (mmio_write_sig MK_i64) Vundef rs) e' m.
Proof.
  intros (_ & RA1 & K & H) W E. destruct (ret_keeps rs Vundef (mmio_write_sig MK_i64) eq_refl K) as (K' & PC' & _).
  split; [rewrite PC'; exact RA1|]. split; [exact K'|].
  destruct W as [->|[->|[->| ->]]]; cbn [holds Z.add Pos.add Pos.succ Pos.add_carry] in *; destruct H as ([[Q1 Q2] (T1 & T2 & T3)] & F & H).
  - destruct H as (R & _). cbn in E. inv E. split; [|exact F]. split; [split; assumption|]. split; [intros _; exact R | split; intros; lia].
  - destruct H as (R & _). cbn in E. inv E. split; [|exact F]. split; [split; assumption|]. split; [intros _; apply T1; lia | split; [intros _; exact R | intros; lia]].
  - destruct H as (R & _). cbn in E. inv E. split; [|exact F]. split; [split; assumption|]. split; [intros; apply T1; lia | split; [intros; apply T2; lia | intros _; exact R]].
  - cbn in E. match type of E with (if ?b then _ else _) = _ => destruct b end; [|discriminate]. inv E. rewrite Q1, Q2, T1, T2, T3 by lia. exists m. split; [exact F|]. eapply busy_copy; [reflexivity|].
    pose proof (ca_pos CA). split; [lia|]. destruct (Mem.range_perm_storebytes m bd (Ptrofs.unsigned od) []) as (m' & ST); [intros o R; cbn in R; lia|].
    cbn [Z.to_nat firstn]. rewrite ST. f_equal. symmetry. exact (Mem.storebytes_empty _ _ _ _ _ ST eq_refl).
Qed.

(** The answer. *)
Lemma after_read rs e m: at_call 21 rs e m -> let x := engine_read (Vlong Int64.zero) COMPLETE e in
  at_point 22 (asm_ret (mmio_read_sig MK_i64) (fst x) rs) (snd x) m.
Proof.
  intros (_ & RA1 & K & (mf & F & B) & _) x. destruct (ret_keeps rs (fst x) (mmio_read_sig MK_i64) eq_refl K) as (K' & PC' & AX).
  split; [rewrite PC'; exact RA1|]. split; [exact K'|]. cbn [holds]. rewrite AX. destruct B as [a b c k -> P|a b c -> P]; cbn.
  - left. split; [reflexivity|]. exists mf. split; [exact F | eapply busy_copy; [reflexivity | exact P]].
  - right. split; [reflexivity|]. split; [split; reflexivity|]. eauto.
Qed.

(** *** The engine *)

Lemma inside_engine rs e m: inside rs e m -> quiet e \/ (copying e m /\ forall e' m', copying e' m' -> inside rs e' m').
Proof.
  intros [(k & R & P & K & H)|[(k & C & RA1 & K & H)|(_ & _ & _ & _ & _ & Q & _)]]; [| |auto].
  - assert (X: (k <= 17 /\ told 0 e \/ quiet e) \/ 18 <= k <= 21 \/ (k = 22 \/ k = 23) /\ copying e m).
    { assert (Y: k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/
             18 <= k <= 21 \/ k = 22 \/ k = 23 \/ k = 24) by lia.
      repeat (destruct Y as [->|Y]; [left; right; exact (proj1 (proj1 H))|]). destruct Y as [Y|[->|[->| ->]]]; [auto | | |].
      - destruct H as [H|H]; [right; right; split; [auto | apply H] | left; right; apply H].
      - destruct H as [H|H]; [right; right; split; [auto | apply H] | left; right; apply H].
      - left. right. apply H. }
    destruct X as [[X|X]|[X|[X CO]]]; [left; apply X | auto | |].
    + right. assert (Y: k = 18 \/ k = 19 \/ k = 20 \/ k = 21) by lia. destruct Y as [->|[->|[->| ->]]]; cbn [holds] in H.
      * split; [exact H|]. intros e' m' CO'. left. exists 18. split; [lia|]. split; [exact P|]. split; [exact K | exact CO'].
      * split; [exact H|]. intros e' m' CO'. left. exists 19. split; [lia|]. split; [exact P|]. split; [exact K | exact CO'].
      * split; [apply H|]. intros e' m' CO'. left. exists 20. split; [lia|]. split; [exact P|]. split; [exact K | split; [exact CO' | apply H]].
      * split; [apply H|]. intros e' m' CO'. left. exists 21. split; [lia|]. split; [exact P|]. split; [exact K | split; [exact CO' | apply H]].
    + destruct X as [->| ->]; cbn [holds] in H.
      * destruct H as [H|H]; [right; split; [exact CO|] | left; apply H]. intros e' m' CO'. left. exists 22. split; [lia|]. split; [exact P|]. split; [exact K | left; split; [apply H | exact CO']].
      * destruct H as [H|H]; [right; split; [exact CO|] | left; apply H]. intros e' m' CO'. left. exists 23. split; [lia|]. split; [exact P|]. split; [exact K | left; split; [apply H | exact CO']].
  - destruct C as [[W PC1]|[-> PC1]].
    + left. destruct W as [->|[->|[->| ->]]]; exact (proj1 (proj1 H)).
    + right. split; [apply H|]. intros e' m' CO'. right. left. exists 21. split; [right; auto|]. split; [exact RA1|]. split; [exact K | split; [exact CO' | apply H]].
Qed.

Theorem inside_run base burst rs e z m pm z' pm': inside rs e m -> stands base e z -> layout base m -> image base m pm -> bytes pm -> engine_step burst z pm z' pm' ->
  let x := vrun (e, m) (moved z z') in
  inside rs (fst x) (snd x) /\ stands base (fst x) z' /\ shaped m (snd x) /\ image base (snd x) pm' /\ bytes pm'.
Proof.
  intros IN ST LA IM BY X. destruct (inside_engine _ _ _ IN) as [[Q _]|[(mf & F & B) NEXT]]; [exfalso; exact (idle_run base _ _ _ _ _ _ Q ST X)|].
  destruct (busy_run base mf bs os bd od n vl (ca_pos CA) (frame_src _ F) (frame_dst _ F) (ca_apart CA) _ _ _ _ _ _ _ B ST LA IM BY X) as (B' & R). split; [|exact R]. apply NEXT. exists mf. auto.
Qed.

(** *** The return *)

Lemma returns copy_id se rs e m: Genv.find_symbol se copy_id = Some bc -> leaving rs e m ->
  exists lv, exec_instr nb ge driver_fn Pret rs m = Next' (rs#PC <- (rs RA)) m lv /\ inner_sp nb ((rs#PC <- (rs RA)) RSP) = Some lv /\
    copy_next copy_id se (rs0, m0) E0 (rs#PC <- (rs RA), m).
Proof.
  intros FS (P & SP1 & RA1 & SV & AX & Q & m1 & ST & OF). pose proof (ca_sp CA) as IS. destruct (inner_sp nb (rs0 RSP)) as [lv|] eqn:E; [|contradiction].
  exists lv. split; [cbn [exec_instr]; rewrite SP1, E; reflexivity|]. split; [change (inner_sp nb (rs RSP) = Some lv); rewrite SP1; exact E|].
  eapply copy_next_intro with (m1 := m1); try eassumption.
  - exact (ca_pc CA).
  - unfold asm_args, loc_arguments. change Archi.ptr64 with true. rewrite W64. cbn. rewrite <- (ca_src CA), <- (ca_dst CA), <- (ca_len CA). reflexivity.
  - exact (ca_ra CA).
  - exact (ca_pos CA).
  - exact (ca_read CA).
  - exact (ca_write CA).
  - exact (ca_apart CA).
  - eapply saved_same; [exact SV | callee].
Qed.

End CODE.

Lemma enters (ge: Genv.symtbl) nb bc rs0 m0 bs os bd od n vl e: called nb bc rs0 m0 bs os bd od n vl -> Archi.win64 = false -> quiet e ->
  exists sp rs' m', exec_instr nb ge driver_fn (Pallocframe 32 (Ptrofs.repr 8) (Ptrofs.repr 0)) rs0 m0 = Next rs' m' /\
    at_point bc rs0 m0 bs os bd od n vl sp 1 rs' e m'.
Proof.
  intros CA W64 Q. destruct (Mem.alloc m0 0 32) as [m1 sp] eqn:AL. pose proof (framed_alloc _ _ _ _ AL) as F1.
  destruct (frame_store m0 sp m1 Mptr 0 (rs0 RSP) F1) as (m2 & S2); [lia | change (size_chunk Mptr) with 8; lia | apply Z.divide_0_r |]. pose proof (framed_store _ _ _ _ _ _ _ _ F1 S2) as F2.
  destruct (frame_store m0 sp m2 Mptr 8 (rs0 RA) F2) as (m3 & S3); [lia | change (size_chunk Mptr) with 8; lia | exists 1; reflexivity |]. pose proof (framed_store _ _ _ _ _ _ _ _ F2 S3) as F3.
  exists sp. eexists _, m3. split.
  - cbn [exec_instr]. rewrite AL. change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 0)) with (Vptr sp (Ptrofs.repr 0)). change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 8)) with (Vptr sp (Ptrofs.repr 8)).
    rewrite slot_store, S2 by (reflexivity || lia). rewrite slot_store, S3 by (reflexivity || lia). reflexivity.
  - split; [unfold nextinstr; cbn; rewrite (ca_pc _ _ _ _ _ _ _ _ _ _ CA); reflexivity|]. split.
    { split; [reflexivity|]. intros r C. destruct r; cbn in C; rewrite ?W64 in C; try discriminate C; reflexivity. }
    split; [split; [exact Q | repeat split; lia]|]. split; [split; [exact F3|]; split|].
    + rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (right; left; change (size_chunk Mptr) with 8; lia). rewrite (Mem.load_store_same _ _ _ _ _ _ S2). f_equal.
      pose proof (ca_sp _ _ _ _ _ _ _ _ _ _ CA) as IS. destruct (rs0 RSP); try (exfalso; apply IS; reflexivity). reflexivity.
    + rewrite (Mem.load_store_same _ _ _ _ _ _ S3). f_equal. exact (ca_ra _ _ _ _ _ _ _ _ _ _ CA).
    + split; [exact (ca_src _ _ _ _ _ _ _ _ _ _ CA)|]. split; [exact (ca_dst _ _ _ _ _ _ _ _ _ _ CA) | exact (ca_len _ _ _ _ _ _ _ _ _ _ CA)].
Qed.

End DRIVER.
