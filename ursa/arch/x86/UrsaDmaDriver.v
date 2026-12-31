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
Require UrsaWords.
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
  intros L K. split; [split|].
  - exact (eq_trans (asm_ret_stack sg v rs) (proj1 K)).
  - eapply saved_same; [exact (proj2 K)|]. intros r C. apply asm_ret_saved. exact C.
  - unfold asm_ret. rewrite L. cbn [set_pair]. split; reflexivity.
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

(** ** The program *)

Section PROGRAM.

Variable copy_id: ident.
Variable me: int.
Variable depth: nat.
Variable burst: Z.
Variable p: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable base: Values.block -> Z.

Let q := with_driver copy_id (Internal (driver_fn me)) p.
Let sk := erase_program p.
Let se := Genv.symboltbl sk.
Notation L1 := (Asm.semantics p se).
Notation L2 := (Asm.semantics q se).
Notation ge1 := (Genv.globalenv se p).
Notation ge2 := (Genv.globalenv se q).
Notation dv := (dma me depth burst).
Notation src := (source copy_id lib p).
Notation cpu := (Smallstep.state (Asm.semantics q)).
Notation move := (move q lib se).
Notation cregs := (c_regs q).
Notation cmem := (c_mem q).
Notation ghist := (ghist dv q).
Notation gnow := (gnow dv q).
Notation g_cpu := (g_cpu dv q).
Notation shadow := (shadow me depth burst q).
Let DT := Asm.semantics_determinate q se.

(** What the program declares: [copy_next] and the two accessor functions, as
    functions that are elsewhere.  Their names are different, and they are
    not in the library. *)
Definition declares (id: ident) : Prop := exists n sg, (prog_defmap p) ! id = Some (Gfun (External (EF_external n sg))).
Record drives : Prop := {
  dr_abi: Archi.win64 = false;
  dr_copy: declares copy_id; dr_write: declares (mmio_write_ident MK_i64); dr_read: declares (mmio_read_ident MK_i64);
  dr_reads: forall kk, mmio_read_ident kk = mmio_read_ident MK_i64 -> kk = MK_i64;
  dr_writes: forall kk, mmio_write_ident kk = mmio_write_ident MK_i64 -> kk = MK_i64;
  dr_names: forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2;
  dr_copy_name: forall kk, copy_id <> mmio_read_ident kk /\ copy_id <> mmio_write_ident kk;
  dr_lib_copy: lib copy_id = None;
  dr_lib: forall kk, lib (mmio_read_ident kk) = None /\ lib (mmio_write_ident kk) = None
}.
Hypothesis DR: drives.
(** The program with the external call doesn't go wrong. *)
Hypothesis SAFE: forall beh, program_behaves src beh -> not_wrong beh.

Lemma declared id: declares id -> exists b n sg, Genv.find_symbol se id = Some b /\ Genv.find_funct_ptr ge1 b = Some (External (EF_external n sg)).
Proof.
  intros (n & sg & D). destruct (proj1 (Genv.find_info_symbol sk id (Gfun tt))) as (b & S & _); [unfold sk; rewrite erase_program_defmap, D; reflexivity|].
  change (Genv.find_symbol se id = Some b) in S. exists b, n, sg. split; [exact S|]. unfold Genv.find_funct_ptr. rewrite Genv.find_def_spec, (Genv.find_invert_symbol _ _ S), D. reflexivity.
Qed.

(** *** Outside the driver the two programs do the same *)

Lemma step_between p1 p2 nb rs m l t s': (forall b o, rs PC = Vptr b o -> Genv.find_funct_ptr (Genv.globalenv se p1) b = Genv.find_funct_ptr (Genv.globalenv se p2) b) ->
  Asm.step nb (Genv.globalenv se p1) (State rs m l) t s' -> Asm.step nb (Genv.globalenv se p2) (State rs m l) t s'.
Proof.
  intros E ST. inv ST; match goal with P: rs PC = _ |- _ => pose proof (E _ _ P) as E1 end; rewrite E1 in *.
  - eapply exec_step_internal; eauto.
  - eapply exec_step_builtin; eauto.
  - eapply exec_step_external; eauto.
Qed.

Lemma external_between p1 p2 rs m l x: (forall b o, rs PC = Vptr b o -> Genv.find_funct_ptr (Genv.globalenv se p1) b = Genv.find_funct_ptr (Genv.globalenv se p2) b) ->
  Asm.at_external (Genv.globalenv se p1) (State rs m l) x -> Asm.at_external (Genv.globalenv se p2) (State rs m l) x.
Proof.
  intros E AT. inversion AT as [rs1 m1 id sg F]; subst. econstructor. rewrite <- F. unfold Genv.find_funct. destruct (rs PC) as [| | | | |b o]; try reflexivity.
  destruct (Ptrofs.eq_dec o Ptrofs.zero); [|reflexivity]. symmetry. exact (E _ _ eq_refl).
Qed.

Lemma off_copy rs: (forall b o, rs PC = Vptr b o -> Genv.find_symbol se copy_id <> Some b) -> forall b o, rs PC = Vptr b o -> Genv.find_funct_ptr ge2 b = Genv.find_funct_ptr ge1 b.
Proof. intros N b o P. apply others_same. exact (N _ _ P). Qed.

(** *** Where the source is *)

(** The source at the call. *)
Definition at_copy (s: cpu) bc rs0 m0 bs os bd od n vl : Prop :=
  exists nb, s = (nb, State rs0 m0 true) /\ Genv.find_symbol se copy_id = Some bc /\ called nb bc rs0 m0 bs os bd od n vl.

Section REACHED.

Variables (s0: Closed.state src) (t0: trace) (s: Closed.state src).
Hypothesis I0: Closed.initial_state src s0.
Hypothesis R0: star (Closed.step src) tt s0 t0 s.
Hypothesis SUP: Mem.sup_include (fst s) (Mem.support (c_mem p s)).

(** An external call that is not in the library. *)
Lemma lib_names id b rs m t r: lib id = None -> Genv.find_symbol se id = Some b -> rs PC = Vptr b Ptrofs.zero -> env_asm lib se (rs, m) t r -> False.
Proof. intros N F P E. inv E. assert (b0 = b) by congruence. subst b0. match goal with F2: Genv.find_symbol se ?i = Some b |- _ => pose proof (Genv.find_symbol_injective se _ _ F2 F) end. congruence. Qed.

(** If the source is where [copy_next] is, it is at a call of it, that has an
    outcome. *)
Lemma source_copies bc o: Genv.find_symbol se copy_id = Some bc -> c_live p s = true -> c_regs p s PC = Vptr bc o -> exists rs0 m0 bs os bd od n vl, at_copy s bc rs0 m0 bs os bd od n vl.
Proof.
  intros FS LV PC0. destruct (dr_copy DR) as (nm & sg & D). destruct (driver_there copy_id (Internal (driver_fn me)) se p bc _ FS D) as [_ F1].
  destruct (safe_goes src SAFE _ _ _ I0 R0) as [(i & r & FI & FN)|(t & s' & ST)].
  - exfalso. destruct s as [nb x]. cbn in FN. inv FN. discriminate LV.
  - destruct s as [nb [rs m l]]. unfold c_live, c_regs, c_mem in *. cbn [fst snd asm_mem] in *. subst l. inversion ST as [s1 t1 s2 ST1|s1 x t1 r s2 AT E AF]; subst.
    + exfalso. destruct s' as [nb2 x2]. destruct ST1 as [ST1 _]. assert (F2: forall x, Genv.find_funct_ptr ge1 bc = Some x -> x = External (EF_external nm sg)) by congruence.
      inversion ST1 as [b1 ? ? ? ? ? ? ? ? P1 FI|b1 ? ? ? ? ? ? ? ? ? ? ? ? P1 FI|b1 ef ? ? ? ? ? ? ? ? P1 FI ? CALL]; subst; (assert (b1 = bc) by congruence; subst b1); apply F2 in FI; try discriminate FI. injection FI as ->. exact CALL.
    + destruct s' as [nb2 x2]. cbn in AT. inversion AT; subst x. destruct E as [E|E].
      * exfalso. inversion E as [b1 id1 n1 sg1 rs1 m1 tx res mx FS' LI PC' EC]; subst. assert (b1 = bc) by congruence. subst b1. pose proof (Genv.find_symbol_injective se _ _ FS' FS). pose proof (dr_lib_copy DR). congruence.
      * inversion E as [b1 rs' m' bs os bd od n vl m1 rs1 m2 FS' PC' ARG RAR POS LB RP AP SB OF P1 P2 P3 P4]; subst. assert (b1 = bc) by congruence. subst b1. destruct AF as [AF _]. inv AF.
        exists rs, m, bs, os, bd, od, n, vl, nb. split; [reflexivity|]. split; [exact FS|].
        unfold asm_args, loc_arguments in ARG. change Archi.ptr64 with true in ARG. rewrite (dr_abi DR) in ARG. cbn in ARG. injection ARG as A1 A2 A3.
        constructor; auto. rewrite <- P3. congruence.
Qed.

(** What the CPU does with the driver in the program: the same as the source,
    or it is at the driver. *)
Lemma move_cases t s': move s t s' ->
  Closed.step src tt s t s' \/ exists bc rs0 m0 bs os bd od n vl, at_copy s bc rs0 m0 bs os bd od n vl.
Proof.
  intros M. destruct (move_code q lib se _ _ _ M) as (LV & b & o & PC0 & _). destruct (classic (Genv.find_symbol se copy_id = Some b)) as [FS|N].
  { right. exists b. exact (source_copies b o FS LV PC0). }
  left. destruct s as [nb [rs m l]]. unfold c_regs in PC0. cbn [snd] in PC0. assert (OC: forall b1 o1, rs PC = Vptr b1 o1 -> Genv.find_funct_ptr ge2 b1 = Genv.find_funct_ptr ge1 b1) by (apply off_copy; congruence).
  destruct s' as [nb' x']. destruct M as [[ST E]|x r AT NM E [AF E2]].
  - apply cstep_prog. split; [exact (step_between _ _ _ _ _ _ _ _ OC ST) | exact E].
  - eapply cstep_env with (q := x) (r := r); [exact (external_between _ _ _ _ _ _ OC AT) | left; exact E | split; assumption].
Qed.

(** An access is in the driver only. *)
Lemma no_access x: Smallstep.at_external L2 s x -> mmio_asm se x -> False.
Proof.
  intros AT MM. destruct (ext_code q se _ _ AT) as (LV & b & o & PC0 & _). destruct s as [nb [rs m l]]. unfold c_regs, c_live in *. cbn [snd] in *. subst l.
  assert (AC: exists id, Genv.find_symbol se id = Some b /\ lib id = None /\ id <> copy_id /\ o = Ptrofs.zero).
  { inversion AT; subst x. inversion MM as [kk b1 rs1 m1 FS PC1|kk b1 rs1 m1 FS PC1]; subst; rewrite PC0 in PC1; injection PC1 as -> ->.
    - exists (mmio_read_ident kk). split; [exact FS|]. split; [apply (dr_lib DR)|]. split; [intros E; exact (proj1 (dr_copy_name DR kk) (eq_sym E)) | reflexivity].
    - exists (mmio_write_ident kk). split; [exact FS|]. split; [apply (dr_lib DR)|]. split; [intros E; exact (proj2 (dr_copy_name DR kk) (eq_sym E)) | reflexivity]. }
  destruct AC as (id & FS & LI & NC & ->).
  assert (OC: forall b1 o1, rs PC = Vptr b1 o1 -> Genv.find_funct_ptr ge2 b1 = Genv.find_funct_ptr ge1 b1).
  { apply off_copy. intros b1 o1 P1 F1. assert (b1 = b) by congruence. subst b1. exact (NC (Genv.find_symbol_injective se _ _ FS F1)). }
  assert (AT1: Smallstep.at_external L1 (nb, State rs m true) x) by exact (external_between _ _ _ _ _ _ OC AT). pose proof (Asm.semantics_determinate p se) as D1.
  destruct (safe_goes src SAFE _ _ _ I0 R0) as [(i & r & FI & FN)|(t & s' & ST)]; [exact (sd_final_noext D1 _ _ _ FN AT1)|].
  inversion ST as [s1 t1 s2 ST1|s1 x2 t1 r s2 A2 E AF]; subst; [eapply (sd_at_external_nostep D1); eauto|]. inversion A2; subst x2. destruct E as [E|E].
  - exact (lib_names _ _ _ _ _ _ LI FS PC0 E).
  - inversion E as [b1 rs' m' bs os bd od n vl m1 rs1 m2 FS' PC']; subst. assert (b1 = b) by congruence. subst b1. exact (NC (Genv.find_symbol_injective se _ _ FS FS')).
Qed.

(** The CPU can go on, or the program has ended. *)
Lemma goes_on: (exists i, gfinal q sk s i) \/ (exists t s', move s t s') \/ exists bc rs0 m0 bs os bd od n vl, at_copy s bc rs0 m0 bs os bd od n vl.
Proof.
  destruct (safe_goes src SAFE _ _ _ I0 R0) as [(i & r & FI & FN)|(t & s' & ST)]; [left; exists i, r; auto|]. right.
  assert (CO: c_live p s = true /\ exists b o, c_regs p s PC = Vptr b o).
  { inversion ST as [s1 t1 s2 ST1|s1 x t1 r s2 AT E AF]; subst; [destruct (move_code p lib se s t s' ltac:(apply move_prog; exact ST1)) as (A & b & o & B & _) | destruct (ext_code p se _ _ AT) as (A & b & o & B & _)]; eauto. }
  destruct CO as (LV & b & o & PC0). destruct (classic (Genv.find_symbol se copy_id = Some b)) as [FS|N].
  { right. exists b. exact (source_copies b o FS LV PC0). }
  left. exists t, s'. pose proof no_access as NA. destruct s as [nb [rs m l]]. unfold c_regs in PC0. cbn [snd] in PC0.
  assert (OC: forall b1 o1, rs PC = Vptr b1 o1 -> Genv.find_funct_ptr ge1 b1 = Genv.find_funct_ptr ge2 b1) by (intros b1 o1 P1; symmetry; revert b1 o1 P1; apply off_copy; congruence).
  destruct s' as [nb' x']. inversion ST as [s1 t1 s2 ST1|s1 x t1 r s2 AT E AF]; subst.
  - destruct ST1 as [ST1 E]. apply move_prog. split; [exact (step_between _ _ _ _ _ _ _ _ OC ST1) | exact E].
  - destruct AF as [AF E2]. pose proof (external_between _ _ _ _ _ _ OC AT) as A2. destruct E as [E|E].
    + eapply move_lib with (r := r); [exact A2 | | exact E | split; assumption]. intros MM. exact (NA x A2 MM).
    + exfalso. inversion AT; subst x. inversion E as [b1 rs' m' bs os bd od n vl m1 rs1 m2 FS' PC']; subst. apply N. change (Genv.find_symbol se copy_id = Some b1) in FS'. congruence.
Qed.

End REACHED.

(** ** The two runs *)

Lemma driver_at bc: Genv.find_symbol se copy_id = Some bc -> Genv.find_funct_ptr ge2 bc = Some (Internal (driver_fn me)).
Proof. intros FS. destruct (dr_copy DR) as (nm & sg & D). exact (proj1 (driver_there copy_id (Internal (driver_fn me)) se p bc _ FS D)). Qed.

(** At an instruction of the driver the CPU executes it. *)
Lemma executes nb bc k rs m i rs1 m1 lv: Genv.find_symbol se copy_id = Some bc -> 0 <= k <= 25 -> rs PC = Vptr bc (Ptrofs.repr k) -> find_instr k (driver_code me) = Some i ->
  exec_instr nb ge2 (driver_fn me) i rs m = Next' rs1 m1 lv ->
  move (nb, State rs m true) E0 (nb, State rs1 m1 lv) /\ forall t s', move (nb, State rs m true) t s' -> t = E0 /\ s' = (nb, State rs1 m1 lv).
Proof.
  intros FS R P FI EX. assert (DA: forall x, Genv.find_funct_ptr ge2 bc = Some x -> x = Internal (driver_fn me)) by (rewrite (driver_at _ FS); congruence).
  assert (U: Ptrofs.unsigned (Ptrofs.repr k) = k) by (apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; change Ptrofs.modulus with (2 ^ 64); lia).
  split.
  - apply move_prog. split; [|reflexivity]. eapply exec_step_internal; [exact P | exact (driver_at _ FS) | rewrite U; exact FI | exact EX].
  - intros t [nb' x'] [[ST E]|x r AT _ _ _]; [subst nb'|exfalso].
    + inversion ST as [b1 o1 f1 i1 ? ? ? ? ? P1 F1 I1 E1|b1 o1 f1 ef1 a1 r1 ? ? v1 ? v2 ? ? P1 F1 I1|b1 ef1 a1 r1 ? ? ? ? ? ? P1 F1]; subst; rewrite P in P1; inversion P1; subst; apply DA in F1; try discriminate F1; injection F1 as ->.
      * rewrite U in I1. cbn [fn_code driver_fn] in I1. rewrite FI in I1. injection I1 as <-. pose proof (eq_trans (eq_sym EX) E1) as E2. injection E2 as <- <- <-. auto.
      * rewrite U in I1. cbn [fn_code driver_fn] in I1. rewrite FI in I1. injection I1 as ->. discriminate EX.
    + inversion AT as [rs2 m2 id sg F]; subst. rewrite P in F. unfold Genv.find_funct in F. destruct (Ptrofs.eq_dec _ _); [apply DA in F; discriminate | discriminate].
Qed.

(** At a call of the driver the CPU is at an access. *)
Lemma accesses bc bw br rs0 m0 bs os bd od n vl sp k rs e m nb ml: Genv.find_symbol se (mmio_write_ident MK_i64) = Some bw -> Genv.find_symbol se (mmio_read_ident MK_i64) = Some br ->
  at_call me bc bw br rs0 m0 bs os bd od n vl sp k rs e m -> Smallstep.at_external L2 (nb, State rs ml true) (rs, ml) /\ mmio_asm se (rs, ml).
Proof.
  intros BW BR (C & _). assert (A: forall id b, declares id -> id <> copy_id -> Genv.find_symbol se id = Some b -> rs PC = Vptr b Ptrofs.zero -> Smallstep.at_external L2 (nb, State rs ml true) (rs, ml)).
  { intros id b DE NE FS P. destruct (declared _ DE) as (b1 & nm & sg & FS1 & F1). assert (b1 = b) by congruence. subst b1.
    apply (at_external_intro ge2 rs ml nm sg). rewrite P. unfold Genv.find_funct. destruct (Ptrofs.eq_dec _ _); [|congruence]. rewrite <- F1. apply others_same.
    intros FC. exact (NE (Genv.find_symbol_injective se _ _ FS FC)). }
  destruct C as [[_ P]|[_ P]].
  - split; [exact (A _ _ (dr_write DR) (not_eq_sym (proj2 (dr_copy_name DR _))) BW P) | eapply mmio_asm_write; eassumption].
  - split; [exact (A _ _ (dr_read DR) (not_eq_sym (proj1 (dr_copy_name DR _))) BR P) | eapply mmio_asm_read; eassumption].
Qed.

(** The source [s], and the CPU [c] with the shadow [e], [m]. *)
Inductive matched (s c: cpu) (e: engine val) (m: mem) : Prop :=
  (* the same state, and the engine has nothing to do *)
  | ma_out: c = s -> m = cmem c -> quiet e -> matched s c e m
  (* the source is at a call, and the CPU in the driver *)
  | ma_in bc rs0 m0 bs os bd od n vl nb sp rs ml:
      s = (nb, State rs0 m0 true) -> Genv.find_symbol se copy_id = Some bc -> called nb bc rs0 m0 bs os bd od n vl ->
      c = (nb, State rs ml true) -> ~ Mem.sup_In sp nb ->
      (exists bw br, Genv.find_symbol se (mmio_write_ident MK_i64) = Some bw /\ Genv.find_symbol se (mmio_read_ident MK_i64) = Some br /\
        inside me bc bw br rs0 m0 bs os bd od n vl sp rs e m) -> matched s c e m.

Record inv (s0: Closed.state src) (t: trace) (h: ghist) : Prop := {
  in_run: exists s, star (Closed.step src) tt s0 t s /\ Mem.sup_include (fst s) (Mem.support (c_mem p s)) /\ matched s (g_cpu (gnow h)) (fst (shadow h)) (snd (shadow h));
  in_stands: stands base (fst (shadow h)) (g_dev _ _ (gnow h));
  in_layout: layout base (snd (shadow h));
  in_image: image base (snd (shadow h)) (g_pm _ _ (gnow h));
  in_bytes: bytes (g_pm _ _ (gnow h));
  in_shaped: shaped (cmem (g_cpu (gnow h))) (snd (shadow h));
  in_shows: shows base (cregs (g_cpu (gnow h))) (g_regs _ _ (gnow h))
}.

(** One step of the CPU. *)
Lemma cpu_follows s0 t s c e m t2 s': Closed.initial_state src s0 -> star (Closed.step src) tt s0 t s -> Mem.sup_include (fst s) (Mem.support (c_mem p s)) ->
  matched s c e m -> move (with_memory q c m) t2 s' ->
  exists s2, star (Closed.step src) tt s0 (t ** t2) s2 /\ Mem.sup_include (fst s2) (Mem.support (c_mem p s2)) /\ matched s2 s' e (cmem s').
Proof.
  intros I0 R SUP MA M. destruct MA as [-> -> Q|bc rs0 m0 bs os bd od n vl nb sp rs ml -> FS CA -> NS (bw & br & BW & BR & IN)].
  - rewrite wm_same in M. destruct (move_cases _ _ _ I0 R SUP _ _ M) as [ST|(bc & rs0 & m0 & bs & os & bd & od & n & vl & nb & E & FS & CA)].
    + exists s'. split; [eapply star_right; [exact R | exact ST | reflexivity]|]. split; [|apply ma_out; auto].
      rewrite (move_nb q lib sk _ _ _ M). intros b V. exact (proj1 (move_shrinks q lib se _ _ _ M) b (SUP b V)).
    + subst s. destruct (enters me ge2 nb bc rs0 m0 bs os bd od n vl e CA (dr_abi DR) Q) as (sp & rs1 & m1 & EX & AP).
      destruct (executes nb bc 0 rs0 m0 _ _ _ _ FS ltac:(lia) (ca_pc _ _ _ _ _ _ _ _ _ _ CA) eq_refl EX) as [_ U]. destruct (U _ _ M) as [-> ->].
      exists (nb, State rs0 m0 true). rewrite E0_right. split; [exact R|]. split; [exact SUP|].
      destruct (declared _ (dr_write DR)) as (bw & _ & _ & BW & _). destruct (declared _ (dr_read DR)) as (br & _ & _ & BR & _).
      eapply ma_in; try eassumption; try reflexivity.
      * intros V. destruct AP as (_ & _ & H). cbn [holds] in H. destruct H as (_ & (F & _) & _). exact (fr_new _ _ _ _ F (ca_nb _ _ _ _ _ _ _ _ _ _ CA _ V)).
      * exists bw, br. split; [exact BW|]. split; [exact BR|]. left. exists 1. split; [lia | exact AP].
  - change (with_memory q (nb, State rs ml true) m) with (nb, State rs m true) in M. destruct IN as [(k & RK & AP)|[(k & AC)|LV]].
    + destruct (point_runs me ge2 nb bc bw br BW BR (dr_abi DR) rs0 m0 bs os bd od n vl CA sp k rs e m RK AP) as (i & rs1 & m1 & (k1 & RK1 & P & FI) & EX & IN).
      destruct (executes nb bc k1 rs m _ _ _ _ FS ltac:(lia) P FI EX) as [_ U]. destruct (U _ _ M) as [-> ->].
      exists (nb, State rs0 m0 true). rewrite E0_right. split; [exact R|]. split; [exact SUP|]. eapply ma_in; try eassumption; try reflexivity. exists bw, br. auto.
    + exfalso. destruct (accesses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nb m BW BR AC) as [AT MM]. destruct M as [ST|x r AT2 NM _ _]; [eapply (sd_at_external_nostep DT); eauto|].
      rewrite (sd_at_external_determ DT _ _ _ AT2 AT) in NM. exact (NM MM).
    + destruct (returns me ge2 nb bc (dr_abi DR) rs0 m0 bs os bd od n vl CA copy_id se rs e m FS LV) as (lv & EX & IS & CN).
      destruct (executes nb bc 25 rs m _ _ _ _ FS ltac:(lia) (proj1 LV) eq_refl EX) as [_ U]. destruct (U _ _ M) as [-> ->].
      destruct LV as (P & SP1 & RA1 & SV & AX & Q & m1 & ST & OF). assert (SI: Mem.sup_include (Mem.support m0) (Mem.support m)) by (rewrite <- (Mem.support_storebytes _ _ _ _ _ ST); exact (of_support _ _ OF)).
      exists (nb, State (rs#PC <- (rs RA)) m lv). split; [eapply star_right; [exact R | | reflexivity]|].
      { eapply cstep_env with (q := (rs0, m0)); [| right; exact CN | split; [|reflexivity]; econstructor; [exact SI | exact IS]].
        destruct (declared _ (dr_copy DR)) as (b1 & nm & sg & FS1 & F1). assert (b1 = bc) by congruence. subst b1.
        apply (at_external_intro ge1 rs0 m0 nm sg). rewrite (ca_pc _ _ _ _ _ _ _ _ _ _ CA). unfold Genv.find_funct. destruct (Ptrofs.eq_dec _ _); [exact F1 | congruence]. }
      split; [intros b V; exact (SI b (ca_nb _ _ _ _ _ _ _ _ _ _ CA b V))|]. apply ma_out; auto.
Qed.

(** *** At an access *)

(** The CPU is at the call [k] of the driver, to the function [id]. *)
Inductive accessing (s c: cpu) (e: engine val) (m: mem) (id: ident) : Prop :=
  | ac_intro bc rs0 m0 bs os bd od n vl nb sp rs ml bw br k:
      s = (nb, State rs0 m0 true) -> Genv.find_symbol se copy_id = Some bc -> called nb bc rs0 m0 bs os bd od n vl ->
      c = (nb, State rs ml true) -> ~ Mem.sup_In sp nb ->
      Genv.find_symbol se (mmio_write_ident MK_i64) = Some bw -> Genv.find_symbol se (mmio_read_ident MK_i64) = Some br ->
      at_call me bc bw br rs0 m0 bs os bd od n vl sp k rs e m ->
      (is_write k /\ id = mmio_write_ident MK_i64) \/ (k = 21 /\ id = mmio_read_ident MK_i64) -> accessing s c e m id.

Lemma at_access s0 t s c e m id: Closed.initial_state src s0 -> star (Closed.step src) tt s0 t s -> Mem.sup_include (fst s) (Mem.support (c_mem p s)) ->
  matched s c e m -> calls q sk c id -> (exists kk, id = mmio_read_ident kk \/ id = mmio_write_ident kk) -> accessing s c e m id.
Proof.
  intros I0 R SUP MA (AT & b & FS & P) ID. destruct MA as [-> -> _|bc rs0 m0 bs os bd od n vl nb sp rs ml -> FC CA -> NS (bw & br & BW & BR & IN)].
  { exfalso. apply (no_access _ _ _ I0 R SUP _ AT). destruct ID as (kk & [->| ->]); [eapply mmio_asm_read | eapply mmio_asm_write]; eassumption. }
  change (rs PC = Vptr b Ptrofs.zero) in P.
  assert (NC: forall k, rs PC <> Vptr bc (Ptrofs.repr k)).
  { intros k P2. rewrite P in P2. injection P2 as -> _. pose proof (Genv.find_symbol_injective se _ _ FS FC) as E. destruct ID as (kk & [->| ->]); [exact (proj1 (dr_copy_name DR kk) (eq_sym E)) | exact (proj2 (dr_copy_name DR kk) (eq_sym E))]. }
  destruct IN as [(k & _ & P2 & _)|[(k & AC)|(P2 & _)]]; [destruct (NC _ P2) | | destruct (NC _ P2)].
  eapply ac_intro with (k := k); try eassumption; try reflexivity.
  destruct AC as (C & _). destruct C as [[W P2]|[-> P2]]; [left | right]; (split; [auto|]); apply (Genv.find_symbol_injective se _ _ FS); congruence.
Qed.

Lemma returns_live nb sp rs (ml: mem) (rs': regset) (m': mem): ~ Mem.sup_In sp nb -> rs' RSP = Vptr sp Ptrofs.zero -> Mem.sup_include (Mem.support ml) (Mem.support m') ->
  Smallstep.after_external L2 (nb, State rs ml true) (rs', m') (nb, State rs' m' true).
Proof.
  intros NS SP1 SI. split; [|reflexivity]. econstructor; [exact SI|]. rewrite SP1. cbn [inner_sp]. destruct (Mem.sup_dec sp nb); [contradiction | reflexivity].
Qed.

Lemma index_word k: 0 <= index k <= 4 -> Int.unsigned (Int.repr (index k)) = index k.
Proof. intros R. apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. lia. Qed.

(** *** All steps *)

Notation B := (device_board dv base q lib sk).
Notation reads := (reads_as me depth burst q).

Lemma inv_step s0 t h l t2 g: Closed.initial_state src s0 -> inv s0 t h -> gstep dv base q lib sk (reads h) l (gnow h) t2 g -> gplaced dv base q (gnow h) g ->
  inv s0 (t ** t2) (GThen dv q h l t2 g).
Proof.
  intros I0 [(s & R & SUP & MA) ST LA IM BY SH SW] X PL.
  pose proof (step_shows _ _ _ _ _ _ _ _ _ _ X SW) as SW'.
  assert (SURJ: shadow h = (fst (shadow h), snd (shadow h))) by apply surjective_pairing.
  unfold reads_as in X. remember (gnow h) as g0 eqn:G0.
  destruct X as [c r d pm m t2 c' r' pm' [-> _] RD M SH2 IM2 BY2 AG|c r d pm x req d' pm' RQ RUN|c r d pm kk i z d' pm' v m c' GE DR' [-> ->] EV RD AF|c r d pm kk i v z d' pm' c' PU DW AF];
    cbn [UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm] in *.
  - (* the CPU *)
    destruct (cpu_follows _ _ _ _ _ _ _ _ I0 R SUP MA M) as (s2 & R2 & SUP2 & MA2).
    constructor; cbn [UrsaDmaCopy.shadow UrsaAnyDevice.gnow UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm fst snd]; auto.
    + eauto.
    + eapply (move_layout base q lib sk c (snd (shadow h))); [| exact SH | exact M | exact PL]. exact (shaped_layout _ _ _ (shaped_sym _ _ SH) LA).
    + exact (shaped_refl base _).
  - (* the engine *)
    destruct MA as [E1 E2 Q|bc rs0 m0 bs os bd od n vl nb sp rs ml E1 FC CA E2 NS (bw & br & BW & BR & IN)]; [exfalso; exact (idle_run base _ _ _ _ _ _ (proj1 Q) ST RUN)|].
    destruct (inside_run me nb bc bw br rs0 m0 bs os bd od n vl CA sp base _ _ _ _ _ _ _ _ IN ST LA IM BY RUN) as (IN' & ST' & SH' & IM' & BY').
    rewrite <- SURJ in *. rewrite E0_right.
    constructor; cbn [UrsaDmaCopy.shadow UrsaAnyDevice.gnow UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm]; rewrite <- ?G0; cbn [UrsaAnyDevice.g_dev]; auto.
    + exists s. split; [exact R|]. split; [exact SUP|]. eapply ma_in; try eassumption. exists bw, br. auto.
    + exact (shaped_layout _ _ _ SH' LA).
    + exact (shaped_trans _ _ _ SH SH').
  - (* an answer *)
    destruct GE as [CL ARG]. destruct (at_access _ _ _ _ _ _ _ I0 R SUP MA CL ltac:(eauto)) as [bc rs0 m0 bs os bd od n vl nb sp rs ml bw br k -> FC CA -> NS BW BR AC KI].
    destruct KI as [[_ E]|[-> E]]; [destruct (dr_names DR _ _ E)|]. apply (dr_reads DR) in E. subst kk.
    pose proof AC as CR. apply call_regs in CR. destruct CR as (R1 & R2 & K & _). change (asm_args (mmio_read_sig MK_i64) rs ml = Vint (fst i) :: Vint (snd i) :: nil) in ARG.
    rewrite (args_read (dr_abi DR)), R1, R2 in ARG. injection ARG as I1 I2. destruct DR' as (_ & ER & ->). rewrite <- I2 in *. change (Int.unsigned (Int.repr (index 21))) with COMPLETE in *.
    destruct (stands_read base _ _ _ _ _ ST ER) as (EV' & ST'). pose proof AC as AP. eapply after_read in AP.
    assert (C2: c' = (nb, State (asm_ret (mmio_read_sig MK_i64) (fst (engine_read (Vlong Int64.zero) COMPLETE (fst (shadow h)))) rs) (snd (shadow h)) true)).
    { apply (sd_after_external_determ DT _ _ _ _ AF). apply returns_live with (sp := sp); [exact NS | exact (proj1 (proj1 (proj2 AP))) | rewrite <- (proj1 SH); intros y Y; exact Y]. }
    subst c'. rewrite E0_right.
    constructor; cbn [UrsaDmaCopy.shadow UrsaAnyDevice.gnow UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm fst snd]; rewrite <- ?I2; auto.
    + exists (nb, State rs0 m0 true). split; [exact R|]. split; [exact SUP|]. eapply ma_in; try eassumption; try reflexivity. exists bw, br. split; [exact BW|]. split; [exact BR|]. left. exists 22. split; [lia | exact AP].
    + exact (shaped_refl base _).
  - (* a write *)
    destruct PU as [CL ARG]. destruct (at_access _ _ _ _ _ _ _ I0 R SUP MA CL ltac:(eauto)) as [bc rs0 m0 bs os bd od n vl nb sp rs ml bw br k -> FC CA -> NS BW BR AC KI].
    destruct KI as [[W E]|[_ E]]; [|destruct (dr_names DR _ _ (eq_sym E))]. apply (dr_writes DR) in E. subst kk.
    pose proof AC as CR. apply call_regs in CR. destruct CR as (R1 & R2 & K & RI). change (asm_args (mmio_write_sig MK_i64) rs ml = Vint (fst i) :: Vint (snd i) :: v :: nil) in ARG.
    rewrite (args_write (dr_abi DR)), R1, R2 in ARG. injection ARG as I1 I2 _. destruct DW as (_ & EW & ->). rewrite (data_is (dr_abi DR)) in *. rewrite <- I2, (index_word _ RI) in EW.
    destruct (stands_write base _ _ _ _ _ _ _ ST (SW RDX) EW) as (e' & EW' & ST'). change (cregs (nb, State rs ml true) RDX) with (rs RDX) in EW'.
    pose proof AC as AP. eapply after_write in AP; [| exact CA | exact W | exact EW'].
    assert (C2: c' = (nb, State (asm_ret (mmio_write_sig MK_i64) Vundef rs) ml true)).
    { apply (sd_after_external_determ DT _ _ _ _ AF). apply returns_live with (sp := sp); [exact NS | exact (proj1 (proj1 (proj2 AP))) | intros y Y; exact Y]. }
    subst c'. rewrite E0_right.
    constructor; cbn [UrsaDmaCopy.shadow UrsaAnyDevice.gnow UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm]; rewrite <- ?G0, <- ?I2, ?(index_word _ RI), ?(data_is (dr_abi DR)); cbn [UrsaAnyDevice.g_cpu];
      change (c_regs q (nb, State rs ml true) RDX) with (rs RDX); rewrite ?EW'; cbn [fst snd]; auto.
    exists (nb, State rs0 m0 true). split; [exact R|]. split; [exact SUP|]. eapply ma_in; try eassumption; try reflexivity. exists bw, br. split; [exact BW|]. split; [exact BR|]. left. exists (k + 1).
    split; [destruct W as [->|[->|[->| ->]]]; lia | exact AP].
Qed.

Lemma start_asm_once x y: start_asm sk x -> start_asm sk y -> x = y.
Proof. intros X Y. inv X. inv Y. congruence. Qed.

(** The source starts in the state of the CPU.  The driver can't be [main]:
    the source could not start. *)
Lemma inv_start h0: Closed.initial_state (B reads) h0 -> exists s0, Closed.initial_state src s0 /\ inv s0 E0 h0.
Proof.
  intros (g & -> & (x & SA & IS) & [Q1 Q2] & LA & IM & BY & SH). destruct g as [c r d pm]. cbn [UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm] in *. exists c.
  assert (I0: Closed.initial_state src c).
  { destruct (classic (exists s1, Closed.initial_state src s1)) as [(s1 & y & SA1 & IS1)|N]; [|exfalso; apply (SAFE (Goes_wrong E0)); apply program_goes_initially_wrong; intros s1 X; eauto].
    pose proof (start_asm_once _ _ SA SA1). subst y. exists x. split; [exact SA|]. destruct c as [nb c], s1 as [nb1 s1]. destruct IS as [IS E]. destruct IS1 as [IS1 _]. split; [|exact E].
    inversion IS1 as [rs m f1 F1 A1 A2]; subst x. inversion IS as [rs' m' f2 F2 A3 A4 E3]; subst. econstructor; eassumption. }
  split with (1 := I0). constructor; cbn [UrsaDmaCopy.shadow UrsaAnyDevice.gnow UrsaAnyDevice.g_cpu UrsaAnyDevice.g_regs UrsaAnyDevice.g_dev UrsaAnyDevice.g_pm fst snd]; auto.
  - exists c. split; [apply star_refl|]. split; [|apply ma_out; [reflexivity | reflexivity | split; reflexivity]].
    destruct c as [nb c]. destruct IS as [IS E]. inv IS. intros b V. exact V.
  - constructor; cbn; auto; [rewrite Q1 | rewrite Q2]; constructor.
  - exact (shaped_refl base _).
Qed.

Lemma inv_star s0 h t2 h': Closed.initial_state src s0 -> star (Closed.step (B reads)) tt h t2 h' -> forall t, inv s0 t h -> inv s0 (t ** t2) h'.
Proof.
  intros I0. induction 1 as [h|h1 t1 h2 t2 h3 t3 ST _ IH E]; intros t I; [rewrite E0_right; exact I|]. subst t3. rewrite <- Eapp_assoc. apply IH. inv ST. eapply inv_step; eassumption.
Qed.

(** The strategy is good. *)
Theorem dma_good h0 t h: Closed.initial_state (B reads) h0 -> star (Closed.step (B reads)) tt h0 t h -> good dv base q lib sk src reads t h.
Proof.
  intros IH ST. destruct (inv_start _ IH) as (s0 & I0 & INV0). pose proof (inv_star _ _ _ _ I0 ST _ INV0) as INV. change (E0 ** t) with t in INV.
  destruct INV as [(s & R & SUP & MA) STA LA IM BY SH SW]. set (c := g_cpu (gnow h)) in *. set (m := snd (shadow h)) in *. set (e := fst (shadow h)) in *.
  assert (RD: reading base (cmem c) (g_pm dv q (gnow h)) m) by (split; [exact SH | exact IM]).
  assert (GO: forall t' s', move (with_memory q c m) t' s' -> exists m' t' s', reads h (GCpu dv) Vundef m' /\ reading base (cmem c) (g_pm dv q (gnow h)) m' /\ move (with_memory q c m') t' s').
  { intros t' s' M. exists m, t', s'. split; [split; [reflexivity | exact I]|]. split; [exact RD | exact M]. }
  assert (ACC: forall id, calls q sk c id -> (exists kk, id = mmio_read_ident kk \/ id = mmio_write_ident kk) -> accessing s c e m id) by (intros id CL ID; exact (at_access _ _ _ _ _ _ _ I0 R SUP MA CL ID)).
  constructor; fold c.
  - exact (run_events src _ _ _ I0 R).
  - intros i F. destruct MA as [E _ _|bc rs0 m0 bs os bd od n vl nb sp rs ml E1 FC CA E2 NS IN].
    + eapply program_runs; [exact I0|]. eapply state_terminates; [exact R|]. destruct F as (r & A & F). exists r. rewrite E in F. auto.
    + exfalso. apply final_facts in F. destruct F as [F _]. rewrite E2 in F. discriminate F.
  - destruct MA as [E EM Q|bc rs0 m0 bs os bd od n vl nb sp rs ml E1 FC CA E2 NS (bw & br & BW & BR & IN)].
    + destruct (goes_on _ _ _ I0 R SUP) as [F|[(t' & s' & M)|(bc & rs0 & m0 & bs & os & bd & od & n & vl & nb & E1 & FC & CA)]]; rewrite <- E in *.
      * left. exact F.
      * right. left. apply (GO t' s'). rewrite EM, wm_same. exact M.
      * right. left. destruct (enters me ge2 nb bc rs0 m0 bs os bd od n vl e CA (dr_abi DR) Q) as (sp & rs1 & m1 & EX & _).
        destruct (executes nb bc 0 rs0 m0 _ _ _ _ FC ltac:(lia) (ca_pc _ _ _ _ _ _ _ _ _ _ CA) eq_refl EX) as [M _]. eapply GO. rewrite EM, wm_same, E1. exact M.
    + right. destruct IN as [(k & RK & AP)|[(k & AC)|LV]].
      * left. destruct (point_runs me ge2 nb bc bw br BW BR (dr_abi DR) rs0 m0 bs os bd od n vl CA sp k rs e m RK AP) as (i & rs1 & m1 & (k1 & RK1 & P & FI) & EX & _).
        destruct (executes nb bc k1 rs m _ _ _ _ FC ltac:(lia) P FI EX) as [M _]. eapply GO. rewrite E2. exact M.
      * right. exists (rs, ml). rewrite E2. exact (accesses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nb ml BW BR AC).
      * left. destruct (returns me ge2 nb bc (dr_abi DR) rs0 m0 bs os bd od n vl CA copy_id se rs e m FC LV) as (lv & EX & _).
        destruct (executes nb bc 25 rs m _ _ _ _ FC ltac:(lia) (proj1 LV) eq_refl EX) as [M _]. eapply GO. rewrite E2. exact M.
  - intros kk CL. destruct (ACC _ CL ltac:(eauto)) as [bc rs0 m0 bs os bd od n vl nb sp rs ml bw br k _ FC CA E2 NS BW BR AC KI].
    destruct KI as [[_ E]|[-> E]]; [destruct (dr_names DR _ _ E)|]. apply (dr_reads DR) in E. subst kk. pose proof AC as CR. apply call_regs in CR. destruct CR as (R1 & R2 & _).
    exists (me, Int.repr (index 21)). split; [exact CL|]. rewrite E2. change (asm_args (mmio_read_sig MK_i64) rs ml = Vint me :: Vint (Int.repr (index 21)) :: nil). rewrite (args_read (dr_abi DR)), R1, R2. reflexivity.
  - intros kk CL. destruct (ACC _ CL ltac:(eauto)) as [bc rs0 m0 bs os bd od n vl nb sp rs ml bw br k _ FC CA E2 NS BW BR AC KI].
    destruct KI as [[W E]|[_ E]]; [|destruct (dr_names DR _ _ (eq_sym E))]. apply (dr_writes DR) in E. subst kk. pose proof AC as CR. apply call_regs in CR. destruct CR as (R1 & R2 & K & _). split.
    + exists (me, Int.repr (index k)), (rs RDX). split; [exact CL|]. rewrite E2. change (asm_args (mmio_write_sig MK_i64) rs ml = Vint me :: Vint (Int.repr (index k)) :: rs RDX :: nil). rewrite (args_write (dr_abi DR)), R1, R2. reflexivity.
    + rewrite E2. eexists. apply returns_live with (sp := sp); [exact NS | rewrite UrsaWords.asm_ret_sp; exact (proj1 K) | intros y Y; exact Y].
  - intros kk i z d' pm' [CL ARG] (_ & ER & ->). destruct (ACC _ CL ltac:(eauto)) as [bc rs0 m0 bs os bd od n vl nb sp rs ml bw br k _ FC CA E2 NS BW BR AC KI].
    destruct KI as [[_ E]|[-> E]]; [destruct (dr_names DR _ _ E)|]. apply (dr_reads DR) in E. subst kk. destruct (stands_read base _ _ _ _ _ STA ER) as (EV & _).
    pose proof AC as CR. apply call_regs in CR. destruct CR as (_ & _ & K & _).
    exists (fst (engine_read (Vlong Int64.zero) (Int.unsigned (snd i)) e)), m. eexists. split; [split; reflexivity|]. split; [exact EV|]. split; [exact RD|]. rewrite E2 in *.
    apply returns_live with (sp := sp); [exact NS | rewrite UrsaWords.asm_ret_sp; exact (proj1 K) | rewrite <- (proj1 SH); intros y Y; exact Y].
Qed.

End PROGRAM.

(** ** The theorem *)

(** Every strategy: the program with the driver, next to the engine, does only
    what the program with the external call does. *)
Theorem dma_any_strategy copy_id me depth burst p lib base:
  let q := with_driver copy_id (Internal (driver_fn me)) p in let sk := erase_program p in let se := Genv.symboltbl sk in let ge := Genv.globalenv se q in
  let src := source copy_id lib p in
  drives copy_id p lib ->
  (forall beh, program_behaves src beh -> not_wrong beh) ->
  (* as in [UrsaAnyStrategy.ursa_any_strategy] *)
  code_apart base ge ->
  (forall ef, used ge ef -> respects base se ef) ->
  (forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg)) ->
  forall pi, let B := device_board (dma me depth burst) base q lib sk pi in
    forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
      only_source (dma me depth burst) base q lib sk src pi t h.
Proof.
  intros q sk se ge src DR SAFE APART RESP RLIB pi B h0 t h I ST.
  exact (any_strategy (dma me depth burst) base q lib sk APART RESP RLIB src (reads_as me depth burst q) (dma_good copy_id me depth burst p lib base DR SAFE) pi h0 t h I ST).
Qed.
