(** * Ursa Major: any processor that implements CompCert's assembly

    The theorems about boards have CompCert's assembly semantics as the CPU:
    its registers and memory hold values, a strategy says which words of the
    units are addresses, and what the CPU stores is in the units' memory at
    once.  Here the CPU is a [processor]: a machine about which nothing is
    known but its steps, its view of the memory as bytes, and what it does on the
    units' bus, in words.  The memory behind the units' port is another array of
    bytes.

    What is assumed of the two is said in Rocq:

    - [implements]: the processor does what the assembly semantics says, where
      it says something, under any reading of its words as values.
    - [pr_step], the memory: when the CPU is at a register of a unit, the
      port's memory is the CPU's view.  At other times it can be
      anything.  And when the CPU has read a register, its view is the port's
      memory.  This is what the barriers of ursa/board/ursa_barriers.h and a
      coherent port are for.

    [ursa_processor]: such a processor next to the netlists of the units and of
    their wrappers does what the CompCert C source does, until there is no room for
    a block of memory.  There is no strategy in it: the proof uses the one of
    [UrsaBoardNetEndless.ursa_board_net_runs].  [bits_cpu_implements]: there are
    such processors. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Asm Clight.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical ClassicalEpsilon.
Require Import UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard.
Require Import UrsaAdapterLive UrsaBoardEndless.
Require Import Conventions Conventions2 PregClass UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless.
Import ListNotations.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaOneReq UrsaBoardNet UrsaBoardNetEndless.

Local Open Scope Z_scope.

(** ** Processors *)

(** What the CPU asks for on the bus of the units: the kind of access, the
    unit and the register, and the word to write. *)
Inductive bus_op : Type :=
  | BRead (kk: mmio_kind) (u j: int)
  | BWrite (kk: mmio_kind) (u j: int) (z: Z).

Record processor : Type := mkproc {
  pstate: Type;
  p_view: pstate -> Z -> Z;                     (**r the bytes that its loads would get *)
  p_bus: pstate -> option bus_op;               (**r the access to a unit that it is at *)
  p_done: pstate -> option int;                 (**r the program has ended *)
  p_step: pstate -> trace -> pstate -> Prop;    (**r a step without the units *)
  p_read: pstate -> Z -> (Z -> Z) -> pstate -> Prop;   (**r it gets a word, and its view is now this *)
  p_wrote: pstate -> pstate -> Prop             (**r its write is done *)
}.

Section PROCESSOR.

Variable base: Values.block -> Z.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation asks := (asks asm p1).
Notation cmem := (c_mem asm).
Notation move := (move asm lib se).

(** The CPU of the assembly semantics is at a write. *)
Definition writes_at (s: cpu) rs m kk b (u j: int) v : Prop :=
  Smallstep.at_external L s (rs, m) /\ Genv.find_symbol se (mmio_write_ident kk) = Some b /\ rs Asm.PC = Vptr b Ptrofs.zero /\
  asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil.
(** It has a step, and there is room for what it allocates. *)
Definition goes (s: cpu) : Prop := exists t s', move s t s' /\ placed base (cmem s) (cmem s').

(** What a unit can do to the memory while the CPU waits for one answer: nothing, or one store.  Then the CPU gets the answer.
    (Until 2026-12-30 [im_read] was for every memory [m'] with the same bytes.  No RISC-V processor is like that: a saved register
    of [m'] can hold a negative number of 32 bits where the bytes have zeros above it, and the machine would load another one.) *)
Definition by_unit (m m': mem) : Prop := exists a o, cpu_sees base a o m m'.
Lemma by_unit_shaped m m': by_unit m m' -> shaped m m'.
Proof. intros (a & o & C). exact (sees_shaped base _ _ _ _ C). Qed.

(** [P] implements the assembly semantics: [R p s] says that the state [p] can
    be read as [s].  A state can have many readings, and what [P] does has to
    fit each of them.  Where the semantics has no step, [P] can do
    anything. 

    [fine p s]: something is asked of the processor in [p] when the semantics is in [s].  A processor that can't do all that the semantics can, says so here;
    the theorems are about its runs up to the first state where this is not so.  With [fun _ _ => True] there is none. *)
Record implements (P: processor) (fine R: pstate P -> cpu -> Prop) : Prop := {
  im_view: forall p s, R p s -> image base (cmem s) (p_view P p) /\ bytes (p_view P p);
  im_done: forall p s i r, R p s -> fine p s -> finish_asm r i -> Smallstep.final_state L s r -> p_done P p = Some i;
  im_busy: forall p s, R p s -> fine p s -> goes s \/ (exists q, Smallstep.at_external L s q /\ mmio_asm se q) -> p_done P p = None;
  (** a step *)
  im_step: forall p s t p', R p s -> fine p s -> goes s -> p_step P p t p' ->
    exists t1 s', move s t1 s' /\ placed base (cmem s) (cmem s') /\ same_trace base se t1 t /\ R p' s';
  im_go: forall p s, R p s -> fine p s -> goes s -> exists t p', p_step P p t p';
  (** it is at the access that the semantics is at *)
  im_reads: forall p s rs m kk b u j, R p s -> fine p s -> asks s rs m kk b u j -> p_bus P p = Some (BRead kk u j);
  im_writes: forall p s rs m kk b u j v, R p s -> fine p s -> writes_at s rs m kk b u j v -> exists z, p_bus P p = Some (BWrite kk u j z) /\ 0 <= z < 2 ^ 64 /\ encodes (penc base) v z;
  im_moves: forall p s, R p s -> fine p s -> goes s -> p_bus P p = None;
  (** it gets the word [z], and the memory [pm], whatever [z] is read as *)
  im_read: forall p s rs m kk b u j z pm p' a m' s', R p s -> fine p s -> asks s rs m kk b u j -> 0 <= z < 2 ^ 64 -> bytes pm -> p_read P p z pm p' ->
    by_unit m m' -> layout base m' -> image base m' pm ->
    Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk a z) rs, m') s' -> R p' s';
  im_read_go: forall p s rs m kk b u j z pm m', R p s -> fine p s -> asks s rs m kk b u j -> 0 <= z < 2 ^ 64 -> bytes pm ->
    by_unit m m' -> layout base m' -> image base m' pm -> exists p', p_read P p z pm p';
  im_wrote: forall p s rs m kk b u j v p' s', R p s -> fine p s -> writes_at s rs m kk b u j v -> p_wrote P p p' ->
    Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' -> R p' s';
  im_wrote_go: forall p s rs m kk b u j v, R p s -> fine p s -> writes_at s rs m kk b u j v -> exists p', p_wrote P p p'
}.

(** ** There are such processors *)

(** One is made of the bits that [UrsaReadCpu.bits_after] gives: the words of its
    registers, and its memory.  The number and the blocks of the memory are
    there only to say what these can be read as. *)
Section BITS_CPU.

Notation ge := (Genv.globalenv se asm).
Notation cregs := (c_regs asm).
Hypothesis APART: code_apart base ge.
Hypothesis RESP: forall ef, used ge ef -> respects base se ef.
Hypothesis RLIB: forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg).
Hypothesis RINJ: forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2.
Hypothesis WINJ: forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2.
Hypothesis RW: forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Record bc_state : Type := mkbits { bc_nb: sup; bc_mem: mem; bc_regs: bits; bc_view: Z -> Z }.
Record means (p: bc_state) (s: cpu) : Prop := {
  me_nb: fst s = bc_nb p; me_shape: shaped (cmem s) (bc_mem p); me_layout: layout base (cmem s);
  me_regs: shows base (cregs s) (bc_regs p); me_image: image base (cmem s) (bc_view p); me_bytes: bytes (bc_view p)
}.

(** The access, for a reading that has one. *)
Definition op_of (p: bc_state) (o: bus_op) : Prop := exists s rs m kk b u j, means p s /\
  (o = BRead kk u j /\ asks s rs m kk b u j \/ exists v, o = BWrite kk u j (mask 64 (bc_regs p (data_reg kk))) /\ writes_at s rs m kk b u j v).

Definition bits_cpu : processor := {|
  pstate := bc_state;
  p_view := bc_view;
  p_bus p := choose (op_of p);
  p_done p := if Z.eq_dec (bc_regs p Asm.PC) 0 then Some (Int.repr (bc_regs p preg_int_res)) else None;
  p_step p t p' := exists s s', means p s /\ move s t s' /\ placed base (cmem s) (cmem s') /\ agreed base asm lib se (bc_regs p) (bc_view p) s t (bc_regs p') (bc_view p') /\
    bytes (bc_view p') /\ bc_nb p' = fst s' /\ bc_mem p' = cmem s';
  p_read p z pm p' := exists kk u j, choose (op_of p) = Some (BRead kk u j) /\ p' = mkbits (bc_nb p) (bc_mem p) (returned (mmio_read_sig kk) (low_word kk z) (bc_regs p)) pm;
  p_wrote p p' := exists kk u j z, choose (op_of p) = Some (BWrite kk u j z) /\ p' = mkbits (bc_nb p) (bc_mem p) (returned (mmio_write_sig kk) 0 (bc_regs p)) (bc_view p)
|}.

Lemma means_alike p s1 s2: means p s1 -> means p s2 -> regs_same base (cregs s1) (cregs s2) /\ alike base (bc_view p) (cmem s1) (cmem s2).
Proof.
  intros [N1 H1 L1 G1 I1 B1] [N2 H2 L2 G2 I2 B2]. split; [exact (shows_same base _ _ _ G1 G2)|]. constructor; auto. exact (shaped_trans _ _ _ H1 (shaped_sym _ _ H2)).
Qed.

(** Two readings that are both at some code are at the same. *)
Lemma means_pc p s1 s2: means p s1 -> means p s2 -> coded asm (erased p1) s1 -> coded asm (erased p1) s2 -> cregs s1 Asm.PC = cregs s2 Asm.PC.
Proof.
  intros M1 M2 (_ & b1 & o1 & P1 & C1) (_ & b2 & o2 & P2 & C2). exact (pc_same base asm se APART _ _ _ _ _ _ _ (me_regs _ _ M1) (me_regs _ _ M2) P1 P2 C1 C2).
Qed.

Lemma goes_coded s: goes s -> coded asm (erased p1) s.
Proof. intros (t & s' & M & _). exact (move_code _ _ _ _ _ _ M). Qed.
Lemma ext_coded s q: Smallstep.at_external L s q -> coded asm (erased p1) s.
Proof. intros AT. exact (ext_code _ _ _ _ AT). Qed.

Lemma op_read p s rs m kk b u j: means p s -> asks s rs m kk b u j -> choose (op_of p) = Some (BRead kk u j).
Proof.
  intros M A. destruct (choose_some (op_of p)) as (o & C & s2 & rs2 & m2 & kk2 & b2 & u2 & j2 & M2 & O); [exists (BRead kk u j), s, rs, m, kk, b, u, j; auto|].
  rewrite C. f_equal. destruct A as (AT & F & PC & AR). pose proof (ext_coded _ _ AT) as C1. destruct (cpu_state asm p1 _ _ _ AT) as [-> ->].
  destruct O as [(-> & AT2 & F2 & PC2 & AR2)|(v & _ & AT2 & F2 & PC2 & _)]; pose proof (ext_coded _ _ AT2) as C2; destruct (cpu_state asm p1 _ _ _ AT2) as [-> ->];
    pose proof (means_pc _ _ _ M M2 C1 C2) as E; rewrite PC, PC2 in E; injection E as ->.
  - assert (kk2 = kk) as -> by (apply RINJ; exact (Genv.find_symbol_injective _ _ _ F2 F)).
    pose proof (mmio_args_regs base false kk _ (cmem s) _ (cmem s2) (proj1 (means_alike _ _ _ M M2))) as AS. cbv zeta iota in AS. rewrite AR, AR2 in AS.
    inv AS. match goal with H: list_forall2 _ (_ :: nil) _ |- _ => inv H end. same_inj. reflexivity.
  - destruct (RW kk kk2). exact (Genv.find_symbol_injective _ _ _ F F2).
Qed.

Lemma op_write p s rs m kk b u j v: means p s -> writes_at s rs m kk b u j v -> choose (op_of p) = Some (BWrite kk u j (mask 64 (bc_regs p (data_reg kk)))).
Proof.
  intros M A. destruct (choose_some (op_of p)) as (o & C & s2 & rs2 & m2 & kk2 & b2 & u2 & j2 & M2 & O); [exists (BWrite kk u j (mask 64 (bc_regs p (data_reg kk)))), s, rs, m, kk, b, u, j; eauto|].
  rewrite C. f_equal. destruct A as (AT & F & PC & AR). pose proof (ext_coded _ _ AT) as C1. destruct (cpu_state asm p1 _ _ _ AT) as [-> ->].
  destruct O as [(_ & AT2 & F2 & PC2 & AR2)|(v2 & -> & AT2 & F2 & PC2 & AR2)]; pose proof (ext_coded _ _ AT2) as C2; destruct (cpu_state asm p1 _ _ _ AT2) as [-> ->];
    pose proof (means_pc _ _ _ M M2 C1 C2) as E; rewrite PC, PC2 in E; injection E as ->.
  - destruct (RW kk2 kk). exact (Genv.find_symbol_injective _ _ _ F2 F).
  - assert (kk2 = kk) as -> by (apply WINJ; exact (Genv.find_symbol_injective _ _ _ F2 F)).
    pose proof (mmio_args_regs base true kk _ (cmem s) _ (cmem s2) (proj1 (means_alike _ _ _ M M2))) as AS. cbv zeta iota in AS. rewrite AR, AR2 in AS.
    inv AS. match goal with H: list_forall2 _ (_ :: _ :: nil) _ |- _ => inv H end. same_inj. reflexivity.
Qed.

Theorem bits_cpu_implements fine: implements bits_cpu fine means.
Proof.
  constructor; cbn [pstate p_view p_bus p_done p_step p_read p_wrote bits_cpu].
  - intros p s M. split; [exact (me_image _ _ M) | exact (me_bytes _ _ M)].
  - intros p s i r M _ F1 F2. destruct (final_facts asm (erased p1) s i) as (_ & PC & EA); [exists r; auto|].
    pose proof (me_regs _ _ M) as SH. pose proof (SH Asm.PC) as S1. pose proof (SH preg_int_res) as S2. rewrite PC in S1. rewrite EA in S2.
    destruct (Z.eq_dec _ 0) as [_|N]; [|destruct N; exact S1]. f_equal. cbn in S2. rewrite S2. apply Int.repr_unsigned.
  - intros p s M _ X. assert (C: coded asm (erased p1) s) by (destruct X as [G|(q & AT & _)]; [exact (goes_coded _ G) | exact (ext_coded _ _ AT)]).
    destruct C as (_ & b & o & PC & CD). pose proof (me_regs _ _ M Asm.PC) as S1. rewrite PC in S1. destruct (Z.eq_dec _ 0) as [E|_]; [|reflexivity].
    destruct (code_nonzero _ _ _ APART _ _ _ CD S1 E).
  - (* a step *)
    intros p s t p' M _ (t0 & s0' & MV0 & _) (sw & sw' & MW & MV & PL & AG & BY & NB & ME).
    destruct (means_alike _ _ _ M MW) as [RS AL]. pose proof (al_layout2 _ _ _ _ AL) as LW.
    assert (LW': layout base (cmem sw')) by exact (layout_step base _ _ LW (move_shrinks _ _ _ _ _ _ MV) PL).
    assert (NBS: fst s = fst sw) by (rewrite (me_nb _ _ M), (me_nb _ _ MW); reflexivity).
    destruct (move_same base asm lib se APART RESP RLIB _ _ _ _ _ _ _ NBS RS AL LW' MV0 MV) as [(t1 & s' & MV1 & T) _].
    destruct (move_same base asm lib se APART RESP RLIB _ _ _ _ _ _ _ NBS RS AL LW' MV1 MV) as [_ X]. destruct (X T) as (_ & pmx & AL').
    assert (RD: reads base asm (bc_regs p) (bc_view p) sw s).
    { constructor; [exact NBS | | exact (me_regs _ _ M) | exact (al_shape _ _ _ _ AL) | exact (me_image _ _ M)].
      rewrite (proj1 (move_code _ _ _ _ _ _ MV0)), (proj1 (move_code _ _ _ _ _ _ MV)). reflexivity. }
    destruct (AG _ _ _ RD MV1 T) as [SH' IM']. exists t1, s'. split; [exact MV1|].
    split; [exact (shaped_placed _ _ _ _ _ (shaped_sym _ _ (al_shape _ _ _ _ AL)) (shaped_sym _ _ (al_shape _ _ _ _ AL')) PL)|]. split; [exact T|].
    constructor; [rewrite NB, (move_nb _ _ _ _ _ _ MV1), (move_nb _ _ _ _ _ _ MV); exact NBS | rewrite ME; exact (al_shape _ _ _ _ AL') | exact (al_layout _ _ _ _ AL') | exact SH' | exact IM' | exact BY].
  - (* there is one *)
    intros p s M _ (t & s' & MV & PL).
    destruct (bits_after base asm lib se APART RESP RLIB (bc_regs p) (bc_view p) s t s' (me_regs _ _ M) (me_image _ _ M) (me_layout _ _ M)) as (r' & pm' & BY & _ & _ & AG);
      [exact (layout_step base _ _ (me_layout _ _ M) (move_shrinks _ _ _ _ _ _ MV) PL) | exact MV|].
    exists t, (mkbits (fst s') (cmem s') r' pm'), s, s'. cbn [bc_nb bc_mem bc_regs bc_view]. auto 10.
  - intros p s rs m kk b u j M _ A. exact (op_read p s rs m kk b u j M A).
  - intros p s rs m kk b u j v M _ A. exists (mask 64 (bc_regs p (data_reg kk))). split; [exact (op_write _ _ _ _ _ _ _ _ _ M A)|]. split; [exact (mask_fit 64 _)|].
    destruct A as (AT & _ & _ & AR). destruct (cpu_state asm p1 _ _ _ AT) as [-> ->]. rewrite (write_data _ _ _ _ _ _ AR). apply enc_mask. apply (me_regs _ _ M).
  - (* a step is no access *)
    intros p s M _ G. destruct (classic (exists o, op_of p o)) as [(o & s2 & rs & m & kk & b & u & j & M2 & O)|N]; [exfalso | unfold choose; destruct (excluded_middle_informative _); [contradiction | reflexivity]].
    assert (Y: Smallstep.at_external L s2 (rs, m) /\ mmio_asm se (rs, m)).
    { destruct O as [(_ & A)|(v & _ & AT & F & PC & AR)]; [split; [exact (proj1 A) | exact (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ A))] | split; [exact AT | eapply mmio_asm_write; eassumption]]. }
    destruct Y as [AT MM]. pose proof (goes_coded _ G) as C1. pose proof (means_pc _ _ _ M M2 C1 (ext_coded _ _ AT)) as E.
    destruct (at_ext_same _ _ _ _ _ AT (proj1 C1) E) as [AT1 E2]. injection E2 as -> ->.
    assert (MM1: mmio_asm se (cregs s, cmem s)) by (inversion MM; subst; [eapply mmio_asm_read; [eassumption | rewrite E; assumption] | eapply mmio_asm_write; [eassumption | rewrite E; assumption]]).
    destruct G as (t & s' & MV & _). pose proof (Asm.semantics_determinate asm se) as DT. destruct MV as [S1|q r A2 N2 _ _]; [eapply (sd_at_external_nostep DT); [exact AT1 | exact S1]|].
    rewrite (sd_at_external_determ DT _ _ _ A2 AT1) in N2. exact (N2 MM1).
  - (* a read *)
    intros p s rs m kk b u j z pm p' a m' s' M _ A Z BY (kk2 & u2 & j2 & C & ->) SS LA IM AF. apply by_unit_shaped in SS. rewrite (op_read _ _ _ _ _ _ _ _ M A) in C. injection C as <- _ _.
    destruct (cpu_state asm p1 _ _ _ (proj1 A)) as [-> ->]. destruct (after_cpu _ _ _ _ _ _ AF) as (E1 & E2 & E3).
    constructor; cbn [bc_nb bc_mem bc_regs bc_view]; rewrite ?E1, ?E2, ?E3; auto; [exact (me_nb _ _ M) | exact (shaped_trans _ _ _ (shaped_sym _ _ SS) (me_shape _ _ M)) |].
    apply shows_returned; [exact (me_regs _ _ M) | apply enc_low; exact Z].
  - intros p s rs m kk b u j z pm m' M _ A _ _ _ _ _. eexists. exists kk, u, j. split; [exact (op_read _ _ _ _ _ _ _ _ M A) | reflexivity].
  - (* a write *)
    intros p s rs m kk b u j v p' s' M _ A (kk2 & u2 & j2 & z & C & ->) AF. rewrite (op_write _ _ _ _ _ _ _ _ _ M A) in C. injection C as <- _ _ _.
    destruct (cpu_state asm p1 _ _ _ (proj1 A)) as [-> ->]. destruct (after_cpu _ _ _ _ _ _ AF) as (E1 & E2 & E3).
    constructor; cbn [bc_nb bc_mem bc_regs bc_view]; rewrite ?E1, ?E2, ?E3; try apply M. apply shows_returned; [exact (me_regs _ _ M) | exact I].
  - intros p s rs m kk b u j v M _ A. eexists. exists kk, u, j. eexists. split; [exact (op_write _ _ _ _ _ _ _ _ _ M A) | reflexivity].
Qed.

(** It can hold any state of the assembly semantics, the first one too. *)
Lemma bits_cpu_holds s: layout base (cmem s) -> exists p, means p s.
Proof.
  intros LA. destruct (image_exists base (cmem s) (layout_realizes _ _ LA)) as (pm & IM).
  destruct (common_bits base asm (fun s1 => s1 = s) s eq_refl) as (r & pm' & BY & X).
  { intros s1 s2 -> ->. split; [intros q; apply same_refl|]. exists pm. constructor; auto using shaped_refl. }
  destruct (X s eq_refl) as [SH IM']. exists (mkbits (fst s) (cmem s) r pm'). constructor; cbn [bc_nb bc_mem bc_regs bc_view]; auto using shaped_refl.
Qed.

End BITS_CPU.

End PROCESSOR.

Section ORDER.
Context {ORD: load_order}.

(** ** Next to the units *)

Section SYSTEM.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Variable P: processor.
Variable R: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop.
Variable fine: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cmem := (c_mem asm).
Notation ndev := (ndev hold single).
Notation nupd := (nupd hold single).
Notation netdev kd := (netdev hold kd (single kd)).
Notation net_cycle kd := (net_cycle hold kd (single kd)).
Notation rvalid kd := (s_rvalid hold kd (single kd)).
Notation awready kd := (s_awready hold kd (single kd)).
Notation rdata kd := (s_rdata hold kd (single kd)).

(** The processor, the netlists, and the memory behind the units' port. *)
Record pr_state : Type := mkpr { pr_cpu: pstate P; pr_dev: ndev; pr_pm: Z -> Z }.

(** When the CPU is at a register of a unit, the port's memory is the CPU's. *)
Definition synced (p: pstate P) (pm: Z -> Z) : Prop := bytes pm /\ (p_bus P p <> None -> pm = p_view P p).
(** Only a CPU that is at a read asks for one on the wires. *)
Definition read_wires (p: pstate P) (u: int) (x: outside) : Prop :=
  x_arvalid x = true -> p_done P p = None /\ exists kk j, p_bus P p = Some (BRead kk u j) /\ window (Int.unsigned j) /\ x_aridx x = Int.unsigned j.

Inductive pr_step : label -> pr_state -> trace -> pr_state -> Prop :=
  (* the CPU by itself *)
  | pr_cpu_step p t p' W pm pm':
      p_done P p = None -> p_bus P p = None -> p_step P p t p' -> synced p' pm' ->
      pr_step Cpu (mkpr p W pm) t (mkpr p' W pm')
  (* a clock cycle of a unit and its wrapper *)
  | pr_cycle p W pm u kd w x w' pm':
      is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
      read_wires p u x -> awready kd x w pm = false -> (rvalid kd w' = true -> rvalid kd w = true) ->
      pr_step (Clock u) (mkpr p W pm) E0 (mkpr p (nupd W u (existT _ kd w')) pm')
  (* the cycle that raises [s_rvalid]: the CPU gets [s_rdata], and sees the
     port's memory *)
  | pr_answer p p' W pm u kd w x w' pm' kk j:
      p_done P p = None -> p_bus P p = Some (BRead kk u j) -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
      awready kd x w pm = false -> rvalid kd w = false -> rvalid kd w' = true ->
      p_read P p (rdata kd w') pm' p' ->
      pr_step (read_label u j (rdata kd w')) (mkpr p W pm) E0 (mkpr p' (nupd W u (existT _ kd w')) pm')
  (* the cycle in which a write is taken *)
  | pr_write p p' W pm u kd w x w' pm' kk j z:
      p_done P p = None -> p_bus P p = Some (BWrite kk u j z) -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
      x_awidx x = Int.unsigned j -> x_wdata x = z -> x_arvalid x = false -> awready kd x w pm = true ->
      p_wrote P p p' ->
      pr_step Cpu (mkpr p W pm) E0 (mkpr p' (nupd W u (existT _ kd w')) pm').

(** The start: the CPU at [main], with the program in memory; the netlists
    after a reset. *)
Definition pr_init (y: pr_state) : Prop :=
  (exists s q, R (pr_cpu y) s /\ start_asm (erased p1) q /\ Smallstep.initial_state L q s /\ layout base (cmem s)) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, pr_dev y u = existT _ kd w /\ net_reset hold kd (single kd) w) /\
  synced (pr_cpu y) (pr_pm y).

Definition pr_system : Closed.semantics :=
  {| Closed.state := pr_state;
     Closed.genvtype := unit;
     Closed.step _ y t y' := exists l, pr_step l y t y';
     Closed.initial_state := pr_init;
     Closed.final_state y i := p_done P (pr_cpu y) = Some i;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** The program needs a block, and there is no room for it. *)
Definition no_room (y: pr_state) : Prop :=
  exists s, R (pr_cpu y) s /\ exists a n, fst n = s /\ no_space base designs false asm lib p1 a n.

(** The processor is in a state in which nothing is asked of it. *)
Definition unfit (y: pr_state) : Prop := exists s, R (pr_cpu y) s /\ ~ fine (pr_cpu y) s.
Definition stops (y: pr_state) : Prop := no_room y \/ unfit y.

(** The register that the CPU writes is one that the wrapper's port has. *)
Definition in_reach (y: pr_state) : Prop := forall kk u j z, p_bus P (pr_cpu y) = Some (BWrite kk u j z) -> window (Int.unsigned j).

(** What one can say of a run, after events [t], at [y]. *)
Record pr_faithful (src: Closed.semantics) (t: trace) (y: pr_state) : Prop := {
  (** the events so far are the source's; a global variable in an event is
      known by its address *)
  pf_events: exists beh t1, program_behaves src beh /\ behavior_prefix t1 beh /\ same_trace base se t1 t;
  (** if the program has ended, the source ends so; or there is no room, and
      the assembly semantics says nothing *)
  pf_end: forall i, p_done P (pr_cpu y) = Some i -> (exists t1, program_behaves src (Terminates t1 i) /\ same_trace base se t1 t) \/ stops y;
  (** if not, the CPU has a step; or is at a read or a write of a unit; or
      there is no room *)
  pf_cpu: in_reach y ->
    (exists i, p_done P (pr_cpu y) = Some i) \/ (exists t' y', pr_step Cpu y t' y') \/
    (exists kk u j, p_bus P (pr_cpu y) = Some (BRead kk u j) /\ is_unit designs u) \/
    (exists kk u j z, p_bus P (pr_cpu y) = Some (BWrite kk u j z) /\ is_unit designs u) \/ stops y;
  (** at a read or write, each unit can have its next clock cycle, whatever
      the memory's bus does: the one that the netlists compute *)
  pf_clock: forall u kd w x, is_unit designs u -> pr_dev y u = existT _ kd w -> fits_bus x -> p_done P (pr_cpu y) = None -> read_wires (pr_cpu y) u x -> awready kd x w (pr_pm y) = false ->
    let r := net_cycle kd x w (pr_pm y) in
    (exists l y', pr_step l y E0 y' /\ pr_dev y' u = existT _ kd (fst r) /\ pr_pm y' = snd r) \/ unfit y;
  (** a write is taken, if the response to the last one is; or there is no
      room *)
  pf_write: forall kk u j z kd w, p_done P (pr_cpu y) = None -> p_bus P (pr_cpu y) = Some (BWrite kk u j z) -> window (Int.unsigned j) -> is_unit designs u ->
    pr_dev y u = existT _ kd w -> s_bvalid hold kd (single kd) w = false -> (exists y', pr_step Cpu y E0 y') \/ stops y
}.

(** ** It does what the board of netlists does *)

Hypothesis IMP: implements base asm lib p1 P fine R.
Hypothesis CK: checked designs hold single.
Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B := (board base designs asm lib p1 hold pi0).
Notation pn := (on_nets base designs asm lib p1 hold single pi0).
Notation N := (net_board base designs asm lib p1 hold single pn).
Notation nnow := (nnow asm hold single).
Notation n_cpu := (n_cpu asm hold single).
Notation n_dev := (n_dev asm hold single).
Notation n_pm := (n_pm asm hold single).
Notation net_run_step := (net_run_step base designs asm lib p1 hold single pn).
Notation move := (move asm lib se).
Hypothesis FIN: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.

(** The good run [h], after events [t1], behind the state [y]. *)
Definition gets_to (t1: trace) (h: nhist asm hold single) : Prop := exists h0, Closed.initial_state N h0 /\ star (Closed.step N) tt h0 t1 h.
Record prel (y: pr_state) (h: nhist asm hold single) : Prop := {
  prl_cpu: R (pr_cpu y) (n_cpu (nnow h));
  prl_dev: n_dev (nnow h) = pr_dev y;
  prl_bytes: bytes (pr_pm y);
  prl_pm: p_bus P (pr_cpu y) <> None -> pr_pm y = n_pm (nnow h)
}.

Lemma run_facts t1 h: gets_to t1 h -> faithful_net src base designs asm lib p1 hold single pn t1 h /\
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) /\
  exists w n, nrel designs asm hold single (nnow h) (bnow asm w) /\ pn h = pi0 w /\ facts base designs asm lib p1 (pi0 w) n /\ brel base designs asm p1 n (bnow asm w).
Proof.
  intros (h0 & I & ST). split; [exact (net_faithful src base designs asm lib p1 hold single pi0 CK FIN h0 t1 h I ST)|].
  destruct (net_run base designs asm lib p1 hold single CK pi0 h0 t1 h I ST) as (w0 & w & I0 & S0 & BH & NR). destruct (proj2 (FIN _ _ _ I0 S0)) as (RW & n & FA & BR).
  split; [exact RW|]. exists w, n. split; [exact NR|]. split; [unfold on_nets; rewrite BH; reflexivity | auto].
Qed.

Lemma gets_next t1 h l t b: gets_to t1 h -> net_step base designs asm lib p1 hold single (pn h) l (nnow h) t b -> net_placed base asm hold single (nnow h) b -> gets_to (t1 ** t) (NThen _ _ _ h l t b).
Proof. intros (h0 & I & ST) S1 PL. exists h0. split; [exact I|]. eapply star_right; [exact ST | constructor; eassumption | reflexivity]. Qed.

Lemma run_layout t1 h: gets_to t1 h -> layout base (cmem (n_cpu (nnow h))).
Proof.
  intros G. destruct (run_facts _ _ G) as (_ & _ & w & n & NR & _ & FA & BR). rewrite <- (nr_cpu _ _ _ _ _ _ NR), <- (proj1 BR). exact (fc_lay _ _ _ _ _ _ _ FA).
Qed.

(** If the CPU is not at a read, no unit and no wrapper is at work, and the memory's bus
    has nothing to do. *)
Lemma at_rest t1 h u kd w: gets_to t1 h -> is_unit designs u -> n_dev (nnow h) u = existT _ kd w ->
  (exists rs m kk b j, asks asm p1 (n_cpu (nnow h)) rs m kk b u j) \/ snd w = mkslave None None None.
Proof.
  intros G [[kd1 f] DU] W. destruct (run_facts _ _ G) as (_ & _ & wh & n & NR & _ & FA & BR). destruct (nr_dev _ _ _ _ _ _ NR u kd1 f DU) as (w1 & wb & fr & A & B0 & ST).
  rewrite W in A. pose proof (f_equal (@projT1 _ _) A) as K. cbn [projT1] in K. subst kd1. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w1.
  destruct (brel_unit base designs asm p1 n _ u kd f wb BR DU B0) as (e2 & e & _ & _ & [Q|(rs & m & j & AT & AC & _)]).
  - right. rewrite <- (sd_b _ _ _ _ _ _ ST). rewrite <- (nr_pm _ _ _ _ _ _ NR). exact (re_bus _ _ (qu_rest _ _ _ Q)).
  - left. rewrite <- (nr_cpu _ _ _ _ _ _ NR). inversion AC; subst. eexists _, _, _, _, _. split; [exact AT|]. eauto.
Qed.

(** Then the port's memory does not matter to a clock cycle. *)
Lemma cycle_apart kd x w pm1 pm2: snd w = mkslave None None None ->
  net_cycle kd x w pm1 = (fst (net_cycle kd x w pm2), pm1) /\ awready kd x w pm1 = awready kd x w pm2.
Proof.
  destruct w as [[u e] b]. cbn [snd]. intros ->.
  assert (E: inputs_of kd x u (mkslave None None None) pm1 = inputs_of kd x u (mkslave None None None) pm2) by reflexivity.
  unfold UrsaWrapperWires.net_cycle, UrsaWrapperWires.s_awready. rewrite E. cbn [fst snd]. split; [|reflexivity]. f_equal.
  unfold bus_mem. cbn [sl_aw sl_w isS]. rewrite andb_false_r. reflexivity.
Qed.

(** The register kind of a read is known. *)
Lemma bus_read p s kk u j: R p s -> fine p s -> p_bus P p = Some (BRead kk u j) -> forall rs m kk' b u' j', asks asm p1 s rs m kk' b u' j' -> kk' = kk /\ u' = u /\ j' = j.
Proof. intros RP FI BU rs m kk' b u' j' A. pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A) as E. rewrite BU in E. injection E as -> -> ->. auto. Qed.

Lemma fit y h: prel y h -> fine (pr_cpu y) (n_cpu (nnow h)) \/ unfit y.
Proof. intros PR. destruct (classic (fine (pr_cpu y) (n_cpu (nnow h)))) as [F|F]; [auto | right; exists (n_cpu (nnow h)); split; [exact (prl_cpu _ _ PR) | exact F]]. Qed.

Lemma final_done t1 h y i: prel y h -> fine (pr_cpu y) (n_cpu (nnow h)) -> gets_to t1 h -> net_final asm p1 hold single (nnow h) i -> p_done P (pr_cpu y) = Some i.
Proof. intros PR FI _ (r & F1 & F2). exact (im_done _ _ _ _ _ _ _ IMP _ _ i r (prl_cpu _ _ PR) FI F1 F2). Qed.

Lemma bus_write p s q u j v: R p s -> fine p s -> Smallstep.at_external L s q -> access p1 q u j (Some v) -> exists kk z, p_bus P p = Some (BWrite kk u j z).
Proof.
  intros RP FI AT AC. inversion AC as [|kk b rs m u' j' v' F PC AR]; subst. destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI (conj AT (conj F (conj PC AR)))) as (z & E & _). eauto.
Qed.

(** What the CPU is at, in the good run. *)
Lemma cpu_at t1 h y: prel y h -> gets_to t1 h -> p_done P (pr_cpu y) = None ->
  (forall kk u j z, p_bus P (pr_cpu y) = Some (BWrite kk u j z) -> window (Int.unsigned j)) ->
  goes base asm lib p1 (n_cpu (nnow h)) \/
  (exists rs m kk b u j, asks asm p1 (n_cpu (nnow h)) rs m kk b u j /\ is_unit designs u) \/
  (exists rs m kk b u j v, writes_at asm p1 (n_cpu (nnow h)) rs m kk b u j v /\ is_unit designs u /\
     ((exists s', Smallstep.after_external L (n_cpu (nnow h)) (asm_ret (mmio_write_sig kk) Vundef rs, m) s') \/ exists kd w, n_dev (nnow h) u = existT _ kd w /\ s_bvalid hold kd (single kd) w = true)) \/
  stops y.
Proof.
  intros PR G ND WIN. destruct (fit _ _ PR) as [FI|NF]; [|right; right; right; right; exact NF]. destruct (run_facts _ _ G) as (FN & RW & _). destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(i & F)|[(t' & b' & S1 & PL)|[(rs & m & kk & bb & u & j & A & IU)|[(q & u & j & v & kd & w & AT & AC & IU & WU & BV)|(a & n & E & NS)]]]].
  - intros q u j v AT AC. destruct (bus_write _ _ _ _ _ _ (prl_cpu _ _ PR) FI AT AC) as (kk & z & BU). exact (WIN _ _ _ _ BU).
  - apply (final_done _ _ _ _ PR FI G) in F. congruence.
  - remember Cpu as l eqn:LL. inversion S1; subst; cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *;
      match goal with E: _ = nnow h |- _ => rewrite <- E in *; cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in * end.
    + left. eexists _, _. split; [apply move_prog; eassumption | exact PL].
    + left. eexists _, _. split; [eapply move_lib; eassumption | exact PL].
    + discriminate.
    + right. left. eauto 10.
    + right. right. left. eexists _, _, _, _, _, _, _. split; [split; [eassumption|]; split; [eassumption|]; split; eassumption|]. split; [assumption|]. left. eauto.
  - right. left. eauto 10.
  - right. right. left. inversion AC; subst. eexists _, _, _, _, _, _, _. split; [split; [exact AT|]; split; [eassumption|]; split; eassumption|]. split; [exact IU|]. right. eauto.
  - right. right. right. left. exists (n_cpu (nnow h)). split; [exact (prl_cpu _ _ PR) | eauto].
Qed.

Lemma goes_off y s: R (pr_cpu y) s -> fine (pr_cpu y) s -> goes base asm lib p1 s -> p_bus P (pr_cpu y) = None.
Proof. exact (im_moves _ _ _ _ _ _ _ IMP _ _). Qed.

(** If the processor has ended, so has the good run. *)
Lemma done_final t1 h y i: prel y h -> gets_to t1 h -> p_done P (pr_cpu y) = Some i -> net_final asm p1 hold single (nnow h) i \/ stops y.
Proof.
  intros PR G D. pose proof (prl_cpu _ _ PR) as RP. destruct (fit _ _ PR) as [FI|NF]; [|right; right; exact NF]. destruct (run_facts _ _ G) as (FN & RW & _).
  assert (NB: goes base asm lib p1 (n_cpu (nnow h)) \/ (exists q, Smallstep.at_external L (n_cpu (nnow h)) q /\ mmio_asm se q) -> False).
  { intros X. pose proof (im_busy _ _ _ _ _ _ _ IMP _ _ RP FI X). congruence. }
  destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(j & F)|[(t' & b' & S1 & PL)|[(rs & m & kk & bb & u & j & A & IU)|[(q & u & j & v & kd & w & AT & AC & _)|(a & n & E & NS)]]]].
  - intros q u j v AT AC. exfalso. apply NB. right. exists q. split; [exact AT | exact (access_mmio _ _ _ _ _ AC)].
  - left. pose proof (final_done _ _ _ _ PR FI G F) as D2. rewrite D in D2. injection D2 as <-. exact F.
  - exfalso. apply NB. remember Cpu as l eqn:LL. inversion S1; subst; cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *;
      match goal with E: _ = nnow h |- _ => rewrite <- E in *; cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in * end.
    + left. eexists _, _. split; [apply move_prog; eassumption | exact PL].
    + left. eexists _, _. split; [eapply move_lib; eassumption | exact PL].
    + discriminate.
    + right. match goal with A: UrsaBoard.asks _ _ _ _ _ _ _ _ _ |- _ => exists (rs, m); split; [exact (proj1 A) | exact (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ A))] end.
    + right. exists (rs, m). split; [assumption | eapply access_mmio, access_write; eassumption].
  - exfalso. apply NB. right. exists (rs, m). split; [exact (proj1 A) | exact (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ A))].
  - exfalso. apply NB. right. exists q. split; [exact AT | exact (access_mmio _ _ _ _ _ AC)].
  - right. left. exists (n_cpu (nnow h)). split; [exact RP | eauto].
Qed.

(** If it is at a read or a write, so is the good run. *)
Lemma read_at t1 h y kk u j: prel y h -> gets_to t1 h -> p_done P (pr_cpu y) = None -> p_bus P (pr_cpu y) = Some (BRead kk u j) ->
  (exists rs m b, asks asm p1 (n_cpu (nnow h)) rs m kk b u j) \/ stops y.
Proof.
  intros PR G ND BU. pose proof (prl_cpu _ _ PR) as RP. destruct (fit _ _ PR) as [FI|NF]; [|right; right; exact NF]. destruct (cpu_at _ _ _ PR G ND) as [GO|[(rs & m & kk' & b & u' & j' & A & _)|[(rs & m & kk' & b & u' & j' & v & A & _)|NR]]]; [intros; congruence | | | | auto].
  - pose proof (im_moves _ _ _ _ _ _ _ IMP _ _ RP FI GO). congruence.
  - pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A) as E. rewrite BU in E. injection E as -> -> ->. left. eauto.
  - destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI A) as (z & E & _). congruence.
Qed.

Lemma write_at t1 h y kk u j z: prel y h -> gets_to t1 h -> p_done P (pr_cpu y) = None -> p_bus P (pr_cpu y) = Some (BWrite kk u j z) -> window (Int.unsigned j) ->
  (exists rs m b v, writes_at asm p1 (n_cpu (nnow h)) rs m kk b u j v /\ encodes (penc base) v z /\
     ((exists s', Smallstep.after_external L (n_cpu (nnow h)) (asm_ret (mmio_write_sig kk) Vundef rs, m) s') \/ exists kd w, n_dev (nnow h) u = existT _ kd w /\ s_bvalid hold kd (single kd) w = true)) \/ stops y.
Proof.
  intros PR G ND BU WJ. pose proof (prl_cpu _ _ PR) as RP. destruct (fit _ _ PR) as [FI|NF]; [|right; right; exact NF]. destruct (cpu_at _ _ _ PR G ND) as [GO|[(rs & m & kk' & b & u' & j' & A & _)|[(rs & m & kk' & b & u' & j' & v & A & _ & D)|NR]]]; [intros; congruence | | | | auto].
  - pose proof (im_moves _ _ _ _ _ _ _ IMP _ _ RP FI GO). congruence.
  - pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A) as E. congruence.
  - destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI A) as (z' & E & _ & EN). rewrite BU in E. injection E as -> -> -> ->. left. eauto 10.
Qed.

(** The cycle that raises [s_rvalid], in the good run: the CPU is at a read,
    and gets the word. *)
Lemma answer_good t1 h u kd x w w' pm': gets_to t1 h -> is_unit designs u -> n_dev (nnow h) u = existT _ kd w -> fits_bus x -> net_cycle kd x w (n_pm (nnow h)) = (w', pm') ->
  awready kd x w (n_pm (nnow h)) = false -> rvalid kd w = false -> rvalid kd w' = true ->
  exists rs m kk b j a m' s', let nx := mkn asm hold single s' (nupd (n_dev (nnow h)) u (existT _ kd w')) pm' None in
    asks asm p1 (n_cpu (nnow h)) rs m kk b u j /\ net_step base designs asm lib p1 hold single (pn h) (read_label u j (rdata kd w')) (nnow h) E0 nx /\
    net_placed base asm hold single (nnow h) nx /\ by_unit base m m' /\ layout base m' /\ image base m' pm' /\ bytes pm' /\ 0 <= rdata kd w' < 2 ^ 64 /\
    Smallstep.after_external L (n_cpu (nnow h)) (asm_ret (mmio_read_sig kk) (decode base kk a (rdata kd w')) rs, m') s'.
Proof.
  intros G IU WU FB NC AW RV RV'. destruct (run_facts _ _ G) as (_ & RW & wh & n & NR & PI & FA & BR).
  destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WU FB NC) as (wb & f & EB & _ & BY' & _ & _ & _ & R0 & _ & R1 & _). cbv zeta in *.
  assert (RD: c_reading (snd (fst wb)) = true) by (rewrite R0 in RV; rewrite RV' in R1; rewrite RV in R1; symmetry in R1; rewrite andb_false_l, orb_false_r in R1; exact R1).
  destruct (board_answers base designs asm lib p1 RW (pi0 wh) n _ u kd wb FA BR IU EB RD) as (rs & m & kk & b & j & bits & m' & s2 & A & _ & SE & AF).
  rewrite (nr_cpu _ _ _ _ _ _ NR), (nr_own _ _ _ _ _ _ NR) in *.
  destruct (after_sp asm p1 _ _ _ (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j (pi0 wh)) (rdata kd w')) rs) _ AF) as (s' & AF').
  { rewrite !asm_ret_sp. reflexivity. }
  destruct (after_cpu _ _ _ _ _ _ AF') as (_ & CM & _). exists rs, m, kk, b, j, (prov_at j (pi0 wh)), m', s'. cbv zeta. set (nx := mkn asm hold single s' (nupd (n_dev (nnow h)) u (existT _ kd w')) pm' None).
  assert (S1: net_step base designs asm lib p1 hold single (pn h) (read_label u j (rdata kd w')) (nnow h) E0 nx).
  { rewrite PI. unfold nx. destruct (nnow h) as [s W pn0 o]. eapply n_answer; try eassumption; reflexivity. }
  assert (PL: net_placed base asm hold single (nnow h) nx).
  { destruct (net_follows base designs asm lib p1 hold single CK _ _ _ _ _ _ NR ltac:(rewrite PI in S1; exact S1)) as (c' & BS & NR').
    unfold net_placed. rewrite <- (nr_cpu _ _ _ _ _ _ NR), <- (nr_cpu _ _ _ _ _ _ NR'). eapply (asked_placed base designs asm lib p1 hold); [destruct IU as [[k g] DU]; exact (some_design _ _ _ DU) | exact RW | exact BS | rewrite (nr_cpu _ _ _ _ _ _ NR); exact A]. }
  pose proof (gets_next _ _ _ _ _ G S1 PL) as G'.
  pose proof (fn_memory _ _ _ _ _ _ _ _ _ _ _ (proj1 (run_facts _ _ G')) eq_refl) as IM. pose proof (run_layout _ _ G') as LA. cbn [UrsaBoardNet.nnow UrsaBoardNet.n_cpu UrsaBoardNet.n_pm nx] in IM, LA.
  change (asm_mem (snd s')) with (cmem s') in IM. rewrite CM in IM, LA.
  split; [exact A|]. split; [exact S1|]. split; [exact PL|]. split; [eexists; eexists; exact SE|]. split; [exact LA|]. split; [exact IM|]. split; [exact BY'|]. split; [|exact AF'].
  exact (reg_range (wrap (load_codes kd) (kd_stores kd) hold true true (single kd)) (snd (fst w')) (rg R_rdata)).
Qed.

(** ** Each step is one of the good run *)

Theorem pr_follows t1 h y l t y': gets_to t1 h -> prel y h -> pr_step l y t y' ->
  stops y \/ exists t' b, net_step base designs asm lib p1 hold single (pn h) l (nnow h) t' b /\ net_placed base asm hold single (nnow h) b /\ same_trace base se t' t /\ prel y' (NThen _ _ _ h l t' b).
Proof.
  intros G PR ST. destruct (fit _ _ PR) as [FI|NF]; [|left; right; exact NF]. pose proof PR as [RP ED BY EP]. destruct (run_facts _ _ G) as (FN & RW & _).
  destruct (nnow h) as [s Wn pn0 o] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm] in *.
  inversion ST as [p t0 p' W pm pm' ND BU PS SY|p W pm u kd w x w' pm' IU WU FB NC RD AW NA|p p' W pm u kd w x w' pm' kk j ND BU IU WU FB NC AW RV RV' PRD|p p' W pm u kd w x w' pm' kk j z ND BU IU WU FB NC XI XD XA AW PW]; subst; cbn [pr_cpu pr_dev pr_pm] in *.
  - (* the CPU *)
    destruct (cpu_at _ _ _ PR G ND) as [GO|[(rs & m & kk & b & u & j & A & _)|[(rs & m & kk & b & u & j & v & A & _)|NR]]]; [cbn [pr_cpu]; intros; congruence | | | | left; exact NR]; rewrite NH in *; cbn [UrsaBoardNet.n_cpu] in *; right.
    2: { pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A). congruence. }
    2: { destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI A) as (z & E & _). congruence. }
    destruct (im_step _ _ _ _ _ _ _ IMP _ _ _ _ RP FI GO PS) as (t' & s' & M & PL & T & R'). destruct (im_view _ _ _ _ _ _ _ IMP _ _ R') as [IM BV].
    exists t', (mkn _ _ _ s' W (p_view P p') o). split; [destruct M; [apply n_prog; assumption | eapply n_lib; eassumption]|]. split; [exact PL|]. split; [exact T|].
    destruct SY as [B1 E1]. constructor; auto.
  - (* a clock cycle *)
    assert (EQ: snd w = mkslave None None None \/ pm = pn0).
    { destruct (p_bus P p) as [bo|] eqn:BU; [right; apply EP; discriminate|]. left.
      destruct (at_rest _ _ u kd w G IU) as [(rs & m & kk & b & j & A)|E]; [rewrite NH; exact WU | | exact E]. rewrite NH in A. cbn [UrsaBoardNet.n_cpu] in A.
      pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A). congruence. }
    assert (Y: exists pn1, net_cycle kd x w pn0 = (w', pn1) /\ awready kd x w pn0 = false /\ (p_bus P p <> None -> pm' = pn1) /\ bytes pm').
    { assert (BP: forall q q', bytes q -> net_cycle kd x w q = (w', q') -> pm = q -> bytes q').
      { intros q q' BQ NQ <-. rewrite NC in NQ. injection NQ as <-. destruct EQ as [E| ->].
        - destruct (cycle_apart kd x w pm pm E) as [C _]. rewrite NC in C. assert (E2: pm' = pm) by congruence. rewrite E2. exact BQ.
        - destruct (run_facts _ _ G) as (_ & _ & wh & n & NR & _). rewrite NH in NR. destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WU FB NC) as (_ & _ & _ & _ & BB & _). exact BB. }
      destruct EQ as [E| ->].
      - destruct (cycle_apart kd x w pn0 pm E) as [C1 C2]. rewrite NC in C1. cbn [fst] in C1. exists pn0. split; [exact C1|]. split; [congruence|].
        destruct (cycle_apart kd x w pm pm E) as [C3 _]. rewrite NC in C3. assert (E3: pm' = pm) by congruence. rewrite E3. split; [exact EP | exact BY].
      - exists pm'. split; [exact NC|]. split; [exact AW|]. split; [auto | exact (BP _ _ BY NC eq_refl)]. }
    destruct Y as (pn1 & NC1 & AW1 & E1 & B1).
    assert (RA: reads_if_asked asm p1 s u x \/ stops (mkpr p W pm)).
    { destruct (x_arvalid x) eqn:AV; [|left; intros X; congruence]. destruct (RD AV) as (ND & kk & j & BU & WJ & XJ).
      destruct (read_at _ _ _ _ _ _ PR G ND BU) as [(rs & m & b & A)|NR]; [|auto]. rewrite NH in A. left. intros _. eauto 10. }
    destruct RA as [RA|NR]; [right | left; exact NR]. exists E0, (mkn _ _ _ s (nupd W u (existT _ kd w')) pn1 (match net_posting hold kd (single kd) w with Some q => Some q | None => o end)).
    split; [|split; [apply placed_refl | split; [apply same_trace_refl|]]].
    + eapply n_cycle; eassumption.
    + constructor; cbn [UrsaBoardNet.nnow UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm pr_cpu pr_dev pr_pm]; auto.
  - (* an answer *)
    assert (E: pm = pn0) by (apply EP; congruence). subst pm. right.
    destruct (answer_good t1 h u kd x w w' pm') as (rs & m & kk2 & b & j2 & a & m' & s' & A & S1 & PL & SS & LA & IM & BY' & Z & AF); try (rewrite NH; assumption); try assumption.
    rewrite NH in *. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm n_own] in *. destruct (bus_read _ _ _ _ _ RP FI BU _ _ _ _ _ _ A) as (-> & _ & ->).
    eexists E0, _. split; [exact S1|]. split; [exact PL|]. split; [apply same_trace_refl|].
    constructor; cbn [UrsaBoardNet.nnow UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm pr_cpu pr_dev pr_pm]; auto.
    exact (im_read _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ _ _ _ _ _ RP FI A Z BY' PRD SS LA IM AF).
  - (* a write *)
    assert (E: pm = pn0) by (apply EP; congruence). subst pm. assert (WJ: window (Int.unsigned j)) by (rewrite <- XI; exact (proj1 FB)).
    destruct (write_at _ _ _ _ _ _ _ PR G ND BU WJ) as [(rs & m & b & v & A & EN & [(s' & AF)|(kd2 & w2 & W2 & BV)])|NR]; [| | auto]; rewrite NH in *; cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *.
    2: { exfalso. rewrite WU in W2. pose proof (f_equal (@projT1 _ _) W2) as K. cbn [projT1] in K. subst kd2. apply Eqdep.EqdepTheory.inj_pair2 in W2. subst w2.
      destruct (run_facts _ _ G) as (_ & _ & wh & n & NR & _). rewrite NH in NR.
      destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WU FB NC) as (wb & f & _ & _ & _ & _ & _ & W0 & _ & V0 & _). cbv zeta in W0.
      cbn [UrsaBoardNet.n_pm] in W0. rewrite AW in W0. unfold wr, in_of in W0. cbn [i_wr] in W0. rewrite <- V0, BV in W0. rewrite andb_false_r in W0. discriminate W0. }
    right. destruct A as (AT & FS & PC & AR). destruct (after_cpu _ _ _ _ _ _ AF) as (_ & CM & _). destruct (cpu_state asm p1 _ _ _ AT) as [_ E2].
    destruct (run_facts _ _ G) as (_ & _ & wh & n & NR & _). rewrite NH in NR.
    destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WU FB NC) as (_ & _ & _ & _ & BY' & _).
    exists E0, (mkn _ _ _ s' (nupd W u (existT _ kd w')) pm' o). split; [eapply n_write; try eassumption; rewrite XD; exact EN|]. split; [unfold net_placed; cbn [UrsaBoardNet.n_cpu]; change (asm_mem (snd s')) with (cmem s'); change (asm_mem (snd s)) with (cmem s); rewrite CM, E2; apply placed_refl|]. split; [apply same_trace_refl|].
    constructor; cbn [UrsaBoardNet.nnow UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm pr_cpu pr_dev pr_pm]; auto.
    eapply (im_wrote _ _ _ _ _ _ _ IMP); [exact RP | exact FI | exact (conj AT (conj FS (conj PC AR))) | exact PW | exact AF].
Qed.

(** A write that need not wait. *)
Lemma write_goes t1 h y kk u j z kd w: gets_to t1 h -> prel y h -> p_done P (pr_cpu y) = None -> p_bus P (pr_cpu y) = Some (BWrite kk u j z) -> window (Int.unsigned j) ->
  is_unit designs u -> pr_dev y u = existT _ kd w -> s_bvalid hold kd (single kd) w = false -> (exists y', pr_step Cpu y E0 y') \/ stops y.
Proof.
  intros G PR ND BU WJ IU WU BV. destruct (fit _ _ PR) as [FI|NF]; [|right; right; exact NF]. pose proof PR as [RP ED BY EP]. destruct (run_facts _ _ G) as (FN & RW & wh & n & NR & _ & _ & BR).
  destruct (write_at _ _ _ _ _ _ _ PR G ND BU WJ) as [(rs & m & b & v & A & EN & [(s' & AF)|(kd2 & w2 & W2 & BV2)])|X]; [left | | auto].
  2: { exfalso. rewrite ED, WU in W2. pose proof (f_equal (@projT1 _ _) W2) as K. cbn [projT1] in K. subst kd2. apply Eqdep.EqdepTheory.inj_pair2 in W2. subst w2. congruence. }
  destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI A) as (z' & E & RZ & _). rewrite BU in E. injection E as <-.
  set (x := mkout false false false false false true true (Int.unsigned j) z false false 0 false).
  assert (FB: fits_bus x) by (split; [exact WJ|]; split; [split; reflexivity || lia | exact RZ]).
  assert (PE: pr_pm y = n_pm (nnow h)) by (apply EP; congruence).
  destruct (net_cycle kd x w (pr_pm y)) as [w' pm'] eqn:NC. rewrite <- ED in WU. pose proof IU as [[kd1 g] DU].
  destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WU FB ltac:(rewrite <- PE; exact NC)) as (wb & f & EB & _ & _ & _ & _ & W0 & _ & V0 & _). cbv zeta in W0.
  assert (kd1 = kd) as ->. { destruct (nr_dev _ _ _ _ _ _ NR u kd1 g DU) as (w1 & _ & _ & C & _). rewrite WU in C. pose proof (f_equal (@projT1 _ _) C) as K. symmetry. exact K. }
  assert (F0: r_fsm (snd (fst (fst wb))) = IDLE).
  { destruct (unit_state base designs asm p1 (fun kd f IN => proj1 (proj1 (CK _ _ IN))) (fun kd f IN => proj1 (proj2 (proj1 (CK _ _ IN)))) (fun kd f IN => proj2 (proj2 (proj1 (CK _ _ IN)))) _ _ _ _ _ _ BR DU EB) as (_ & _ & _ & _ & [(_ & (_ & rs2 & m2 & kk2 & b2 & j2 & A2))|(_ & _ & F)]); [|exact F].
    exfalso. rewrite (nr_cpu _ _ _ _ _ _ NR) in A2. pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A2). congruence. }
  assert (AW: awready kd x w (pr_pm y) = true).
  { rewrite PE, W0. unfold wr, in_of. cbn [i_wr x x_awvalid x_wvalid]. rewrite <- V0, BV. cbn [negb andb]. apply isst_iff. exact F0. }
  destruct (im_wrote_go _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI A) as (p' & PW). destruct y as [p W pm]. cbn [pr_cpu pr_dev pr_pm] in *. rewrite ED in WU.
  eexists. eapply pr_write; try eassumption; reflexivity.
Qed.

(** ** Finite runs *)

Notation S := pr_system.

Lemma pr_start y: pr_init y -> exists h, Closed.initial_state N h /\ prel y h.
Proof.
  intros ((s & q & RP & SA & IS & LA) & DV & SY). destruct (im_view _ _ _ _ _ _ _ IMP _ _ RP) as [IM BV].
  set (b := mkn asm hold single s (pr_dev y) (p_view P (pr_cpu y)) None). exists (NStart _ _ _ b). split.
  - exists b. split; [reflexivity|]. split; [exists q; auto|]. split; [exact LA|]. split; [exact DV|]. split; [exact IM|]. auto.
  - destruct SY as [B1 E1]. constructor; auto.
Qed.

(** From one state to another: the good run goes along, until there is no
    room. *)
Theorem pr_goes y t y': star (Closed.step S) tt y t y' -> forall t1 h, gets_to t1 h -> prel y h ->
  (exists t2 h', gets_to (t1 ** t2) h' /\ prel y' h' /\ same_trace base se t2 t) \/
  exists ta z tb t2 h', star (Closed.step S) tt y ta z /\ star (Closed.step S) tt z tb y' /\ t = ta ** tb /\ stops z /\ gets_to (t1 ** t2) h' /\ prel z h' /\ same_trace base se t2 ta.
Proof.
  induction 1 as [y|y ta y1 tb y2 t S1 S2 IH ->]; intros t1 h G PR; [left; exists E0, h; rewrite E0_right; split; [exact G|]; split; [exact PR | apply same_trace_refl]|].
  destruct S1 as (l & S1). destruct (pr_follows _ _ _ _ _ _ G PR S1) as [NR|(t' & b & NS & PL & T & PR')].
  { right. exists E0, y, (ta ** tb), E0, h. split; [apply star_refl|]. split; [eapply star_step; [exists l; exact S1 | exact S2 | reflexivity]|]. rewrite E0_right. split; [reflexivity|]. split; [exact NR|]. split; [exact G|]. split; [exact PR | apply same_trace_refl]. }
  destruct (IH _ _ (gets_next _ _ _ _ _ G NS PL) PR') as [(t2 & h' & G' & PR2 & T2)|(tc & z & td & t2 & h' & A & B0 & -> & NR & G' & PR2 & T2)]; rewrite Eapp_assoc in G'.
  - left. exists (t' ** t2), h'. split; [exact G'|]. split; [exact PR2 | exact (same_trace_app _ _ _ _ _ _ T T2)].
  - right. exists (ta ** tc), z, td, (t' ** t2), h'. split; [eapply star_step; [exists l; exact S1 | exact A | reflexivity]|]. split; [exact B0|]. rewrite Eapp_assoc. split; [reflexivity|]. split; [exact NR|]. split; [exact G'|]. split; [exact PR2 | exact (same_trace_app _ _ _ _ _ _ T T2)].
Qed.

Theorem pr_good t1 t h y: gets_to t1 h -> prel y h -> same_trace base se t1 t -> pr_faithful src t y.
Proof.
  intros G PR T. pose proof PR as [RP ED BY EP]. destruct (run_facts _ _ G) as (FN & RW & _). constructor.
  - destruct (fn_events _ _ _ _ _ _ _ _ _ _ _ FN) as (beh & BE & PF). eauto.
  - intros i D. destruct (done_final _ _ _ _ PR G D) as [F|NR]; [left | auto]. exists t1. split; [|exact T]. exact (fn_end _ _ _ _ _ _ _ _ _ _ _ FN _ F).
  - intros WIN. destruct (p_done P (pr_cpu y)) as [i|] eqn:ND; [eauto|]. destruct (fit _ _ PR) as [FI|NF]; [|right; right; right; right; right; exact NF]. destruct (cpu_at _ _ _ PR G ND WIN) as [GO|[(rs & m & kk & b & u & j & A & IU)|[(rs & m & kk & b & u & j & v & A & IU & _)|NR]]].
    + right. left. destruct (im_go _ _ _ _ _ _ _ IMP _ _ RP FI GO) as (t' & p' & PS). destruct (im_step _ _ _ _ _ _ _ IMP _ _ _ _ RP FI GO PS) as (t2 & s' & _ & _ & _ & R'). destruct (im_view _ _ _ _ _ _ _ IMP _ _ R') as [_ BV].
      pose proof (im_moves _ _ _ _ _ _ _ IMP _ _ RP FI GO) as BU. destruct y as [p W pm]. cbn [pr_cpu] in *. exists t', (mkpr p' W (p_view P p')). apply pr_cpu_step; auto. split; auto.
    + right. right. left. exists kk, u, j. split; [exact (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A) | exact IU].
    + right. right. right. left. destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ RP FI A) as (z & BU & _). eauto 10.
    + auto 6.
  - intros u kd w x IU WU FB ND RD AW r. destruct (fit _ _ PR) as [FI|NF]; [left | right; exact NF]. destruct y as [p W pm]. cbn [pr_cpu pr_dev pr_pm] in *. destruct (net_cycle kd x w pm) as [w' pm'] eqn:NC. subst r. cbn [fst snd].
    assert (UP: forall z, nupd W u z u = z) by (intros z; unfold UrsaBoardNet.nupd; destruct (Int.eq_dec u u); congruence).
    destruct (rvalid kd w' && negb (rvalid kd w)) eqn:RI.
    + apply andb_prop in RI as [R1 R0]. apply negb_true_iff in R0. rewrite <- ED in WU.
      assert (E: pm = n_pm (nnow h)).
      { destruct (p_bus P p) as [bo|] eqn:BU; [apply EP; discriminate|]. exfalso.
        destruct (at_rest _ _ _ _ _ G IU WU) as [(rs & m & kk & b & j & A)|E]; [pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A); congruence|].
        destruct (cycle_apart kd x w (n_pm (nnow h)) pm E) as [C1 C2]. rewrite NC in C1. cbn [fst] in C1.
        destruct (answer_good _ _ u kd x w w' _ G IU WU FB C1 ltac:(congruence) R0 R1) as (rs & m & kk & b & j & a & m' & s' & A & _).
        pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A). congruence. }
      subst pm. destruct (answer_good _ _ u kd x w w' _ G IU WU FB NC AW R0 R1) as (rs & m & kk & b & j & a & m' & s' & A & _ & _ & SS & LA & IM & BY' & Z & _).
      destruct (im_read_go _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ _ _ RP FI A Z BY' SS LA IM) as (p' & PRD).
      eexists _, _. split; [eapply pr_answer; [exact ND | exact (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI A) | exact IU | rewrite <- ED; exact WU | exact FB | exact NC | exact AW | exact R0 | exact R1 | exact PRD]|].
      cbn [pr_dev pr_pm]. rewrite UP. auto.
    + eexists _, _. split; [eapply pr_cycle; try eassumption|cbn [pr_dev pr_pm]; rewrite UP; auto].
      intros R1. rewrite R1 in RI. cbn [andb] in RI. apply negb_false_iff in RI. exact RI.
  - intros kk u j z kd w ND BU WJ IU WU BV. exact (write_goes _ _ _ _ _ _ _ _ _ G PR ND BU WJ IU WU BV).
Qed.

(** ** Infinite runs *)

Definition at_read (y: pr_state) (u: int) : Prop := is_unit designs u /\ exists kk j, p_bus P (pr_cpu y) = Some (BRead kk u j).
Definition at_write (y: pr_state) (u: int) : Prop := is_unit designs u /\ exists kk j z, p_bus P (pr_cpu y) = Some (BWrite kk u j z).

(** A run is fair as in [fair_net]: again and again
    - the CPU has a step, if it is not at a read, or at a write that waits;
    - no write waits for the response to the last one to be taken;
    - a read is accepted by the wrapper, if there is one;
    - a wrapper that has accepted one has a clock cycle;
    - the memory's bus has done what a wrapper wants. *)
Record fair_pr (y: nat -> pr_state) (lb: nat -> label) : Prop := {
  fpr_cpu: often (fun i => cpu_moves (lb i) \/ (p_done P (pr_cpu (y i)) = None /\ exists u, at_read (y i) u) \/
    p_done P (pr_cpu (y i)) = None /\ exists u, at_write (y i) u /\ s_bvalid _ _ _ (projT2 (pr_dev (y i) u)) = true /\ in_reach (y i));
  fpr_response: forall u, often (fun i => at_write (y i) u -> s_bvalid _ _ _ (projT2 (pr_dev (y i) u)) = false);
  fpr_ask: forall u, often (fun i => at_read (y i) u -> net_pending _ _ _ (projT2 (pr_dev (y i) u)));
  fpr_clock: forall u, is_unit designs u -> often (fun i => net_pending _ _ _ (projT2 (pr_dev (y i) u)) -> lb i = Clock u \/ cpu_moves (lb i));
  fpr_bus: forall u c, is_unit designs u -> often (fun i => net_wants _ _ _ (projT2 (pr_dev (y i) u)) <> Some c)
}.

Hypothesis NINF: forall (h: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state N (h O) ->
  (forall i, net_run_step (lb i) (h i) (tr i) (h (Datatypes.S i))) -> fair_net designs asm p1 hold single h lb -> exists beh, program_behaves src beh /\ is_run tr beh.

(** The good run behind an infinite one, if there is always room. *)
Lemma pr_behind (y: nat -> pr_state) tr lb: pr_init (y O) -> (forall i, pr_step (lb i) (y i) (tr i) (y (Datatypes.S i))) -> (forall i, ~ stops (y i)) ->
  exists (h: nat -> nhist asm hold single) (tr1: nat -> trace), Closed.initial_state N (h O) /\ (forall i, net_run_step (lb i) (h i) (tr1 i) (h (Datatypes.S i))) /\
    (forall i, prel (y i) (h i)) /\ (forall i, exists t1, gets_to t1 (h i)) /\ forall i, same_trace base se (tr1 i) (tr i).
Proof.
  intros I ST ROOM. destruct (pr_start _ I) as (h0 & I0 & PR0). assert (G0: gets_to E0 h0) by (exists h0; split; [exact I0 | apply star_refl]).
  set (Q := fun i h => (exists t1, gets_to t1 h) /\ prel (y i) h).
  assert (NEXT: forall i h, Q i h -> exists x: trace * nhist asm hold single, net_run_step (lb i) h (fst x) (snd x) /\ same_trace base se (fst x) (tr i) /\ Q (Datatypes.S i) (snd x)).
  { intros i h ((t1 & G) & PR). destruct (pr_follows _ _ _ _ _ _ G PR (ST i)) as [NR|(t' & b & NS & PL & T & PR')]; [destruct (ROOM i NR)|].
    exists (t', NThen _ _ _ h (lb i) t' b). cbn [fst snd]. split; [constructor; assumption|]. split; [exact T|]. split; [eexists; exact (gets_next _ _ _ _ _ G NS PL) | exact PR']. }
  set (nx := fun i (s: {h | Q i h}) => constructive_indefinite_description _ (NEXT i (proj1_sig s) (proj2_sig s))).
  set (hs := fix f i : {h | Q i h} := match i with O => exist (Q O) h0 (conj (ex_intro _ E0 G0) PR0) | Datatypes.S i => exist _ (snd (proj1_sig (nx i (f i)))) (proj2 (proj2 (proj2_sig (nx i (f i))))) end).
  exists (fun i => proj1_sig (hs i)), (fun i => fst (proj1_sig (nx i (hs i)))). split; [|split; [|split; [|split]]].
  - exact I0.
  - intros i. exact (proj1 (proj2_sig (nx i (hs i)))).
  - intros i. exact (proj2 (proj2_sig (hs i))).
  - intros i. exact (proj1 (proj2_sig (hs i))).
  - intros i. exact (proj1 (proj2 (proj2_sig (nx i (hs i))))).
Qed.

Theorem pr_endless (y: nat -> pr_state) tr lb: pr_init (y O) -> (forall i, pr_step (lb i) (y i) (tr i) (y (Datatypes.S i))) -> (forall i, ~ stops (y i)) -> fair_pr y lb ->
  exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh'.
Proof.
  intros I ST ROOM [F1 F2 F3 F4 F5]. destruct (pr_behind y tr lb I ST ROOM) as (h & tr1 & I1 & S1 & PR & G & T).
  assert (DEV: forall i u, n_dev (nnow (h i)) u = pr_dev (y i) u) by (intros i u; rewrite (prl_dev _ _ (PR i)); reflexivity).
  destruct (NINF h tr1 lb I1 S1) as (beh & BE & RU).
  { assert (FIT: forall j, fine (pr_cpu (y j)) (n_cpu (nnow (h j)))) by (intros j; destruct (fit _ _ (PR j)) as [FI|NF]; [exact FI | destruct (ROOM j (or_intror NF))]).
    constructor.
    - intros i. destruct (F1 i) as (j & LE & X). exists j. split; [exact LE|]. cbv zeta. destruct (G j) as (t1 & Gj). destruct X as [X|[(ND & u & IU & kk & r & BU)|(ND & u & (IU & kk & r & z & BU) & BV & IR)]]; [auto| |].
      + right. left. exists u. split; [exact IU|]. destruct (read_at _ _ _ _ _ _ (PR j) Gj ND BU) as [(rs & m & b & A)|NR]; [eauto 10 | destruct (ROOM j NR)].
      + destruct (run_facts _ _ Gj) as (FN & _).
        assert (Z: net_writes designs asm p1 hold single (nnow (h j)) u \/ exists v, net_asks designs asm p1 hold single (nnow (h j)) v).
        { destruct (cpu_at t1 (h j) (y j) (PR j) Gj ND) as [GO|[(rs & m & kk' & b & u' & j' & A & IU')|[(rs & m & kk' & b & u' & j' & v & A & _)|NR]]]; [| | | | destruct (ROOM j NR)].
          - exact IR.
          - pose proof (im_moves _ _ _ _ _ _ _ IMP _ _ (prl_cpu _ _ (PR j)) (FIT j) GO). congruence.
          - right. exists u'. split; [exact IU' | eauto 10].
          - left. split; [exact IU|]. destruct (im_writes _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ (prl_cpu _ _ (PR j)) (FIT j) A) as (z' & E & _). rewrite BU in E. injection E as -> -> -> _. destruct A as (A1 & A2 & A3 & A4). exists (rs, m), j', v. split; [exact A1 | exact (access_write p1 _ _ _ _ _ _ _ A2 A3 A4)]. }
        destruct Z as [Z|Z]; [|auto]. right. right. exists u. split; [exact Z|]. unfold dev_bvalid. rewrite DEV. exact BV.
    - intros u i. destruct (F2 u i) as (j & LE & X). exists j. split; [exact LE|]. cbv zeta. intros (IU & q & r & v & AT & AC). unfold dev_bvalid. rewrite DEV. apply X. split; [exact IU|].
      destruct (bus_write _ _ _ _ _ _ (prl_cpu _ _ (PR j)) (FIT j) AT AC) as (kk & z & BU). eauto.
    - intros u i. destruct (F3 u i) as (j & LE & X). exists j. split; [exact LE|]. cbv zeta. intros (IU & rs & m & kk & b & r & A). unfold dev_pending. rewrite DEV. apply X. split; [exact IU|].
      exists kk, r. exact (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ (prl_cpu _ _ (PR j)) (FIT j) A).
    - intros u IU i. destruct (F4 u IU i) as (j & LE & X). exists j. split; [exact LE|]. unfold dev_pending. rewrite DEV. exact X.
    - intros u c IU i. destruct (F5 u c IU i) as (j & LE & X). exists j. split; [exact LE|]. unfold dev_wants. rewrite DEV. exact X. }
  destruct (is_run_exists se tr) as (beh' & RU'). exists beh, beh'. split; [exact BE|]. split; [exact RU'|]. exact (same_runs base se tr1 tr T _ _ RU RU').
Qed.

End SYSTEM.

(** ** The theorem *)

(** A processor that implements CompCert's assembly semantics, next to the
    netlists of the units and of their wrappers: after each finite run it has
    done what the source does, or there was no room for a block somewhere on the
    way, and it had until then.  And in an infinite run that is fair, if there
    is always room, the events are those of a behavior of the source.
    [fine]: the states of the assembly semantics that the processor supports.  It may stop to do what the source does at one that it does not.
    A processor that supports all has [fun _ _ => True]. *)
Theorem ursa_processor opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in
      (* and these, before it prints the wrapper *)
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      forall (P: processor) (R: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop) (fine: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop), implements base asm lib p1 P fine R ->
        let S := pr_system base designs asm p1 hold single P R in
        let good := pr_faithful base designs asm lib p1 hold single P R fine src in
        (forall y0 t y, Closed.initial_state S y0 -> star (Closed.step S) (Closed.globalenv S) y0 t y ->
           good t y \/ exists t1 y1 t2, star (Closed.step S) (Closed.globalenv S) y0 t1 y1 /\ star (Closed.step S) (Closed.globalenv S) y1 t2 y /\ t = t1 ** t2 /\
             good t1 y1 /\ stops base designs asm lib p1 hold single P R fine y1) /\
        (forall (y: nat -> pr_state hold single P) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state S (y O) ->
           (forall i, pr_step designs hold single P (lb i) (y i) (tr i) (y (Datatypes.S i))) ->
           (forall i, ~ stops base designs asm lib p1 hold single P R fine (y i)) -> fair_pr designs hold single P y lb ->
           exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh').
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src se WOK SAFE HOLD P R fine IMP. destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & INF & _). cbv zeta in FIN, INF.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  split.
  - intros y0 t y I ST. destruct (pr_start base designs asm lib p1 hold single P R fine IMP pi0 y0 I) as (h & I0 & PR).
    assert (G: gets_to base designs asm lib p1 hold single pi0 E0 h) by (exists h; split; [exact I0 | apply star_refl]).
    destruct (pr_goes base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN y0 t y ST E0 h G PR) as [(t2 & h' & G' & PR' & T2)|(ta & z & tb & t2 & h' & A & B & E & NR & G' & PR' & T2)].
    + left. exact (pr_good base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ G' PR' T2).
    + right. exists ta, z, tb. split; [exact A|]. split; [exact B|]. split; [exact E|]. split; [|exact NR]. exact (pr_good base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ G' PR' T2).
  - intros y tr lb I ST ROOM FAIR. destruct (pr_start base designs asm lib p1 hold single P R fine IMP pi0 _ I) as (h & (b & _ & I0) & _).
    destruct (init_rel base designs asm p1 hold single b I0) as (c & IC & _).
    assert (RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) by exact (proj1 (proj2 (FIN (BStart asm c) E0 (BStart asm c) ltac:(exists c; auto) (star_refl _ _ _)))).
    exact (pr_endless base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN (net_endless base designs asm lib p1 hold single CK pi0 src RW INF) y tr lb I ST ROOM FAIR).
Qed.

End ORDER.
