(** * Ursa Major: a CPU next to a device on bits

    A device sees bits: the words that the CPU writes to it, its own state,
    the bytes of the memory.  CompCert's assembly semantics works on values,
    and has to know of a word whether it is a number or an address, and of
    which block.  A _strategy_ says how the CPU reads the words that come
    from the device, and the bytes that the device has changed.

    [any_strategy]: if with one strategy each finite run does what the source
    does and is not stuck, then with every strategy each finite run does only
    what the source does.  Nothing is assumed of the device but its type
    ([device]); what it has to do is in the hypothesis about the one
    strategy ([good]).

    [UrsaAnyStrategy] has the units of this compiler as an instance;
    [UrsaDma] is another device. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Conventions Conventions2 PregClass.
Require Import HWStub RTLtoKIRproof UrsaCircuit UrsaFlat UrsaLayout UrsaDecode UrsaKAsm UrsaKAsmProof UrsaCloseCC UrsaCloseInit UrsaAdapterData.
Require Import ClosedSmallstep ClosedBehaviors UrsaReadings UrsaReadStep UrsaReadCpu.
Require Asm UrsaWords.

Local Open Scope Z_scope.

(** ** The registers at an access *)

(** The CPU reads and writes a device with the functions [mmio_read] and
    [mmio_write].  Here are the register with the result of a function, and
    the one with the third argument of [mmio_write]: the word for the
    device. *)
Definition result_reg (sg: signature) : Asm.preg :=
  match map_rpair Asm.preg_of (loc_result sg) with One p => p | Twolong p _ => p end.
Definition data_reg (kk: mmio_kind) : Asm.preg :=
  match loc_arguments (mmio_write_sig kk) with
  | _ :: _ :: One (Locations.R r) :: nil => Asm.preg_of r
  | _ => Asm.PC
  end.

(** The registers after a call that returns the word [z]. *)
Definition returned (sg: signature) (z: Z) (r: bits) : bits :=
  fun p => if Asm.preg_eq p Asm.PC then r preg_ra else if Asm.preg_eq p (result_reg sg) then z else r p.

(** A 32-bit result is the low half of the word. *)
Definition low_word (kk: mmio_kind) (z: Z) : Z := match kk with MK_i32 | MK_f32 => z mod Int.modulus | _ => z end.

Lemma shows_returned base sg v z rs r: shows base rs r -> encodes (penc base) v z -> shows base (asm_ret sg v rs) (returned sg z r).
Proof.
  intros SH E p. destruct (loc_result_one sg) as (r0 & L & _). unfold asm_ret, returned, result_reg. rewrite L. cbn [map_rpair Asm.set_pair].
  unfold Asm.Pregmap.set at 1. destruct (Asm.PregEq.eq p Asm.PC); destruct (Asm.preg_eq p Asm.PC); try congruence; [apply SH|].
  unfold Asm.Pregmap.set. destruct (Asm.PregEq.eq p (Asm.preg_of r0)); destruct (Asm.preg_eq p (Asm.preg_of r0)); try congruence.
  unfold Asm.undef_caller_save_regs. destruct (_ || _); [apply SH | constructor].
Qed.

Lemma write_data kk rs m u j v: asm_args (mmio_write_sig kk) rs m = u :: j :: v :: nil -> v = rs (data_reg kk).
Proof. unfold asm_args, data_reg, loc_arguments; loc_arguments_abi; destruct kk; cbn; intros E; injection E as <- <- <-; reflexivity. Qed.

(** The arguments that say which register, and of which unit, are in registers. *)
Lemma mmio_args_regs base (w: bool) kk rs1 m1 rs2 m2: regs_same base rs1 rs2 ->
  let sg := if w then mmio_write_sig kk else mmio_read_sig kk in list_forall2 (same base) (asm_args sg rs1 m1) (asm_args sg rs2 m2).
Proof.
  intros R. destruct w; cbv zeta iota; unfold asm_args, loc_arguments; loc_arguments_abi; destruct kk; cbn; repeat (constructor; [apply R|]); constructor.
Qed.

(** ** Devices *)

(** The number of a device's register: the first two arguments of
    [mmio_read] and [mmio_write]. *)
Definition reg_index : Type := (int * int)%type.

(** A device on bits.  Each kind of step goes from the device's state and the
    bytes of the memory to new ones, and may have more than one outcome. *)
Record device : Type := {
  dv_state: Type;
  (** the state at the start *)
  dv_init: dv_state -> Prop;
  (** what tells its steps from each other: a clock, a channel *)
  dv_act: Type;
  (** a step by itself.  The bus shows it which register the CPU waits to
      read, if any; a device can ignore that *)
  dv_run: dv_act -> option reg_index -> dv_state -> (Z -> Z) -> dv_state -> (Z -> Z) -> Prop;
  (** the CPU reads a register and gets a word *)
  dv_read: reg_index -> dv_state -> (Z -> Z) -> Z -> dv_state -> (Z -> Z) -> Prop;
  (** the CPU writes a word to a register *)
  dv_write: reg_index -> Z -> dv_state -> (Z -> Z) -> dv_state -> (Z -> Z) -> Prop
}.

(** ** The board *)

Section BOARD.

Variable dv: device.
Variable base: Values.block -> Z.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
(** The names of the program's globals, and its [main]. *)
Variable sk: AST.program unit unit.
Let se := Genv.symboltbl sk.
Notation L := (Asm.semantics asm se).
Notation ge := (Genv.globalenv se asm).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation enc := (encodes (penc base)).
Notation cregs := (c_regs asm).
Notation cmem := (c_mem asm).
Notation live := (c_live asm).
Notation move := (move asm lib se).
Notation shows := (shows base).
Notation same_trace := (same_trace base se).
Notation alike := (alike base).
Let DT := Asm.semantics_determinate asm se.

(** The CPU's state and the bits in its registers; the device; the bytes of
    the memory.  The memory in [g_cpu] is what the CPU has last seen of them:
    the device may have gone on since. *)
Record gstate : Type := mkg { g_cpu: cpu; g_regs: bits; g_dev: dv_state dv; g_pm: Z -> Z }.

(** The CPU calls the function [id], which is not in the program. *)
Definition calls (s: cpu) (id: ident) : Prop :=
  Smallstep.at_external L s (cregs s, cmem s) /\ exists b, Genv.find_symbol se id = Some b /\ cregs s Asm.PC = Vptr b Ptrofs.zero.
(** It reads register [i], or writes [v] to it. *)
Definition gets (s: cpu) (kk: mmio_kind) (i: reg_index) : Prop :=
  calls s (mmio_read_ident kk) /\ asm_args (mmio_read_sig kk) (cregs s) (cmem s) = Vint (fst i) :: Vint (snd i) :: nil.
Definition puts (s: cpu) (kk: mmio_kind) (i: reg_index) (v: val) : Prop :=
  calls s (mmio_write_ident kk) /\ asm_args (mmio_write_sig kk) (cregs s) (cmem s) = Vint (fst i) :: Vint (snd i) :: v :: nil.

(** [m'] is a reading of the bytes [pm], with the blocks and permissions of
    [m]: a device allocates nothing. *)
Definition reading (m: mem) (pm: Z -> Z) (m': mem) : Prop := shaped m m' /\ image base m' pm.
Definition with_memory (s: cpu) (m: mem) : cpu := (fst s, match snd s with Asm.State rs _ l => Asm.State rs m l end).

Inductive glabel : Type :=
  | GCpu
  | GRun (x: dv_act dv)
  | GRead (kk: mmio_kind) (i: reg_index) (z: Z)
  | GWrite (kk: mmio_kind) (i: reg_index) (z: Z).

(** A step.  [a l v m]: in the step [l] the CPU may read the word as the value
    [v] and the bytes of the memory as [m]. *)
Inductive gstep (a: glabel -> val -> mem -> Prop) : glabel -> gstate -> trace -> gstate -> Prop :=
  (* the CPU by itself.  Its new registers and bytes are what the assembly
     semantics says for _each_ reading of the old ones that has this step *)
  | g_move s r d pm m t s' r' pm':
      a GCpu Vundef m -> reading (cmem s) pm m -> move (with_memory s m) t s' ->
      shows (cregs s') r' -> image base (cmem s') pm' -> bytes pm' -> agreed base asm lib se r pm (with_memory s m) t r' pm' ->
      gstep a GCpu (mkg s r d pm) t (mkg s' r' d pm')
  (* the device by itself *)
  | g_run s r d pm x req d' pm':
      (forall i, req = Some i -> exists kk, gets s kk i) -> dv_run dv x req d pm d' pm' ->
      gstep a (GRun x) (mkg s r d pm) E0 (mkg s r d' pm')
  (* the CPU gets the word [z] from the device *)
  | g_read s r d pm kk i z d' pm' v m s':
      gets s kk i -> dv_read dv i d pm z d' pm' -> a (GRead kk i z) v m -> enc v (low_word kk z) -> reading (cmem s) pm' m ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) v (cregs s), m) s' ->
      gstep a (GRead kk i z) (mkg s r d pm) E0 (mkg s' (returned (mmio_read_sig kk) (low_word kk z) r) d' pm')
  (* the device gets the word in the CPU's register, whatever its value *)
  | g_write s r d pm kk i v z d' pm' s':
      puts s kk i v -> dv_write dv i (r (data_reg kk)) d pm d' pm' ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef (cregs s), cmem s) s' ->
      gstep a (GWrite kk i (r (data_reg kk))) (mkg s r d pm) E0 (mkg s' (returned (mmio_write_sig kk) z r) d' pm').

(** New blocks get addresses that are free. *)
Definition gplaced (g g': gstate) : Prop := placed base (cmem (g_cpu g)) (cmem (g_cpu g')).

(** What has happened. *)
Inductive ghist : Type :=
  | GStart (g: gstate)
  | GThen (h: ghist) (l: glabel) (t: trace) (g: gstate).
Definition gnow (h: ghist) : gstate := match h with GStart g => g | GThen _ _ _ g => g end.

(** A strategy says, from what has happened, how the CPU may read a word and
    the memory.  One that computes a value and a memory is a special case. *)
Definition strategy : Type := ghist -> glabel -> val -> mem -> Prop.

Definition ginit (g: gstate) : Prop :=
  (exists q, start_asm sk q /\ Smallstep.initial_state L q (g_cpu g)) /\ dv_init dv (g_dev g) /\
  layout base (cmem (g_cpu g)) /\ image base (cmem (g_cpu g)) (g_pm g) /\ bytes (g_pm g) /\ shows (cregs (g_cpu g)) (g_regs g).
Definition gfinal (s: cpu) (i: int) : Prop := exists r, finish_asm r i /\ Smallstep.final_state L s r.

Inductive ghstep (pi: strategy) : ghist -> trace -> ghist -> Prop :=
  | ghstep_intro h l t g: gstep (pi h) l (gnow h) t g -> gplaced (gnow h) g -> ghstep pi h t (GThen h l t g).

Definition device_board (pi: strategy) : Closed.semantics :=
  {| Closed.state := ghist;
     Closed.genvtype := unit;
     Closed.step _ := ghstep pi;
     Closed.initial_state h := exists g, h = GStart g /\ ginit g;
     Closed.final_state h i := gfinal (g_cpu (gnow h)) i;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** ** The hypotheses *)

(** What the one strategy has to do: a proof about the program, its driver and
    the device, with the readings that it likes best. *)
Record good (src: Closed.semantics) (pi: strategy) (t: trace) (h: ghist) : Prop := {
  (** the events so far are the source's *)
  gd_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  gd_end: forall i, gfinal (g_cpu (gnow h)) i -> program_behaves src (Terminates t i);
  (** if not, the CPU can go on, or is at an access *)
  gd_cpu: (exists i, gfinal (g_cpu (gnow h)) i) \/
    (exists m t' s', pi h GCpu Vundef m /\ reading (cmem (g_cpu (gnow h))) (g_pm (gnow h)) m /\ move (with_memory (g_cpu (gnow h)) m) t' s') \/
    (exists q, Smallstep.at_external L (g_cpu (gnow h)) q /\ mmio_asm se q);
  (** which has a register's number, not something undefined *)
  gd_gets: forall kk, calls (g_cpu (gnow h)) (mmio_read_ident kk) -> exists i, gets (g_cpu (gnow h)) kk i;
  gd_puts: forall kk, calls (g_cpu (gnow h)) (mmio_write_ident kk) ->
    (exists i v, puts (g_cpu (gnow h)) kk i v) /\
    exists s', Smallstep.after_external L (g_cpu (gnow h)) (asm_ret (mmio_write_sig kk) Vundef (cregs (g_cpu (gnow h))), cmem (g_cpu (gnow h))) s';
  (** and if the device answers, the strategy has a reading *)
  gd_answer: forall kk i z d' pm', gets (g_cpu (gnow h)) kk i -> dv_read dv i (g_dev (gnow h)) (g_pm (gnow h)) z d' pm' ->
    exists v m s', pi h (GRead kk i z) v m /\ enc v (low_word kk z) /\ reading (cmem (g_cpu (gnow h))) pm' m /\
      Smallstep.after_external L (g_cpu (gnow h)) (asm_ret (mmio_read_sig kk) v (cregs (g_cpu (gnow h))), m) s'
}.

(** About the program and its place in memory, as in [UrsaReadStep]. *)
Hypothesis APART: code_apart base ge.
Hypothesis RESP: forall ef, used ge ef -> respects base se ef.
Hypothesis RLIB: forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg).

(** ** Two runs with the same bits *)

Record sync0 (g1 g2: gstate) : Prop := {
  sy_dev: g_dev g1 = g_dev g2; sy_pm: g_pm g1 = g_pm g2; sy_bits: g_regs g1 = g_regs g2;
  sy_nb: fst (g_cpu g1) = fst (g_cpu g2);
  sy_1: shows (cregs (g_cpu g1)) (g_regs g2); sy_2: shows (cregs (g_cpu g2)) (g_regs g2);
  sy_shape: shaped (cmem (g_cpu g1)) (cmem (g_cpu g2)); sy_layout: layout base (cmem (g_cpu g1))
}.
Definition sync (g1 g2: gstate) : Prop := sync0 g1 g2 /\ live (g_cpu g1) = live (g_cpu g2).

(** There is an instruction or a function where the CPU is. *)
Definition coded (s: cpu) : Prop := live s = true /\ exists b o, cregs s Asm.PC = Vptr b o /\ code_at ge b (Ptrofs.unsigned o).
(** The CPU can't go on, and the program has not ended. *)
Definition over (s: cpu) : Prop := ~ coded s /\ forall i, ~ gfinal s i.

Lemma wm_regs s m: cregs (with_memory s m) = cregs s.
Proof. destruct s as [nb [rs m0 l]]. reflexivity. Qed.
Lemma wm_live s m: live (with_memory s m) = live s.
Proof. destruct s as [nb [rs m0 l]]. reflexivity. Qed.
Lemma wm_mem s m: cmem (with_memory s m) = m.
Proof. destruct s as [nb [rs m0 l]]. reflexivity. Qed.
Lemma wm_same s: with_memory s (cmem s) = s.
Proof. destruct s as [nb [rs m0 l]]. reflexivity. Qed.

Lemma move_coded s m t s': move (with_memory s m) t s' -> coded s.
Proof. intros M. pose proof (move_code asm lib se _ _ _ M) as X. rewrite wm_live, wm_regs in X. exact X. Qed.

Lemma final_facts s i: gfinal s i -> live s = false /\ cregs s Asm.PC = Vnullptr /\ cregs s preg_int_res = Vint i.
Proof. intros (r & [A B] & F). destruct s as [nb s]. unfold c_live, c_regs. cbn [snd]. inv F. cbn in *. auto. Qed.

Lemma after_cpu s rs m s': Smallstep.after_external L s (rs, m) s' -> cregs s' = rs /\ cmem s' = m /\ fst s' = fst s.
Proof. destruct s as [nb a1], s' as [nb' a']. intros [A ->]. inv A. auto. Qed.

(** The bits in the registers stay those of the values. *)
Lemma step_shows a l g t g': gstep a l g t g' -> shows (cregs (g_cpu g)) (g_regs g) -> shows (cregs (g_cpu g')) (g_regs g').
Proof.
  intros X SH. inv X; cbn [g_cpu g_regs] in *; try assumption;
    match goal with A: Smallstep.after_external _ _ _ _ |- _ => rewrite (proj1 (after_cpu _ _ _ _ A)) end; apply shows_returned; auto. exact I.
Qed.

Lemma shaped_reading pm m1 m2 m1' m2': layout base m1 -> shaped m1 m2 -> reading m1 pm m1' -> reading m2 pm m2' -> alike pm m1' m2'.
Proof.
  intros LA S [S1 I1] [S2 I2]. constructor; auto; [|exact (shaped_layout _ _ _ S1 LA)].
  eapply shaped_trans; [apply shaped_sym; exact S1|]. exact (shaped_trans _ _ _ S S2).
Qed.

Section GOOD.

Variable src: Closed.semantics.
Variable pi0: strategy.
Notation good := (good src pi0).

Lemma goes_code t h: good t h -> (exists i, gfinal (g_cpu (gnow h)) i) \/ coded (g_cpu (gnow h)).
Proof.
  intros G. destruct (gd_cpu _ _ _ _ G) as [F|[(m & t' & s' & _ & _ & M)|(q & AT & _)]]; [auto | right; exact (move_coded _ _ _ _ M) | right; eapply ext_code; exact AT].
Qed.

Lemma null_zero r rs: shows rs r -> rs Asm.PC = Vnullptr -> r Asm.PC = 0.
Proof. intros S E. pose proof (S Asm.PC) as X. rewrite E in X. exact X. Qed.

(** If one of them has returned from [main] and the other has not, then the
    other is stuck. *)
Lemma sync_or_over t h g2: good t h -> sync0 (gnow h) g2 -> sync (gnow h) g2 \/ over (g_cpu g2).
Proof.
  intros G S. destruct (Bool.bool_dec (live (g_cpu (gnow h))) (live (g_cpu g2))) as [E|N]; [left; split; assumption|]. right. split.
  - intros (LV & b & o & P & C). destruct (goes_code _ _ G) as [(i & F)|(L1 & _)]; [|congruence].
    apply final_facts in F. destruct F as (_ & PC & _). pose proof (null_zero _ _ (sy_1 _ _ S) PC) as Z0.
    pose proof (sy_2 _ _ S Asm.PC) as X. rewrite P in X. exact (code_nonzero base asm se APART _ _ _ C X Z0).
  - intros i F. apply final_facts in F. destruct F as (L2 & PC & _). destruct (goes_code _ _ G) as [(i1 & F1)|(L1 & b & o & P & C)].
    + apply final_facts in F1. destruct F1 as (L1 & _). congruence.
    + pose proof (sy_1 _ _ S Asm.PC) as X. rewrite P in X. exact (code_nonzero base asm se APART _ _ _ C X (null_zero _ _ (sy_2 _ _ S) PC)).
Qed.

Lemma sync_pc t h g2: good t h -> sync (gnow h) g2 -> coded (g_cpu g2) ->
  live (g_cpu (gnow h)) = true /\ cregs (g_cpu (gnow h)) Asm.PC = cregs (g_cpu g2) Asm.PC.
Proof.
  intros G [S LV] (L2 & b & o & P & C). rewrite LV. split; [exact L2|].
  destruct (goes_code _ _ G) as [(i & F)|(L1 & b1 & o1 & P1 & C1)]; [apply final_facts in F; destruct F; congruence|].
  exact (pc_same base asm se APART _ _ _ _ _ _ _ (sy_1 _ _ S) (sy_2 _ _ S) P1 P C1 C).
Qed.

Lemma mmio_pc rs m rs' m': rs Asm.PC = rs' Asm.PC -> mmio_asm se (rs, m) -> mmio_asm se (rs', m').
Proof. intros E M. inv M; [eapply mmio_asm_read | eapply mmio_asm_write]; try eassumption; congruence. Qed.

(** Both make a step by themselves, or none. *)
Lemma sync_move t h g2 m2 t2 s2': good t h -> sync (gnow h) g2 -> move (with_memory (g_cpu g2) m2) t2 s2' ->
  exists m1 t1 s1', pi0 h GCpu Vundef m1 /\ reading (cmem (g_cpu (gnow h))) (g_pm (gnow h)) m1 /\ move (with_memory (g_cpu (gnow h)) m1) t1 s1'.
Proof.
  intros G S M. pose proof (move_coded _ _ _ _ M) as C2. destruct (sync_pc _ _ _ G S C2) as (L1 & E).
  destruct (gd_cpu _ _ _ _ G) as [(i & F)|[X|(q & AT & MM)]]; [apply final_facts in F; destruct F; congruence | exact X|]. exfalso.
  assert (E': cregs (with_memory (g_cpu g2) m2) Asm.PC = cregs (g_cpu (gnow h)) Asm.PC) by (rewrite wm_regs; auto).
  destruct (at_ext_same asm se (with_memory (g_cpu g2) m2) _ _ AT ltac:(rewrite wm_live; exact (proj1 C2)) E') as [AT2 ->].
  destruct M as [ST|q2 r2 A2 N2 _ _]; [eapply (sd_at_external_nostep DT); eauto|].
  rewrite (sd_at_external_determ DT _ _ _ A2 AT2) in N2. apply N2. eapply mmio_pc; [symmetry; exact E' | exact MM].
Qed.

(** *** Accesses *)

Lemma sync_calls t h g2 id: good t h -> sync (gnow h) g2 -> calls (g_cpu g2) id -> calls (g_cpu (gnow h)) id.
Proof.
  intros G S (AT & b & FS & PC). destruct (sync_pc _ _ _ G S (ext_code asm se _ _ AT)) as (L1 & E).
  destruct (at_ext_same asm se _ _ _ AT L1 E) as [AT1 _]. split; [exact AT1|]. exists b. split; [exact FS | congruence].
Qed.

(** The CPU is at an access of the other run, too, to the same register. *)
Lemma sync_gets t h g2 kk i: good t h -> sync (gnow h) g2 -> gets (g_cpu g2) kk i -> gets (g_cpu (gnow h)) kk i.
Proof.
  intros G S (CL & ARG). destruct (gd_gets _ _ _ _ G kk (sync_calls _ _ _ _ G S CL)) as ([u j] & CL1 & A1). split; [exact CL1|].
  pose proof (mmio_args_regs base false kk _ (cmem (g_cpu (gnow h))) _ (cmem (g_cpu g2)) (shows_same base _ _ _ (sy_1 _ _ (proj1 S)) (sy_2 _ _ (proj1 S)))) as AS.
  cbv zeta iota in AS. rewrite A1, ARG in AS. destruct i as [u2 j2]. cbn [fst snd] in *. inv AS. match goal with H: list_forall2 _ (_ :: nil) _ |- _ => inv H end. same_inj. exact A1.
Qed.

Lemma sync_puts t h g2 kk i v: good t h -> sync (gnow h) g2 -> puts (g_cpu g2) kk i v -> exists v1, puts (g_cpu (gnow h)) kk i v1.
Proof.
  intros G S (CL & ARG). destruct (gd_puts _ _ _ _ G kk (sync_calls _ _ _ _ G S CL)) as (([u j] & v1 & CL1 & A1) & _). exists v1. split; [exact CL1|].
  pose proof (mmio_args_regs base true kk _ (cmem (g_cpu (gnow h))) _ (cmem (g_cpu g2)) (shows_same base _ _ _ (sy_1 _ _ (proj1 S)) (sy_2 _ _ (proj1 S)))) as AS.
  cbv zeta iota in AS. rewrite A1, ARG in AS. destruct i as [u2 j2]. cbn [fst snd] in *. inv AS. match goal with H: list_forall2 _ (_ :: _ :: nil) _ |- _ => inv H end. same_inj. exact A1.
Qed.

(** *** One step of both *)

Lemma move_nb s t s': move s t s' -> fst s' = fst s.
Proof. destruct s as [n1 a1], s' as [n2 a2]. intros [ST|q r _ _ _ F]; [destruct ST as [_ ->] | destruct F as [_ ->]]; reflexivity. Qed.

(** The memory after a step is laid out, if the new blocks are placed. *)
Lemma move_layout s m t s': layout base (cmem s) -> shaped (cmem s) m -> move (with_memory s m) t s' -> placed base (cmem s) (cmem s') -> layout base (cmem s').
Proof.
  intros LA S M PL. pose proof (move_shrinks asm lib se _ _ _ M) as SH. rewrite wm_mem in SH.
  exact (layout_step base _ _ (shaped_layout _ _ _ S LA) SH (shaped_placed _ _ _ _ _ S (shaped_refl base _) PL)).
Qed.

Lemma sync_layout2 g1 g2: sync0 g1 g2 -> layout base (cmem (g_cpu g2)).
Proof. intros S. exact (shaped_layout _ _ _ (sy_shape _ _ S) (sy_layout _ _ S)). Qed.

Theorem sync_step a t h g2 l t2 g2': good t h -> sync (gnow h) g2 -> gstep a l g2 t2 g2' -> gplaced g2 g2' ->
  exists t1 g1', gstep (pi0 h) l (gnow h) t1 g1' /\ gplaced (gnow h) g1' /\ same_trace t1 t2 /\ sync0 g1' g2'.
Proof.
  intros G S X PL. pose proof S as [S0 SL]. pose proof (sync_layout2 _ _ S0) as LY2.
  assert (PLC: forall g1', shaped (cmem (g_cpu g1')) (cmem (g_cpu g2')) -> gplaced (gnow h) g1').
  { intros g1' SH. unfold gplaced. eapply shaped_placed; [apply shaped_sym; exact (sy_shape _ _ S0) | apply shaped_sym; exact SH | exact PL]. }
  inversion X as [s r d pm m t0 s' r' pm' A2 RD2 M2 SH2 IM2 BY2 AG|s r d pm x req d' pm' RQ RUN|s r d pm kk i z d' pm' v m s' G2 DR A2 E2 RD2 AF2|s r d pm kk i v z d' pm' s' P2 DW AF2]; subst.
  - (* the CPU *)
    destruct (sync_move _ _ _ _ _ _ G S M2) as (m1 & t0 & s0 & A1 & RD1 & M0). destruct (gnow h) as [s1 r1 d1 pm1].
    destruct S0 as [SD SP SB SN S1 S2 SS LA]. cbn [g_cpu g_regs g_dev g_pm] in *. subst r1 d1 pm1.
    pose proof (shaped_reading _ _ _ _ _ LA SS RD1 RD2) as AL. pose proof (shows_same base _ _ _ S1 S2) as RS.
    pose proof (move_layout _ _ _ _ LY2 (proj1 RD2) M2 PL) as LA2.
    pose proof (fun t x => move_same base asm lib se APART RESP RLIB pm (with_memory s1 m1) t x (with_memory s m) t2 s') as MS.
    rewrite !wm_regs, !wm_mem in MS.
    destruct (MS _ _ SN RS AL LA2 M0 M2) as [(t1 & s1' & M1 & T) _]. destruct (MS _ _ SN RS AL LA2 M1 M2) as [_ AGR]. destruct (AGR T) as (_ & pmx & AX).
    assert (AG1: agreed base asm lib se r pm (with_memory s1 m1) t1 r' pm').
    { intros x tx x' [R1 R2 R3 R4 R5] MX TX. apply (AG x tx x'); [|exact MX | eapply same_trace_trans; [exact TX | exact T]].
      constructor; [rewrite R1; exact SN | rewrite R2, !wm_live; exact SL | exact R3 | | exact R5].
      rewrite wm_mem in *. eapply shaped_trans; [exact R4 | exact (al_shape _ _ _ _ AL)]. }
    destruct (AG1 (with_memory s1 m1) t1 s1') as (SH' & IM'); [| exact M1 | apply same_trace_refl|].
    { constructor; [reflexivity | reflexivity | rewrite wm_regs; exact S1 | exact (shaped_refl base _) | rewrite wm_mem; exact (al_1 _ _ _ _ AL)]. }
    exists t1, (mkg s1' r' d pm'). split; [eapply g_move; eassumption|]. split; [apply PLC; exact (al_shape _ _ _ _ AX)|]. split; [exact T|].
    constructor; cbn [g_cpu g_regs g_dev g_pm]; auto; [|exact (al_shape _ _ _ _ AX) | exact (al_layout _ _ _ _ AX)].
    rewrite (move_nb _ _ _ M1), (move_nb _ _ _ M2). exact SN.
  - (* the device *)
    assert (RQ1: forall i, req = Some i -> exists kk, gets (g_cpu (gnow h)) kk i) by (intros i E; destruct (RQ _ E) as (kk & GG); exists kk; exact (sync_gets _ _ _ _ _ G S GG)).
    destruct (gnow h) as [s1 r1 d1 pm1]. destruct S0 as [SD SP SB SN S1 S2 SS LA]. cbn [g_cpu g_regs g_dev g_pm] in *. subst r1 d1 pm1.
    exists E0, (mkg s1 r d' pm'). split; [eapply g_run; eassumption|]. split; [apply PLC; exact SS|]. split; [apply same_trace_refl|]. constructor; auto.
  - (* an answer *)
    pose proof (sync_gets _ _ _ _ _ G S G2) as G1. pose proof (gd_answer _ _ _ _ G) as AN.
    destruct (gnow h) as [s1 r1 d1 pm1]. destruct S0 as [SD SP SB SN S1 S2 SS LA]. cbn [g_cpu g_regs g_dev g_pm] in *. subst r1 d1 pm1.
    destruct (AN _ _ _ _ _ G1 DR) as (v1 & m1 & s1' & A1 & E1 & RD1 & AF1). destruct (after_cpu _ _ _ _ AF1) as (R1 & C1 & N1). destruct (after_cpu _ _ _ _ AF2) as (R2 & C2 & N2).
    pose proof (shaped_reading _ _ _ _ _ LA SS RD1 RD2) as AL.
    exists E0. eexists. split; [eapply g_read; eassumption|]. split; [apply PLC; cbn [g_cpu]; rewrite C1, C2; exact (al_shape _ _ _ _ AL)|]. split; [apply same_trace_refl|].
    constructor; cbn [g_cpu g_regs g_dev g_pm]; auto; [congruence | rewrite R1; apply shows_returned; assumption | rewrite R2; apply shows_returned; assumption | rewrite C1, C2; exact (al_shape _ _ _ _ AL) | rewrite C1; exact (al_layout _ _ _ _ AL)].
  - (* a write *)
    destruct (sync_puts _ _ _ _ _ _ G S P2) as (v1 & P1). destruct (proj2 (gd_puts _ _ _ _ G kk (proj1 P1))) as (s1' & AF1).
    destruct (gnow h) as [s1 r1 d1 pm1]. destruct S0 as [SD SP SB SN S1 S2 SS LA]. cbn [g_cpu g_regs g_dev g_pm] in *. subst r1 d1 pm1.
    destruct (after_cpu _ _ _ _ AF1) as (R1 & C1 & N1). destruct (after_cpu _ _ _ _ AF2) as (R2 & C2 & N2).
    exists E0. eexists. split; [eapply g_write with (z := z); eassumption|]. split; [apply PLC; cbn [g_cpu]; rewrite C1, C2; exact SS|]. split; [apply same_trace_refl|].
    constructor; cbn [g_cpu g_regs g_dev g_pm]; auto; [congruence | rewrite R1; apply shows_returned; [assumption | exact I] | rewrite R2; apply shows_returned; [assumption | exact I] | rewrite C1, C2; exact SS | rewrite C1; exact LA].
Qed.

(** ** Runs *)

Notation B0 := (device_board pi0).
Hypothesis GOOD: forall h0 t h, Closed.initial_state B0 h0 -> star (Closed.step B0) tt h0 t h -> good t h.

(** The run of [pi0] next to a run of another strategy. *)
Definition next_to (h0: ghist) (t: trace) (h: ghist) : Prop :=
  exists t1 h1, star (Closed.step B0) tt h0 t1 h1 /\ same_trace t1 t /\ (sync (gnow h1) (gnow h) \/ over (g_cpu (gnow h))).

(** Only the device goes on then. *)
Lemma over_step a l g t g': over (g_cpu g) -> gstep a l g t g' -> t = E0 /\ g_cpu g' = g_cpu g /\ exists x, l = GRun x.
Proof.
  intros [O _] X. inv X; cbn [g_cpu] in *; [| eauto | |]; exfalso; apply O.
  - eapply move_coded; eassumption.
  - match goal with C: gets _ _ _ |- _ => eapply ext_code; exact (proj1 (proj1 C)) end.
  - match goal with C: puts _ _ _ _ |- _ => eapply ext_code; exact (proj1 (proj1 C)) end.
Qed.

Lemma next_step pi h0 t h t2 h': Closed.initial_state B0 h0 -> next_to h0 t h -> ghstep pi h t2 h' -> next_to h0 (t ** t2) h'.
Proof.
  intros I0 (t1 & h1 & R & T & S) ST. pose proof (GOOD _ _ _ I0 R) as G. inversion ST as [h2 l t3 g X PL]; subst. destruct S as [S|O].
  - destruct (sync_step _ _ _ _ _ _ _ G S X PL) as (t4 & g1 & ST1 & PL1 & T4 & S0).
    assert (R': star (Closed.step B0) tt h0 (t1 ** t4) (GThen h1 l t4 g1)) by (eapply star_right; [exact R | constructor; [exact ST1 | exact PL1] | reflexivity]).
    exists (t1 ** t4), (GThen h1 l t4 g1). split; [exact R'|]. split; [exact (same_trace_app base se _ _ _ _ T T4)|].
    exact (sync_or_over _ _ _ (GOOD _ _ _ I0 R') S0).
  - destruct (over_step _ _ _ _ _ O X) as (-> & EC & _). rewrite E0_right. exists t1, h1. split; [exact R|]. split; [exact T|]. right. cbn [gnow]. rewrite EC. exact O.
Qed.

Lemma next_run pi h0 h t h': Closed.initial_state B0 h0 -> star (Closed.step (device_board pi)) tt h t h' -> forall t0, next_to h0 t0 h -> next_to h0 (t0 ** t) h'.
Proof.
  intros I0. induction 1 as [x|x1 t1 x2 t2 x3 t ST _ IH E]; intros t0 N; [rewrite E0_right; exact N|]. subst t. rewrite <- Eapp_assoc. exact (IH _ (next_step _ _ _ _ _ _ I0 N ST)).
Qed.

(** Next to every run is one of [pi0], with the same bits. *)
Theorem runs_next pi h0 t h: Closed.initial_state B0 h0 -> star (Closed.step (device_board pi)) tt h0 t h -> next_to h0 t h.
Proof.
  intros I0 ST. change t with (E0 ** t). eapply next_run; try eassumption. exists E0, h0. split; [apply star_refl|]. split; [apply same_trace_refl|]. left.
  destruct I0 as (g & -> & _ & _ & LA & _ & _ & SH). split; [|reflexivity]. constructor; auto. exact (shaped_refl base _).
Qed.

(** What one can say of a run with any strategy, after the events [t], at
    [h]. *)
Record only_source (pi: strategy) (t: trace) (h: ghist) : Prop := {
  (** the events so far are the source's *)
  os_events: exists beh t1, program_behaves src beh /\ behavior_prefix t1 beh /\ same_trace t1 t;
  (** if the program has ended, the source ends so *)
  os_end: forall i, gfinal (g_cpu (gnow h)) i -> exists t1, program_behaves src (Terminates t1 i) /\ same_trace t1 t;
  (** and the bits stop no step of the CPU that its semantics has *)
  os_moves: forall m t' s', pi h GCpu Vundef m -> reading (cmem (g_cpu (gnow h))) (g_pm (gnow h)) m -> move (with_memory (g_cpu (gnow h)) m) t' s' ->
    placed base (cmem (g_cpu (gnow h))) (cmem s') ->
    exists r' pm', gstep (pi h) GCpu (gnow h) t' (mkg s' r' (g_dev (gnow h)) pm')
}.

Theorem any_strategy pi h0 t h: Closed.initial_state (device_board pi) h0 -> star (Closed.step (device_board pi)) tt h0 t h -> only_source pi t h.
Proof.
  intros I ST. destruct (runs_next _ _ _ _ I ST) as (t1 & h1 & R & T & S). pose proof (GOOD _ _ _ I R) as G. constructor.
  - destruct (gd_events _ _ _ _ G) as (beh & A & B). eauto.
  - intros i F. destruct S as [S|(_ & O)]; [|destruct (O _ F)]. exists t1. split; [|exact T]. apply (gd_end _ _ _ _ G).
    destruct (final_facts _ _ F) as (L2 & _ & RS2). destruct (goes_code _ _ G) as [(i1 & F1)|(L1 & _)]; [|destruct S; congruence].
    destruct (final_facts _ _ F1) as (_ & _ & RS1). pose proof (shows_same base _ _ _ (sy_1 _ _ (proj1 S)) (sy_2 _ _ (proj1 S)) preg_int_res) as X.
    rewrite RS1, RS2 in X. same_inj. exact F1.
  - intros m t' s' A RD M PL. destruct S as [S|(O & _)]; [|destruct (O (move_coded _ _ _ _ M))]. pose proof (sync_layout2 _ _ (proj1 S)) as LA. pose proof (sy_2 _ _ (proj1 S)) as SH.
    destruct (gnow h) as [s r d pm]. cbn [g_cpu g_regs g_dev g_pm] in *.
    destruct (bits_after base asm lib se APART RESP RLIB r pm (with_memory s m) t' s') as (r' & pm' & BY & SH' & IM & AG);
      [rewrite wm_regs; exact SH | rewrite wm_mem; exact (proj2 RD) | rewrite wm_mem; exact (shaped_layout _ _ _ (proj1 RD) LA) | exact (move_layout _ _ _ _ LA (proj1 RD) M PL) | exact M|].
    exists r', pm'. eapply g_move; eassumption.
Qed.

End GOOD.
End BOARD.
