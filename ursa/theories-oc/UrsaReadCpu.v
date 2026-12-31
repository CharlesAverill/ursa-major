(** * Ursa Major: the bits of a CPU

    [holds s r pm]: the state [s] of the assembly semantics is a reading of
    the bits [r] in the registers and [pm] in the memory.  The CPU by itself
    makes a step ([move]) of the program or of a library function.  Two
    readings of the same bits make the same step ([move_same]), so there are
    bits that every reading of the step agrees on ([bits_after]): what a
    register holds is a fact of the bits, also where one reading has lost
    it. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Conventions.
Require Import KIR RTLtoKIRproof HWStub UrsaCircuit UrsaFlat UrsaLayout UrsaDecode UrsaReadings UrsaReadStep UrsaKAsm UrsaCloseCC UrsaAdapterData.
Require Import PregClass.
Require Asm.
From Stdlib Require Import Classical ClassicalEpsilon.

Local Open Scope Z_scope.

Section CPU.

Variable base: Values.block -> Z.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable se: Genv.symtbl.
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation enc := (encodes (penc base)).
Notation same_trace := (same_trace base se).
Notation alike := (alike base).

Definition c_regs (s: cpu) : Asm.regset := match snd s with Asm.State rs _ _ => rs end.
Definition c_live (s: cpu) : bool := match snd s with Asm.State _ _ l => l end.
Definition c_mem (s: cpu) : mem := asm_mem (snd s).

(** The words of the registers. *)
Definition bits : Type := Asm.preg -> Z.
Definition shows (rs: Asm.regset) (r: bits) : Prop := forall p, enc (rs p) (r p).

(** A step of the CPU that has nothing to do with the units. *)
Inductive move (s: cpu) (t: trace) (s': cpu) : Prop :=
  | move_prog: Smallstep.step L (Smallstep.globalenv L) s t s' -> move s t s'
  | move_lib q r: Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' -> move s t s'.

(** [s1] could be the state [s], for all that the bits say: the same blocks
    in memory, and registers and bytes that stand for the same words. *)
Record reads (r: bits) (pm: Z -> Z) (s s1: cpu) : Prop := {
  rd_nb: fst s1 = fst s;
  rd_live: c_live s1 = c_live s;
  rd_regs: shows (c_regs s1) r;
  rd_shape: shaped (c_mem s1) (c_mem s);
  rd_image: image base (c_mem s1) pm
}.

Lemma shows_same rs1 rs2 r: shows rs1 r -> shows rs2 r -> regs_same base rs1 rs2.
Proof. intros A B p. exists (r p). auto. Qed.

Notation ge := (Genv.globalenv se asm).

(** What the program and its placement must be like ([UrsaReadStep]). *)
Hypothesis APART: code_apart base ge.
Hypothesis RESP: forall ef, used ge ef -> respects base se ef.
Hypothesis RLIB: forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg).

Lemma move_shrinks s t s': move s t s' -> shrinks (c_mem s) (c_mem s').
Proof.
  destruct s as [nb s], s' as [nb' s']. unfold c_mem. cbn [snd]. intros [ST|q r AT _ E AF].
  - destruct ST as [ST _]. exact (asm_step_shrinks _ _ _ _ _ ST).
  - inv AT. inv E. destruct AF as [AF _]. inv AF. cbn. eapply shrinks_external; eauto.
Qed.

(** The place where the CPU is. *)
Lemma move_code s t s': move s t s' -> c_live s = true /\ exists b o, c_regs s Asm.PC = Vptr b o /\ code_at ge b (Ptrofs.unsigned o).
Proof.
  destruct s as [nb [rs m l]], s' as [nb' [rs' m' l']]. unfold c_live, c_regs. cbn [snd]. intros [ST|q r AT _ _ _].
  - destruct ST as [ST _]. assert (l = true) by (inv ST; reflexivity). subst l. split; [reflexivity | eapply step_code; exact ST].
  - eapply external_code. exact AT.
Qed.

Lemma ext_code s q: Smallstep.at_external L s q -> c_live s = true /\ exists b o, c_regs s Asm.PC = Vptr b o /\ code_at ge b (Ptrofs.unsigned o).
Proof. destruct s as [nb [rs m l]]. intros AT. eapply external_code. exact AT. Qed.

Lemma code_nonzero b o z: code_at ge b (Ptrofs.unsigned o) -> enc (Vptr b o) z -> z <> 0.
Proof. intros C E. exact (proj1 (APART _ _ _ _ _ C C E E)). Qed.

Lemma pc_same rs1 rs2 r b1 o1 b2 o2: shows rs1 r -> shows rs2 r -> rs1 Asm.PC = Vptr b1 o1 -> rs2 Asm.PC = Vptr b2 o2 ->
  code_at ge b1 (Ptrofs.unsigned o1) -> code_at ge b2 (Ptrofs.unsigned o2) -> rs1 Asm.PC = rs2 Asm.PC.
Proof.
  intros A B P1 P2 C1 C2. rewrite P1, P2. apply (same_pc base _ APART); auto. rewrite <- P1, <- P2. exact (shows_same _ _ _ A B Asm.PC).
Qed.

(** Being at a call that leaves the program depends on [PC] only. *)
Lemma at_ext_same s1 s2 q: Smallstep.at_external L s2 q -> c_live s1 = true -> c_regs s1 Asm.PC = c_regs s2 Asm.PC ->
  Smallstep.at_external L s1 (c_regs s1, c_mem s1) /\ q = (c_regs s2, c_mem s2).
Proof.
  destruct s1 as [n1 [rs1 m1 l1]], s2 as [n2 [rs2 m2 l2]]. unfold c_live, c_regs, c_mem. cbn [snd asm_mem]. intros AT -> E. inv AT.
  split; [|reflexivity]. econstructor. rewrite E. eassumption.
Qed.

Lemma lib_ret_same sg v1 v2 rs1 rs2: regs_same base rs1 rs2 -> same base v1 v2 -> regs_same base (asm_lib_ret sg v1 rs1) (asm_lib_ret sg v2 rs2).
Proof.
  intros R V. unfold asm_lib_ret, asm_ret. apply rs_set; [|apply R]. apply rs_set; [|apply rs_saved; assumption]. apply rs_pair; [exact V|]. do 2 apply rs_saved. exact R.
Qed.

Theorem move_same pm s1 t1 s1' s2 t2 s2':
  fst s1 = fst s2 -> regs_same base (c_regs s1) (c_regs s2) -> alike pm (c_mem s1) (c_mem s2) -> layout base (c_mem s2') ->
  move s1 t1 s1' -> move s2 t2 s2' ->
  (exists t s, move s1 t s /\ same_trace t t2) /\
  (same_trace t1 t2 -> regs_same base (c_regs s1') (c_regs s2') /\ exists pm', alike pm' (c_mem s1') (c_mem s2')).
Proof.
  intros NB R A LA M1 M2.
  destruct (move_code _ _ _ M1) as (L1 & b1 & o1 & P1 & C1). destruct (move_code _ _ _ M2) as (L2 & b2 & o2 & P2 & C2).
  assert (E: c_regs s1 Asm.PC = c_regs s2 Asm.PC) by (rewrite P1, P2; apply (same_pc base _ APART); auto; rewrite <- P1, <- P2; apply R).
  pose proof (Asm.semantics_determinate asm se) as D. pose proof M1 as M0.
  destruct M1 as [S1|q1 r1 A1 N1 E1 F1]; destruct M2 as [S2|q2 r2 A2 N2 E2 F2].
  - destruct s1 as [n1 [rs1 m1 l1]], s2 as [n2 [rs2 m2 l2]], s1' as [n1' [rs1' m1' l1']], s2' as [n2' [rs2' m2' l2']].
    unfold c_live, c_regs, c_mem in *. cbn [fst snd asm_mem] in *. subst n1 l1 l2. destruct S1 as [S1 ->]. destruct S2 as [S2 ->].
    destruct (step_same base ge APART RESP n2 pm _ _ _ _ _ _ _ _ _ _ _ _ R A LA S1 S2) as [(t & rs & m & l & S3 & T) X].
    split; [|exact X]. exists t, (n2, Asm.State rs m l). split; [apply move_prog; split; [exact S3 | reflexivity] | exact T].
  - exfalso. destruct (at_ext_same s1 s2 _ A2 L1 E) as [AX _]. eapply (sd_at_external_nostep D); eauto.
  - exfalso. destruct (at_ext_same s2 s1 _ A1 L2 (eq_sym E)) as [AX _]. eapply (sd_at_external_nostep D); eauto.
  - destruct s1 as [n1 [rs1 m1 l1]], s2 as [n2 [rs2 m2 l2]], s1' as [n1' [rs1' m1' l1']], s2' as [n2' [rs2' m2' l2']].
    unfold c_live, c_regs, c_mem in *. cbn [fst snd asm_mem] in *. subst n1 l1 l2.
    pose proof A1 as A1'. pose proof A2 as A2'. inv A1. inv A2. inversion E1 as [bf idf nf sgf rsx mx tx res m' FS LI PC CX]; subst. inversion E2 as [bf' idf' nf' sgf' rsx mx tx res' m'' FS' LI' PC' CX']; subst.
    rewrite PC, PC' in E. injection E as <-. pose proof (Genv.find_symbol_injective se _ _ FS FS') as <-. rewrite LI in LI'. injection LI' as <- <-.
    pose proof (asm_args_same base _ _ _ _ _ R A sgf) as AS.
    destruct F1 as [F1 ->]. destruct F2 as [F2 ->]. inversion F1; subst. inversion F2; subst.
    destruct (RLIB _ _ _ LI _ _ _ _ _ _ _ _ _ _ _ AS A CX CX' LA) as [(t & r & m & CY & T) X]. split.
    + exists t, (n2, Asm.State (asm_lib_ret sgf r rs1) m l1'). split; [|exact T]. eapply move_lib with (r := (asm_lib_ret sgf r rs1, m)); [exact A1' | exact N1 | econstructor; eauto|].
      split; [|reflexivity]. econstructor; [eapply external_call_support; exact CY|].
      match goal with I: Asm.inner_sp n2 (asm_lib_ret sgf res rs1 _) = _ |- _ => rewrite asm_lib_ret_sp in I |- *; exact I end.
    + intros T'. destruct (X T') as (V & Y). split; [apply lib_ret_same; assumption | exact Y].
Qed.

(** ** Bits for all the readings of a step *)

(** An unknown byte. *)
Lemma byte_once mv y1 y2: byte_ok base mv y1 -> byte_ok base mv y2 -> (forall y, byte_ok base mv y) \/ y1 = y2.
Proof.
  destruct mv as [|b|v q n]; cbn [byte_ok]; [auto | intros; right; congruence |]. intros [->|A]; [left; auto|]. intros [->|B]; [left; auto|]. right. congruence.
Qed.

Lemma byte_mod mv y: byte_ok base mv y -> byte_ok base mv (y mod 256).
Proof.
  destruct mv as [|b|v q n]; cbn [byte_ok]; [auto | |].
  - intros ->. apply Z.mod_small. apply Byte.unsigned_range.
  - intros [->|A]; [auto|]. right. rewrite A. apply Zmod_mod.
Qed.

(** If the outcomes agree two by two, there are bits for all of them. *)
Lemma common_bits (P: cpu -> Prop) s0: P s0 ->
  (forall s1 s2, P s1 -> P s2 -> regs_same base (c_regs s1) (c_regs s2) /\ exists pm, alike pm (c_mem s1) (c_mem s2)) ->
  exists r pm, bytes pm /\ forall s, P s -> shows (c_regs s) r /\ image base (c_mem s) pm.
Proof.
  intros P0 PAIR.
  assert (RG: forall p, exists z, forall s, P s -> enc (c_regs s p) z).
  { intros p. destruct (classic (exists s, P s /\ c_regs s p <> Vundef)) as [(s & PS & N)|N].
    - destruct (enc_some base (c_regs s p)) as (z & E). exists z. intros s' PS'. destruct (proj1 (PAIR s s' PS PS') p) as (z' & E1 & E2).
      rewrite (enc_det _ _ _ _ N E E1). exact E2.
    - exists 0. intros s PS. destruct (Val.eq (c_regs s p) Vundef) as [->|X]; [exact I|]. exfalso. apply N. eauto. }
  assert (BY: forall z, exists y, 0 <= y < 256 /\ forall s b o mv, P s -> Mem.loadbytes (c_mem s) b o 1 = Some (mv :: nil) -> base b + o = z -> byte_ok base mv y).
  { intros z. destruct (classic (exists s b o mv, P s /\ Mem.loadbytes (c_mem s) b o 1 = Some (mv :: nil) /\ base b + o = z /\ ~ (forall y, byte_ok base mv y))) as [(s & b & o & mv & PS & LB & EZ & N)|N].
    - destruct (PAIR s s PS PS) as (_ & pm0 & A0). pose proof (al_1 _ _ _ _ A0 _ _ _ LB) as B0. rewrite EZ in B0.
      exists (pm0 z mod 256). split; [apply Z.mod_pos_bound; lia|]. intros s' b' o' mv' PS' LB' EZ'. apply byte_mod.
      destruct (PAIR s s' PS PS') as (_ & pm1 & A1). pose proof (al_1 _ _ _ _ A1 _ _ _ LB) as B1. pose proof (al_2 _ _ _ _ A1 _ _ _ LB') as B2. rewrite EZ in B1. rewrite EZ' in B2.
      destruct (byte_once _ _ _ B0 B1) as [F|EQ]; [contradiction | rewrite EQ; exact B2].
    - exists 0. split; [lia|]. intros s b o mv PS LB EZ. apply NNPP. intros X. apply N. exists s, b, o, mv. repeat split; auto. }
  destruct (choice _ RG) as (r & HR). destruct (choice _ BY) as (pm & HP). exists r, pm. split; [intros z; exact (proj1 (HP z))|].
  intros s PS. split; [intros p; exact (HR p s PS)|]. intros b o mv LB. exact (proj2 (HP _) s b o mv PS LB eq_refl).
Qed.

(** What every reading of the bits before the step makes of the ones
    after it. *)
Definition agreed (r: bits) (pm: Z -> Z) (s: cpu) (t: trace) (r': bits) (pm': Z -> Z) : Prop :=
  forall s1 t1 s1', reads r pm s s1 -> move s1 t1 s1' -> same_trace t1 t -> shows (c_regs s1') r' /\ image base (c_mem s1') pm'.

Theorem bits_after r pm s t s': shows (c_regs s) r -> image base (c_mem s) pm -> layout base (c_mem s) -> layout base (c_mem s') -> move s t s' ->
  exists r' pm', bytes pm' /\ shows (c_regs s') r' /\ image base (c_mem s') pm' /\ agreed r pm s t r' pm'.
Proof.
  intros SH IM LA LA' M.
  set (P := fun s1' => exists s1 t1, reads r pm s s1 /\ move s1 t1 s1' /\ same_trace t1 t).
  assert (P0: P s') by (exists s, t; split; [constructor; auto using shaped_refl | split; [exact M | apply same_trace_refl]]).
  assert (AL: forall s1 s2, reads r pm s s1 -> reads r pm s s2 -> alike pm (c_mem s1) (c_mem s2)).
  { intros s1 s2 R1 R2. constructor; [eapply shaped_trans; [exact (rd_shape _ _ _ _ R1) | apply shaped_sym; exact (rd_shape _ _ _ _ R2)] | | exact (rd_image _ _ _ _ R1) | exact (rd_image _ _ _ _ R2)].
    eapply shaped_layout; [apply shaped_sym; exact (rd_shape _ _ _ _ R1) | exact LA]. }
  assert (R0: reads r pm s s) by (constructor; auto using shaped_refl).
  destruct (common_bits P s' P0) as (r' & pm' & BY & ALL).
  { intros s1' s2' (s1 & t1 & R1 & M1 & T1) (s2 & t2 & R2 & M2 & T2).
    assert (LY: layout base (c_mem s2')).
    { destruct (move_same pm s2 t2 s2' s t s') as [_ X]; [exact (rd_nb _ _ _ _ R2) | exact (shows_same _ _ _ (rd_regs _ _ _ _ R2) SH) | exact (AL _ _ R2 R0) | exact LA' | exact M2 | exact M|].
      destruct (X T2) as (_ & pm2 & A2). exact (al_layout _ _ _ _ A2). }
    destruct (move_same pm s1 t1 s1' s2 t2 s2') as [_ X]; [rewrite (rd_nb _ _ _ _ R1); symmetry; exact (rd_nb _ _ _ _ R2) | exact (shows_same _ _ _ (rd_regs _ _ _ _ R1) (rd_regs _ _ _ _ R2)) | exact (AL _ _ R1 R2) | exact LY | exact M1 | exact M2|].
    apply X. eapply same_trace_trans; [exact T1 | apply same_trace_sym; exact T2]. }
  exists r', pm'. split; [exact BY|]. split; [exact (proj1 (ALL _ P0))|]. split; [exact (proj2 (ALL _ P0))|].
  intros s1 t1 s1' R1 M1 T1. apply ALL. exists s1, t1. auto.
Qed.

End CPU.
