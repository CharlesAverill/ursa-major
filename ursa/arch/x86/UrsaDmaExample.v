(** * Ursa Major: one program next to the DMA engine

    [UrsaDmaDriver.dma_any_strategy] is about any program that meets its
    hypotheses.  Here is one, to show that a program can meet them all
    ([copies]):
<<
    char src[16] = {1, 2, ..., 16}, dst[16];
    int main() { char *p = copy_next(src, dst, 16); return p[3]; }
>>
    With an external call that copies it always ends, without an event, and
    returns 4 ([copies_ends]).  So with the driver and the engine it does
    nothing else, with every strategy ([copies_any_strategy]).  It uses the
    word that the engine gives it as a pointer.

    The names of the accessor functions are parameters, so this is for any
    names that are all different ([names]). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Memdata Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Conventions Conventions1 Conventions2 PregClass Machregs.
Require Import HWStub RTLtoKIRproof UrsaFlat UrsaLayout UrsaDecode UrsaKAsm UrsaKAsmProof UrsaClose UrsaCloseCC UrsaCloseInit UrsaAdapterData.
Require Import ClosedSmallstep ClosedBehaviors UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaDma UrsaDmaCopy UrsaDmaDriver.
Require UrsaLayer2 UrsaTheorem.
Require Import Asm.
From Stdlib Require Import Classical.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope asm.

(** ** Programs that end *)

Section ENDS.

Variable S: Closed.semantics.
Variable v: int.

(** From [s] each run ends without an event, with the result [v]. *)
Inductive ends : Closed.state S -> Prop :=
  | ends_now s: Closed.final_state S s v -> (forall i, Closed.final_state S s i -> i = v) ->
      (forall t s', ~ Closed.step S (Closed.globalenv S) s t s') -> ends s
  | ends_later s: (forall i, ~ Closed.final_state S s i) -> (exists t s', Closed.step S (Closed.globalenv S) s t s') ->
      (forall t s', Closed.step S (Closed.globalenv S) s t s' -> t = E0) -> (forall t s', Closed.step S (Closed.globalenv S) s t s' -> ends s') -> ends s.

Lemma ends_next s: (forall i, ~ Closed.final_state S s i) -> (exists t s', Closed.step S (Closed.globalenv S) s t s') ->
  (forall t s', Closed.step S (Closed.globalenv S) s t s' -> t = E0 /\ ends s') -> ends s.
Proof. intros A B C. apply ends_later; auto; intros t s' X; apply (C t s' X). Qed.

Lemma ends_behaves s: ends s -> forall beh, state_behaves S s beh -> beh = Terminates E0 v.
Proof.
  induction 1 as [s F U NS|s NF (t0 & s0 & S0) Z _ IH]; intros beh B.
  - destruct B as [t s' r R F'|t s' R FS|T FR|t s' R NS' NF'].
    + inv R; [rewrite (U _ F'); reflexivity | destruct (NS _ _ H)].
    + exfalso. inv R; [inv FS; exact (NS _ _ H) | exact (NS _ _ H)].
    + exfalso. inv FR. match goal with R: star _ _ _ _ _ |- _ => inv R end; [congruence | eapply NS; eassumption].
    + exfalso. inv R; [exact (NF' _ F) | exact (NS _ _ H)].
  - destruct B as [t s' r R F'|t s' R FS|T FR|t s' R NS' NF'].
    + inv R; [destruct (NF _ F')|]. pose proof (Z _ _ H) as ->; pose proof (IH _ _ H) as IH'. apply IH'. eapply state_terminates; eassumption.
    + inv R; [inv FS; pose proof (IH _ _ H) as IH'; apply (IH' (Diverges E0)); eapply state_diverges; [apply star_refl | assumption]|].
      pose proof (Z _ _ H) as ->; pose proof (IH _ _ H) as IH'. apply IH'. eapply state_diverges; eassumption.
    + inv FR. match goal with R: star _ _ _ _ _ |- _ => inv R end; [congruence|]. match goal with X: Closed.step _ _ _ _ _ |- _ => pose proof (Z _ _ X) as ->; pose proof (IH _ _ X) as IH' end.
      apply (IH' (Reacts _)). apply state_reacts. econstructor; eassumption.
    + inv R; [destruct (NS' _ _ S0)|]. pose proof (Z _ _ H) as ->; pose proof (IH _ _ H) as IH'. apply IH'. eapply state_goes_wrong; eassumption.
Qed.

End ENDS.

(** ** The program *)

Section EXAMPLE.

Variables main_id src_id dst_id copy_id: ident.
Definition kinds : list mmio_kind := [MK_i32; MK_i64; MK_f32; MK_f64].
Definition names : list ident := [main_id; src_id; dst_id; copy_id] ++ List.map mmio_read_ident kinds ++ List.map mmio_write_ident kinds.
Hypothesis NAMES: list_norepet names.
Hypothesis W64: Archi.win64 = false.

Definition main_code : code :=
  [ Pallocframe 16 (Ptrofs.repr 8) (Ptrofs.repr 0);
    Pmov_rs RDI src_id; Pmov_rs RSI dst_id; Pmovq_ri RDX (Int64.repr 16);
    Pcall_s copy_id copy_sig;
    Pmovzb_rm RAX (Addrmode (Some RAX) None (inl 3));
    Pfreeframe 16 (Ptrofs.repr 8) (Ptrofs.repr 0);
    Pret ].
Definition main_fn : function := mkfunction main_sg main_code.

Definition numbers : list Z := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16].
Definition var (l: list init_data) (ro: bool) : globdef fundef unit := Gvar {| gvar_info := tt; gvar_init := l; gvar_readonly := ro; gvar_volatile := false |}.
Definition ext (s: String.string) (sg: signature) : globdef fundef unit := Gfun (External (EF_external s sg)).

Definition copies : Asm.program := {|
  prog_defs := [ (main_id, Gfun (Internal main_fn)); (src_id, var (List.map (fun z => Init_int8 (Int.repr z)) numbers) true); (dst_id, var [Init_space 16] false);
                 (copy_id, ext "copy_next" copy_sig); (mmio_write_ident MK_i64, ext "mmio_write" (mmio_write_sig MK_i64)); (mmio_read_ident MK_i64, ext "mmio_read" (mmio_read_sig MK_i64)) ];
  prog_public := [main_id]; prog_main := main_id |}.
(** There is no library. *)
Definition no_lib : ident -> option (String.string * signature) := fun _ => None.

Notation p := copies.
Let sk := erase_program p.
Let se := Genv.symboltbl sk.
Notation ge := (Genv.globalenv se p).
Notation src := (source copy_id no_lib p).
Notation L := (Asm.semantics p se).

Lemma names_ne : forall i j a b, nth_error names i = Some a -> nth_error names j = Some b -> i <> j -> a <> b.
Proof.
  clear W64. revert NAMES. generalize names. induction 1 as [|x l N _ IH]; intros i j a b A B NE; [destruct i; discriminate A|].
  destruct i as [|i], j as [|j]; cbn in A, B; [congruence | | |].
  - injection A as <-. intros ->. apply N. exact (nth_error_In _ _ B).
  - injection B as <-. intros ->. apply N. exact (nth_error_In _ _ A).
  - eapply IH; [exact A | exact B | congruence].
Qed.

Lemma defs_norepet: list_norepet (prog_defs_names p).
Proof.
  unfold prog_defs_names, p. cbn [List.map prog_defs fst].
  repeat (constructor; [intros IN; cbn [In] in IN; repeat (destruct IN as [IN|IN]; [revert IN; match goal with |- ?b = ?a -> False =>
    let rec at_ x l n := lazymatch l with x :: _ => constr:(n) | _ :: ?l => at_ x l (Datatypes.S n) end in
    let l := eval cbn in names in let i := at_ b l 0%nat in let j := at_ a l 0%nat in exact (names_ne i j b a eq_refl eq_refl ltac:(discriminate)) end|]); exact IN|]).
  constructor.
Qed.

Lemma defined id g: In (id, g) (prog_defs p) -> (prog_defmap p) ! id = Some g.
Proof. apply prog_defmap_norepet, defs_norepet. Qed.

(** The hypothesis on what the program declares. *)
Theorem copies_drives: drives copy_id p no_lib.
Proof.
  assert (R: forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2).
  { intros k1 k2 E. destruct k1, k2; try reflexivity; exfalso; revert E;
      [exact (names_ne 4 5 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 4 6 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 4 7 _ _ eq_refl eq_refl ltac:(discriminate))
      |exact (names_ne 5 4 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 5 6 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 5 7 _ _ eq_refl eq_refl ltac:(discriminate))
      |exact (names_ne 6 4 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 6 5 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 6 7 _ _ eq_refl eq_refl ltac:(discriminate))
      |exact (names_ne 7 4 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 7 5 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 7 6 _ _ eq_refl eq_refl ltac:(discriminate))]. }
  assert (W: forall k, mmio_write_ident k = mmio_write_ident MK_i64 -> k = MK_i64).
  { intros k E. destruct k; try reflexivity; exfalso; revert E;
      [exact (names_ne 8 9 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 10 9 _ _ eq_refl eq_refl ltac:(discriminate))|exact (names_ne 11 9 _ _ eq_refl eq_refl ltac:(discriminate))]. }
  set (kn := fun k => match k with MK_i32 => 0 | MK_i64 => 1 | MK_f32 => 2 | MK_f64 => 3 end%nat).
  assert (NR: forall k, nth_error names (4 + kn k) = Some (mmio_read_ident k)) by (intros []; reflexivity).
  assert (NW: forall k, nth_error names (8 + kn k) = Some (mmio_write_ident k)) by (intros []; reflexivity).
  constructor; auto.
  - exact (ex_intro _ "copy_next"%string (ex_intro _ copy_sig (defined _ (ext "copy_next" copy_sig) ltac:(cbn; auto 12)))).
  - exact (ex_intro _ "mmio_write"%string (ex_intro _ (mmio_write_sig MK_i64) (defined _ (ext "mmio_write" (mmio_write_sig MK_i64)) ltac:(cbn; auto 12)))).
  - exact (ex_intro _ "mmio_read"%string (ex_intro _ (mmio_read_sig MK_i64) (defined _ (ext "mmio_read" (mmio_read_sig MK_i64)) ltac:(cbn; auto 12)))).
  - intros k1 k2. eapply names_ne; [apply NR | apply NW |]. destruct k1, k2; discriminate.
  - intros k. split; (eapply (names_ne 3); [reflexivity | first [apply NR | apply NW] | destruct k; discriminate]).
Qed.

(** ** It ends *)

Lemma placed_at id g: In (id, g) (prog_defs p) -> exists b, Genv.find_symbol se id = Some b /\ Genv.find_info se b = Some (erase_globdef g) /\ Genv.find_def ge b = Some g.
Proof.
  intros IN. apply defined in IN. destruct (proj1 (Genv.find_info_symbol sk id (erase_globdef g))) as (b & S & F); [unfold sk; rewrite erase_program_defmap, IN; reflexivity|].
  change (Genv.find_symbol se id = Some b) in S. exists b. split; [exact S|]. split; [exact F|]. rewrite Genv.find_def_spec, (Genv.find_invert_symbol _ _ S). exact IN.
Qed.

Lemma next_ofs k: 0 <= k < 100 -> Ptrofs.add (Ptrofs.repr k) Ptrofs.one = Ptrofs.repr (k + 1).
Proof. intros R. unfold Ptrofs.add, Ptrofs.one. rewrite !Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; change Ptrofs.modulus with (2 ^ 64); lia). reflexivity. Qed.

(** A load is about the bytes. *)
Lemma load_bytes m1 m2 ch b1 b2 o: Mem.loadbytes m1 b1 o (size_chunk ch) = Mem.loadbytes m2 b2 o (size_chunk ch) -> Mem.load ch m1 b1 o = Mem.load ch m2 b2 o.
Proof.
  intros E. destruct (Mem.load ch m1 b1 o) as [v|] eqn:L1.
  - destruct (Mem.load_loadbytes _ _ _ _ _ L1) as (l & B & ->). rewrite E in B. symmetry. apply Mem.loadbytes_load; [exact B|]. exact (proj2 (Mem.load_valid_access _ _ _ _ _ L1)).
  - destruct (Mem.load ch m2 b2 o) as [v|] eqn:L2; [|reflexivity]. destruct (Mem.load_loadbytes _ _ _ _ _ L2) as (l & B & ->). rewrite <- E in B.
    rewrite (Mem.loadbytes_load _ _ _ _ _ B (proj2 (Mem.load_valid_access _ _ _ _ _ L2))) in L1. discriminate.
Qed.

Lemma app_inv_head_length {A} (l1: list A): forall l2 r1 r2, l1 ++ r1 = l2 ++ r2 -> length l1 = length l2 -> l1 = l2 /\ r1 = r2.
Proof. induction l1 as [|a l1 IH]; intros [|b l2] r1 r2 E N; try discriminate N; [auto|]. injection E as -> E. injection N as N. destruct (IH _ _ _ E N) as [-> ->]. auto. Qed.

Section RUN.

Variables bm bs bd bc: Values.block.
Hypothesis BM: Genv.find_symbol se main_id = Some bm.
Hypothesis BS: Genv.find_symbol se src_id = Some bs.
Hypothesis BD: Genv.find_symbol se dst_id = Some bd.
Hypothesis BC: Genv.find_symbol se copy_id = Some bc.
Hypothesis FM: Genv.find_funct_ptr ge bm = Some (Internal main_fn).
Hypothesis FC: Genv.find_funct_ptr ge bc = Some (External (EF_external "copy_next" copy_sig)).
Notation ends := (ends src (Int.repr 4)).

Lemma same_ptr b o b' o': Vptr b o = Vptr b' o' -> b' = b /\ o' = o.
Proof. intros E. split; congruence. Qed.

Lemma steps s t s': Closed.step src (Closed.globalenv src) s t s' -> cstep (Asm.semantics p) (source_env copy_id no_lib) se tt s t s'.
Proof. exact (fun X => X). Qed.

(** An instruction of [main]. *)
Lemma main_step nb k rs m i rs' m' lv: rs PC = Vptr bm (Ptrofs.repr k) -> 0 <= k <= 7 -> find_instr k main_code = Some i ->
  exec_instr nb ge main_fn i rs m = Next' rs' m' lv -> ends (nb, State rs' m' lv) -> ends (nb, State rs m true).
Proof.
  intros P R FI EX E. assert (DA: forall x, Genv.find_funct_ptr ge bm = Some x -> x = Internal main_fn) by (rewrite FM; congruence).
  assert (U: Ptrofs.unsigned (Ptrofs.repr k) = k) by (apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; change Ptrofs.modulus with (2 ^ 64); lia).
  apply ends_next.
  - intros r (x & _ & F). inv F.
  - exists E0, (nb, State rs' m' lv). apply cstep_prog. split; [|reflexivity]. eapply exec_step_internal; [exact P | exact FM | rewrite U; exact FI | exact EX].
  - intros t [nb' x'] X. apply steps in X. inversion X as [s0 t0 s1 ST|s0 q t0 r s1 AT _ _]; subst.
    + destruct ST as [ST ->]. inversion ST as [b1 o1 f1 i1 ? ? ? ? ? P1 F1 I1 E1|b1 o1 f1 ef1 a1 r1 ? ? v1 ? v2 ? ? P1 F1 I1|b1 ef1 a1 r1 ? ? ? ? ? ? P1 F1]; subst;
        rewrite P in P1; apply same_ptr in P1; destruct P1 as [-> E0']; try subst o1; apply DA in F1; try discriminate F1; injection F1 as ->; rewrite U in I1; cbn [fn_code main_fn] in I1; rewrite FI in I1; injection I1 as I1; subst.
      * pose proof (eq_trans (eq_sym EX) E1) as E2. injection E2 as <- <- <-. auto.
      * discriminate EX.
    + exfalso. inversion AT as [rs2 m2 id sg F]; subst. rewrite P in F. unfold Genv.find_funct in F. destruct (Ptrofs.eq_dec _ _); [rewrite FM in F|]; discriminate F.
Qed.

(** The memory at the start, and with the frame. *)
Variables (m0 m1: mem) (sp0: Values.block).
Hypothesis M0: Genv.init_mem sk = Some m0.
Hypothesis A0: Mem.alloc m0 0 0 = (m1, sp0).

Lemma var_block id l ro: In (id, var l ro) (prog_defs p) -> forall b, Genv.find_symbol se id = Some b -> Mem.valid_block m0 b /\
  Mem.range_perm m0 b 0 (init_data_list_size l) Cur (if ro then Readable else Writable) /\ Genv.load_store_init_data se m0 b 0 l.
Proof.
  intros IN b FS. destruct (placed_at _ _ IN) as (b' & FS' & FI & _). assert (b' = b) by congruence. subst b'. split; [exact (Genv.find_symbol_not_fresh _ _ M0 FS)|].
  destruct (Genv.init_mem_characterization sk b (proj2 (Genv.find_var_info_iff _ _ _) FI) M0) as (RP & _ & LS & _). split; [exact RP | exact (LS eq_refl)].
Qed.

Lemma run_ends: ends (Mem.support m1, State (init_regs bm sp0) m1 true).
Proof.
  destruct (var_block src_id _ true ltac:(cbn; auto) bs BS) as (VS & PS & LS). destruct (var_block dst_id _ false ltac:(cbn; auto) bd BD) as (VD & PD & _).
  change (init_data_list_size _) with 16 in PS, PD. destruct LS as (_ & _ & _ & LS & _).
  assert (NSD: bs <> bd). { intros E. rewrite E in BS. exact (names_ne 1 2 _ _ eq_refl eq_refl ltac:(discriminate) (Genv.find_symbol_injective se _ _ BS BD)). }
  pose proof (framed_alloc _ _ _ _ A0) as F0. destruct (Mem.alloc m1 0 16) as [m2 sp] eqn:A1. pose proof (framed_alloc _ _ _ _ A1) as F1.
  assert (V1: forall b, Mem.valid_block m0 b -> Mem.valid_block m1 b /\ b <> sp0 /\ b <> sp).
  { intros b V. pose proof (Mem.valid_block_alloc _ _ _ _ _ A0 _ V) as V'. split; [exact V'|]. split; intros ->; [exact (Mem.fresh_block_alloc _ _ _ _ _ A0 V) | exact (Mem.fresh_block_alloc _ _ _ _ _ A1 V')]. }
  destruct (V1 _ VS) as (_ & S1 & S2). destruct (V1 _ VD) as (_ & D1 & D2).
  assert (FS: forall m o v, framed m1 sp 16 m -> o = 0 \/ o = 8 -> exists m', Mem.store Mptr m sp o v = Some m').
  { intros m o v F O. assert (VA: Mem.valid_access m Mptr sp o Writable).
    { split; [|change (align_chunk Mptr) with 8; destruct O as [->| ->]; [apply Z.divide_0_r | exists 1; reflexivity]].
      intros x X. change (size_chunk Mptr) with 8 in X. eapply Mem.perm_implies; [apply (fr_free _ _ _ _ F); lia | constructor]. }
    destruct (Mem.valid_access_store m Mptr sp o v VA) as (m' & ST). eauto. }
  destruct (FS m2 0 (Vptr sp0 Ptrofs.zero) F1 (or_introl eq_refl)) as (m3 & T3). pose proof (framed_store _ _ _ _ _ _ _ _ F1 T3) as F3.
  destruct (FS m3 8 Vnullptr F3 (or_intror eq_refl)) as (m4 & T4). pose proof (framed_store _ _ _ _ _ _ _ _ F3 T4) as F4.
  assert (K0: Mem.load Mptr m4 sp 0 = Some (Vptr sp0 Ptrofs.zero)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ T4) by (right; left; change (size_chunk Mptr) with 8; lia); exact (Mem.load_store_same _ _ _ _ _ _ T3)).
  assert (K8: Mem.load Mptr m4 sp 8 = Some Vnullptr) by exact (Mem.load_store_same _ _ _ _ _ _ T4).
  assert (OLD: forall b o n, b <> sp0 -> b <> sp -> Mem.loadbytes m4 b o n = Mem.loadbytes m0 b o n) by (intros; rewrite (framed_loadbytes _ _ _ _ _ _ _ F4), (framed_loadbytes _ _ _ _ _ _ _ F0) by assumption; reflexivity).
  assert (SY: forall id b, Genv.find_symbol se id = Some b -> Genv.symbol_address ge id Ptrofs.zero = Vptr b Ptrofs.zero) by (intros id b E; unfold Genv.symbol_address; change (Genv.find_symbol ge id) with (Genv.find_symbol se id); rewrite E; reflexivity).
  (* the frame, and the arguments *)
  eapply (main_step _ 0); [reflexivity | lia | reflexivity | |].
  { cbn [exec_instr]. rewrite A1. change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 0)) with (Vptr sp (Ptrofs.repr 0)). change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 8)) with (Vptr sp (Ptrofs.repr 8)).
    rewrite slot_store by (reflexivity || lia). change (init_regs bm sp0 RSP) with (Vptr sp0 Ptrofs.zero). rewrite T3, slot_store by (reflexivity || lia). change (init_regs bm sp0 RA) with Vnullptr. rewrite T4. reflexivity. }
  eapply (main_step _ 1); [cbn; f_equal; exact (next_ofs 0 ltac:(lia)) | lia | reflexivity | reflexivity |].
  eapply (main_step _ 2); [cbn; f_equal; rewrite (next_ofs 0) by lia; exact (next_ofs 1 ltac:(lia)) | lia | reflexivity | reflexivity |].
  eapply (main_step _ 3); [cbn; f_equal; rewrite (next_ofs 0), (next_ofs 1) by lia; exact (next_ofs 2 ltac:(lia)) | lia | reflexivity | reflexivity |].
  eapply (main_step _ 4); [cbn; f_equal; rewrite (next_ofs 0), (next_ofs 1), (next_ofs 2) by lia; exact (next_ofs 3 ltac:(lia)) | lia | reflexivity | reflexivity |].
  match goal with |- ends (_, State ?r _ _) => set (rs := r) end.
  assert (RP: rs PC = Vptr bc Ptrofs.zero) by exact (SY _ _ BC).
  assert (RR: rs RA = Vptr bm (Ptrofs.repr 5)) by reflexivity.
  assert (R1: rs RDI = Vptr bs Ptrofs.zero) by exact (SY _ _ BS). assert (R2: rs RSI = Vptr bd Ptrofs.zero) by exact (SY _ _ BD).
  assert (R3: rs RDX = Vlong (Int64.repr 16)) by reflexivity. assert (R4: rs RSP = Vptr sp Ptrofs.zero) by reflexivity.
  assert (AR: asm_args copy_sig rs m4 = [rs RDI; rs RSI; rs RDX]) by (unfold asm_args, loc_arguments; change Archi.ptr64 with true; rewrite W64; reflexivity).
  rewrite R1, R2, R3 in AR. clearbody rs. clear R1 R2 R3 SY.
  (* the call *)
  assert (DC: forall x, Genv.find_funct_ptr ge bc = Some x -> x = External (EF_external "copy_next" copy_sig)) by (rewrite FC; congruence).
  destruct (Mem.range_perm_loadbytes m0 bs 0 16 PS) as (vl & LV). assert (LV4: Mem.loadbytes m4 bs 0 16 = Some vl) by (rewrite OLD by assumption; exact LV).
  assert (PD4: Mem.range_perm m4 bd 0 16 Cur Writable) by (intros x X; apply (fr_perm _ _ _ _ F4); [exact D2|]; apply (fr_perm _ _ _ _ F0); [exact D1 | exact (PD x X)]).
  assert (NSP: ~ Mem.sup_In sp (Mem.support m1)) by exact (Mem.fresh_block_alloc _ _ _ _ _ A1).
  assert (IS: inner_sp (Mem.support m1) (Vptr sp Ptrofs.zero) = Some true) by (cbn [inner_sp]; destruct (Mem.sup_dec sp (Mem.support m1)); [contradiction | reflexivity]).
  assert (AT: Smallstep.at_external L (Mem.support m1, State rs m4 true) (rs, m4)).
  { apply (at_external_intro ge rs m4 "copy_next" copy_sig). rewrite RP. unfold Genv.find_funct. destruct (Ptrofs.eq_dec _ _); [exact FC | congruence]. }
  apply ends_next.
  { intros r (x & _ & F). inv F. }
  { destruct (copy_next_total copy_id se bc rs m4 bs Ptrofs.zero bd Ptrofs.zero (Int64.repr 16) vl BC RP AR) as (r & CN); [change (rs preg_ra) with (rs RA); rewrite RR; reflexivity | reflexivity | exact LV4 | exact PD4 | left; exact NSD|].
    destruct r as [rs' m']. exists E0. eexists (_, State rs' m' true). eapply cstep_env; [exact AT | right; exact CN|]. inversion CN; subst. split; [|reflexivity]. econstructor.
    - match goal with O: only_frames ?m _, S: Mem.storebytes _ _ _ _ = Some ?m |- _ => rewrite <- (Mem.support_storebytes _ _ _ _ _ S); exact (of_support _ _ O) end.
    - match goal with E: rs' preg_sp = _ |- _ => change (rs' SP) with (rs' preg_sp); rewrite E; change (rs preg_sp) with (rs RSP); rewrite R4; exact IS end. }
  intros t s' ST. apply steps in ST. inversion ST as [s1 t1 s2 X|s1 q t1 r s2 AT' EN AF]; subst.
  { exfalso. destruct s' as [nb' x']. destruct X as [X _]. inversion X; subst; match goal with P: rs PC = _ |- _ => rewrite RP in P; apply same_ptr in P; destruct P as [-> _] end; match goal with F: Genv.find_funct_ptr _ _ = _ |- _ => apply DC in F; try discriminate F; injection F as -> end. contradiction. }
  inversion AT'; subst. destruct EN as [EN|CN]; [inversion EN; discriminate|].
  inversion CN as [b rs1 mx bs1 os bd1 od n vl1 m5 rs' m' FS1 P1 AR1 _ _ LB _ _ SB OF PC' AX SP' _]; subst. rewrite AR in AR1. injection AR1 as <- <- <- <- <-. change (Int64.unsigned (Int64.repr 16)) with 16 in LB. change (Ptrofs.unsigned Ptrofs.zero) with 0 in LB, SB.
  rewrite LV4 in LB. injection LB as <-. split; [reflexivity|]. destruct s' as [nb2 s2]. destruct AF as [AF ->]. inversion AF as [? ? ? ? lv SI IS2]; subst.
  change (rs preg_sp) with (rs RSP) in SP'. change (rs' preg_sp) with (rs' RSP) in SP'. change (rs preg_ra) with (rs RA) in PC'. rewrite R4 in SP'. rewrite RR in PC'.
  change (rs' SP) with (rs' RSP) in IS2. rewrite SP', IS in IS2. injection IS2 as <-. change (rs' (result_reg copy_sig)) with (rs' RAX) in AX.
  assert (V5: forall b, Mem.valid_block m4 b -> Mem.valid_block m5 b) by (intros x; exact (Mem.storebytes_valid_block_1 _ _ _ _ _ SB x)).
  assert (VP: Mem.valid_block m5 sp) by (apply V5; eapply Mem.perm_valid_block; apply (fr_free _ _ _ _ F4 0); lia).
  assert (VQ: Mem.valid_block m5 bd) by (apply V5; eapply Mem.perm_valid_block; apply (PD4 0); lia).
  (* the byte *)
  assert (LD: Mem.load Mint8unsigned m' bd 3 = Some (Vint (Int.repr 4))).
  { rewrite (load_bytes m' m0 Mint8unsigned bd bs 3); [exact LS|]. rewrite (of_bytes _ _ OF) by exact VQ. pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ SB) as L5.
    rewrite (Mem.loadbytes_length _ _ _ _ _ LV) in L5. change (Z.of_nat (Z.to_nat 16)) with (3 + (1 + 12)) in L5. change 16 with (3 + (1 + 12)) in LV.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ L5) as (a1 & a2 & A2 & A3 & EA); [lia | lia|]. destruct (Mem.loadbytes_split _ _ _ _ _ _ A3) as (a3 & a4 & A4 & _ & EB); [lia | lia|].
    destruct (Mem.loadbytes_split _ _ _ _ _ _ LV) as (c1 & c2 & C2 & C3 & EC); [lia | lia|]. destruct (Mem.loadbytes_split _ _ _ _ _ _ C3) as (c3 & c4 & C4 & _ & ED); [lia | lia|].
    change (size_chunk Mint8unsigned) with 1. cbn [Z.add] in A4, C4. change (0 + 3) with 3 in *. rewrite A4, C4. f_equal.
    pose proof (Mem.loadbytes_length _ _ _ _ _ A2) as N1. pose proof (Mem.loadbytes_length _ _ _ _ _ C2) as N2. pose proof (Mem.loadbytes_length _ _ _ _ _ A4) as N3. pose proof (Mem.loadbytes_length _ _ _ _ _ C4) as N4.
    subst a2 c2. rewrite EC in EA. destruct (app_inv_head_length _ _ _ _ EA) as [_ E2]; [congruence|]. destruct (app_inv_head_length _ _ _ _ E2) as [E3 _]; [congruence|]. symmetry. exact E3. }
  assert (KP: forall o, Mem.load Mptr m' sp o = Mem.load Mptr m4 sp o).
  { intros o. apply load_bytes. rewrite (of_bytes _ _ OF) by exact VP. apply (Mem.loadbytes_storebytes_other _ _ _ _ _ SB); [change (size_chunk Mptr) with 8; lia | left; auto]. }
  destruct (Mem.range_perm_free m' sp 0 16) as (m6 & FR).
  { intros x X. apply (of_perm _ _ OF); [exact VP|]. eapply Mem.perm_storebytes_1; [exact SB|]. exact (fr_free _ _ _ _ F4 x X). }
  eapply (main_step _ 5); [exact PC' | lia | reflexivity | |].
  { cbn [exec_instr]. unfold exec_load. replace (eval_addrmode ge _ rs') with (Vptr bd (Ptrofs.repr 3)) by (unfold eval_addrmode; change Archi.ptr64 with true; cbn [eval_addrmode64]; rewrite AX; reflexivity).
    change (Mem.loadv Mint8unsigned m' (Vptr bd (Ptrofs.repr 3))) with (Mem.load Mint8unsigned m' bd 3). rewrite LD. reflexivity. }
  eapply (main_step _ 6); [cbn; rewrite PC'; cbn; f_equal; exact (next_ofs 5 ltac:(lia)) | lia | reflexivity | |].
  { cbn [exec_instr]. match goal with |- context [Val.offset_ptr ?v _] => change v with (rs' RSP) end. rewrite SP'.
    change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 0)) with (Vptr sp (Ptrofs.repr 0)). change (Val.offset_ptr (Vptr sp Ptrofs.zero) (Ptrofs.repr 8)) with (Vptr sp (Ptrofs.repr 8)).
    rewrite !slot_load, !KP, K0, K8 by (reflexivity || lia). change (free' m' sp (Ptrofs.unsigned Ptrofs.zero) (Ptrofs.unsigned Ptrofs.zero + 16)) with (Mem.free m' sp 0 16). rewrite FR. reflexivity. }
  eapply (main_step _ 7); [cbn; rewrite PC'; cbn; f_equal; rewrite (next_ofs 5) by lia; exact (next_ofs 6 ltac:(lia)) | lia | reflexivity | |].
  { cbn [exec_instr]. match goal with |- context [inner_sp _ ?v] => change v with (Vptr sp0 Ptrofs.zero) end. cbn [inner_sp].
    destruct (Mem.sup_dec sp0 (Mem.support m1)) as [_|N]; [reflexivity | destruct N; exact (Mem.valid_new_block _ _ _ _ _ A0)]. }
  (* the end *)
  apply ends_now.
  - eexists. split; [|constructor]. split; reflexivity.
  - intros i (r & [_ E] & F). inv F. cbn in E. congruence.
  - intros t s' X. apply steps in X. inversion X as [s1 t1 s2 Y|s1 q t1 r s2 Y _ _]; subst; [destruct s' as [nb' x']; destruct Y as [Y _]|]; inversion Y.
Qed.

End RUN.

Lemma init_ok id v: In (id, Gvar v) (prog_defs sk) -> Genv.init_data_list_aligned 0 (gvar_init v) /\
  forall i o, In (Init_addrof i o) (gvar_init v) -> exists b, Genv.find_symbol (Genv.symboltbl sk) i = Some b.
Proof.
  intros IN. unfold sk, erase_program, copies in IN. cbn in IN.
  destruct IN as [IN|[IN|[IN|[IN|[IN|[IN|[]]]]]]]; try discriminate IN; injection IN as _ <-; (split; [cbn; repeat match goal with |- _ /\ _ => split end; try exact Logic.I; apply Z.divide_1_l|]);
    intros i o J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); destruct J.
Qed.

(** Every run of the source ends, and returns [src[3]]. *)
Theorem copies_ends beh: program_behaves src beh -> beh = Terminates E0 (Int.repr 4).
Proof.
  destruct (placed_at main_id _ ltac:(cbn; auto)) as (bm & BM & _ & DM). destruct (placed_at src_id _ ltac:(cbn; auto)) as (bs & BS & _). destruct (placed_at dst_id _ ltac:(cbn; auto)) as (bd & BD & _).
  destruct (placed_at copy_id _ ltac:(cbn; auto)) as (bc & BC & _ & DC).
  assert (FM: Genv.find_funct_ptr ge bm = Some (Internal main_fn)) by (unfold Genv.find_funct_ptr; rewrite DM; reflexivity).
  assert (FC: Genv.find_funct_ptr ge bc = Some (External (EF_external "copy_next" copy_sig))) by (unfold Genv.find_funct_ptr; rewrite DC; reflexivity).
  intros B. destruct B as [s beh [q [IQ IS]] B|NI].
  - apply (ends_behaves src (Int.repr 4) s); [|exact B]. inversion IQ as [m0 b m sp M0 SM A0]; subst. assert (E: Some b = Some bm) by (rewrite <- SM; exact BM). injection E as ->.
    destruct s as [nb s]. destruct IS as [IS ->]. inversion IS; subst. eapply run_ends; eassumption.
  - exfalso. destruct (Genv.init_mem_exists sk init_ok) as (m0 & M0).
    destruct (Mem.alloc m0 0 0) as [m sp] eqn:A0. apply (NI (Mem.support m, State (init_regs bm sp) m true)). exists (init_regs bm sp, m). split; [econstructor; [exact M0 | exact BM | exact A0]|]. split; [|reflexivity].
    econstructor; [|discriminate|discriminate]. change (init_regs bm sp PC) with (Vptr bm Ptrofs.zero). unfold Genv.find_funct. destruct (Ptrofs.eq_dec _ _); [exact FM | congruence].
Qed.

(** ** With the driver and the engine *)

Section BOARD.

Variables (me: int) (depth: nat) (burst: Z) (base: Values.block -> Z).
Let q := with_driver copy_id (Internal (driver_fn me)) p.
Let ge2 := Genv.globalenv se q.

Lemma functions b f: Genv.find_funct_ptr ge2 b = Some f ->
  (exists id, Genv.find_symbol se id = Some b) /\ (f = Internal main_fn \/ f = Internal (driver_fn me) \/ exists n sg, f = External (EF_external n sg)).
Proof.
  intros F. unfold Genv.find_funct_ptr in F. destruct (Genv.find_def ge2 b) as [[g|]|] eqn:E; try discriminate F. injection F as ->. unfold ge2 in E. rewrite Genv.find_def_spec in E.
  destruct (Genv.invert_symbol se b) as [id|] eqn:IV; [|discriminate E]. split; [exists id; exact (Genv.invert_find_symbol _ _ IV)|].
  apply in_prog_defmap in E. unfold q, with_driver in E. cbn [prog_defs] in E. apply in_map_iff in E. destruct E as ([i g] & E & IN).
  unfold put_driver in E. cbn [fst snd] in E. destruct (peq i copy_id).
  - injection E as _ E. destruct g; [injection E as <-; auto | discriminate E].
  - injection E as _ ->. cbn in IN. repeat (destruct IN as [IN|IN]; [inversion IN; subst; eauto|]). destruct IN.
Qed.

(** The external functions are only the accessors. *)
Lemma copies_used ef: used ge2 ef -> respects base se ef.
Proof.
  intros U. pose proof (fun b f F => proj2 (functions b f F)) as D.
  inversion U as [b f o ef' args res F I|b ef' F]; subst.
  - exfalso. assert (N: forall c, Forall (fun i => match i with Pbuiltin _ _ _ => False | _ => True end) c -> forall o, find_instr o c = Some (Pbuiltin ef args res) -> False).
    { induction 1 as [|i c H _ IH]; intros o' X; [discriminate X|]. cbn [find_instr] in X. destruct (zeq o' 0); [injection X as ->; exact H | exact (IH _ X)]. }
    destruct (D _ _ F) as [E|[E|(n & sg & E)]]; try discriminate E; injection E as ->; refine (N _ _ _ I); repeat constructor.
  - destruct (D _ _ F) as [E|[E|(n & sg & E)]]; try discriminate E. injection E as ->. apply respects_external.
Qed.

(** With every strategy: no event, and if the program has ended then it
    returned [src[3]]. *)
Theorem copies_any_strategy: code_apart base ge2 ->
  forall pi, let B := device_board (dma me depth burst) base q no_lib sk pi in
    forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h -> t = E0 /\ forall i, Closed.final_state B h i -> i = Int.repr 4.
Proof.
  intros APART pi B h0 t h I ST.
  destruct (dma_any_strategy copy_id me depth burst p no_lib base copies_drives) with (pi := pi) (h0 := h0) (t := t) (h := h) as [(beh & t1 & PB & (beh' & E) & T) EN _]; auto.
  - intros beh PB. rewrite (copies_ends _ PB). exact Logic.I.
  - exact copies_used.
  - discriminate.
  - split.
    + rewrite (copies_ends _ PB) in E. destruct beh'; try discriminate E. cbn in E. injection E as E _. symmetry in E. apply app_eq_nil in E. destruct E as [-> _]. inversion T. reflexivity.
    + intros i F. destruct (EN i F) as (t2 & PB2 & _). apply copies_ends in PB2. congruence.
Qed.

(** The other hypothesis, on the addresses, can be met, too: there are
    addresses for the blocks with which code is apart and the board has a
    start. *)
Lemma sup_info (Q: globdef unit unit -> Prop) (l: list (ident * globdef unit unit)) b: (forall i g, In (i, g) l -> Q g) ->
  forall g0: Genv.symtbl, (Mem.sup_In b (Genv.genv_sup g0) -> exists g, Genv.find_info g0 b = Some g /\ Q g) ->
  Mem.sup_In b (Genv.genv_sup (Genv.add_globals g0 l)) -> exists g, Genv.find_info (Genv.add_globals g0 l) b = Some g /\ Q g.
Proof.
  induction l as [|[i g] l IH]; intros A g0 H0; [exact H0|]. cbn [Genv.add_globals List.fold_left]. apply IH; [intros j h IN; apply (A j h); right; exact IN|].
  unfold Genv.find_info. cbn [Genv.add_global Genv.genv_sup Genv.genv_info snd]. rewrite NMap.gsspec.
  destruct (NMap.elt_eq b _) as [E|N]; [intros _; exists g; split; [reflexivity | apply (A i g); left; reflexivity]|]. intros IN.
  apply Mem.sup_incr_tid_in in IN; [|red; pose proof (Mem.tid_valid (Genv.genv_sup g0)); lia]. destruct IN as [E|IN]; [contradiction | exact (H0 IN)].
Qed.

Lemma find_instr_range c: forall o, find_instr o c <> None -> 0 <= o < Z.of_nat (length c).
Proof.
  induction c as [|i c IH]; intros o N; [destruct N; reflexivity|]. cbn [find_instr length] in *. destruct (zeq o 0); [lia|]. specialize (IH _ N). lia.
Qed.

Theorem copies_start pi: exists base h0, code_apart base ge2 /\ Closed.initial_state (device_board (dma me depth burst) base q no_lib sk pi) h0.
Proof.
  destruct (Genv.init_mem_exists sk init_ok) as (m0 & M0). destruct (Mem.alloc m0 0 0) as [m sp] eqn:A0. destruct (placed_at main_id _ ltac:(cbn; auto)) as (bm & BM & _ & DM).
  set (bs := Mem.sup_list (Mem.support m0)).
  assert (TOT: total (fun _ => 0) (fun _ => 100) bs = 600) by (unfold bs; rewrite <- (Genv.init_mem_genv_sup _ M0); reflexivity).
  pose (b0 := place (fun _ => 0) (fun _ => 100) bs 1).
  assert (RG: forall b o, Mem.sup_In b (Mem.support m0) -> 0 <= o < 100 -> 1 <= b0 b + o < 601).
  { intros b o IN R. apply Mem.sup_list_in in IN. pose proof (place_range (fun _ => 0) (fun _ => 100) bs 1 b o IN R) as X. rewrite TOT in X. fold b0 in X. lia. }
  assert (AP: forall b1 o1 b2 o2, Mem.sup_In b1 (Mem.support m0) -> Mem.sup_In b2 (Mem.support m0) -> b1 <> b2 -> 0 <= o1 < 100 -> 0 <= o2 < 100 -> b0 b1 + o1 <> b0 b2 + o2).
  { intros b1 o1 b2 o2 I1 I2. apply Mem.sup_list_in in I1, I2. exact (place_apart (fun _ => 0) (fun _ => 100) bs 1 b1 o1 b2 o2 I1 I2). }
  assert (LV: forall b o, live m b o -> Mem.sup_In b (Mem.support m0) /\ 0 <= o < 100).
  { intros b o P. pose proof (Mem.perm_alloc_inv _ _ _ _ _ A0 _ _ _ _ P) as X. destruct (eq_block b sp); [lia|]. pose proof (Mem.perm_valid_block _ _ _ _ _ X) as V. split; [exact V|].
    red in V. rewrite <- (Genv.init_mem_genv_sup _ M0) in V.
    destruct (sup_info (fun g => match g with Gvar v => init_data_list_size (gvar_init v) = 16 | _ => True end) (prog_defs sk) b) with (g0 := Genv.empty_stbl (prog_public sk)) as (g & FI & SZ);
      [| intros IN; destruct (Mem.empty_in _ IN) | exact V|].
    { intros i g IN. unfold sk, erase_program, copies in IN. cbn in IN. destruct IN as [IN|[IN|[IN|[IN|[IN|[IN|[]]]]]]]; injection IN as _ <-; reflexivity || exact Logic.I. }
    pose proof (Genv.init_mem_characterization_gen _ M0 b FI) as CH. destruct g as [f|v].
    - destruct CH as [_ CH]. destruct (CH _ _ _ X). lia.
    - destruct CH as (_ & CH & _). destruct (CH _ _ _ X) as [R _]. lia. }
  assert (CA: forall b o, code_at ge2 b o -> Mem.sup_In b (Mem.support m0) /\ 0 <= o < 100).
  { intros b o C. assert (F: exists f, Genv.find_funct_ptr ge2 b = Some f) by (destruct C as [(f & F & _)|(ef & F & _)]; eauto). destruct F as (f & F). destruct (functions _ _ F) as ((id & FS) & D).
    split; [rewrite <- (Genv.init_mem_genv_sup _ M0); exact (Genv.genv_symb_range _ _ FS)|]. destruct C as [(f' & F' & I)|(ef & _ & ->)]; [|lia].
    apply find_instr_range in I. rewrite F in F'. injection F' as ->. destruct D as [D|[D|(n & sg & D)]]; try discriminate D; injection D as ->; cbn in I; lia. }
  assert (LA: layout b0 m).
  { constructor.
    - intros b o P. destruct (LV _ _ P) as [IN R]. pose proof (RG _ _ IN R). change UrsaCircuit.M64 with 18446744073709551616. lia.
    - intros b1 o1 b2 o2 N P1 P2. destruct (LV _ _ P1) as [IN1 R1]. destruct (LV _ _ P2) as [IN2 R2]. auto. }
  destruct (UrsaTheorem.image_exists _ _ (layout_realizes _ _ LA)) as (pm & IM).
  exists b0, (GStart _ q (mkg (dma me depth burst) q (Mem.support m, State (init_regs bm sp) m true) (fun r => UrsaLayer2.bits_of b0 (init_regs bm sp r)) (mkengine 0 0 0 [] []) (fun z => (pm z) mod 256))).
  split.
  - intros b1 o1 b2 o2 z C1 C2 Z1 Z2. destruct (CA _ _ C1) as [IN1 R1]. destruct (CA _ _ C2) as [IN2 R2]. pose proof (RG _ _ IN1 R1) as Q1. pose proof (RG _ _ IN2 R2) as Q2.
    unfold UrsaCircuit.penc in Z1, Z2. change UrsaCircuit.M64 with 18446744073709551616 in Z1, Z2. rewrite Z.mod_small in Z1, Z2 by lia. split; [lia|]. destruct (eq_block b1 b2) as [->|N]; [|exfalso; apply (AP _ _ _ _ IN1 IN2 N R1 R2); lia].
    split; [reflexivity|]. rewrite <- (Ptrofs.repr_unsigned o1), <- (Ptrofs.repr_unsigned o2). f_equal. lia.
  - eexists. split; [reflexivity|]. split; [|split; [split; reflexivity|]; split; [exact LA|]; split; [|split]].
    + exists (init_regs bm sp, m). split; [econstructor; [exact M0 | exact BM | exact A0]|]. split; [|reflexivity]. econstructor; [|discriminate|discriminate].
      change (init_regs bm sp PC) with (Vptr bm Ptrofs.zero). unfold Genv.find_funct. destruct (Ptrofs.eq_dec _ _); [|congruence].
      transitivity (Genv.find_funct_ptr ge bm); [|unfold Genv.find_funct_ptr; rewrite DM; reflexivity]. apply others_same. intros E.
      exact (names_ne 0 3 _ _ eq_refl eq_refl ltac:(discriminate) (Genv.find_symbol_injective se _ _ BM E)).
    + intros b o mv L. specialize (IM _ _ _ L). cbn [g_pm g_cpu] in *. unfold byte_ok in *; destruct mv as [|by0|v q0 n0]; [exact Logic.I | rewrite IM; apply Z.mod_small; apply Byte.unsigned_range |].
      destruct IM as [Q|Q]; [left; exact Q | right; rewrite Q; apply Zmod_mod].
    + intros z. apply Z.mod_pos_bound. lia.
    + intros r. apply UrsaLayer2.bits_of_enc.
Qed.

End BOARD.

End EXAMPLE.
