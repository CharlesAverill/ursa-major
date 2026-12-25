(** * Ursa Major: a copy by the DMA engine, for any CPU

    For the theorem in [UrsaDmaDriver] ([dma_any_strategy]):
    - the program with an external call that copies bytes ([copy_next],
      [source]), and the program with a driver in its place ([with_driver]);
    - the strategy: the engine once more, with CompCert's values in its
      registers and CompCert's memory ([shadow], [reads_as]);
    - what a step of the engine does to that ([busy_run]).

    docs/devices.md says why the statement is as it is. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Memdata Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Conventions Conventions2 PregClass.
Require Import HWStub RTLtoKIRproof UrsaCircuit UrsaFlat UrsaLayout UrsaDecode UrsaKAsm UrsaKAsmProof UrsaClose UrsaCloseCC UrsaCloseInit UrsaAdapterData.
Require Import ClosedSmallstep ClosedBehaviors UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaDma.
Require Asm Asmgenproof0 UrsaWords.
From Stdlib Require Import Classical.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The external call *)

(** The two ranges are apart. *)
Definition apart (bs: Values.block) (os: Z) (bd: Values.block) (od n: Z) : Prop := bs <> bd \/ os + n <= od \/ od + n <= os.

(** [m'] is [m], but for blocks that a call has allocated and freed since. *)
Record only_frames (m m': mem) : Prop := {
  of_support: Mem.sup_include (Mem.support m) (Mem.support m');
  of_perm: forall b o k p, Mem.valid_block m b -> (Mem.perm m' b o k p <-> Mem.perm m b o k p);
  of_dead: forall b o k p, ~ Mem.valid_block m b -> ~ Mem.perm m' b o k p;
  of_bytes: forall b o n, Mem.valid_block m b -> Mem.loadbytes m' b o n = Mem.loadbytes m b o n
}.

Section COPY.

(** The name of the function: [void *copy_next(void *src, void *dst, long n)]. *)
Variable copy_id: ident.
Definition copy_sig : signature := mksignature (Xptr :: Xptr :: Xlong :: nil) Xptr cc_default.

(** It copies [n] bytes and returns the target.  If the source can't be read,
    or the target written, or they overlap, or there is nothing to copy, then
    it has no outcome.  The registers that a call may change have any values
    after it. *)
Inductive copy_next (se: Genv.symtbl) : query Asm.li_asm -> trace -> reply Asm.li_asm -> Prop :=
  | copy_next_intro b rs m bs os bd od n vl m1 rs' m':
      Genv.find_symbol se copy_id = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args copy_sig rs m = Vptr bs os :: Vptr bd od :: Vlong n :: nil ->
      Val.load_result Mptr (rs preg_ra) = rs preg_ra ->
      0 < Int64.unsigned n ->
      Mem.loadbytes m bs (Ptrofs.unsigned os) (Int64.unsigned n) = Some vl ->
      Mem.range_perm m bd (Ptrofs.unsigned od) (Ptrofs.unsigned od + Int64.unsigned n) Cur Writable ->
      apart bs (Ptrofs.unsigned os) bd (Ptrofs.unsigned od) (Int64.unsigned n) ->
      Mem.storebytes m bd (Ptrofs.unsigned od) vl = Some m1 -> only_frames m1 m' ->
      rs' Asm.PC = rs preg_ra -> rs' (result_reg copy_sig) = Vptr bd od -> rs' preg_sp = rs preg_sp ->
      (forall r, is_callee_save r = true -> rs' (Asm.preg_of r) = rs (Asm.preg_of r)) ->
      copy_next se (rs, m) E0 (rs', m').

(** It is stuck for no other reason: a call that meets the conditions has an
    outcome. *)
Lemma copy_next_total se b rs m bs os bd od n vl:
  Genv.find_symbol se copy_id = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
  asm_args copy_sig rs m = Vptr bs os :: Vptr bd od :: Vlong n :: nil ->
  Val.load_result Mptr (rs preg_ra) = rs preg_ra ->
  0 < Int64.unsigned n ->
  Mem.loadbytes m bs (Ptrofs.unsigned os) (Int64.unsigned n) = Some vl ->
  Mem.range_perm m bd (Ptrofs.unsigned od) (Ptrofs.unsigned od + Int64.unsigned n) Cur Writable ->
  apart bs (Ptrofs.unsigned os) bd (Ptrofs.unsigned od) (Int64.unsigned n) ->
  exists r, copy_next se (rs, m) E0 r.
Proof.
  intros FS P AR RA N L W AP. destruct (Mem.range_perm_storebytes m bd (Ptrofs.unsigned od) vl) as (m1 & ST).
  { rewrite (Mem.loadbytes_length _ _ _ _ _ L), Z2Nat.id by lia. exact W. }
  destruct (loc_result_one copy_sig) as (r0 & LR & CS).
  assert (NC: forall r, is_callee_save r = true -> Asm.preg_of r <> Asm.preg_of r0) by (intros r C E; apply Asmgenproof0.preg_of_injective in E; congruence).
  assert (NP: forall r, Asm.preg_of r <> Asm.PC) by (intros r; destruct r; discriminate).
  exists (asm_ret copy_sig (Vptr bd od) rs, m1). eapply copy_next_intro; try eassumption.
  - constructor; [intros x X; exact X | tauto | intros x o k q V Q; exact (V (Mem.perm_valid_block _ _ _ _ _ Q)) | reflexivity].
  - unfold asm_ret. apply Asm.Pregmap.gss.
  - unfold asm_ret, result_reg. rewrite LR. cbn [map_rpair Asm.set_pair]. rewrite Asm.Pregmap.gso by apply NP. apply Asm.Pregmap.gss.
  - apply UrsaWords.asm_ret_sp.
  - intros r C. unfold asm_ret. rewrite LR. cbn [map_rpair Asm.set_pair]. rewrite Asm.Pregmap.gso by apply NP. apply Asm.Pregmap.gso. exact (NC r C).
Qed.

(** The program with that call, and the library [lib]. *)
Definition source_env (lib: ident -> option (String.string * signature)) (se: Genv.symtbl) (q: query Asm.li_asm) (t: trace) (r: reply Asm.li_asm) : Prop :=
  env_asm lib se q t r \/ copy_next se q t r.
Definition source (lib: ident -> option (String.string * signature)) (p: Asm.program) : Closed.semantics :=
  let sk := erase_program p in closed (Asm.semantics p) (source_env lib) (start_asm sk) finish_asm (Genv.symboltbl sk).

(** ** A driver in its place *)

Variable driver: Asm.fundef.
Definition put_driver (d: ident * globdef Asm.fundef unit) : ident * globdef Asm.fundef unit :=
  if peq (fst d) copy_id then (fst d, match snd d with Gfun _ => Gfun driver | v => v end) else d.
Definition with_driver (p: Asm.program) : Asm.program := mkprogram (List.map put_driver (prog_defs p)) (prog_public p) (prog_main p).

(** The same names. *)
Lemma with_driver_erase p: erase_program (with_driver p) = erase_program p.
Proof.
  unfold erase_program, with_driver. cbn. f_equal. rewrite map_map. apply map_ext. intros [id g]. unfold put_driver. cbn [fst snd].
  destruct (peq id copy_id); [|reflexivity]. destruct g; reflexivity.
Qed.

Lemma with_driver_defs p id: (prog_defmap (with_driver p)) ! id = option_map (fun g => snd (put_driver (id, g))) (prog_defmap p) ! id.
Proof.
  unfold prog_defmap, PTree_Properties.of_list. cbn [prog_defs with_driver].
  assert (X: forall l m m', (forall i, m' ! i = option_map (fun g => snd (put_driver (i, g))) m ! i) ->
    (fold_left (fun m (kv: ident * globdef Asm.fundef unit) => PTree.set (fst kv) (snd kv) m) (List.map put_driver l) m') ! id =
    option_map (fun g => snd (put_driver (id, g))) (fold_left (fun m kv => PTree.set (fst kv) (snd kv) m) l m) ! id).
  { induction l as [|[i g] l IH]; intros m m' E; [apply E|]. cbn [List.map fold_left]. apply IH. intros j.
    assert (F: fst (put_driver (i, g)) = i) by (unfold put_driver; cbn; destruct (peq i copy_id); reflexivity). rewrite F. cbn [fst snd].
    rewrite !PTree.gsspec. destruct (peq j i) as [->|]; [reflexivity | apply E]. }
  apply X. intros i. rewrite PTree.gempty. reflexivity.
Qed.

Lemma driver_there se p b f: Genv.find_symbol se copy_id = Some b -> (prog_defmap p) ! copy_id = Some (Gfun f) ->
  Genv.find_funct_ptr (Genv.globalenv se (with_driver p)) b = Some driver /\ Genv.find_funct_ptr (Genv.globalenv se p) b = Some f.
Proof.
  intros S D. unfold Genv.find_funct_ptr. rewrite !Genv.find_def_spec, (Genv.find_invert_symbol _ _ S), with_driver_defs, D. cbn.
  unfold put_driver. cbn. destruct (peq copy_id copy_id); [auto | congruence].
Qed.

Lemma others_same se p b: Genv.find_symbol se copy_id <> Some b ->
  Genv.find_funct_ptr (Genv.globalenv se (with_driver p)) b = Genv.find_funct_ptr (Genv.globalenv se p) b.
Proof.
  intros N. unfold Genv.find_funct_ptr. rewrite !Genv.find_def_spec. destruct (Genv.invert_symbol se b) as [id|] eqn:E; [|reflexivity].
  apply Genv.invert_find_symbol in E. rewrite with_driver_defs. destruct ((prog_defmap p) ! id) as [g|]; [|reflexivity]. cbn.
  unfold put_driver. cbn. destruct (peq id copy_id); [subst; contradiction | reflexivity].
Qed.

End COPY.

(** ** Programs that don't go wrong *)

Section SAFE.

Variable S: Closed.semantics.
Hypothesis SAFE: forall beh, program_behaves S beh -> not_wrong beh.
Variables (s0: Closed.state S) (t: trace) (s: Closed.state S).
Hypothesis I0: Closed.initial_state S s0.
Hypothesis R: star (Closed.step S) (Closed.globalenv S) s0 t s.

Lemma safe_goes: (exists i, Closed.final_state S s i) \/ exists t' s', Closed.step S (Closed.globalenv S) s t' s'.
Proof.
  destruct (classic (exists i, Closed.final_state S s i)) as [F|F]; [auto|]. destruct (classic (exists t' s', Closed.step S (Closed.globalenv S) s t' s')) as [G|G]; [auto|]. exfalso.
  apply (SAFE (Goes_wrong t)). eapply program_runs; [exact I0|]. eapply state_goes_wrong; [exact R | intros t' s' X; eauto | intros r X; eauto].
Qed.

Lemma run_events: exists beh, program_behaves S beh /\ behavior_prefix t beh.
Proof.
  destruct (state_behaves_exists S s) as (beh & B). exists (behavior_app t beh). split; [|exists beh; reflexivity].
  eapply program_runs; [exact I0 | eapply state_behaves_app; eassumption].
Qed.

End SAFE.

(** ** The frame of the driver *)

(** [m] is [m0] with one block more, [sp], of [sz] bytes. *)
Record framed (m0: mem) (sp: Values.block) (sz: Z) (m: mem) : Prop := {
  fr_new: ~ Mem.valid_block m0 sp;
  fr_support: Mem.sup_include (Mem.support m0) (Mem.support m);
  fr_perm: forall b o k p, b <> sp -> (Mem.perm m b o k p <-> Mem.perm m0 b o k p);
  fr_contents: forall b, b <> sp -> NMap.get _ b (Mem.mem_contents m) = NMap.get _ b (Mem.mem_contents m0);
  fr_free: Mem.range_perm m sp 0 sz Cur Freeable;
  fr_size: forall o k p, Mem.perm m sp o k p -> 0 <= o < sz
}.

Lemma framed_alloc m0 sz m sp: Mem.alloc m0 0 sz = (m, sp) -> framed m0 sp sz m.
Proof.
  intros A. constructor.
  - exact (Mem.fresh_block_alloc _ _ _ _ _ A).
  - intros b V. exact (Mem.valid_block_alloc _ _ _ _ _ A b V).
  - intros b o k p N. split; [intros P; exact (Mem.perm_alloc_4 _ _ _ _ _ A _ _ _ _ P N) | exact (Mem.perm_alloc_1 _ _ _ _ _ A b o k p)].
  - intros b N. pose proof (Mem.alloc_result _ _ _ _ _ A) as E. injection A as <- _.
    change (NMap.get _ b (NMap.set _ (Mem.nextblock m0) (ZMap.init Undef) (Mem.mem_contents m0)) = NMap.get _ b (Mem.mem_contents m0)). apply NMap.gso. congruence.
  - intros o R. exact (Mem.perm_alloc_2 _ _ _ _ _ A o Cur R).
  - intros o k p P. exact (Mem.perm_alloc_3 _ _ _ _ _ A _ _ _ P).
Qed.

Lemma framed_store m0 sp sz m ch o v m': framed m0 sp sz m -> Mem.store ch m sp o v = Some m' -> framed m0 sp sz m'.
Proof.
  intros [A B C D E F] ST. constructor.
  - exact A.
  - rewrite (Mem.support_store _ _ _ _ _ _ ST). exact B.
  - intros b o' k p N. rewrite <- (C b o' k p N). split; [exact (Mem.perm_store_2 _ _ _ _ _ _ ST _ _ _ _) | exact (Mem.perm_store_1 _ _ _ _ _ _ ST _ _ _ _)].
  - intros b N. rewrite (Mem.store_mem_contents _ _ _ _ _ _ ST), NMap.gsspec. destruct (NMap.elt_eq b sp); [contradiction | exact (D b N)].
  - intros o' R. eapply Mem.perm_store_1; [exact ST | exact (E o' R)].
  - intros o' k p P. eapply F. eapply Mem.perm_store_2; [exact ST | exact P].
Qed.

(** The same bytes stored in both. *)
Lemma framed_storebytes m0 sp sz m b o vl m1 m': framed m0 sp sz m -> b <> sp ->
  Mem.storebytes m0 b o vl = Some m1 -> Mem.storebytes m b o vl = Some m' -> framed m1 sp sz m'.
Proof.
  intros [A B C D E F] N S0 S1. constructor.
  - intros V. apply A. exact (Mem.storebytes_valid_block_2 _ _ _ _ _ S0 _ V).
  - rewrite (Mem.support_storebytes _ _ _ _ _ S0), (Mem.support_storebytes _ _ _ _ _ S1). exact B.
  - intros b' o' k p N'. split; intros P.
    + eapply Mem.perm_storebytes_1; [exact S0|]. apply C; [exact N'|]. eapply Mem.perm_storebytes_2; [exact S1 | exact P].
    + eapply Mem.perm_storebytes_1; [exact S1|]. apply C; [exact N'|]. eapply Mem.perm_storebytes_2; [exact S0 | exact P].
  - intros b' N'. rewrite (Mem.storebytes_mem_contents _ _ _ _ _ S0), (Mem.storebytes_mem_contents _ _ _ _ _ S1), !NMap.gsspec, !D by auto. reflexivity.
  - intros o' R. eapply Mem.perm_storebytes_1; [exact S1 | exact (E o' R)].
  - intros o' k p P. eapply F. eapply Mem.perm_storebytes_2; [exact S1 | exact P].
Qed.

Local Transparent Mem.loadbytes.
Lemma framed_loadbytes m0 sp sz m b o n: framed m0 sp sz m -> b <> sp -> Mem.loadbytes m b o n = Mem.loadbytes m0 b o n.
Proof.
  intros FR N. unfold Mem.loadbytes. rewrite (fr_contents _ _ _ _ FR b N).
  destruct (Mem.range_perm_dec m b o (o + n) Cur Readable) as [R|R]; destruct (Mem.range_perm_dec m0 b o (o + n) Cur Readable) as [R0|R0]; try reflexivity;
    exfalso; [apply R0 | apply R]; intros x X; apply (fr_perm _ _ _ _ FR); auto.
Qed.

(** The frame is freed. *)
Lemma framed_free m0 sp sz m m': framed m0 sp sz m -> Mem.free m sp 0 sz = Some m' -> only_frames m0 m'.
Proof.
  intros FR F. assert (NE: forall b, Mem.valid_block m0 b -> b <> sp) by (intros b V ->; exact (fr_new _ _ _ _ FR V)).
  assert (OLD: forall b o k p, b <> sp -> (Mem.perm m' b o k p <-> Mem.perm m0 b o k p)).
  { intros b o k p N. rewrite <- (fr_perm _ _ _ _ FR b o k p N). split; [exact (Mem.perm_free_3 _ _ _ _ _ F b o k p) | apply (Mem.perm_free_1 _ _ _ _ _ F); auto]. }
  constructor.
  - rewrite (Mem.support_free _ _ _ _ _ F). exact (fr_support _ _ _ _ FR).
  - intros b o k p V. apply OLD. auto.
  - intros b o k p V P. destruct (eq_block b sp) as [->|N].
    + pose proof (fr_size _ _ _ _ FR _ _ _ (Mem.perm_free_3 _ _ _ _ _ F _ _ _ _ P)) as R. exact (Mem.perm_free_2 _ _ _ _ _ F o k p R P).
    + apply V. eapply Mem.perm_valid_block. apply OLD; eassumption.
  - intros b o n V. rewrite <- (framed_loadbytes _ _ _ _ b o n FR (NE _ V)). unfold Mem.loadbytes.
    assert (CO: Mem.mem_contents m' = Mem.mem_contents m) by (rewrite (Mem.free_result _ _ _ _ _ F); reflexivity). rewrite CO.
    destruct (Mem.range_perm_dec m' b o (o + n) Cur Readable) as [R|R]; destruct (Mem.range_perm_dec m b o (o + n) Cur Readable) as [R0|R0]; try reflexivity;
      exfalso; [apply R0 | apply R]; intros x X.
    + exact (Mem.perm_free_3 _ _ _ _ _ F _ _ _ _ (R x X)).
    + apply (Mem.perm_free_1 _ _ _ _ _ F); auto.
Qed.

Local Opaque Mem.loadbytes.

(** ** The strategy *)

(** The engine with values in its registers.  [Some n]: it copies [n] more
    bytes of the oldest job, in CompCert's memory; [None]: that job is done. *)
Definition vcopy (m: mem) (src dst: val) (k n: Z) : mem :=
  match src, dst with
  | Vptr bs os, Vptr bd od =>
      match Mem.loadbytes m bs (Ptrofs.unsigned os + k) n with
      | Some vl => match Mem.storebytes m bd (Ptrofs.unsigned od + k) vl with Some m' => m' | None => m end
      | None => m
      end
  | _, _ => m
  end.
Definition vrun (x: engine val * mem) (o: option Z) : engine val * mem :=
  let (e, m) := x in
  match e_queue e with
  | j :: q =>
      match o with
      | Some n => (mkengine (e_src e) (e_dst e) (e_len e) (mkjob (j_src j) (j_dst j) (j_len j) (j_done j + n) :: q) (e_complete e), vcopy m (j_src j) (j_dst j) (j_done j) n)
      | None => (mkengine (e_src e) (e_dst e) (e_len e) q (e_complete e ++ [j_dst j]), m)
      end
  | [] => x
  end.

(** How many bytes it has copied between two states. *)
Definition moved (e e': engine Z) : option Z :=
  match e_queue e, e_queue e' with
  | j :: q, j' :: q' => if Nat.eqb (length q) (length q') then Some (j_done j' - j_done j) else None
  | _, _ => None
  end.

Section STRATEGY.

Variable me: int.
Variable depth: nat.
Variable burst: Z.
Variable asm: Asm.program.
Notation dv := (dma me depth burst).
Notation ghist := (ghist dv asm).
Notation gnow := (gnow dv asm).

(** The registers of the engine as values, and the CPU's memory with what the
    engine has copied. *)
Fixpoint shadow (h: ghist) : engine val * mem :=
  match h with
  | GStart _ _ g => (mkengine Vundef Vundef Vundef [] [], c_mem asm (g_cpu _ _ g))
  | GThen _ _ h l _ g =>
      match l with
      | GCpu _ => (fst (shadow h), c_mem asm (g_cpu _ _ g))
      | GRun _ _ => vrun (shadow h) (moved (g_dev _ _ (gnow h)) (g_dev _ _ g))
      | GRead _ _ i _ => (snd (engine_read (Vlong Int64.zero) (Int.unsigned (snd i)) (fst (shadow h))), snd (shadow h))
      | GWrite _ kk i _ =>
          (match engine_write depth (Int.unsigned (snd i)) (c_regs asm (g_cpu _ _ (gnow h)) (data_reg kk)) (fst (shadow h)) with
           | Some e => e | None => fst (shadow h) end, snd (shadow h))
      end
  end.

(** The strategy: the CPU sees the shadow. *)
Definition reads_as : strategy dv asm := fun h l v m =>
  m = snd (shadow h) /\
  match l with GRead _ _ i _ => v = fst (engine_read (Vlong Int64.zero) (Int.unsigned (snd i)) (fst (shadow h))) | _ => True end.

End STRATEGY.

(** ** The words and the values *)

Section STANDS.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).

Record job_stands (j: job val) (z: job Z) : Prop := {
  js_src: enc (j_src j) (j_src z); js_dst: enc (j_dst j) (j_dst z); js_len: enc (j_len j) (j_len z); js_done: j_done j = j_done z
}.
Record stands (v: engine val) (z: engine Z) : Prop := {
  st_src: enc (e_src v) (e_src z); st_dst: enc (e_dst v) (e_dst z); st_len: enc (e_len v) (e_len z);
  st_queue: list_forall2 job_stands (e_queue v) (e_queue z);
  st_complete: list_forall2 enc (e_complete v) (e_complete z)
}.

Lemma stands_read r v z x z': stands v z -> engine_read 0 r z = (x, z') ->
  enc (fst (engine_read (Vlong Int64.zero) r v)) x /\ stands (snd (engine_read (Vlong Int64.zero) r v)) z'.
Proof.
  intros ST R. pose proof (st_complete _ _ ST) as E. unfold engine_read in *. destruct (Z.eqb r COMPLETE); [|inv R; split; [reflexivity | exact ST]].
  destruct E as [|d dz ok okz E1 E2]; inv R; cbn [fst snd]; [split; [reflexivity | exact ST]|].
  split; [assumption|]. destruct ST. constructor; auto.
Qed.

Lemma stands_write depth r u x v z z': stands v z -> enc u x -> engine_write depth r x z = Some z' ->
  exists v', engine_write depth r u v = Some v' /\ stands v' z'.
Proof.
  intros [A B C D E] U W. unfold engine_write in *. repeat destruct (Z.eqb r _); try (inv W; eexists; split; [reflexivity | constructor; cbn; auto]).
  rewrite (list_forall2_length D). destruct (Nat.ltb _ _); [|discriminate]. inv W. eexists. split; [reflexivity|]. constructor; cbn; auto.
  apply list_forall2_app; [exact D|]. constructor; [constructor; auto | constructor].
Qed.

(** ** A copy *)

Lemma match_shift p q vl: forall a b, (forall i, 0 <= i < Z.of_nat (length vl) -> p (a + i) = q (b + i)) -> bytes_match base vl q b -> bytes_match base vl p a.
Proof.
  induction vl as [|mv vl IH]; intros a b E M; [exact I|]. destruct M as [M1 M2]. cbn [length] in E. split.
  - specialize (E 0 ltac:(lia)). rewrite !Z.add_0_r in E. rewrite E. exact M1.
  - apply (IH (a + 1) (b + 1)); [|exact M2]. intros i R. rewrite <- !Z.add_assoc. apply E. lia.
Qed.

Lemma copied_at pm s d n i: bytes pm -> 0 <= i < n -> copied pm s d n (d + i) = pm (s + i).
Proof.
  intros BY R. unfold copied, flat_write. destruct (zle d (d + i)); [|lia]. destruct (zlt (d + i) (d + n)); [|lia]. cbn [andb proj_sumbool].
  replace (d + i - d) with (Z.of_nat (Z.to_nat i)) by lia. change 256 with (256 ^ Z.of_nat 1) at 2. rewrite flat_slice by (auto; lia).
  rewrite Z2Nat.id by lia. cbn [flat]. lia.
Qed.

Lemma copied_out pm s d n z: ~ (d <= z < d + n) -> copied pm s d n z = pm z.
Proof. intros R. unfold copied, flat_write. destruct (zle d z); [|reflexivity]. destruct (zlt z (d + n)); [lia | reflexivity]. Qed.

Lemma copied_bytes pm s d n: bytes pm -> bytes (copied pm s d n).
Proof. intros BY z. unfold copied, flat_write. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply BY]. Qed.

Section CALL.

(** A call: the memory when the engine starts, and what it copies. *)
Variable mf: mem.
Variables (bs: Values.block) (os: ptrofs) (bd: Values.block) (od: ptrofs) (n: int64) (vl: list memval).
Notation S := (Ptrofs.unsigned os).
Notation D := (Ptrofs.unsigned od).
Notation N := (Int64.unsigned n).
Hypothesis POS: 0 < N.
Hypothesis SRC: Mem.loadbytes mf bs S N = Some vl.
Hypothesis DST: Mem.range_perm mf bd D (D + N) Cur Writable.
Hypothesis APART: apart bs S bd D N.

(** [m] is that memory with the first [k] bytes copied. *)
Definition part (k: Z) (m: mem) : Prop := 0 <= k <= N /\ Mem.storebytes mf bd D (firstn (Z.to_nat k) vl) = Some m.

Lemma vl_length: length vl = Z.to_nat N.
Proof. exact (Mem.loadbytes_length _ _ _ _ _ SRC). Qed.

Lemma part_all m: part N m -> Mem.storebytes mf bd D vl = Some m.
Proof. intros [_ ST]. rewrite <- vl_length, firstn_all in ST. exact ST. Qed.

Lemma part_shaped k m: part k m -> shaped mf m.
Proof.
  intros [_ ST]. split; [symmetry; exact (Mem.support_storebytes _ _ _ _ _ ST)|]. intros b o k' p.
  split; [exact (Mem.perm_storebytes_1 _ _ _ _ _ ST _ _ _ _) | exact (Mem.perm_storebytes_2 _ _ _ _ _ ST _ _ _ _)].
Qed.

(** The next [c] bytes: what they are, and what the engine does with them. *)
Lemma part_more k m c: part k m -> 0 < c -> k + c <= N ->
  exists wl m', length wl = Z.to_nat c /\ Mem.loadbytes m bs (S + k) c = Some wl /\ Mem.storebytes m bd (D + k) wl = Some m' /\ part (k + c) m'.
Proof.
  intros [K ST] C LE. pose proof SRC as L. replace N with (k + (c + (N - k - c))) in L by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ L) as (l1 & l2 & L1 & L2 & E); [lia | lia |].
  destruct (Mem.loadbytes_split _ _ _ _ _ _ L2) as (l3 & l4 & L3 & L4 & E2); [lia | lia |].
  pose proof (Mem.loadbytes_length _ _ _ _ _ L1) as N1. pose proof (Mem.loadbytes_length _ _ _ _ _ L3) as N3.
  assert (F1: firstn (Z.to_nat k) vl = l1) by (rewrite E, <- N1, firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r; reflexivity).
  assert (F2: firstn (Z.to_nat (k + c)) vl = l1 ++ l3).
  { rewrite E, E2, app_assoc. replace (Z.to_nat (k + c)) with (length (l1 ++ l3)) by (rewrite length_app; lia).
    rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r. reflexivity. }
  rewrite F1 in ST.
  destruct (Mem.range_perm_storebytes m bd (D + k) l3) as (m' & ST').
  { intros o R. eapply Mem.perm_storebytes_1; [exact ST|]. apply DST. lia. }
  exists l3, m'. split; [exact N3|]. split; [|split; [exact ST'|]].
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST); [exact L3 | lia |]. destruct APART as [X|[X|X]]; [auto | right; left; lia | right; right; lia].
  - split; [lia|]. rewrite F2. eapply Mem.storebytes_concat; [exact ST|]. replace (Z.of_nat (length l1)) with k by lia. exact ST'.
Qed.

(** The addresses don't wrap around. *)
Lemma src_word z m: shaped mf m -> layout base m -> enc (Vptr bs os) z -> z = base bs + S.
Proof.
  intros [_ SH] LA E. cbn in E. unfold penc in E. rewrite E. apply Z.mod_small.
  assert (P: live m bs S) by (apply SH; eapply Mem.perm_cur_max; eapply Mem.perm_implies; [apply (Mem.loadbytes_range_perm _ _ _ _ _ SRC); lia | constructor]).
  pose proof (lay_range _ _ LA _ _ P). lia.
Qed.
Lemma dst_word z m: shaped mf m -> layout base m -> enc (Vptr bd od) z -> z = base bd + D /\ z <> 0.
Proof.
  intros [_ SH] LA E. cbn in E. unfold penc in E.
  assert (P: live m bd D) by (apply SH; eapply Mem.perm_cur_max; eapply Mem.perm_implies; [apply DST; lia | constructor]).
  pose proof (lay_range _ _ LA _ _ P). rewrite Z.mod_small in E by lia. lia.
Qed.

(** From the command until the CPU has its answer. *)
Inductive busy (e: engine val) (m: mem) : Prop :=
  | busy_copy a b c k: e = mkengine a b c [mkjob (Vptr bs os) (Vptr bd od) (Vlong n) k] [] -> part k m -> busy e m
  | busy_done a b c: e = mkengine a b c [] [Vptr bd od] -> part N m -> busy e m.

Lemma busy_shaped e m: busy e m -> shaped mf m.
Proof. intros [? ? ? k _ P|? ? ? _ P]; exact (part_shaped _ _ P). Qed.

Theorem busy_run burst e z m pm z' pm': busy e m -> stands e z -> layout base m -> image base m pm -> bytes pm -> engine_step burst z pm z' pm' ->
  let x := vrun (e, m) (moved z z') in
  busy (fst x) (snd x) /\ stands (fst x) z' /\ shaped m (snd x) /\ image base (snd x) pm' /\ bytes pm'.
Proof.
  intros B ST LA IM BY X. pose proof (busy_shaped _ _ B) as SH. destruct ST as [A1 A2 A3 QU CO]. destruct B as [a b c k -> P|a b c -> P]; cbn [e_src e_dst e_len e_queue e_complete] in *.
  2: { inv QU. inv X; discriminate. }
  inv QU. match goal with J: job_stands _ _, Q: list_forall2 _ [] _ |- _ => destruct J as [J1 J2 J3 J4]; inv Q end. cbn [j_src j_dst j_len j_done] in *.
  destruct X as [a' b' c' s d l k' cnt q ok pm R LE|a' b' c' s d l q ok pm]; cbn [e_src e_dst e_len e_queue e_complete] in *;
    match goal with E: _ = _ :: _ |- _ => inv E | E: _ :: _ = _ |- _ => inv E end; cbn [j_src j_dst j_len j_done] in *.
  - unfold moved. cbn [e_queue length Nat.eqb j_done]. replace (k' + cnt - k') with cnt by lia. cbn [vrun e_queue j_src j_dst j_len j_done e_src e_dst e_len e_complete fst snd].
    cbn in J3. subst. destruct (part_more _ _ cnt P ltac:(lia) LE) as (wl & m' & LW & LB & SB & P').
    pose proof (src_word _ _ SH LA J1) as ->. destruct (dst_word _ _ SH LA J2) as [-> _].
    unfold vcopy. rewrite LB, SB. split; [eapply busy_copy; [reflexivity | exact P']|]. split; [constructor; cbn [e_src e_dst e_len e_queue e_complete]; auto; constructor; [constructor; cbn [j_src j_dst j_len j_done]; auto; reflexivity | constructor]|]. split.
    { eapply shaped_trans; [apply shaped_sym; exact SH | exact (part_shaped _ _ P')]; exact base. }
    split; [|apply copied_bytes; exact BY].
    eapply image_storebytes; [exact (layout_realizes _ _ LA) | exact IM | exact SB | |].
    + intros y OUT. apply copied_out. lia.
    + replace (base bd + (D + k')) with (base bd + D + k') by lia. apply (match_shift _ pm _ _ (base bs + S + k')).
      * intros i RI. apply copied_at; [exact BY | lia].
      * replace (base bs + S + k') with (base bs + (S + k')) by lia. apply (image_bytes base m pm); [exact IM|]. replace (Z.of_nat (length wl)) with cnt by lia. exact LB.
  - unfold moved. cbn in J3. subst. cbn [e_queue vrun e_src e_dst e_len e_complete fst snd app j_dst]. split; [eapply busy_done; [reflexivity | exact P]|].
    split; [constructor; cbn; auto; [constructor | inv CO; constructor; [exact J2 | constructor]]|]. split; [exact (shaped_refl base _) | auto].
Qed.

End CALL.

(** An engine with an empty queue does nothing. *)
Lemma idle_run burst e z pm z' pm': e_queue e = [] -> stands e z -> engine_step burst z pm z' pm' -> False.
Proof. intros Q ST X. pose proof (st_queue _ _ ST) as F. rewrite Q in F. inv X; cbn in F; inv F. Qed.

End STANDS.
