(** * Ursa Major: the program next to the board's wrapper

    [UrsaWords.words] is the compiled program next to the netlists of its
    units.  Its adapter is still a rule of the system: the answers to a
    unit's loads are right, a store is a store.  Here is the system with
    the hardware that does this ([bstep]): each unit is in its wrapper
    (ursa/hwgen/board.ml; [UrsaAdapterFsm.step]), and behind
    the wrappers is one flat memory of bytes, on a bus that moves words and
    takes the time that it likes.  A step is a step of the CPU, or one clock
    cycle of one wrapper: the clocks need not have to do with each other.

    [board_follows]: what this system does, [words] does.  [board_goes_on]:
    a wrapper can always have its next cycle, and the CPU its next step.
    So [ursa_board]: the theorem about [words] holds for the wrapper, for
    finite runs of programs compiled with -fhw-fast. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject Extends Ext Eventsrel.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require UrsaXtick.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Import UrsaFrontOC UrsaBackOC UrsaSplitFastproof UrsaFastEnd.
Require Asm Asmrel Clight RTLtyping UrsaStubspecPro.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical ClassicalEpsilon.
Require Import UrsaNetlist UrsaWords.
Import ListNotations.
Require Import UrsaBits UrsaReqs UrsaFlat UrsaCoherence UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts.

Local Open Scope Z_scope.

(** ** The system *)

Section ORDER.
(** The order of a unit's loads on the ports of its wrapper. *)
Context {ORD: load_order}.

(** The wrapper of a unit [kd]: the registers of the circuit, of the state
    machine and of the CPU's side, and what its bus has accepted. *)
Definition parts (kd: kdesign) : Type := (kenv (bus_design kd) * regs * cregs * slave)%type.
Definition wrapper : Type := { kd: kdesign & parts kd }.
Definition bdev : Type := int -> wrapper.
Definition bupd (W: bdev) (u: int) (x: wrapper) : bdev := fun v => if Int.eq_dec v u then x else W v.
Notation wsys kd := (sys (kenv (bus_design kd))).

(** The wrapper next to the memory: a state of [UrsaAdapterFsm]. *)
Definition with_mem (kd: kdesign) (w: parts kd) (pm: Z -> Z) : wsys kd :=
  mksys _ (fst (fst (fst w))) (snd (fst (fst w))) (snd (fst w)) (snd w) pm.
Definition parts_of (kd: kdesign) (S: wsys kd) : parts kd := (s_u _ S, s_r _ S, s_c _ S, s_b _ S).

Lemma with_parts kd S: with_mem kd (parts_of kd S) (s_m _ S) = S.
Proof. destruct S. reflexivity. Qed.

(** The status, the command and [was_busy]: a unit that works has no
    command; one that has just stopped with status 0 is at a store; and one
    that has not run yet has 0 in [ret]. *)
Definition jw_of (get: Z -> option Z) (po: option (memory_chunk * positive * positive)) (bf: bool) : Prop :=
  (get (kreg_index KRstatus) = Some st_busy -> get (kreg_index KRcmd) = Some 0) /\
  (bf = true -> get (kreg_index KRstatus) = Some st_idle -> get (kreg_index KRcmd) = Some 0 /\ po <> None) /\
  (bf = false -> get (kreg_index KRstatus) = Some st_idle -> get (kreg_index KRcmd) = Some 0 -> get (kreg_index KRret) = Some 0).

Lemma kreg_of_pseudo p: kreg_of_idx (kreg_index (KRpseudo p)) = Some (KRpseudo p).
Proof.
  unfold kreg_of_idx. cbn [kreg_index]. repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
  destruct (Z_lt_dec 16 (16 + Zpos p)); [|lia]. do 2 f_equal. lia.
Qed.

(** What a write of the port does to the registers. *)
Section PUT.

Variable kd: kdesign.

Lemma some_state (e: kenv kd): exists st, krel kd st e.
Proof. exists (fun r => match kmap kd r with Some i => bz (Environments.getenv (KIRtoKoika.REnv (kn kd)) e i) | None => 0 end). intros r i M. rewrite M. reflexivity. Qed.

Lemma put_get e idx z r r': kreg_of_widx idx = Some r' -> kd_mapped kd r = true -> kreg_of_idx (kreg_index r) = Some r ->
  kget kd (kput kd e idx z) (kreg_index r) = if kreg_eq r r' then Some (mask (kreg_width kd r) z) else kget kd e (kreg_index r).
Proof.
  intros W M K. destruct (some_state e) as (st & R). rewrite (kget_ctl kd _ _ r (krel_put kd st e idx z R) M K), (kget_ctl kd _ _ r R M K), kwrite_idx, W.
  unfold kset. destruct (kreg_eq r r'); [subst; reflexivity | reflexivity].
Qed.

(** The two that resume a unit after its store. *)
Definition resumed_at (e: kenv kd) (n: positive) : kenv kd := kput kd (kput kd e (kreg_index KRpc) (Zpos n)) (kreg_index KRcmd) cmd_resume.

Lemma resumed_status e n: kget kd (resumed_at e n) (kreg_index KRstatus) = kget kd e (kreg_index KRstatus).
Proof.
  etransitivity; [exact (put_get _ (kreg_index KRcmd) _ KRstatus KRcmd eq_refl eq_refl eq_refl) | exact (put_get e (kreg_index KRpc) _ KRstatus KRpc eq_refl eq_refl eq_refl)].
Qed.

Lemma resumed_cmd e n: kget kd (resumed_at e n) (kreg_index KRcmd) = Some 2.
Proof. exact (put_get _ (kreg_index KRcmd) _ KRcmd KRcmd eq_refl eq_refl eq_refl). Qed.

Lemma jw_resumed e n: kget kd e (kreg_index KRstatus) = Some 0 -> jw_of (kget kd (resumed_at e n)) (kposted (existT _ kd (resumed_at e n))) false.
Proof. intros S. unfold jw_of. rewrite resumed_status, resumed_cmd, S. repeat split; discriminate. Qed.

End PUT.

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
(** How long a read of the status waits. *)
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation access := (access p1).

Definition wcycle (kd: kdesign) (i: inputs) (S: wsys kd) : wsys kd :=
  step (kenv (bus_design kd)) (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i S.

(** The store that the machine begins in this cycle: chunk, address, word.
    The hardware has the size of the chunk; the chunk is for the type of
    the value in CompCert's memory. *)
Definition posting (kd: kdesign) (S: wsys kd) : option (memory_chunk * Z * Z) :=
  let v := uview_of kd (s_u _ S) in
  if posted _ (uview_of kd) S && isst (r_fsm (s_r _ S)) IDLE then
    match List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc v)) (kd_stores kd) with
    | Some (_, (ch, src, _)) => Some (ch, v_ret v, v_x v src)
    | None => None
    end
  else None.

(** [b_own]: the store that a wrapper has made for its unit since the CPU
    began to wait, if any.  The CPU's memory gets it when the CPU goes on. *)
Record bstate : Type := mkb { b_cpu: cpu; b_dev: bdev; b_pm: Z -> Z; b_own: option (memory_chunk * Z * Z) }.
Definition b_mem (b: bstate) : mem := asm_mem (snd (b_cpu b)).

(** The CPU at a read of register [j] of unit [u]. *)
Definition asks (s: cpu) rs m kk b (u j: int) : Prop :=
  Smallstep.at_external L s (rs, m) /\ Genv.find_symbol se (mmio_read_ident kk) = Some b /\ rs Asm.PC = Vptr b Ptrofs.zero /\
  asm_args (mmio_read_sig kk) rs m = Vint u :: Vint j :: nil.

(** The index of a register fits the 16 bits of the address that the
    wrapper has: the unit's window on the CPU's bus. *)
Definition window (z: Z) : Prop := 0 <= z < 2 ^ 16.
Definition calm (i: inputs) : Prop := window (i_widx i) /\ window (i_aridx i) /\ i_wr i = false.

Definition cpu_sees (a: prov) (o: option (memory_chunk * Z * Z)) (m m': mem) : Prop :=
  match o with
  | None => m' = m
  | Some (ch, za, zd) => exists bl ofs, penc base bl ofs za /\ Mem.valid_pointer m bl (Ptrofs.unsigned ofs) = true /\
      Mem.store ch m bl (Ptrofs.unsigned ofs) (decode_mem base ch a zd) = Some m'
  end.

Inductive bstep (a: prov) : label -> bstate -> trace -> bstate -> Prop :=
  (* the CPU; what it stores gets to the flat memory *)
  | b_prog s t s' W pm pm' o:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> image base (asm_mem (snd s')) pm' -> bytes pm' ->
      bstep a Cpu (mkb s W pm o) t (mkb s' W pm' o)
  | b_lib s q t r s' W pm pm' o:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      image base (asm_mem (snd s')) pm' -> bytes pm' ->
      bstep a Cpu (mkb s W pm o) t (mkb s' W pm' o)
  (* a clock cycle of a wrapper, with any inputs from the memory's bus; the
     CPU's side asks for a read only if the CPU is at one *)
  | b_cycle s W pm o u kd w i:
      is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = false ->
      (i_ar i = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) ->
      bstep a (Clock u) (mkb s W pm o) E0
        (let S := with_mem kd w pm in let S' := wcycle kd i S in
         mkb s (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') (match posting kd S with Some x => Some x | None => o end))
  (* the cycle in which the CPU gets the answer: the word that the unit's
     port has latched *)
  | b_answer s rs m m' s' W pm o u kd w i kk b j bits:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = true ->
      plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      bstep a (read_label u j bits) (mkb s W pm o) E0
        (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') None)
  (* the cycle in which a write of the CPU is accepted *)
  | b_write s rs m s' W pm o u kd w i kk b j v:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false ->
      r_fsm (snd (fst (fst w))) = IDLE -> encodes (penc base) v (i_wdata i) ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      bstep a Cpu (mkb s W pm o) E0
        (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') o).

Definition bplaced (b b': bstate) : Prop := placed base (b_mem b) (b_mem b').

(** The start: the CPU at [main], the wrappers after a reset. *)
Definition reset_ok (kd: kdesign) (w: parts kd) : Prop :=
  fst (fst (fst w)) = kreset (bus_design kd) /\ (forall pm, rest _ (with_mem kd w pm)) /\ r_busy (snd (fst (fst w))) = false /\
  c_waiting (snd (fst w)) = false /\ c_reading (snd (fst w)) = false /\ c_idx (snd (fst w)) = 0.

Definition binit (b: bstate) : Prop :=
  (exists q, start_asm (erased p1) q /\ Smallstep.initial_state L q (b_cpu b)) /\ layout base (b_mem b) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, b_dev b u = existT _ kd w /\ reset_ok kd w) /\
  image base (b_mem b) (b_pm b) /\ bytes (b_pm b) /\ b_own b = None.

Definition bfinal (b: bstate) (i: int) : Prop := exists r, finish_asm r i /\ Smallstep.final_state L (b_cpu b) r.

(** ** What is true of its states *)

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Definition jw (kd: kdesign) (e: kenv kd) (bf: bool) : Prop := jw_of (kget kd e) (kposted (existT _ kd e)) bf.

(** A wrapper that the CPU does not wait for; its unit holds [e]. *)
Record quiet (kd: kdesign) (e: kenv kd) (S: wsys kd) : Prop := {
  qu_rest: rest _ S;
  qu_post: posted _ (uview_of kd) S = false;
  qu_wait: c_waiting (s_c _ S) = false;
  qu_read: c_reading (s_c _ S) = false;
  qu_ix: ix (c_idx (s_c _ S));
  qu_port: port_rel kd (s_u _ S) e;
  qu_jw: jw kd e (r_busy (s_r _ S))
}.

(** The unit [e] has stopped at a store. *)
Definition storing (kd: kdesign) (e: kenv kd) ch (src nx: positive) (za zd: Z) : Prop :=
  kready (existT _ kd e) /\ kposted (existT _ kd e) = Some (ch, src, nx) /\
  kget kd e (kreg_index KRret) = Some za /\ kget kd e (kreg_index (KRpseudo src)) = Some zd /\ 0 <= za /\ za + size_chunk ch <= 2 ^ 64.

(** One that it waits for, with memory [m], at register [j]. *)
Inductive phase (kd: kdesign) (e: kenv kd) (S: wsys kd) (o: option (memory_chunk * Z * Z)) (m: mem) (j: Z) : Prop :=
  (* the unit works, or its loads are made *)
  | ph_wait s0:
      o = None -> image base m (s_m _ S) -> bytes (s_m _ S) -> rest _ s0 -> posted _ (uview_of kd) s0 = false -> s_m _ s0 = s_m _ S ->
      linv _ (ucyc_of kd) (uview_of kd) s0 S -> port_rel kd (s_u _ s0) e ->
      c_waiting (s_c _ S) = true -> c_reading (s_c _ S) = false -> c_idx (s_c _ S) = j -> jw kd e (r_busy (s_r _ S)) -> phase kd e S o m j
  (* it has just stopped at a store *)
  | ph_post:
      o = None -> image base m (s_m _ S) -> bytes (s_m _ S) -> rest _ S -> posted _ (uview_of kd) S = true ->
      c_waiting (s_c _ S) = true -> c_reading (s_c _ S) = false -> c_idx (s_c _ S) = 1 -> j = 1 ->
      port_rel kd (s_u _ S) e -> jw kd e (r_busy (s_r _ S)) -> phase kd e S o m j
  (* the store is made *)
  | ph_store s0 ch src nx za zd:
      o = Some (ch, za, zd) -> image base m (s_m _ s0) -> bytes (s_m _ s0) -> posted _ (uview_of kd) s0 = true -> storing kd e ch src nx za zd ->
      sinv _ (ucyc_of kd) (uview_of kd) s0 ch src nx S -> c_reading (s_c _ S) = false -> r_fsm (s_r _ S) <> IDLE -> j = 1 ->
      port_rel kd (s_u _ s0) e -> phase kd e S o m j
  (* the CPU gets its answer in the next cycle *)
  | ph_read:
      o = None -> image base m (s_m _ S) -> bytes (s_m _ S) -> rest _ S -> posted _ (uview_of kd) S = false ->
      c_waiting (s_c _ S) = false -> c_reading (s_c _ S) = true -> ix (c_idx (s_c _ S)) -> port_rel kd (s_u _ S) e -> jw kd e (r_busy (s_r _ S)) ->
      (forall e2 z xt, port_rel kd e2 e -> latched kd (s_u _ S) = latched kd (ncyc (bus_design kd) (UrsaBusNet.words (w_idle j) z xt) e2)) ->
      c_idx (s_c _ S) = j -> phase kd e S o m j
  (* it gets the status 0, of the unit that has stored *)
  | ph_done ch src nx za zd pm0:
      o = Some (ch, za, zd) -> image base m pm0 -> bytes pm0 -> s_m _ S = flat_write pm0 za (size_chunk ch) zd ->
      storing kd e ch src nx za zd -> rest _ S -> posted _ (uview_of kd) S = false ->
      c_waiting (s_c _ S) = false -> c_reading (s_c _ S) = true -> ix (c_idx (s_c _ S)) -> j = 1 -> r_busy (s_r _ S) = false ->
      port_rel kd (s_u _ S) (resumed_at kd e nx) ->
      latched kd (s_u _ S) = Some st_idle -> phase kd e S o m j.

(** *** One wrapper *)

Section UNIT.

Variable kd: kdesign.
Variable f: RTL.function.
Hypothesis IN: In (kd, f) designs.
Let OK := BOK _ _ IN.
Let NR := NREP _ _ IN.
Let RQ := ROK _ _ IN.
Let NF := NOF _ _ IN.
Notation U := (kenv (bus_design kd)).
Notation uc := (ucyc_of kd).
Notation vw := (uview_of kd).

Lemma window_ix z: window z -> ix z.
Proof. unfold window, ix. lia. Qed.

Lemma calm_ok i: calm i -> in_ok i.
Proof. intros (A & B & _). split; apply window_ix; assumption. Qed.

Lemma idle_v w z xt u: c_ce w = 0 -> c_we w = 0 -> vw (uc w z xt u) = vw u.
Proof. apply (idle_uview kd OK RQ NF). Qed.

Lemma busy_status S e: port_rel kd (s_u _ S) e -> posted _ vw S = r_busy (s_r _ S) && match kget kd e (kreg_index KRstatus) with Some z => Z.eqb z 0 | None => false end.
Proof. intros P. unfold posted. rewrite (st_get kd _ _ P). reflexivity. Qed.

(** A cycle of a wrapper at rest that the CPU does not wait for. *)
Lemma quiet_cycle S e i: rest _ S -> posted _ vw S = false -> c_waiting (s_c _ S) = false -> ix (c_idx (s_c _ S)) -> port_rel kd (s_u _ S) e -> calm i ->
  let S' := wcycle kd i S in
  rest _ S' /\ posted _ vw S' = false /\ s_m _ S' = s_m _ S /\ s_r _ S' = s_r _ S /\ port_rel kd (s_u _ S') e /\ c_reading (s_c _ S') = false /\
  c_waiting (s_c _ S') = i_ar i && negb (c_reading (s_c _ S)) /\
  c_idx (s_c _ S') = (if i_ar i && negb (c_reading (s_c _ S)) then i_aridx i else c_idx (s_c _ S)) /\ posting kd S = None.
Proof.
  intros R P W X PR CA S'. pose proof CA as (_ & _ & NW).
  assert (RU: run U vw true S = false) by (unfold run; rewrite W; reflexivity).
  destruct (rest_idle U uc vw (kd_stores kd) hold true i S R (calm_ok i CA) NW X P RU) as (R' & M' & RR & ID). fold (wcycle kd i S) in *. fold S' in R', M', RR, ID.
  pose proof (idles_port kd OK _ _ e ID PR) as PR'.
  assert (LA: latch U vw true S = false) by (unfold latch; rewrite W; reflexivity).
  split; [exact R'|]. split; [rewrite (busy_status _ _ PR'), RR, <- (busy_status _ _ PR); exact P|]. split; [exact M'|]. split; [exact RR|]. split; [exact PR'|].
  unfold S', wcycle. cbn [step s_c cregs_next c_waiting c_reading c_idx]. unfold accept. rewrite W, LA, andb_true_r. split; [reflexivity|].
  split; [destruct (i_ar i && _); reflexivity|]. split; [reflexivity|]. unfold posting. rewrite P. reflexivity.
Qed.

(** The CPU waits, and the unit is not clocked in this cycle. *)
Lemma wait_cycle e S m j i: phase kd e S None m j -> r_fsm (s_r _ S) <> WRITE ->
  posted _ vw S = false -> c_waiting (s_c _ S) = true -> calm i -> ce U vw true S = false ->
  let S' := wcycle kd i S in phase kd e S' None m j /\ s_m _ S' = s_m _ S /\ posting kd S = None.
Proof.
  intros PH _ NP W CA CE S'. inversion PH as [s0 O IM BY R0 P0 M0 LI PR WA RE IX JW|O IM BY R P|s0 ch src nx za zd O|O IM BY R P WA|ch src nx za zd pm0 O]; try congruence.
  pose proof CA as (_ & _ & NW). pose proof (calm_ok i CA) as IO.
  assert (BY0: bytes (s_m _ s0)) by (rewrite M0; exact BY).
  pose proof (linv_step U uc vw (kd_stores kd) hold true idle_v s0 P0 BY0 (args_ok kd RQ NF (s_u _ s0)) i S LI IO NW CE) as LI'.
  fold (wcycle kd i S) in LI'. fold S' in LI'.
  pose proof (li_m _ _ _ _ _ LI') as M'. pose proof (li_busy _ _ _ _ _ LI') as B'. pose proof (li_busy _ _ _ _ _ LI) as B0. pose proof (li_ix _ _ _ _ _ LI) as X.
  assert (MM: s_m _ S' = s_m _ S) by congruence.
  assert (JW': jw kd e (r_busy (s_r _ S'))) by (rewrite B', <- B0; exact JW).
  split; [|split; [exact MM | unfold posting; rewrite NP; reflexivity]].
  assert (WE: we U i S = false).
  { unfold we, wr. rewrite NW. pose proof (li_fsm _ _ _ _ _ LI) as LF. destruct (r_fsm (s_r _ S)); try contradiction; reflexivity. }
  destruct (latch U vw true S) eqn:LA.
  - (* the answer: of a unit that has stopped, or BUSY *)
    assert (C: c_waiting (s_c _ S') = false /\ c_reading (s_c _ S') = true /\ c_idx (s_c _ S') = c_idx (s_c _ S)).
    { unfold S', wcycle. cbn [step s_c cregs_next c_waiting c_reading c_idx]. unfold accept. rewrite W, LA, andb_false_r. auto. }
    destruct C as (C1 & C2 & C3).
    apply ph_read; auto; try (rewrite MM; assumption).
    + exact (linv_rest _ _ _ _ _ LI' C1).
    + exact (linv_posted _ _ _ idle_v _ P0 _ LI').
    + rewrite C3. exact X.
    + exact (idles_port kd OK _ _ e (li_u _ _ _ _ _ LI') PR).
    + intros e2 z xt P2. subst j. change (s_u _ S') with (uc (w_ctl U vw true i S) (w_dat U vw (kd_stores kd) i S) (given U vw S) (s_u _ S)).
      rewrite (idle_word U vw true i S CE WE). destruct (idle_fields _ X) as (I1 & I2 & I3).
      eapply (port_same kd OK); try eassumption; try reflexivity. exact (idles_port kd OK _ _ e (li_u _ _ _ _ _ LI) PR).
    + congruence.
  - destruct (waits_on U uc vw (kd_stores kd) hold true i S W LA) as (C1 & C2 & C3). fold (wcycle kd i S) in C1, C2, C3. fold S' in C1, C2, C3.
    eapply ph_wait with (s0 := s0); eauto; try (rewrite MM; assumption); try congruence.
Qed.

(** The unit has its clock cycle.  [xt]: the answers from the latches. *)
Lemma tick_cycle_ok e S m j i:
  phase kd e S None m j -> posted _ vw S = false -> calm i -> ce U vw true S = true -> realizes base m ->
  (~ kready (existT _ kd e) -> forall xt, adapter_ok base m xt ->
     (exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None) /\ cycle_ok (existT _ kd e) (existT _ kd (ncyc kd xt e))) ->
  let S' := wcycle kd i S in
  j = 1 /\ ~ kready (existT _ kd e) /\ posting kd S = None /\ s_m _ S' = s_m _ S /\
  exists xt, adapter_ok base m xt /\ (exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None) /\
    phase kd (ncyc kd xt e) S' None m j.
Proof.
  intros PH NP CA CE REAL TK S'. pose proof CE as CE'. unfold ce in CE'. rewrite !andb_true_iff in CE'. destruct CE' as [[[F _] _] RU].
  destruct (run_waits U vw true S RU) as (W & X1 & LA). apply isst_iff in F.
  inversion PH as [s0 O IM BY R0 P0 M0 LI PR WA RE IX JW|O IM BY R P|s0 ch src nx za zd O|O IM BY R P WA|ch src nx za zd pm0 O]; try congruence.
  pose proof CA as (_ & _ & NW). pose proof (calm_ok i CA) as IO.
  pose proof (idles_port kd OK _ _ e (li_u _ _ _ _ _ LI) PR) as PS.
  assert (J: j = 1) by congruence.
  assert (NR0: ~ kready (existT _ kd e)).
  { intros [N1 N2]. unfold kgetu in N1, N2. cbn [projT1 projT2] in N1, N2. rewrite (st_get kd _ _ PS) in N1. rewrite (cmd_get kd _ _ PS) in N2.
    injection N2 as N2. pose proof (works U vw true S W LA NP F) as AR. unfold at_rest in AR. cbn [v_cmd v_status uview_of] in AR.
    rewrite N2, Z.eqb_refl in AR. cbn [andb] in AR. apply negb_false_iff, Z.eqb_eq in AR. apply N1. rewrite AR. reflexivity. }
  split; [exact J|]. split; [exact NR0|]. split; [unfold posting; rewrite NP; reflexivity|].
  assert (IM0: image base m (s_m _ s0)) by (rewrite M0; exact IM). assert (BY0: bytes (s_m _ s0)) by (rewrite M0; exact BY).
  pose proof (bus_adapter_ok base m _ REAL IM0) as AO. destruct (TK NR0 _ AO) as [RUN (CY1 & CY2)].
  destruct (unit_tick kd OK NR RQ NF hold true base s0 e PR i S LI IO NW CE RUN) as (_ & _ & _ & PR' & _ & M' & R' & _).
  destruct (linv_tick U uc vw (kd_stores kd) hold true idle_v s0 i S LI IO NW CE) as (_ & _ & _ & _ & _ & _ & BS).
  fold (wcycle kd i S) in PR', M', R', BS. fold S' in PR', M', R', BS.
  assert (MM: s_m _ S' = s_m _ S) by congruence. split; [exact MM|].
  exists (bus_adapter base (s_m _ s0)). split; [exact AO|]. split; [exact RUN|].
  destruct (waits_on U uc vw (kd_stores kd) hold true i S W LA) as (C1 & C2 & C3). fold (wcycle kd i S) in C1, C2, C3. fold S' in C1, C2, C3.
  assert (JW': jw kd (ncyc kd (bus_adapter base (s_m _ s0)) e) (r_busy (s_r _ S'))).
  { rewrite BS. pose proof (st_get kd _ _ PR) as G. cbn [v_status uview_of]. unfold kgetu in CY1, CY2. cbn [projT1 projT2] in CY1, CY2. destruct JW as (J1 & _ & _).
    destruct (Z.eqb_spec (stB kd (s_u _ s0) KRstatus) 1) as [E|NE].
    - assert (SB: kget kd e (kreg_index KRstatus) = Some st_busy) by (rewrite G, E; reflexivity). destruct (CY1 SB (J1 SB)) as [A B].
      split; [intros _; exact A|]. split; [intros _ Z; split; [exact A | exact (B Z)] | discriminate].
    - assert (SB: kget kd e (kreg_index KRstatus) <> Some st_busy) by (rewrite G; intros Z; injection Z as Z; contradiction). destruct (CY2 SB) as [A B].
      split; [intros _; exact A|]. split; [discriminate|]. intros _ Z. rewrite B in Z. discriminate Z. }
  destruct (posted _ vw S') eqn:P'.
  - apply ph_post; auto; try (rewrite MM; assumption); congruence.
  - eapply ph_wait with (s0 := S'); auto; try (rewrite MM; assumption); try congruence.
    apply linv_start; [exact R'|]. rewrite C3, X1. unfold ix. lia.
Qed.

(** The unit has stopped at a store: the machine takes it. *)
Lemma post_cycle e S m j i ch src nx za zd:
  phase kd e S None m j -> posted _ vw S = true -> calm i -> storing kd e ch src nx za zd ->
  let S' := wcycle kd i S in phase kd e S' (Some (ch, za, zd)) m j /\ posting kd S = Some (ch, za, zd).
Proof.
  intros PH P CA ST S'. pose proof CA as (_ & _ & NW). pose proof (calm_ok i CA) as IO.
  inversion PH as [s0 O IM BY R0 P0 M0 LI PR WA RE IX JW|O IM BY R _ WA RE IX J PR JW|s0 c1 src0 nx0 za0 zd0 O|O IM BY R P0 WA|c1 src0 nx0 za0 zd0 pm0 O]; try congruence.
  { exfalso. rewrite (linv_posted _ _ _ idle_v _ P0 _ LI) in P. discriminate. }
  destruct ST as (RDY & PO & RT & SR & G0 & G1). pose proof (re_fsm _ _ R) as F.
  assert (V: exists nd, List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc (vw (s_u _ S)))) (kd_stores kd) = Some (nd, (ch, src, nx)) /\
             v_ret (vw (s_u _ S)) = za /\ v_x (vw (s_u _ S)) src = zd).
  { unfold kposted, kgetu in PO. cbn [projT1 projT2] in PO.
    destruct (kget kd e (kreg_index KRstatus)) as [z|]; [|discriminate]. destruct (kget kd e (kreg_index KRpc)) as [pc|] eqn:PC; [|discriminate].
    destruct (Z.eqb z st_idle); [|discriminate].
    destruct (view_get kd _ _ (kreg_index KRpc) KRpc _ PR eq_refl PC) as [_ V2]. destruct (view_get kd _ _ (kreg_index KRret) KRret _ PR eq_refl RT) as [_ V3].
    destruct (view_get kd _ _ (kreg_index (KRpseudo src)) (KRpseudo src) _ PR (kreg_of_pseudo src) SR) as [MS V4].
    cbn [v_pc v_ret v_x uview_of]. rewrite V2, V3, MS, V4. destruct (List.find _ (kd_stores kd)) as [[nd t]|]; [|discriminate]. injection PO as ->. eauto. }
  destruct V as (nd & AT & V3 & V4).
  assert (PG: posting kd S = Some (ch, za, zd)).
  { unfold posting. rewrite P, F, AT, V3, V4. reflexivity. }
  split; [|exact PG].
  assert (X: ix (c_idx (s_c _ S))) by (rewrite IX; unfold ix; lia).
  pose proof (sinv_start U uc vw S R ch src nx WA IX X) as SI.
  assert (A1: 0 <= v_ret (vw (s_u _ S))) by (rewrite V3; exact G0). assert (A2: v_ret (vw (s_u _ S)) + size_chunk ch <= 2 ^ 64) by (rewrite V3; exact G1).
  pose proof (sinv_step U uc vw (kd_stores kd) hold true idle_v S P nd ch src nx AT A1 A2 i S SI IO NW ltac:(rewrite F; discriminate)) as SI'.
  assert (LA: latch U vw true S = false) by (rewrite (sinv_latch U uc vw true idle_v S P ch src nx S SI), F; reflexivity).
  destruct (waits_on U uc vw (kd_stores kd) hold true i S WA LA) as (_ & C2 & _).
  eapply ph_store with (s0 := S) (src := src) (nx := nx); eauto.
  - unfold storing. auto 7.
  - change (s_r U S') with (regs_next U vw (kd_stores kd) true i S). unfold regs_next, wr. rewrite F, NW, P. discriminate.
Qed.

(** And makes it. *)
Lemma store_cycle e S o m j i: phase kd e S (Some o) m j -> c_reading (s_c _ S) = false -> calm i ->
  let S' := wcycle kd i S in phase kd e S' (Some o) m j /\ posting kd S = None.
Proof.
  intros PH NRD CA S'. pose proof CA as (_ & _ & NW). pose proof (calm_ok i CA) as IO.
  inversion PH as [s0 O|O|s0 ch src nx za zd O IM BY P ST SI RE NI J PR|O|ch src nx za zd pm0 O IM BY M ST R P WA RE]; try discriminate; try congruence.
  injection O as ->. split.
  2: { unfold posting. destruct (isst (r_fsm (s_r _ S)) IDLE) eqn:E; [apply isst_iff in E; contradiction|]. rewrite andb_false_r. reflexivity. }
  pose proof ST as (RDY & PO & RT & SR & G0 & G1).
  assert (V: exists nd, List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc (vw (s_u _ s0)))) (kd_stores kd) = Some (nd, (ch, src, nx)) /\
             v_ret (vw (s_u _ s0)) = za /\ v_x (vw (s_u _ s0)) src = zd /\ kget kd e (kreg_index KRstatus) = Some 0).
  { unfold kposted, kgetu in PO. cbn [projT1 projT2] in PO.
    destruct (kget kd e (kreg_index KRstatus)) as [z|]; [|discriminate]. destruct (kget kd e (kreg_index KRpc)) as [pc|] eqn:PC; [|discriminate].
    destruct (Z.eqb_spec z st_idle) as [->|]; [|discriminate].
    destruct (view_get kd _ _ (kreg_index KRpc) KRpc _ PR eq_refl PC) as [_ V2]. destruct (view_get kd _ _ (kreg_index KRret) KRret _ PR eq_refl RT) as [_ V3].
    destruct (view_get kd _ _ (kreg_index (KRpseudo src)) (KRpseudo src) _ PR (kreg_of_pseudo src) SR) as [MS V4].
    cbn [v_pc v_ret v_x uview_of]. rewrite V2, V3, MS, V4. destruct (List.find _ (kd_stores kd)) as [[nd t]|]; [|discriminate]. injection PO as ->. eauto 6. }
  destruct V as (nd & AT & V3 & V4 & S0).
  assert (A1: 0 <= v_ret (vw (s_u _ s0))) by (rewrite V3; exact G0). assert (A2: v_ret (vw (s_u _ s0)) + size_chunk ch <= 2 ^ 64) by (rewrite V3; exact G1).
  destruct (si_wait _ _ _ _ _ _ _ _ SI) as [WA IX].
  destruct (state_eq (r_fsm (s_r _ S)) RESUME) as [F|F].
  - (* done *)
    destruct (sinv_last U uc vw (kd_stores kd) hold true idle_v s0 P ch src nx i S SI IO NW F) as (R' & P' & M' & (u2 & r2 & xt2 & (u1 & r1 & xt1 & ID & -> & E2) & -> & E1) & C1 & C2 & C3).
    fold (wcycle kd i S) in *. fold S' in R', P', M', E1, C1, C2, C3.
    assert (X1: ix 1) by (unfold ix; lia). pose proof (idles_port kd OK _ _ e ID PR) as P1.
    assert (ON: forall k, 0 <= k < 16 -> idx_on kd k) by (intros k K r _ E; destruct r; try reflexivity; cbn [kreg_index] in E; lia).
    destruct (port_write kd OK xt1 (kreg_index KRpc) 1 (Zpos nx) u1 e ltac:(unfold ix; cbn; lia) X1 (ON 2 ltac:(lia)) P1) as [P2 _].
    change (ncyc _ _ u1) with (uc (w_write (kreg_index KRpc) 1) (Zpos nx) xt1 u1) in P2. rewrite <- E2 in P2.
    destruct (port_write kd OK xt2 (kreg_index KRcmd) 1 cmd_resume u2 _ ltac:(unfold ix; cbn; lia) X1 (ON 0 ltac:(lia)) P2) as [P3 RD].
    change (ncyc _ _ u2) with (uc (w_write (kreg_index KRcmd) 1) cmd_resume xt2 u2) in P3, RD. rewrite <- E1 in P3, RD.
    assert (CM: kget kd e (kreg_index KRcmd) = Some 0) by exact (proj2 RDY).
    eapply ph_done with (src := src) (nx := nx) (pm0 := s_m _ s0); eauto.
    + rewrite M', V3, V4. reflexivity.
    + rewrite C3. exact X1.
    + change (s_r U S') with (regs_next U vw (kd_stores kd) true i S). unfold regs_next. rewrite F. reflexivity.
    + rewrite (RD 0 (ON 1 ltac:(lia))).
      * unfold UrsaBusNet.seen. change (Z.eqb 1 (kreg_index KRstatus)) with true. cbv iota.
        rewrite (put_get kd e _ _ KRcmd KRpc) by reflexivity. cbn [kreg_eq]. destruct (kreg_eq KRcmd KRpc); [discriminate|]. rewrite CM. reflexivity.
      * change 1 with (kreg_index KRstatus). rewrite (put_get kd e _ _ KRstatus KRpc) by reflexivity. destruct (kreg_eq KRstatus KRpc); [discriminate | exact S0].
  - pose proof (sinv_step U uc vw (kd_stores kd) hold true idle_v s0 P nd ch src nx AT A1 A2 i S SI IO NW F) as SI'.
    assert (LA: latch U vw true S = false).
    { rewrite (sinv_latch U uc vw true idle_v s0 P ch src nx S SI). unfold isst. destruct (state_eq _ _); [contradiction | reflexivity]. }
    destruct (waits_on U uc vw (kd_stores kd) hold true i S WA LA) as (_ & C2 & _).
    eapply ph_store with (s0 := s0) (src := src) (nx := nx); eauto.
    change (s_r U S') with (regs_next U vw (kd_stores kd) true i S). pose proof (si_fsm _ _ _ _ _ _ _ _ SI) as LF. unfold regs_next.
    destruct (r_fsm (s_r _ S)); try contradiction; [destruct (bvalid _ i S), (again _ S); discriminate | discriminate].
Qed.

End UNIT.

(** ** The board follows [words] *)

Notation nstate := (nstate asm).
Notation nstep := (nstep base designs false asm lib p1).
Notation facts := (facts base designs asm lib p1).
Let DT := Asm.semantics_determinate asm se.

Lemma in_designs u kd f: dunit_of designs u = Some (kd, f) -> In (kd, f) designs.
Proof. apply dunit_of_in. Qed.

(** The state of a quiet wrapper does not depend on the memory. *)
Lemma quiet_any kd e S pm: quiet kd e S -> quiet kd e (with_mem kd (parts_of kd S) pm).
Proof. intros [[R1 R2 R3 R4 R5 R6 R7] P W R X PR JW]. constructor; [constructor; assumption | exact P | exact W | exact R | exact X | exact PR | exact JW]. Qed.

Definition all_quiet (P: int -> Prop) (p: pdev) (W: bdev) : Prop :=
  forall u kd f, P u -> dunit_of designs u = Some (kd, f) ->
    exists w e2 e, W u = existT _ kd w /\ p u = existT _ kd e2 /\ port_rel kd e2 e /\ forall pm, quiet kd e (with_mem kd w pm).

(** The units of [words] hold the same registers.  The CPU waits for one of
    them, or for none. *)
Definition brel (n: nstate) (b: bstate) : Prop :=
  fst n = b_cpu b /\
  ((b_own b = None /\ image base (b_mem b) (b_pm b) /\ bytes (b_pm b) /\ all_quiet (fun _ => True) (snd n) (b_dev b)) \/
   exists u kd f w e2 e rs m j, dunit_of designs u = Some (kd, f) /\ b_dev b u = existT _ kd w /\ snd n u = existT _ kd e2 /\ port_rel kd e2 e /\
     Smallstep.at_external L (b_cpu b) (rs, m) /\ access (rs, m) u j None /\ window (Int.unsigned j) /\
     all_quiet (fun v => v <> u) (snd n) (b_dev b) /\ phase kd e (with_mem kd w (b_pm b)) (b_own b) m (Int.unsigned j)).

Lemma asks_access s rs m kk b u j: asks s rs m kk b u j -> access (rs, m) u j None.
Proof. intros (_ & FS & PC & AR). exact (access_read p1 kk b rs m u j FS PC AR). Qed.

Lemma access_mmio q u j o: access q u j o -> mmio_asm se q.
Proof. intros A. inv A; [eapply mmio_asm_read | eapply mmio_asm_write]; eauto. Qed.

Lemma read_or_write q u j v u' j': designs <> nil -> access q u j (Some v) -> access q u' j' None -> False.
Proof.
  intros NE A B. inv A; inv B.
  match goal with F1: Genv.find_symbol _ (mmio_write_ident ?k1) = Some ?b1, F2: Genv.find_symbol _ (mmio_read_ident ?k2) = Some ?b2 |- _ =>
    assert (E: b1 = b2) by congruence; rewrite E in F1; exact (read_not_write designs p1 RW k2 k1 b2 NE F2 F1) end.
Qed.

Lemma some_design u x: dunit_of designs u = Some x -> designs <> nil.
Proof. intros D E. rewrite E in D. discriminate. Qed.

Lemma real_of a n: facts a n -> realizes base (n_mem asm n).
Proof. intros F. exact (layout_realizes base _ (fc_lay _ _ _ _ _ _ _ F)). Qed.

(** If a unit has stopped at a store and the CPU reads its status, the
    store can be made: [words] can go on, and this is how. *)
Lemma words_store a n rs m u j kd f e2 e ch src nx:
  facts a n -> Smallstep.at_external L (fst n) (rs, m) -> access (rs, m) u j None -> Int.unsigned j = kreg_index KRstatus ->
  dunit_of designs u = Some (kd, f) -> snd n u = existT _ kd e2 -> port_rel kd e2 e -> kready (existT _ kd e) -> kposted (existT _ kd e) = Some (ch, src, nx) ->
  exists kk b za zd bl o m' s', Genv.find_symbol se (mmio_read_ident kk) = Some b /\ rs Asm.PC = Vptr b Ptrofs.zero /\
    asm_args (mmio_read_sig kk) rs m = Vint u :: Vint j :: nil /\ storing kd e ch src nx za zd /\ penc base bl o za /\
    Mem.valid_pointer m bl (Ptrofs.unsigned o) = true /\ Mem.store ch m bl (Ptrofs.unsigned o) (decode_mem base ch a zd) = Some m' /\
    Smallstep.after_external L (fst n) (asm_ret (mmio_read_sig kk) (decode base kk None st_idle) rs, m') s'.
Proof.
  intros FA AT AC IX DU PU PR RDY PO. pose proof (some_design _ _ DU) as NE.
  pose proof (real_of _ _ FA) as REAL. unfold n_mem in REAL. rewrite (at_mem asm _ _ _ AT) in REAL. cbn [snd] in REAL.
  destruct (fc_step _ _ _ _ _ _ _ FA) as [(x & r & _ & F)|(l & t & n' & NC & ST)]; [exfalso; exact (sd_final_noext DT _ _ _ F AT)|].
  destruct n as [s p]. cbn [fst snd] in *.
  assert (RW1: kready (whole (p u))) by (rewrite PU; apply (whole_ready _ _ _ PR); exact RDY).
  assert (PW: kposted (whole (p u)) = Some (ch, src, nx)) by (rewrite PU, (whole_posted _ _ _ PR); exact PO).
  inv ST.
  - exfalso. eapply (sd_at_external_nostep DT); eauto.
  - exfalso. match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N (access_mmio _ _ _ _ AC)) end.
  - destruct (NC u0 eq_refl).
  - destruct (NC u0 eq_refl).
  - exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
    match goal with F: Genv.find_symbol _ (mmio_read_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_read_sig ?k) rs m = _ |- _ => pose proof (access_read p1 _ _ _ _ _ _ F P A) as AC2 end.
    pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u0. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i.
    match goal with N: ~ _ |- _ => apply N end. split; [exact IX|]. split; [exact RW1 | rewrite PW; discriminate].
  - exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
    match goal with F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_write_sig ?k) rs m = _ |- _ => pose proof (access_write p1 _ _ _ _ _ _ _ F P A) as AC2 end.
    exact (read_or_write _ _ _ _ _ _ NE AC2 AC).
  - match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
    match goal with F: Genv.find_symbol _ (mmio_read_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_read_sig ?k) rs m = _ |- _ => pose proof (access_read p1 _ _ _ _ _ _ F P A) as AC2 end.
    pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u0. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i.
    match goal with Y: kposted (whole (p u)) = Some (?c, _, _) |- _ => tryif constr_eq c ch then fail else (rewrite PW in Y; injection Y as <- <- <-) end.
    match goal with ME: Mem.store _ _ _ _ _ = Some _, PE: penc _ _ _ _, VP: Mem.valid_pointer _ _ _ = true |- _ => rename ME into MS; rename PE into PA; rename VP into V0 end.
    destruct (ctl_get kd e2 e KRret PR eq_refl eq_refl) as (v1 & G1 & G2).
    match goal with G: kgetu (whole (p u)) (kreg_index KRret) = Some _ |- _ => rewrite PU, G2 in G; injection G as -> end.
    destruct (fc_src _ _ _ _ _ _ _ FA (rs, m) u j kd f e2 e ch src nx AT AC IX DU PU PR RDY PO) as (v2 & G3).
    pose proof (whole_get _ _ _ _ _ PR G3) as G4.
    match goal with G: kgetu (whole (p u)) (kreg_index (KRpseudo src)) = Some _ |- _ => rewrite PU in G; unfold whole, kgetu in G; cbn [projT1 projT2] in G; rewrite G4 in G; injection G as -> end.
    assert (V: forall k, 0 <= k < size_chunk ch -> Mem.valid_pointer m bl (Ptrofs.unsigned o + k) = true).
    { intros k Kr. apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Writable; [|constructor].
      destruct (Mem.store_valid_access_3 _ _ _ _ _ _ MS) as [RP _]. apply RP. lia. }
    pose proof (size_chunk_pos ch) as SZ. pose proof (address base m bl o _ REAL V0 PA) as AD.
    pose proof (valid_range _ _ _ _ REAL V0). pose proof (valid_range _ _ _ _ REAL (V (size_chunk ch - 1) ltac:(lia))).
    do 8 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [|split; [exact PA|]; split; [exact V0|]; split; [exact MS | eassumption]].
    split; [exact RDY|]. split; [exact PO|]. split; [exact G1|]. split; [exact G3|]. lia.
Qed.

(** *** The store in CompCert's memory and on the bus *)

Lemma flat_write_mod pm a n x y: 0 <= n -> x mod 256 ^ n = y mod 256 ^ n -> flat_write pm a n x = flat_write pm a n y.
Proof.
  intros N E. apply Axioms.functional_extensionality. intros z. unfold flat_write.
  destruct (zle a z), (zlt z (a + n)); try reflexivity. cbn [andb proj_sumbool].
  rewrite <- (byte_mod x n), <- (byte_mod y n), E by lia. reflexivity.
Qed.

Lemma mod_mod_pow z n k: 0 <= n <= k -> (z mod 256 ^ k) mod 256 ^ n = z mod 256 ^ n.
Proof.
  intros N. replace k with (n + (k - n)) by lia. rewrite Z.pow_add_r by lia.
  rewrite mod_mul by (apply Z.pow_pos_nonneg; lia). rewrite Z.mul_comm, Z.mod_add by (apply Z.pow_nonzero; lia). apply Zmod_mod.
Qed.

Lemma decode_mem_bits ch a z: bits_of base (decode_mem base ch a z) mod 256 ^ size_chunk ch = z mod 256 ^ size_chunk ch.
Proof.
  assert (I: forall n, 0 <= n <= 4 -> Int.unsigned (Int.repr z) mod 256 ^ n = z mod 256 ^ n).
  { intros n N. rewrite Int.unsigned_repr_eq. change Int.modulus with (256 ^ 4). apply mod_mod_pow. exact N. }
  assert (J: Int64.unsigned (Int64.repr z) mod 256 ^ 8 = z mod 256 ^ 8).
  { rewrite Int64.unsigned_repr_eq. change Int64.modulus with (256 ^ 8). apply mod_mod_pow. lia. }
  assert (K: bits_of base (UrsaDecode.word base a z) mod 256 ^ 8 = z mod 256 ^ 8).
  { destruct a as [b|]; [|exact J]. cbn [UrsaDecode.word bits_of]. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with (256 ^ 8). change M64 with (256 ^ 8).
    rewrite Zmod_mod, Zplus_mod_idemp_r. f_equal. lia. }
  destruct ch; cbn [decode_mem size_chunk]; try exact K; try (apply I; lia); cbn [bits_of].
  - rewrite Float32.to_of_bits. apply I. lia.
  - rewrite Float.to_of_bits. exact J.
Qed.

Lemma store_image ch m bl o a zd m' pm za: realizes base m -> image base m pm -> penc base bl o za -> Mem.valid_pointer m bl (Ptrofs.unsigned o) = true ->
  Mem.store ch m bl (Ptrofs.unsigned o) (decode_mem base ch a zd) = Some m' -> image base m' (flat_write pm za (size_chunk ch) zd).
Proof.
  intros REAL IM PE V ST. rewrite (address base m bl o za REAL V PE).
  rewrite <- (flat_write_mod pm _ (size_chunk ch) (bits_of base (decode_mem base ch a zd)) zd).
  - exact (image_store base m ch bl _ _ m' pm REAL IM ST).
  - pose proof (size_chunk_pos ch). lia.
  - apply decode_mem_bits.
Qed.

(** *** Updates *)

Lemma bupd_same W u x: bupd W u x u = x.
Proof. unfold bupd. destruct (Int.eq_dec u u); congruence. Qed.
Lemma bupd_other W u x v: v <> u -> bupd W u x v = W v.
Proof. unfold bupd. destruct (Int.eq_dec v u); congruence. Qed.
Lemma pupd_same p u x: pupd p u x u = x.
Proof. unfold pupd. destruct (Int.eq_dec u u); congruence. Qed.
Lemma pupd_other p u x v: v <> u -> pupd p u x v = p v.
Proof. unfold pupd. destruct (Int.eq_dec v u); congruence. Qed.

Lemma others_upd p W u x y: all_quiet (fun v => v <> u) p W -> all_quiet (fun v => v <> u) (pupd p u y) (bupd W u x).
Proof. intros Q v kd f N D. destruct (Q v kd f N D) as (w & e2 & e & A & B). exists w, e2, e. rewrite bupd_other, pupd_other by exact N. auto. Qed.
Lemma others_bupd p W u x: all_quiet (fun v => v <> u) p W -> all_quiet (fun v => v <> u) p (bupd W u x).
Proof. intros Q v kd f N D. destruct (Q v kd f N D) as (w & e2 & e & A & B). exists w, e2, e. rewrite bupd_other by exact N. auto. Qed.

(** All are quiet if the others are, and this one. *)
Lemma all_again p W u kd f S e2 e: dunit_of designs u = Some (kd, f) -> all_quiet (fun v => v <> u) p W ->
  p u = existT _ kd e2 -> port_rel kd e2 e -> quiet kd e S -> all_quiet (fun _ => True) p (bupd W u (existT _ kd (parts_of kd S))).
Proof.
  intros DU Q PU PR QS v kd' f' _ D. destruct (Int.eq_dec v u) as [->|N].
  - rewrite DU in D. injection D as <- <-. exists (parts_of kd S), e2, e. rewrite bupd_same. split; [reflexivity|]. split; [exact PU|]. split; [exact PR|].
    intros pm. apply quiet_any. exact QS.
  - destruct (Q v kd' f' N D) as (w & e3 & e4 & A & B). exists w, e3, e4. rewrite bupd_other by exact N. auto.
Qed.

(** *** One clock cycle of a wrapper *)

(** Its own state before: that of a quiet unit, or of the one that the CPU
    waits for. *)
Lemma cycle_follows a n s W pm o u kd w i:
  facts a n -> brel n (mkb s W pm o) -> is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = false ->
  (i_ar i = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) ->
  let S := with_mem kd w pm in let S' := wcycle kd i S in
  let b' := mkb s (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') (match posting kd S with Some x => Some x | None => o end) in
  brel n b' \/ exists n', nstep a (Clock u) n E0 n' /\ fst n' = fst n /\ brel n' b'.
Proof.
  intros FA [EC MODE] [[kd0 f] DU] WU CA NRD AR S S' b'. cbn [b_cpu b_dev b_pm b_own] in *. unfold b_mem in MODE. cbn [b_cpu] in MODE.
  assert (QUIET: forall e2 e, snd n u = existT _ kd e2 -> port_rel kd e2 e -> In (kd, f) designs -> quiet kd e S -> all_quiet (fun v => v <> u) (snd n) W ->
            (o = None /\ image base (asm_mem (snd s)) pm /\ bytes pm) ->
            dunit_of designs u = Some (kd, f) -> brel n b').
  { intros e2 e PU PR INN Q OT (O & IM & BY) DU'. destruct Q as [R P WA RE X PS JW].
    destruct (quiet_cycle kd f INN S e i R P WA X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & PG). fold S' in R', P', M', RR, PR', C1, C2, C3.
    split; [exact EC|]. unfold b'. cbn [b_cpu b_dev b_pm b_own]. rewrite PG. change (c_reading (s_c _ S)) with (c_reading (snd (fst w))) in C1, C3. rewrite NRD, andb_true_r in C1, C3.
    destruct (i_ar i) eqn:IA.
    - (* the CPU begins to wait *)
      right. destruct (AR eq_refl) as (rs & m & kk & bb & j & ASK & WIN & IX). pose proof (asks_access _ _ _ _ _ _ _ ASK) as AC. destruct ASK as (AT & _).
      assert (EM: asm_mem (snd s) = m) by exact (at_mem asm _ _ _ AT).
      exists u, kd, f, (parts_of kd S'), e2, e, rs, m, j. rewrite with_parts. split; [exact DU'|]. split; [apply bupd_same|]. split; [exact PU|]. split; [exact PR|].
      split; [exact AT|]. split; [exact AC|]. split; [exact WIN|]. split; [apply others_bupd; exact OT|]. rewrite <- EM.
      eapply ph_wait with (s0 := S'); auto; try (rewrite M'; assumption).
      + apply linv_start; [exact R'|]. rewrite C3, IX. apply window_ix. exact WIN.
      + rewrite C3. exact IX.
      + rewrite RR. exact JW.
    - left. split; [exact O|]. split; [rewrite M'; exact IM|]. split; [rewrite M'; exact BY|].
      eapply all_again; eauto. constructor; auto; [rewrite C3; exact X | rewrite RR; exact JW]. }
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & P0 & PR & AT & AC & WIN & OT & PH)].
  - left. destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & B & C & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. eapply QUIET; eauto using in_designs. intros v kd' f' _ D. exact (Q v kd' f' I D).
  - destruct (Int.eq_dec u u0) as [->|NE].
    + (* the unit that the CPU waits for *)
      rewrite DU in D0. injection D0 as -> ->. rewrite WU in W0. pose proof (f_equal (@projT1 _ _) W0) as EK. cbn [projT1] in EK. subst kd1.
      apply Eqdep.EqdepTheory.inj_pair2 in W0. subst w1. fold S in PH. pose proof (in_designs _ _ _ DU) as INN. assert (NRD2: c_reading (s_c _ S) = false) by exact NRD.
      assert (STAY: forall o', phase kd e S' o' m (Int.unsigned j) -> (match posting kd S with Some x => Some x | None => o end) = o' -> brel n b').
      { intros o' PH' E. split; [exact EC|]. right. unfold b'. cbn [b_cpu b_dev b_pm b_own]. rewrite E.
        exists u0, kd, f1, (parts_of kd S'), e2, e, rs, m, j. rewrite with_parts, bupd_same. repeat (split; [solve [auto using others_bupd]|]). exact PH'. }
      assert (ATN: Smallstep.at_external L (fst n) (rs, m)) by (rewrite EC; exact AT).
      assert (REAL: realizes base m).
      { pose proof (real_of _ _ FA) as X. unfold n_mem in X. rewrite EC, (at_mem asm _ _ _ AT) in X. exact X. }
      destruct o as [[[ch za] zd]|].
      * left. destruct (store_cycle kd f1 INN e S _ m _ i PH NRD CA) as [PH' PG]. eapply STAY; [exact PH' | rewrite PG; reflexivity].
      * destruct (posted _ (uview_of kd) S) eqn:PO.
        -- (* it has stopped at a store *)
           left. assert (J: Int.unsigned j = 1 /\ port_rel kd (s_u _ S) e /\ jw kd e (r_busy (s_r _ S))).
           { inversion PH; try congruence; [|auto]. exfalso.
             match goal with LI: linv _ _ _ _ _, Q0: posted _ _ _ = false |- _ => rewrite (linv_posted _ _ _ (idle_v kd f1 INN) _ Q0 _ LI) in PO end. discriminate. }
           destruct J as (J & PS & (J1 & J2 & J3)). rewrite (busy_status kd S e PS) in PO. apply andb_prop in PO as PO2. destruct PO2 as [B1 B2].
           destruct (kget kd e (kreg_index KRstatus)) as [z|] eqn:G; [|discriminate]. apply Z.eqb_eq in B2. subst z.
           destruct (J2 B1 eq_refl) as [CM KP]. destruct (kposted (existT _ kd e)) as [[[ch src] nx]|] eqn:KPO; [|congruence].
           assert (RDY: kready (existT _ kd e)) by (split; unfold kgetu; cbn [projT1 projT2]; [rewrite G; discriminate | exact CM]).
           destruct (words_store a n rs m u0 j kd f1 e2 e ch src nx FA ATN AC J DU P0 PR RDY KPO) as (kk & bb & za & zd & _ & _ & _ & _ & _ & _ & _ & STO & _).
           destruct (post_cycle kd f1 INN e S m _ i ch src nx za zd PH ltac:(rewrite (busy_status kd S e PS), G; exact PO) CA STO) as [PH' PG].
           eapply STAY; [exact PH' | rewrite PG; reflexivity].
        -- destruct (ce _ (uview_of kd) true S) eqn:CE.
           ++ (* it has its clock cycle *)
              right.
              destruct (tick_cycle_ok kd f1 INN e S m _ i PH PO CA CE REAL) as (J & NRY & PG & M' & xt & AO & (st & RD & K) & PH').
              { intros NRY xt AO. exact (fc_tick _ _ _ _ _ _ _ FA (rs, m) u0 j kd f1 e2 e xt ATN AC DU P0 PR NRY AO). }
              exists (fst n, pupd (snd n) u0 (pcyc (w_tick 0) 0 xt (snd n u0))). split; [|split; [reflexivity|]].
              ** destruct n as [s0 p]. cbn [fst snd] in *. eapply n_clock_wait with (q := (rs, m)) (i := j); eauto; [discriminate | exists (kd, f1); exact DU | | unfold ix; lia].
                 rewrite P0. intros X. apply NRY. apply (whole_ready _ _ _ PR). exact X.
              ** split; [exact EC|]. right. unfold b'. cbn [b_cpu b_dev b_pm b_own fst snd]. rewrite PG.
                 exists u0, kd, f1, (parts_of kd S'), (ncyc (bus_design kd) (UrsaBusNet.words (w_tick 0) 0 xt) e2), (ncyc kd xt e), rs, m, j.
                 rewrite with_parts, bupd_same, pupd_same, P0. split; [exact DU|]. split; [reflexivity|]. split; [reflexivity|].
                 split; [exact (proj1 (port_tick kd (BOK _ _ INN) xt st e2 e 0 0 ltac:(unfold ix; lia) RD K PR))|].
                 split; [exact AT|]. split; [exact AC|]. split; [exact WIN|]. split; [|exact PH'].
                 exact (others_upd _ _ _ _ _ OT).
           ++ left. assert (WA: c_waiting (s_c _ S) = true /\ r_fsm (s_r _ S) <> WRITE).
              { inversion PH; try congruence. split; [assumption|]. match goal with LI: linv _ _ _ _ _ |- _ => pose proof (li_fsm _ _ _ _ _ LI) as LF end.
                destruct (r_fsm (s_r _ S)); try contradiction; discriminate. }
              destruct WA as [WA NWR]. destruct (wait_cycle kd f1 INN e S m _ i PH NWR PO WA CA CE) as (PH' & _ & PG).
              eapply STAY; [exact PH' | rewrite PG; reflexivity].
    + (* another one *)
      left. destruct (OT u kd0 f NE DU) as (w0 & e3 & e4 & A & B & C & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
      apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0.
      assert (IA: i_ar i = false).
      { destruct (i_ar i) eqn:IA; [|reflexivity]. exfalso. destruct (AR eq_refl) as (rs2 & m2 & kk & bb & j2 & ASK & _). pose proof (asks_access _ _ _ _ _ _ _ ASK) as AC2.
        destruct ASK as (AT2 & _). pose proof (sd_at_external_determ DT _ _ _ AT AT2) as EQ. injection EQ as -> ->.
        exact (NE (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC))). }
      destruct (QQ pm) as [R P WA RE X PS JW]. pose proof (in_designs _ _ _ DU) as INN.
      destruct (quiet_cycle kd f INN S e4 i R P WA X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & PG). fold S' in R', P', M', RR, PR', C1, C2, C3. rewrite IA in C1, C3. cbn [andb] in C1, C3.
      split; [exact EC|]. right. unfold b'. cbn [b_cpu b_dev b_pm b_own]. rewrite PG, M'.
      exists u0, kd1, f1, w1, e2, e, rs, m, j. rewrite (bupd_other _ _ _ u0) by congruence. repeat (split; [solve [auto]|]). split; [|exact PH].
      intros v kd' f' N D. destruct (Int.eq_dec v u) as [->|N2].
      * rewrite DU in D. injection D as <- <-. exists (parts_of kd S'), e3, e4. rewrite bupd_same. split; [reflexivity|]. split; [exact B|]. split; [exact C|].
        intros pm2. apply quiet_any. constructor; auto; [rewrite C3; exact X | rewrite RR; exact JW].
      * rewrite bupd_other by exact N2. exact (OT v kd' f' N D).
Qed.

Lemma others_pupd p W u y: all_quiet (fun v => v <> u) p W -> all_quiet (fun v => v <> u) (pupd p u y) W.
Proof. intros Q v kd f N D. destruct (Q v kd f N D) as (w & e2 & e & A & B). exists w, e2, e. rewrite pupd_other by exact N. auto. Qed.

(** The CPU does not read, instead of a store, the status of a unit that has
    stopped at one: the unit has not run yet, and has 0 in [ret], so [words]
    could not go on. *)
Lemma not_at_store a n rs m u j kd f e2 e (S: wsys kd):
  facts a n -> Smallstep.at_external L (fst n) (rs, m) -> access (rs, m) u j None -> dunit_of designs u = Some (kd, f) ->
  snd n u = existT _ kd e2 -> port_rel kd e2 e -> port_rel kd (s_u _ S) e -> posted _ (uview_of kd) S = false -> jw kd e (r_busy (s_r _ S)) ->
  ~ (Int.unsigned j = kreg_index KRstatus /\ kready (whole (snd n u)) /\ kposted (whole (snd n u)) <> None).
Proof.
  intros FA AT AC DU P0 PR PS PO JW (IX & RDY & KP). rewrite P0 in RDY, KP. apply (whole_ready _ _ _ PR) in RDY. rewrite (whole_posted _ _ _ PR) in KP.
  assert (REAL: realizes base m).
  { pose proof (real_of _ _ FA) as X. unfold n_mem in X. rewrite (at_mem asm _ _ _ AT) in X. exact X. }
  destruct (kposted (existT _ kd e)) as [[[ch src] nx]|] eqn:KPO; [|congruence].
  destruct (words_store a n rs m u j kd f e2 e ch src nx FA AT AC IX DU P0 PR RDY KPO) as (_ & _ & za & zd & bl & ofs & _ & _ & _ & _ & _ & (_ & _ & RT & _) & PE & V0 & _).
  destruct JW as (_ & _ & J3).
  assert (S0: kget kd e (kreg_index KRstatus) = Some 0).
  { unfold kposted, kgetu in KPO. cbn [projT1 projT2] in KPO. destruct (kget kd e (kreg_index KRstatus)) as [z|]; [|discriminate].
    destruct (kget kd e (kreg_index KRpc)); [|discriminate]. destruct (Z.eqb_spec z st_idle) as [->|]; [reflexivity | discriminate]. }
  assert (B0: r_busy (s_r _ S) = false).
  { rewrite (busy_status kd S e PS), S0 in PO. rewrite andb_true_r in PO. exact PO. }
  rewrite (J3 B0 S0 (proj2 RDY)) in RT. injection RT as <-.
  pose proof (address base m bl ofs 0 REAL V0 PE). pose proof (valid_range _ _ _ _ REAL V0). lia.
Qed.

(** *** The CPU gets its answer *)

Lemma answer_follows a n s rs m m' s' W pm o u kd w i kk bb j bits:
  facts a n -> brel n (mkb s W pm o) -> asks s rs m kk bb u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = true ->
  plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees a o m m' ->
  Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
  let S' := wcycle kd i (with_mem kd w pm) in let b' := mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') None in
  exists n', nstep a (read_label u j bits) n E0 n' /\ fst n' = s' /\ brel n' b'.
Proof.
  intros FA [EC MODE] ASK [[kd0 f] DU] WU CA RD PL SEES AF S' b'. cbn [b_cpu b_dev b_pm b_own] in *.
  pose proof (asks_access _ _ _ _ _ _ _ ASK) as AC2. destruct ASK as (AT & FS & PC & ARG).
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & D0 & W0 & P0 & PR & AT1 & AC & WIN & OT & PH)].
  { exfalso. destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. pose proof (qu_read _ _ _ (QQ pm)) as X. change (c_reading (snd (fst w)) = false) in X. congruence. }
  pose proof (sd_at_external_determ DT _ _ _ AT AT1) as EQ. injection EQ as <- <-.
  pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u0. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst j1.
  rewrite DU in D0. injection D0 as -> ->. rewrite WU in W0. pose proof (f_equal (@projT1 _ _) W0) as EK. cbn [projT1] in EK. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in W0. subst w1. set (S := with_mem kd w pm) in *. pose proof (in_designs _ _ _ DU) as INN.
  assert (RD2: c_reading (s_c _ S) = true) by exact RD.
  assert (ATN: Smallstep.at_external L (fst n) (rs, m)) by (rewrite EC; exact AT).
  assert (REAL: realizes base m).
  { pose proof (real_of _ _ FA) as X. unfold n_mem in X. rewrite EC, (at_mem asm _ _ _ AT) in X. exact X. }
  assert (EM: asm_mem (snd s') = m') by exact (proj2 (ext_mem asm p1 _ _ _ _ AT AF)).
  assert (WJ: wire j = Int.unsigned j) by (apply wire_small; unfold window in WIN; lia).
  destruct n as [s0 p]. cbn [fst snd] in *. subst s0.
  inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE|O IM BY R P1 WA RE|s1 ch src nx za zd O IM BY P1 ST SI RE|O IM BY R PO WA _ X PS JW SH|ch src nx za zd pm0 O IM BY MS ST R PO WA _ X J BF PS LT]; try congruence.
  - (* what a register holds, or BUSY *)
    subst o. cbn [cpu_sees] in SEES. subst m'.
    destruct (quiet_cycle kd f1 INN S e i R PO WA X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & _). fold S' in R', P', M', RR, PR', C1, C2, C3. rewrite RD2, andb_false_r in C1, C3.
    assert (PLAT: plat (pcyc (w_idle (wire j)) 0 (fun _ _ _ => 0) (p u)) = Some bits).
    { rewrite P0, WJ. unfold plat, pcyc. cbn [projT1 projT2]. rewrite <- (SH e2 0 (fun _ _ _ => 0) PR). exact PL. }
    exists (s', pupd p u (pcyc (w_idle (wire j)) 0 (fun _ _ _ => 0) (p u))). split; [|split; [reflexivity|]].
    + eapply n_read; eauto; [exists (kd, f1); exact DU|]. exact (not_at_store a (s, p) rs m u j kd f1 e2 e S FA AT AC DU P0 PR PS PO JW).
    + split; [reflexivity|]. left. unfold b', b_mem. cbn [b_cpu b_dev b_pm b_own snd]. rewrite EM, M'. split; [reflexivity|]. split; [exact IM|]. split; [exact BY|].
      eapply all_again; [exact DU | apply others_pupd; exact OT | rewrite pupd_same, P0; reflexivity | |].
      * exact (proj1 (port_idle kd (BOK _ _ INN) (fun _ _ _ => 0) (wire j) 0 e2 e (wire_ix j) PR)).
      * constructor; auto; [rewrite C3; exact X | rewrite RR; exact JW].
  - (* the status 0, after a store *)
    subst o. destruct SEES as (bl & ofs & PE & V0 & MST).
    destruct (quiet_cycle kd f1 INN S _ i R PO WA X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & _). fold S' in R', P', M', RR, PR', C1, C2, C3. rewrite RD2, andb_false_r in C1, C3.
    pose proof ST as (RDY & KPO & RT & SR & _).
    assert (B0: bits = st_idle) by (unfold plat in PL; cbn [projT1 projT2] in PL; change (latched kd (s_u _ S) = Some bits) in PL; congruence). subst bits.
    assert (IX: Int.unsigned j = kreg_index KRstatus) by exact J.
    unfold prov_at in AF. rewrite (status_no_data j IX) in AF.
    replace (read_label u j st_idle) with Cpu by (unfold read_label; rewrite andb_false_r; reflexivity).
    assert (X1: ix 1) by (unfold ix; lia).
    assert (ON: forall k, 0 <= k < 16 -> idx_on kd k) by (intros k K r _ E; destruct r; try reflexivity; cbn [kreg_index] in E; lia).
    eexists (s', _). split; [|split; [reflexivity|]].
    + eapply n_store with (w1 := 1) (w2 := 1) (xt1 := fun _ _ _ => 0) (xt2 := fun _ _ _ => 0); try eassumption; try (exists (kd, f1); exact DU).
      * rewrite P0. apply (whole_ready _ _ _ PR). exact RDY.
      * rewrite P0, (whole_posted _ _ _ PR). exact KPO.
      * rewrite P0. exact (whole_get _ _ _ _ _ PR RT).
      * rewrite P0. exact (whole_get _ _ _ _ _ PR SR).
    + split; [reflexivity|]. left. unfold b', b_mem. cbn [b_cpu b_dev b_pm b_own snd]. rewrite EM, M', MS. split; [reflexivity|].
      split; [exact (store_image ch m bl ofs a zd m' pm0 za REAL IM PE V0 MST)|].
      split. { intros z. unfold flat_write. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply BY]. }
      eapply all_again; [exact DU | apply others_pupd; exact OT | rewrite pupd_same, P0; reflexivity | |].
      * unfold pcyc. cbn [projT1 projT2].
        apply (port_write kd (BOK _ _ INN)); [unfold ix; cbn; lia | exact X1 | apply (ON 0); lia |].
        apply (port_write kd (BOK _ _ INN)); [unfold ix; cbn; lia | exact X1 | apply (ON 2); lia | exact PR].
      * constructor; auto; [rewrite C3; exact X|]. rewrite RR, BF. apply jw_resumed.
        unfold kposted, kgetu in KPO. cbn [projT1 projT2] in KPO. destruct (kget kd e (kreg_index KRstatus)) as [z|]; [|discriminate].
        destruct (kget kd e (kreg_index KRpc)); [|discriminate]. destruct (Z.eqb_spec z st_idle) as [->|]; [reflexivity | discriminate].
Qed.

(** *** The CPU writes a register *)

Lemma write_follows a n s rs m s' W pm o u kd w i kk bb j v:
  facts a n -> brel n (mkb s W pm o) ->
  Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some bb -> rs Asm.PC = Vptr bb Ptrofs.zero ->
  asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
  window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false -> encodes (penc base) v (i_wdata i) ->
  Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
  let S' := wcycle kd i (with_mem kd w pm) in let b' := mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') o in
  exists n', nstep a Cpu n E0 n' /\ fst n' = s' /\ brel n' b'.
Proof.
  intros FA [EC MODE] AT FS PC ARG [[kd0 f] DU] WU WIN WI2 IW IX IA ENC AF S' b'. cbn [b_cpu b_dev b_pm b_own] in *.
  pose proof (access_write p1 kk _ _ _ _ _ _ FS PC ARG) as AC2. pose proof (some_design _ _ DU) as NE.
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & D0 & W0 & P0 & PR & AT1 & AC & _)].
  2: { exfalso. pose proof (sd_at_external_determ DT _ _ _ AT AT1) as EQ. injection EQ as <- <-. exact (read_or_write _ _ _ _ _ _ NE AC2 AC). }
  destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & P0 & PR & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
  apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. pose proof (in_designs _ _ _ DU) as INN. set (S := with_mem kd w pm) in *.
  destruct (QQ pm) as [R PO WA RE X PS JW]. fold S in R, PO, WA, RE, X, PS, JW.
  assert (EM: asm_mem (snd s) = m /\ asm_mem (snd s') = m) by exact (ext_mem asm p1 _ _ _ _ AT AF). destruct EM as [EM1 EM2].
  assert (WJ: wire j = Int.unsigned j) by (apply wire_small; unfold window in WIN; lia).
  destruct (fc_acc _ _ _ _ _ _ _ FA (rs, m) u j (Some v) kd f ltac:(rewrite EC; exact AT) AC2 DU) as [ON AC3]. destruct (AC3 ltac:(discriminate)) as [RDW _].
  destruct n as [s0 p]. cbn [fst snd] in *. subst s0. rewrite P0 in RDW. apply (whole_ready _ _ _ PR) in RDW. destruct RDW as [NB CM].
  unfold kgetu in NB, CM. cbn [projT1 projT2] in NB, CM.
  destruct (rest_write (kenv (bus_design kd)) (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i S R IW) as (R' & M' & U'). fold (wcycle kd i S) in R', M', U'. fold S' in R', M', U'.
  assert (JX: ix (Int.unsigned j)) by (apply window_ix; exact WIN).
  assert (PR': port_rel kd (s_u _ S') (kput kd e (Int.unsigned j) (i_wdata i))).
  { rewrite U', IX. exact (proj1 (port_write kd (BOK _ _ INN) _ (Int.unsigned j) _ (i_wdata i) _ e JX X ON PS)). }
  assert (BF: r_busy (s_r _ S') = r_busy (s_r _ S)).
  { change (s_r _ S') with (regs_next (kenv (bus_design kd)) (uview_of kd) (kd_stores kd) true i S). unfold regs_next, wr. rewrite (re_fsm _ _ R), IW. reflexivity. }
  assert (LA: latch _ (uview_of kd) true S = false) by (unfold latch; rewrite WA; reflexivity).
  assert (C: c_waiting (s_c _ S') = false /\ c_reading (s_c _ S') = false /\ c_idx (s_c _ S') = c_idx (s_c _ S)).
  { unfold S', wcycle. cbn [step s_c cregs_next c_waiting c_reading c_idx]. unfold accept. rewrite IA, LA. auto. }
  destruct C as (C1 & C2 & C3).
  (* the status and the return value stay as they are *)
  assert (KEEP: forall r, r = KRstatus \/ r = KRret -> kget kd (kput kd e (Int.unsigned j) (i_wdata i)) (kreg_index r) = kget kd e (kreg_index r)).
  { intros r HR. destruct (kreg_of_widx (Int.unsigned j)) as [r'|] eqn:KW; [|unfold kput; rewrite KW; reflexivity].
    rewrite (put_get kd e _ _ r r' KW) by (destruct HR as [->| ->]; reflexivity). destruct (kreg_eq r r') as [<-|]; [|reflexivity]. exfalso.
    unfold kreg_of_widx in KW. destruct (kreg_of_idx (Int.unsigned j)) as [r1|]; [|discriminate]. destruct HR as [->| ->]; destruct r1; discriminate. }
  assert (P': posted _ (uview_of kd) S' = false).
  { rewrite (busy_status kd S' _ PR'), BF, (KEEP KRstatus (or_introl eq_refl)), <- (busy_status kd S e PS). exact PO. }
  assert (JW': jw kd (kput kd e (Int.unsigned j) (i_wdata i)) (r_busy (s_r _ S'))).
  { unfold jw, jw_of. rewrite BF, (KEEP KRstatus (or_introl eq_refl)), (KEEP KRret (or_intror eq_refl)). destruct JW as (J1 & J2 & J3).
    split; [intros B; destruct (NB B)|]. split.
    - intros B S0. exfalso. rewrite (busy_status kd S e PS), B, S0 in PO. discriminate PO.
    - intros B S0 _. exact (J3 B S0 CM). }
  eexists (s', _). split; [|split; [reflexivity|]].
  - eapply n_write with (w := 0) (xt := fun _ _ _ => 0) (z := i_wdata i); try eassumption; [exists (kd, f); exact DU | unfold ix; lia].
  - split; [reflexivity|]. left. unfold b', b_mem in *. cbn [b_cpu b_dev b_pm b_own snd] in *. rewrite EM1 in IM. rewrite EM2, M'. split; [exact O|]. split; [exact IM|]. split; [exact BY|].
    eapply all_again; [exact DU | apply others_pupd; intros v0 kd' f' _ D; exact (Q v0 kd' f' I D) | rewrite pupd_same, P0; reflexivity | |].
    + unfold pcyc. cbn [projT1 projT2]. rewrite WJ. exact (proj1 (port_write kd (BOK _ _ INN) _ (Int.unsigned j) 0 (i_wdata i) e2 e JX ltac:(unfold ix; lia) ON PR)).
    + constructor; auto. rewrite C3. exact X.
Qed.

(** ** Every step *)

Theorem board_follows a n l b t b':
  facts a n -> brel n b -> bstep a l b t b' -> bplaced b b' ->
  (t = E0 /\ b_mem b' = b_mem b /\ brel n b') \/ exists l' n', nstep a l' n t n' /\ nplaced base asm n n' /\ brel n' b'.
Proof.
  intros FA BR ST PL. pose proof BR as [EC MODE].
  assert (PLN: forall n', fst n' = b_cpu b' -> nplaced base asm n n').
  { intros n' E. unfold nplaced, n_mem. rewrite EC, E. exact PL. }
  inv ST; cbn [b_cpu b_dev b_pm b_own] in *.
  - (* the CPU *)
    right. destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & _ & _ & _ & _ & AT1 & _)];
      [|exfalso; eapply (sd_at_external_nostep DT); eauto].
    destruct n as [s0 p]. cbn [fst snd] in *. subst s0. exists Cpu, (s', p). split; [apply n_prog; assumption|]. split; [apply PLN; reflexivity|].
    split; [reflexivity|]. left. auto.
  - right. destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & _ & _ & _ & _ & AT1 & AC & _)].
    2: { exfalso. match goal with A: Smallstep.at_external _ _ q, N: ~ mmio_asm _ q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT1) in N; exact (N (access_mmio _ _ _ _ AC)) end. }
    destruct n as [s0 p]. cbn [fst snd] in *. subst s0. exists Cpu, (s', p). split; [eapply n_lib; eauto|]. split; [apply PLN; reflexivity|].
    split; [reflexivity|]. left. auto.
  - destruct (cycle_follows a n s W pm o u kd w i FA BR ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [X|(n' & X1 & X2 & X3)].
    + left. auto.
    + right. exists (Clock u), n'. split; [exact X1|]. split; [apply PLN; cbn [b_cpu]; congruence | exact X3].
  - right. edestruct answer_follows as (n' & X1 & X2 & X3); eauto. exists (read_label u j bits), n'. split; [exact X1|]. split; [apply PLN; exact X2 | exact X3].
  - right. edestruct write_follows as (n' & X1 & X2 & X3); eauto. exists Cpu, n'. split; [exact X1|]. split; [apply PLN; exact X2 | exact X3].
Qed.

(** *** Nothing holds it up *)

Lemma after_any s sg v v2 rs m s': Smallstep.after_external L s (asm_ret sg v rs, m) s' -> exists s2, Smallstep.after_external L s (asm_ret sg v2 rs, m) s2.
Proof.
  intros A. destruct s as [nb a1], s' as [nb' a']. cbn in A. destruct A as [A ->]. inv A. eexists (nb, _). split; [|reflexivity].
  econstructor; [assumption|]. rewrite asm_ret_sp in *. eassumption.
Qed.

(** In the cycle in which a wrapper has the answer, the CPU is at its read, and
    can take it. *)
Theorem board_answers a n b u kd w:
  facts a n -> brel n b -> is_unit designs u -> b_dev b u = existT _ kd w -> c_reading (snd (fst w)) = true ->
  exists rs m kk bb j bits m' s', asks (b_cpu b) rs m kk bb u j /\ plat (existT _ kd (fst (fst (fst w)))) = Some bits /\ cpu_sees a (b_own b) m m' /\
    Smallstep.after_external L (b_cpu b) (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s'.
Proof.
  intros FA BR IU WU RD. destruct b as [s W pm o]. cbn [b_cpu b_dev b_pm b_own] in *.
  destruct BR as [EC MODE]. pose proof IU as [[kd0 f] DU]. cbn [b_cpu b_dev b_pm b_own] in *.
  assert (NQ: forall e, ~ quiet kd e (with_mem kd w pm)) by (intros e QQ; pose proof (qu_read _ _ _ QQ) as X; change (c_reading (snd (fst w)) = false) in X; congruence).
  destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & P0 & PR & AT & AC & WIN & OT & PH)].
  { exfalso. destruct (Q u kd0 f I DU) as (w0 & e2 & e & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. exact (NQ _ (QQ pm)). }
  destruct (Int.eq_dec u u0) as [->|NE].
  2: { exfalso. destruct (OT u kd0 f NE DU) as (w0 & e3 & e4 & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. exact (NQ _ (QQ pm)). }
  rewrite DU in D0. injection D0 as -> ->. rewrite WU in W0. pose proof (f_equal (@projT1 _ _) W0) as EK. cbn [projT1] in EK. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in W0. subst w1. pose proof (in_designs _ _ _ DU) as INN.
  assert (ATN: Smallstep.at_external L (fst n) (rs, m)) by (rewrite EC; exact AT).
  assert (GO: forall kk bb bits v m' s1, asks s rs m kk bb u0 j -> plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees a o m m' ->
             Smallstep.after_external L s (asm_ret (mmio_read_sig kk) v rs, m') s1 ->
             exists rs m kk bb j bits m' s', asks s rs m kk bb u0 j /\ plat (existT _ kd (fst (fst (fst w)))) = Some bits /\ cpu_sees a o m m' /\
               Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s').
  { intros kk bb bits v m' s1 ASK PL SE AF. destruct (after_any _ _ _ (decode base kk (prov_at j a) bits) _ _ _ AF) as (s2 & AF2). exists rs, m, kk, bb, j, bits, m', s2. auto. }
  set (S := with_mem kd w pm) in *. assert (RD2: c_reading (s_c _ S) = true) by exact RD.
  inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE|O IM BY R P1 WA RE|s1 ch src nx za zd O IM BY P1 ST SI RE|O IM BY R PO WA _ X PS JW SH|ch src nx za zd pm0 O IM BY MS ST R PO WA _ X J BF PS LT]; try congruence.
  - assert (BT: exists bits, plat (existT _ kd (fst (fst (fst w)))) = Some bits) by (exact (port_shows kd (s_u _ S) e PS)). destruct BT as (bits & BT).
    pose proof (not_at_store a n rs m u0 j kd f1 e2 e S FA ATN AC DU P0 PR PS PO JW) as NS.
    destruct (fc_step _ _ _ _ _ _ _ FA) as [(x & r & _ & F)|(l & t & n' & NC & STP)]; [exfalso; exact (sd_final_noext DT _ _ _ F ATN)|].
    destruct n as [s0 p]. cbn [fst snd] in *. subst s0. inv STP.
    + exfalso. eapply (sd_at_external_nostep DT); eauto.
    + exfalso. match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N (access_mmio _ _ _ _ AC)) end.
    + destruct (NC u eq_refl).
    + destruct (NC u eq_refl).
    + match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
      match goal with F: Genv.find_symbol _ (mmio_read_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_read_sig ?k) rs m = _ |- _ => pose proof (access_read p1 _ _ _ _ _ _ F P A) as AC2 end.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i.
      eapply GO with (m' := m); eauto; [repeat split; eassumption | reflexivity].
    + exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
      match goal with F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_write_sig ?k) rs m = _ |- _ => pose proof (access_write p1 _ _ _ _ _ _ _ F P A) as AC2 end.
      exact (read_or_write _ _ _ _ _ _ (some_design _ _ DU) AC2 AC).
    + exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
      match goal with F: Genv.find_symbol _ (mmio_read_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_read_sig ?k) rs m = _ |- _ => pose proof (access_read p1 _ _ _ _ _ _ F P A) as AC2 end.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i.
      apply NS. split; [assumption|]. split; [assumption | congruence].
  - pose proof ST as (RDY & KPO & RT & SR & _).
    destruct (words_store a n rs m u0 j kd f1 e2 e ch src nx FA ATN AC J DU P0 PR RDY KPO) as (kk & bb & za1 & zd1 & bl & ofs & m' & s1 & F & PC & AR1 & (_ & _ & RT1 & SR1 & _) & PE & V0 & MST & AF).
    assert (za1 = za) by congruence. assert (zd1 = zd) by congruence. subst za1 zd1. rewrite EC in AF.
    eapply GO; [exact (conj AT (conj F (conj PC AR1))) | exact LT | subst o; exists bl, ofs; split; [exact PE | split; [exact V0 | exact MST]] | exact AF].
Qed.

(** Each wrapper can have its next clock cycle, whatever comes from the
    memory's bus; if it is that of an answer, the CPU can take it. *)
Theorem board_clocks a n b u kd w i:
  facts a n -> brel n b -> is_unit designs u -> b_dev b u = existT _ kd w -> calm i ->
  (i_ar i = true -> c_reading (snd (fst w)) = false -> exists rs m kk bb j, asks (b_cpu b) rs m kk bb u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) ->
  exists l b', bstep a l b E0 b' /\ (l = Clock u \/ exists j bits, l = read_label u j bits) /\
    b_dev b' u = existT _ kd (parts_of kd (wcycle kd i (with_mem kd w (b_pm b)))) /\ b_pm b' = s_m _ (wcycle kd i (with_mem kd w (b_pm b))).
Proof.
  intros FA BR IU WU CA AR. destruct b as [s W pm o]. cbn [b_cpu b_dev b_pm b_own] in *.
  destruct (c_reading (snd (fst w))) eqn:RD.
  2: { eexists (Clock u), _. split; [eapply b_cycle; eauto|]. split; [left; reflexivity|]. cbn [b_dev b_pm]. rewrite bupd_same. auto. }
  destruct (board_answers a n _ u kd w FA BR IU WU RD) as (rs & m & kk & bb & j & bits & m' & s' & ASK & PL & SE & AF). cbn [b_cpu b_own] in *.
  eexists (read_label u j bits), _. split; [eapply b_answer; eauto|]. split; [right; eauto|]. cbn [b_dev b_pm]. rewrite bupd_same. auto.
Qed.

(** The CPU is at the end, or can go on, or waits for a wrapper. *)
Theorem board_cpu a n b: facts a n -> brel n b ->
  (* the interconnect has room for the registers that the program uses *)
  (forall q u j v, Smallstep.at_external L (b_cpu b) q -> access q u j (Some v) -> window (Int.unsigned j)) ->
  (exists i, bfinal b i) \/ (exists t b', bstep a Cpu b t b' /\ bplaced b b') \/
  (exists rs m kk bb u j, asks (b_cpu b) rs m kk bb u j /\ is_unit designs u) \/ no_space base designs false asm lib p1 a n.
Proof.
  intros FA BR WIN. destruct (fc_step _ _ _ _ _ _ _ FA) as [F|(l & t & n' & NC & STP)]; [left; destruct F as (x & r & F1 & F2); exists x, r; rewrite <- (proj1 BR); auto|]. right.
  destruct (classic (cpu_can base designs false asm lib p1 a n)) as [(l1 & t1 & n1 & NC1 & ST1 & PL)|N].
  2: { right. right. split; [exists l, t, n'; auto|]. intros l1 t1 n1 NC1 ST1 PL. apply N. exists l1, t1, n1. auto. }
  clear l t n' NC STP. destruct b as [s W pm o]. destruct BR as [EC MODE]. cbn [b_cpu b_dev b_pm b_own] in *.
  assert (IMG: forall m', layout base m' -> exists pm', image base m' pm' /\ bytes pm').
  { intros m' LAY. destruct (image_exists base m' (layout_realizes base _ LAY)) as (q & Q). exists (fun z => q z mod 256). split; [|intros z; apply Z.mod_pos_bound; lia].
    intros bl ofs mv LB. specialize (Q _ _ _ LB). unfold byte_ok in *; destruct mv as [|by0|v q0 n0]; [exact I | rewrite Q; apply Z.mod_small; apply Byte.unsigned_range |].
    destruct Q as [Q|Q]; [left; exact Q | right; rewrite Q; apply Zmod_mod]. }
  pose proof (nstep_layout base designs false asm lib p1 a l1 n t1 n1 ST1 PL (fc_lay _ _ _ _ _ _ _ FA)) as LAY.
  destruct n as [s0 p]. cbn [fst snd] in *. subst s0. inv ST1.
  - left. destruct (IMG _ LAY) as (pm' & IM & BY). exists t1, (mkb s' W pm' o). split; [apply b_prog; assumption | exact PL].
  - left. destruct (IMG _ LAY) as (pm' & IM & BY). exists t1, (mkb s' W pm' o). split; [eapply b_lib; eauto | exact PL].
  - destruct (NC1 u eq_refl).
  - destruct (NC1 u eq_refl).
  - right. left. exists rs, m, kk, b, u, i. split; [repeat split; assumption | assumption].
  - (* a write: the wrapper takes it at once *)
    left. match goal with F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_write_sig ?k) rs m = _ |- _ => pose proof (access_write p1 _ _ _ _ _ _ _ F P A) as AC2 end.
    match goal with U: is_unit _ u |- _ => pose proof U as [[kd f] DU] end.
    destruct MODE as [(O & IM & BY & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & D0 & _ & _ & _ & AT1 & AC & _)].
    2: { exfalso. match goal with A: Smallstep.at_external _ _ (rs, m) |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT1) as EQ end. injection EQ as <- <-. exact (read_or_write _ _ _ _ _ _ (some_design _ _ DU) AC2 AC). }
    destruct (Q u kd f I DU) as (w0 & e2 & e & A & _ & _ & QQ).
    set (ip := mkinputs false false false false false true (Int.unsigned i) z false 0).
    eexists E0, _. split; [eapply b_write with (i := ip) (kd := kd) (w := w0); try eassumption; try reflexivity|].
    + eapply WIN; eauto.
    + unfold window. cbn. lia.
    + exact (re_fsm _ _ (qu_rest _ _ _ (QQ pm))).
    + exact PL.
  - right. left. exists rs, m, kk, b, u, i. split; [repeat split; assumption | assumption].
Qed.

End BOARD.

(** ** Runs *)

(** A run of [words], with what holds of its states ([UrsaBoardFacts]). *)
Theorem words_facts opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      (forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd)) /\
      (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) /\
      exists pi: strategy asm, let W := words base designs false asm lib p1 pi in
        (forall h0, Closed.initial_state W h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e) /\
        (forall h0 t h, Closed.initial_state W h0 -> star (Closed.step W) (Closed.globalenv W) h0 t h ->
           faithful_words src base designs false asm lib p1 pi t h /\ facts base designs asm lib p1 (pi h) (now asm h)).
Proof.
  intros PV T BOK. destruct (compiled_hosted (Some opts) p asm designs PV T BOK) as (p1 & P1 & HO).
  destruct (ursa_hardware (Some opts) p asm designs PV T BOK) as (p1' & P1' & FIN). rewrite P1 in P1'. injection P1' as <-.
  exists p1. split; [exact P1|]. intros base lib src SAFE.
  pose proof (HO base lib SAFE) as HS. pose proof HS as [NREP RINJ WINJ RW ANSW READS STORES (HINV & I1 & I2 & I3 & I4 & I5)].
  split; [exact NREP|]. split; [exact RW|].
  specialize (FIN base lib SAFE). cbv zeta in FIN. subst src. cbn [runs_free] in *.
  set (tick2 := spec_tick (Some opts) (units_of designs)) in *. set (ans2 := spec_answer (Some opts) (units_of designs)) in *.
  exists (from_hardware base designs false tick2 ans2 asm lib p1 HINV). cbv zeta. split.
  - intros h0 I u kd f e' DU PU.
    edestruct (stands_init base designs false tick2 ans2 asm lib p1) as (k0 & IK & S0); try eassumption.
    destruct S0 as (_ & (_ & EP & _) & HI). destruct (I3 _ HI) as (b & PR). destruct (PR _ _ _ DU) as (e & e2 & A & _ & X).
    rewrite EP, PU in A. pose proof (Eqdep.EqdepTheory.inj_pair2 _ _ _ _ _ A) as A2. subst e2. eauto.
  - intros h0 t h I ST.
    edestruct (stands_init base designs false tick2 ans2 asm lib p1) as (k0 & IK & S0); try eassumption.
    edestruct (stands_run base designs false tick2 ans2 asm lib p1) as (k & RK & SK); try eassumption.
    destruct (FIN _ _ _ IK RK) as [[A B _] _].
    assert (LAY: layout base (n_mem asm (now asm h))) by exact (proj2 (proj2 (proj1 (proj2 SK)))).
    split; [split; [exact A | | | |]|].
    + intros r F. apply B. eapply (stands_end base designs false tick2 ans2 asm lib p1); eassumption.
    + eapply (stands_on base designs false tick2 ans2 asm lib p1); eassumption.
    + apply clocks. exact LAY.
    + apply layout_realizes. exact LAY.
    + exact (stand_facts base designs asm lib p1 tick2 ans2 BOK HS HINV h k I3 I4 (I5 eq_refl) SK).
Qed.

Section RUNS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.

(** What has happened on the board, as in [UrsaWords.hist]; and which words
    are addresses. *)
Inductive bhist : Type :=
  | BStart (b: bstate asm)
  | BThen (h: bhist) (l: label) (t: trace) (b: bstate asm).
Definition bnow (h: bhist) : bstate asm := match h with BStart b => b | BThen _ _ _ b => b end.
Definition bstrategy : Type := bhist -> prov.

Inductive bhstep (pi: bstrategy) : bhist -> trace -> bhist -> Prop :=
  | bhstep_intro h l t b: bstep base designs asm lib p1 hold (pi h) l (bnow h) t b -> bplaced base asm (bnow h) b -> bhstep pi h t (BThen h l t b).

(** The program next to the wrappers of its units and one flat memory. *)
Definition board (pi: bstrategy) : Closed.semantics :=
  {| Closed.state := bhist;
     Closed.genvtype := unit;
     Closed.step _ := bhstep pi;
     Closed.initial_state h := exists b, h = BStart b /\ binit base designs asm p1 b;
     Closed.final_state h i := bfinal asm p1 (bnow h) i;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Variable pw: strategy asm.
Notation WS := (words base designs false asm lib p1 pw).
Notation brel := (brel base designs asm p1).
Notation facts := (facts base designs asm lib p1).
Hypothesis PORTS: forall h0, Closed.initial_state WS h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e.
Hypothesis FACTS: forall h0 t h, Closed.initial_state WS h0 -> star (Closed.step WS) tt h0 t h -> facts (pw h) (now asm h).

(** The run of [words] that a run of the board stands for. *)
Fixpoint shadow (h: bhist) : option (hist asm) :=
  match h with
  | BStart b => choose (fun w => Closed.initial_state WS w /\ brel (now asm w) b)
  | BThen h l t b =>
      match shadow h with
      | Some w => choose (fun w' => ((w' = w /\ t = E0) \/ Closed.step WS tt w t w') /\ brel (now asm w') b)
      | None => None
      end
  end.

Definition on_board : bstrategy := fun h => match shadow h with Some w => pw w | None => None end.

Lemma reset_zero kd r: r = KRstatus \/ r = KRcmd \/ r = KRret -> stB kd (kreset (bus_design kd)) r = 0.
Proof.
  intros R. unfold stB. destruct (kmap (bus_design kd) r) as [i|] eqn:M; [|reflexivity]. unfold kreset, kenc.
  rewrite Environments.getenv_create, bz_kbits, (kreg_at_map _ _ _ M). destruct R as [->|[->| ->]]; apply Zmod_0_l.
Qed.

Lemma shadow_init h: Closed.initial_state (board on_board) h -> exists w, shadow h = Some w /\ Closed.initial_state WS w /\ brel (now asm w) (bnow h).
Proof.
  intros (b & -> & ST & LAY & DEV & IM & BY & OW). cbn [shadow bnow].
  set (n := (b_cpu asm b, (fun u => existT (fun kd => kenv (bus_design kd)) (projT1 (b_dev asm b u)) (kreset (bus_design (projT1 (b_dev asm b u))))) : pdev)).
  assert (IW: Closed.initial_state WS (Start asm n)).
  { exists n. split; [reflexivity|]. split; [exact ST|]. split; [exact LAY|]. intros u kd f D. destruct (DEV u kd f D) as (w & E & _). cbn [snd n]. rewrite E. reflexivity. }
  destruct (choose_some (fun w => Closed.initial_state WS w /\ brel (now asm w) b)) as (w & C & X); [|exists w; auto].
  exists (Start asm n). split; [exact IW|]. split; [reflexivity|]. left. split; [exact OW|]. split; [exact IM|]. split; [exact BY|].
  intros u kd f _ D. destruct (DEV u kd f D) as (w & E & (K & R & RB & WA & RE & IX)).
  assert (PU: snd (now asm (Start asm n)) u = existT _ kd (kreset (bus_design kd))) by (cbn [now snd n]; rewrite E; reflexivity).
  destruct (PORTS _ IW u kd f _ D PU) as (e & PR). exists w, (kreset (bus_design kd)), e. split; [exact E|]. split; [exact PU|]. split; [exact PR|]. intros pm.
  assert (S0: kget kd e (kreg_index KRstatus) = Some 0) by (rewrite (st_get kd _ _ PR), reset_zero by auto; reflexivity).
  constructor.
  - apply R.
  - unfold posted. cbn [s_r with_mem]. rewrite RB. reflexivity.
  - exact WA.
  - exact RE.
  - cbn [s_c with_mem]. rewrite IX. unfold ix. lia.
  - cbn [s_u with_mem]. rewrite K. exact PR.
  - cbn [s_r with_mem]. rewrite RB. unfold jw, jw_of. rewrite S0. split; [discriminate|]. split; [discriminate|]. intros _ _ _.
    destruct PR as (st & R1 & R2). rewrite (kget_ctl kd st e KRret R1 eq_refl eq_refl), <- (stB_eq kd st _ KRret R2 eq_refl), reset_zero by auto. reflexivity.
Qed.

Lemma shadow_step h t h' w: shadow h = Some w -> brel (now asm w) (bnow h) -> facts (pw w) (now asm w) -> Closed.step (board on_board) tt h t h' ->
  exists w', shadow h' = Some w' /\ ((w' = w /\ t = E0) \/ Closed.step WS tt w t w') /\ brel (now asm w') (bnow h').
Proof.
  intros SH BR FA ST. cbn in ST. inv ST. cbn [bnow shadow]. rewrite SH.
  match goal with X: bstep _ _ _ _ _ _ _ _ _ _ _, PL: bplaced _ _ _ _ |- _ => unfold on_board in X; rewrite SH in X;
    pose proof (board_follows base designs asm lib p1 hold BOK ROK NOF NREP RW _ _ _ _ _ _ FA BR X PL) as F end.
  apply choose_some. destruct F as [(-> & _ & B)|(l' & n' & X & PL & B)].
  - exists w. auto.
  - exists (Then asm w l' t n'). split; [right; exists l'; constructor; assumption | exact B].
Qed.

Theorem shadow_run h0 t h: star (Closed.step (board on_board)) tt h0 t h -> forall w0 wi t0, shadow h0 = Some w0 -> brel (now asm w0) (bnow h0) ->
  Closed.initial_state WS wi -> star (Closed.step WS) tt wi t0 w0 ->
  exists w, shadow h = Some w /\ star (Closed.step WS) tt wi (t0 ** t) w /\ brel (now asm w) (bnow h).
Proof.
  induction 1 as [h|h1 t1 h2 t2 h3 t ST _ IH E]; intros w0 wi t0 SH BR IW RW0; [exists w0; rewrite E0_right; auto|].
  destruct (shadow_step _ _ _ _ SH BR (FACTS _ _ _ IW RW0) ST) as (w1 & S1 & X & B1). subst t.
  destruct X as [(-> & ->)|X].
  - destruct (IH w0 wi t0 S1 B1 IW RW0) as (w & A & B & C). exists w. auto.
  - destruct (IH w1 wi (t0 ** t1) S1 B1 IW) as (w & A & B & C); [eapply star_right; eauto|]. exists w. rewrite <- Eapp_assoc. auto.
Qed.

End RUNS.

(** What one can say of a run on the board, after events [t], at [h]. *)
Record faithful_board (src: Closed.semantics) base designs asm lib p1 hold (pi: bstrategy asm) (t: trace) (h: bhist asm) : Prop := {
  (** the events so far are the source's *)
  fb_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  fb_end: forall r, bfinal asm p1 (bnow asm h) r -> program_behaves src (Terminates t r);
  (** if not, the CPU can go on, or waits for the answer of a wrapper, or
      needs a block of memory for which there is no room *)
  fb_cpu: (forall q u j v, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (b_cpu asm (bnow asm h)) q ->
             access p1 q u j (Some v) -> window (Int.unsigned j)) ->
    (exists i, bfinal asm p1 (bnow asm h) i) \/
    (exists t' b', bstep base designs asm lib p1 hold (pi h) Cpu (bnow asm h) t' b' /\ bplaced base asm (bnow asm h) b') \/
    (exists rs m kk bb u j, asks asm p1 (b_cpu asm (bnow asm h)) rs m kk bb u j /\ is_unit designs u) \/
    exists a n, fst n = b_cpu asm (bnow asm h) /\ no_space base designs false asm lib p1 a n;
  (** each wrapper can always have its next clock cycle: the one that the
      state machine says, whatever the memory's bus does *)
  fb_clock: forall u kd w i, is_unit designs u -> b_dev asm (bnow asm h) u = existT _ kd w -> calm i ->
    (i_ar i = true -> c_reading (snd (fst w)) = false ->
       exists rs m kk bb j, asks asm p1 (b_cpu asm (bnow asm h)) rs m kk bb u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) ->
    let S' := wcycle hold kd i (with_mem kd w (b_pm asm (bnow asm h))) in
    exists l b', bstep base designs asm lib p1 hold (pi h) l (bnow asm h) E0 b' /\ b_dev asm b' u = existT _ kd (parts_of kd S') /\ b_pm asm b' = s_m _ S';
  (** when no store of a unit is on its way, the flat memory holds the
      CPU's *)
  fb_memory: b_own asm (bnow asm h) = None -> image base (b_mem asm (bnow asm h)) (b_pm asm (bnow asm h))
}.

(** With the state of [words] behind each state of a run ([backed]), which
    [UrsaBoardCT] needs. *)
Definition backed base designs asm lib p1 (pi: bstrategy asm) (h: bhist asm) : Prop :=
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) /\
  exists n, facts base designs asm lib p1 (pi h) n /\ brel base designs asm p1 n (bnow asm h).

Theorem ursa_board_backed opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
          faithful_board src base designs asm lib p1 hold pi t h /\ backed base designs asm lib p1 pi h.
Proof.
  intros PV T OKS.
  assert (BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true) by (intros kd f IN; exact (proj1 (OKS _ _ IN))).
  assert (ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true) by (intros kd f IN; exact (proj1 (proj2 (OKS _ _ IN)))).
  assert (NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true) by (intros kd f IN; exact (proj2 (proj2 (OKS _ _ IN)))).
  destruct (words_facts opts p asm designs PV T BOK) as (p1 & P1 & X). exists p1. split; [exact P1|]. intros base lib hold src SAFE.
  destruct (X base lib SAFE) as (NREP & RW & pw & PORTS & FA). cbv zeta in PORTS, FA.
  exists (on_board base designs asm lib p1 pw). intros B h0 t h I ST.
  assert (FC: forall w0 t0 w, Closed.initial_state (words base designs false asm lib p1 pw) w0 -> star (Closed.step (words base designs false asm lib p1 pw)) tt w0 t0 w ->
            facts base designs asm lib p1 (pw w) (now asm w)) by (intros w0 t0 w I0 S0; exact (proj2 (FA _ _ _ I0 S0))).
  destruct (shadow_init base designs asm lib p1 hold pw PORTS h0 I) as (w0 & S0 & IW & B0).
  destruct (shadow_run base designs asm lib p1 hold BOK ROK NOF NREP RW pw FC h0 t h ST w0 w0 E0 S0 B0 IW (star_refl _ _ _)) as (w & SH & RW1 & BR).
  destruct (FA _ _ _ IW RW1) as [[A E _ _ _] FW]. change (E0 ** t) with t in *.
  assert (PI: on_board base designs asm lib p1 pw h = pw w) by (unfold on_board; rewrite SH; reflexivity).
  split; [|split; [exact RW | exists (now asm w); rewrite PI; auto]]. constructor.
  - exact A.
  - intros r (rr & F1 & F2). apply E. exists rr. split; [exact F1|]. rewrite (proj1 BR). exact F2.
  - intros WIN. rewrite PI. destruct (board_cpu base designs asm lib p1 hold RW (pw w) _ _ FW BR WIN) as [C|[C|[C|C]]]; auto.
    right. right. right. exists (pw w), (now asm w). split; [exact (proj1 BR) | exact C].
  - intros u kd ww i IU WU CA AR S'. rewrite PI.
    destruct (board_clocks base designs asm lib p1 hold RW (pw w) _ _ u kd ww i FW BR IU WU CA AR) as (l & b' & S1 & _ & S2 & S3). eauto.
  - intros O. destruct BR as [_ [(_ & IM & _)|(u & kd & f & ww & e2 & e & rs & m & j & _ & _ & _ & _ & AT & _ & _ & _ & PH)]]; [exact IM|].
    unfold b_mem. rewrite (at_mem asm _ _ _ AT). inversion PH; try congruence; assumption.
Qed.

Theorem ursa_board opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
          faithful_board src base designs asm lib p1 hold pi t h.
Proof.
  intros PV T OKS. destruct (ursa_board_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE. destruct (X base lib hold SAFE) as (pi & Y). exists pi. intros B h0 t h I ST. exact (proj1 (Y h0 t h I ST)).
Qed.

End ORDER.
Notation wsys kd := (sys (kenv (bus_design kd))).
