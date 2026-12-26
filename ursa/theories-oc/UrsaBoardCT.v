(** * Ursa Major: correct, and constant time, in one system

    [UrsaBoard.ursa_board] is about the compiled program next to the
    wrappers of its units and one flat memory ([board]).
    [UrsaCTStart.ct_start] is about a wrapper and a unit alone, and assumes
    what the CPU does meanwhile.  Here the second is said of the first:
    take a run of each of two boards, up to where a unit gets START, and on.
    The programs, their inputs and all that they did before can differ.

    - [polls]: while the unit works, the CPU only reads the status.  This is
      no assumption: it follows from the invariants of [ursa_board].
    - [secret_free]: if the public registers are the same at START, and the
      bus has the same timing, then what can be seen of the wrapper is the
      same in each of its clock cycles, up to the one in which the CPU gets
      the answer DONE.
    - [ursa_board_ct]: a compiled program does what its source does, and has
      [secret_free], under one strategy. *)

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
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet UrsaCTPort UrsaCTStart UrsaBoardFacts UrsaBoard.
Import ListNotations.

Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

Notation wsys kd := (sys (kenv (bus_design kd))).

(** ** The unit of a wrapper *)

Section UNIT.

Variable kd: kdesign.
Notation U := (kenv (bus_design kd)).

(** It does not work: the CPU may write to it ([kready]). *)
Definition rests (u: U) : Prop := stB kd u KRcmd = cmd_none /\ stB kd u KRstatus <> st_busy.

Lemma rests_ready u e: port_rel kd u e -> (rests u <-> kready (existT _ kd e)).
Proof.
  intros P. unfold rests, kready, kgetu. cbn [projT1 projT2]. rewrite (st_get kd _ _ P), (cmd_get kd _ _ P).
  split; intros [A B]; split; congruence.
Qed.

(** Until the CPU has got the answer DONE: it waits for the status, or has
    just got it, or the unit works. *)
Definition working (S: wsys kd) : Prop :=
  (c_waiting (s_c _ S) = true \/ c_reading (s_c _ S) = true -> c_idx (s_c _ S) = kreg_index KRstatus) /\
  (c_waiting (s_c _ S) = false -> c_reading (s_c _ S) = false -> ~ rests (s_u _ S)).

(** Where it can stop: at the end, or at a store that the wrapper makes. *)
Definition stops_own (u: U) : Prop := rests u -> stB kd u KRstatus = st_done \/
  stB kd u KRstatus = st_idle /\ UrsaCT.posted kd cmd_none st_idle (stB kd u KRpc) <> None.

Definition says_done (x: bus_wires) : Prop := w_answer x = true /\ w_state x = Some st_done.

End UNIT.

(** A unit that never asks the CPU needs no description of upcalls. *)
Definition no_upcalls : policy := mkpolicy nil false nil.

Lemma check_no_upcalls d y c pub: y_loads y = nil -> ct_check d y c pub = true -> no_cpu c = true -> ct_check d no_upcalls c pub = true.
Proof.
  intros NL OK NC. destruct (ct_points _ _ _ _ OK) as [WF PT].
  assert (SD: forall p, said y p = said no_upcalls p) by (intros p; unfold said; rewrite NL; reflexivity).
  assert (E: ct_errors d no_upcalls c pub = nil).
  { unfold ct_errors. rewrite WF. cbn [app]. cbv zeta.
    assert (X: forall p, In p (start_points pub ++ c) -> bad_point d no_upcalls c (wires d) p = nil).
    { intros p IN. pose proof (PT p (in_app_or _ _ _ IN)) as B. unfold bad_point, bad_request, bad_cycle in *. rewrite <- SD.
      apply app_eq_nil in B. destruct B as [-> B]. apply app_eq_nil in B. destruct B as [-> B]. apply app_eq_nil in B. destruct B as [-> _].
      cbn [app]. unfold bad_upcall.
      apply in_app_or in IN. destruct IN as [IN|IN].
      - unfold start_points in IN. apply in_map_iff in IN. destruct IN as (s & <- & _). reflexivity.
      - unfold no_cpu in NC. rewrite forallb_forall in NC. specialize (NC p IN). apply negb_true_iff in NC. rewrite NC, andb_false_r. reflexivity. }
    revert X. generalize (start_points pub ++ c). intros l X. induction l as [|p l IH]; cbn [flat_map]; [reflexivity|].
    rewrite (X p (or_introl eq_refl)). apply IH. intros q IN. apply X. right. exact IN. }
  unfold ct_check. rewrite E. reflexivity.
Qed.

(** ** Two units in lockstep stop where a unit may *)

Section OWN.

Variable d: kdesign.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d no_upcalls c pub = true.
Notation V := (regs_of d).

Lemma point_own p e s1 s2 u: bad_point d no_upcalls c (wires d) p = nil -> prel p s1 s2 ->
  (forall r, r = KRcmd \/ r = KRstatus \/ r = KRpc -> V e r = s1 r /\ V e r = s2 r \/ V e r = s2 r) ->
  s2 KRcmd = V e KRcmd -> s2 KRstatus = V e KRstatus -> s2 KRpc = V e KRpc ->
  port_rel d u e -> stops_own d u.
Proof.
  intros B P _ E1 E2 E3 PR [K S]. rewrite (stB_regs d _ e KRcmd PR eq_refl) in K. rewrite !(stB_regs d _ e KRstatus PR eq_refl) in *. rewrite (stB_regs d _ e KRpc PR eq_refl).
  pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in Pk, Ps, Pn. cbn [at_point] in Pk, Ps, Pn.
  assert (K0: p_cmd p = cmd_none) by (destruct Pk; congruence). assert (S0: p_status p = V e KRstatus) by (destruct Ps; congruence).
  pose proof (status_4 d e) as R. unfold st_busy, st_idle, st_done in *.
  assert (V e KRstatus = 0 \/ V e KRstatus = 2 \/ V e KRstatus = 3) as [Z|[Z|Z]] by lia; [right | exfalso | left; exact Z].
  - split; [exact Z|]. destruct (point_store d no_upcalls c p B _ _ P K0 ltac:(rewrite S0; exact Z)) as (n & sz & nx & Q & PO & _).
    rewrite Q in Pn. replace (V e KRpc) with n by (destruct Pn; congruence). unfold st_idle in PO. rewrite PO. discriminate.
  - destruct (point_upcall d no_upcalls c p B _ _ P K0 ltac:(rewrite S0; exact Z)) as (n & v & _ & Q & _). cbn in Q. discriminate.
Qed.

Lemma prel_sym p s1 s2: prel p s1 s2 -> prel p s2 s1.
Proof. intros P r. specialize (P r). unfold rrel in *. destruct (at_point p r); [tauto | auto | auto]. Qed.

Lemma ongoing_own s1 s2: ongoing d no_upcalls c pub s1 s2 -> r_fsm (s_r _ s1) = IDLE -> stops_own d (s_u _ s1) /\ stops_own d (s_u _ s2).
Proof.
  intros [S|S] F.
  - destruct S as [(e1 & e2 & A1 & A2 & _) _ _ _].
    assert (X: forall s e, at_begin d s e -> stops_own d (s_u _ s)).
    { intros s e A [K _]. exfalso. rewrite (stB_regs d _ e KRcmd (ab_port _ _ _ A) eq_refl), (proj1 (ab_fresh _ _ _ A)) in K. discriminate. }
    split; eapply X; eauto.
  - destruct (sm_units _ _ _ _ _ S) as (p & e1 & e2 & B & P & _ & Q). rewrite F in Q. destruct Q as [R1 R2]. split.
    + eapply (point_own p e1 (V e2) (V e1)); eauto using prel_sym.
    + eapply (point_own p e2 (V e1) (V e2)); eauto.
Qed.

End OWN.

(** The memory is no part of it: other wrappers and the CPU can write to it
    between two cycles. *)
Lemma ongoing_mem d c pub s1 s2 pm1 pm2: ongoing d no_upcalls c pub s1 s2 ->
  ongoing d no_upcalls c pub (with_mem d (parts_of d s1) pm1) (with_mem d (parts_of d s2) pm2).
Proof.
  intros [[(e1 & e2 & [[A1 A2 A3 A4 A5 A6] A7 A8 A9 A10 A11 A12] & [[B1 B2 B3 B4 B5 B6] B7 B8 B9 B10 B11 B12] & PB) WA RE HE]|[C1 C2 C3 C4 C5 C6]]; [left|right; constructor; assumption].
  constructor; [|assumption..]. exists e1, e2. split; [constructor; [constructor|..]; assumption|]. split; [constructor; [constructor|..]; assumption | exact PB].
Qed.

Lemma ongoing_fsm d c pub s1 s2: ongoing d no_upcalls c pub s1 s2 -> r_fsm (s_r _ s1) = r_fsm (s_r _ s2).
Proof.
  intros [[(e1 & e2 & X & Z & _) _ _ _]|S]; [|exact (sr_fsm _ _ (sm_regs _ _ _ _ _ S))].
  rewrite (id_fsm _ _ (ab_idle _ _ _ X)), (id_fsm _ _ (ab_idle _ _ _ Z)). reflexivity.
Qed.

(** ** One board *)

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation bstate := (bstate asm).
Notation mkb := (mkb asm).
Notation asks := (asks asm p1).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation wcycle := (wcycle hold).
Notation facts := (facts base designs asm lib p1).
Notation brel := (brel base designs asm p1).
Notation access := (access p1).

(** *** Whose clock cycle a step is *)

(** The steps of the board ([bstep]; the same premises), with the wrapper
    that has a clock cycle in it, and the inputs of the cycle. *)
Inductive bstep_in (a: prov) : option (int * inputs) -> label -> bstate -> trace -> bstate -> Prop :=
  | i_prog s t s' W pm pm' o:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> image base (asm_mem (snd s')) pm' -> bytes pm' ->
      bstep_in a None Cpu (mkb s W pm o) t (mkb s' W pm' o)
  | i_lib s q t r s' W pm pm' o:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      image base (asm_mem (snd s')) pm' -> bytes pm' ->
      bstep_in a None Cpu (mkb s W pm o) t (mkb s' W pm' o)
  | i_cycle s W pm o u kd w i:
      is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = false ->
      (i_ar i = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j) ->
      bstep_in a (Some (u, i)) (Clock u) (mkb s W pm o) E0
        (let S := with_mem kd w pm in let S' := wcycle kd i S in
         mkb s (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') (match posting kd S with Some x => Some x | None => o end))
  | i_answer s rs m m' s' W pm o u kd w i kk b j bits:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> c_reading (snd (fst w)) = true ->
      plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees base a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      bstep_in a (Some (u, i)) (read_label u j bits) (mkb s W pm o) E0
        (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') None)
  | i_write s rs m s' W pm o u kd w i kk b j v:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false ->
      r_fsm (snd (fst (fst w))) = IDLE -> encodes (penc base) v (i_wdata i) ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      bstep_in a (Some (u, i)) Cpu (mkb s W pm o) E0
        (let S' := wcycle kd i (with_mem kd w pm) in mkb s' (bupd W u (existT _ kd (parts_of kd S'))) (s_m _ S') o).

Theorem bstep_inputs a l b t b': bstep a l b t b' <-> exists x, bstep_in a x l b t b'.
Proof.
  split.
  - intros S. inv S; eexists; [eapply i_prog | eapply i_lib | eapply i_cycle | eapply i_answer | eapply i_write]; eassumption.
  - intros (x & S). inv S; [eapply b_prog | eapply b_lib | eapply b_cycle | eapply b_answer | eapply b_write]; eassumption.
Qed.

(** The wrapper of unit [u], its design being [kd], in state [b]. *)
Definition wrapper_at (b: bstate) (u: int) (kd: kdesign) (S: wsys kd) : Prop :=
  exists w, b_dev asm b u = existT _ kd w /\ S = with_mem kd w (b_pm asm b).

(** *** What a cycle of a wrapper does while its unit works *)

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Let DT := Asm.semantics_determinate asm se.

(** From [brel]: the CPU waits for this wrapper, or does not. *)
Lemma brel_wrapper n b u kd f w: brel n b -> dunit_of designs u = Some (kd, f) -> b_dev asm b u = existT _ kd w ->
  let S := with_mem kd w (b_pm asm b) in
  exists e2 e, snd n u = existT _ kd e2 /\ port_rel kd e2 e /\
    (quiet kd e S \/
     exists rs m j, Smallstep.at_external L (b_cpu asm b) (rs, m) /\ access (rs, m) u j None /\ window (Int.unsigned j) /\
       phase base kd e S (b_own asm b) m (Int.unsigned j)).
Proof.
  intros [EC MODE] DU WU S. destruct MODE as [(_ & _ & _ & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & P0 & PR & AT & AC & WIN & OT & PH)].
  - destruct (Q u kd f I DU) as (w0 & e2 & e & A & B & C & QQ). rewrite WU in A. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. exists e2, e. split; [exact B|]. split; [exact C|]. left. exact (QQ _).
  - destruct (Int.eq_dec u u0) as [->|NE].
    + rewrite DU in D0. injection D0 as <- <-. rewrite WU in W0. apply Eqdep.EqdepTheory.inj_pair2 in W0. subst w1.
      exists e2, e. split; [exact P0|]. split; [exact PR|]. right. exists rs, m, j. split; [exact AT|]. split; [exact AC|]. split; [exact WIN | exact PH].
    + destruct (OT u kd f NE DU) as (w0 & e3 & e4 & A & B & C & QQ). rewrite WU in A. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. exists e3, e4. split; [exact B|]. split; [exact C|]. left. exact (QQ _).
Qed.

(** If the CPU does not wait for it, the wrapper is at rest. *)
Lemma phase_waits kd e S o m j: phase base kd e S o m j -> c_waiting (s_c _ S) = true \/ c_reading (s_c _ S) = true.
Proof. intros P. inversion P; auto. left. match goal with X: sinv _ _ _ _ _ _ _ _ |- _ => exact (proj1 (si_wait _ _ _ _ _ _ _ _ X)) end. Qed.

Lemma still_same kd e i S: bus_ok kd = true -> calm i -> ix (c_idx (s_c _ S)) -> r_fsm (s_r _ S) = IDLE -> c_waiting (s_c _ S) = false -> port_rel kd (s_u _ S) e ->
  port_rel kd (s_u _ (wcycle kd i S)) e.
Proof.
  intros B CA X F W PR. apply (one_waits kd B hold true i S e); auto; try (rewrite F; discriminate).
  - apply CA.
  - exact (calm_ok i CA).
  - unfold ce, run. rewrite W, !andb_false_r. reflexivity.
Qed.

Lemma calm_next kd i S: c_waiting (s_c _ S) = false -> c_waiting (s_c _ (wcycle kd i S)) = i_ar i && negb (c_reading (s_c _ S)) /\ c_reading (s_c _ (wcycle kd i S)) = false.
Proof.
  intros W. unfold UrsaBoard.wcycle. cbn [step s_c cregs_next c_waiting c_reading]. unfold accept, latch. rewrite W. cbn [andb negb]. rewrite andb_true_r.
  split; [destruct (_ && _)|]; reflexivity.
Qed.

Theorem works_on a n b u kd f w i l t b':
  facts a n -> brel n b -> dunit_of designs u = Some (kd, f) -> b_dev asm b u = existT _ kd w ->
  let S := with_mem kd w (b_pm asm b) in
  bstep_in a (Some (u, i)) l b t b' -> working kd S -> (r_fsm (s_r _ S) = IDLE -> stops_own kd (s_u _ S)) ->
  polls kd i S /\ wrapper_at b' u kd (wcycle kd i S) /\ (says_done (seen kd S true) \/ working kd (wcycle kd i S)).
Proof.
  intros FA BR DU WU S ST [WI WN] OWN. pose proof (in_designs designs _ _ _ DU) as INN. pose proof (BOK _ _ INN) as BK.
  destruct (brel_wrapper n b u kd f w BR DU WU) as (e2 & e & P0 & PR & MODE). fold S in MODE.
  assert (EC: fst n = b_cpu asm b) by exact (proj1 BR).
  assert (NXT: forall i, c_waiting (s_c _ (wcycle kd i S)) = true \/ c_reading (s_c _ (wcycle kd i S)) = true -> asks_status kd i S -> c_idx (s_c _ (wcycle kd i S)) = kreg_index KRstatus).
  { intros i0 H A. unfold UrsaBoard.wcycle in *. cbn [step s_c cregs_next c_waiting c_reading c_idx] in *. destruct (accept _ i0 S) eqn:AC; [exact (A AC)|].
    apply WI. destruct (latch _ (uview_of kd) true S) eqn:LA; [left; unfold latch in LA; apply andb_prop in LA; apply LA | destruct H; [auto | discriminate]]. }
  assert (WA': forall s2 W x, b' = mkb s2 (bupd W u (existT _ kd (parts_of kd (wcycle kd i S)))) (s_m _ (wcycle kd i S)) x -> wrapper_at b' u kd (wcycle kd i S)).
  { intros s2 W x ->. exists (parts_of kd (wcycle kd i S)). cbn [b_dev b_pm]. rewrite bupd_same, with_parts. auto. }
  inversion ST as [| |s W pm o u1 kd1 w1 i1 IU W1 CA RE AR|s rs m m' s' W pm o u1 kd1 w1 i1 kk bb j bits ASK IU W1 CA RE PL SE AF|s rs m s' W pm o u1 kd1 w1 i1 kk bb j v AT FS PC ARG IU W1 WIN WX IW IX IA FI EN AF]; subst;
    cbn [b_dev b_pm b_cpu b_own] in *; rewrite WU in W1; pose proof (f_equal (@projT1 _ _) W1) as EK; cbn [projT1] in EK; subst kd1; apply Eqdep.EqdepTheory.inj_pair2 in W1; subst w1.
  - (* a cycle; the CPU may begin to wait *)
    change (c_reading (s_c _ S) = false) in RE.
    assert (QI: c_waiting (s_c _ S) = false -> quiet kd e S).
    { intros W0. destruct MODE as [Q|(rs & m & j & _ & _ & _ & PH)]; [exact Q|]. destruct (phase_waits _ _ _ _ _ _ PH); congruence. }
    assert (AK: asks_status kd i S).
    { intros AC. unfold accept in AC. rewrite !andb_true_iff, !negb_true_iff in AC. destruct AC as [[IA _] W0].
      destruct (AR IA) as (rs & m & kk & bb & j & ASK & _ & ->). pose proof (asks_access asm p1 _ _ _ _ _ _ _ ASK) as AC2.
      destruct (fc_wait _ _ _ _ _ _ _ FA (rs, m) u j None kd f ltac:(rewrite EC; apply ASK) AC2 DU) as [RY|[_ J]]; [exfalso | exact J].
      apply (WN W0 RE). apply (rests_ready kd _ e (qu_port _ _ _ (QI W0))). rewrite P0 in RY. apply (whole_ready _ _ _ PR). exact RY. }
    split; [constructor; [apply CA | exact (calm_ok i CA) | exact AK]|]. split; [eapply WA'; reflexivity|]. right. split; [intros H; exact (NXT i H AK)|].
    intros W' R'. destruct (c_waiting (s_c _ S)) eqn:W0.
    + exfalso. unfold UrsaBoard.wcycle in W', R'. cbn [step s_c cregs_next c_waiting c_reading] in W', R'. rewrite R', W0 in W'. destruct (accept _ i S); discriminate.
    + specialize (QI eq_refl). pose proof (still_same kd e i S BK CA (qu_ix _ _ _ QI) (re_fsm _ _ (qu_rest _ _ _ QI)) W0 (qu_port _ _ _ QI)) as PR'.
      intros RS. apply (WN eq_refl RE). apply (rests_ready kd _ e (qu_port _ _ _ QI)). apply (rests_ready kd _ e PR'). exact RS.
  - (* the CPU gets an answer *)
    change (c_reading (s_c _ S) = true) in RE.
    assert (AK: asks_status kd i S) by (intros AC; unfold accept in AC; rewrite RE, andb_false_r in AC; discriminate).
    split; [constructor; [apply CA | exact (calm_ok i CA) | exact AK]|]. split; [eapply WA'; reflexivity|].
    destruct MODE as [Q|(rs1 & m1 & j1 & AT1 & AC1 & WIN & PH)]; [pose proof (qu_read _ _ _ Q); congruence|].
    assert (ATN: Smallstep.at_external L (fst n) (rs1, m1)) by (rewrite EC; exact AT1).
    assert (GO: forall e0, c_waiting (s_c _ S) = false -> r_fsm (s_r _ S) = IDLE -> ix (c_idx (s_c _ S)) -> port_rel kd (s_u _ S) e0 -> ~ rests kd (s_u _ S) -> working kd (wcycle kd i S)).
    { intros e0 W0 F X PS NR. split; [intros H; exact (NXT i H AK)|]. intros _ _ RS. apply NR. apply (rests_ready kd _ e0 PS).
      apply (rests_ready kd _ e0 (still_same kd e0 i S BK CA X F W0 PS)). exact RS. }
    inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE1|O IM BY R P1 WA RE1|s1 ch src nx za zd O IM BY P1 STO SI RE1|O IM BY R PO WA _ X PS JW SH CI|ch src nx za zd pm0 O IM BY MS STO R PO WA _ X J BF PS LT]; try congruence.
    + assert (D: {rests kd (s_u _ S)} + {~ rests kd (s_u _ S)}).
      { unfold rests. destruct (Z.eq_dec (stB kd (s_u _ S) KRcmd) cmd_none), (Z.eq_dec (stB kd (s_u _ S) KRstatus) st_busy); [right|left|right|right]; tauto. }
      destruct D as [RS|NR]; [|right; exact (GO e WA (re_fsm _ _ R) X PS NR)].
      assert (J1: Int.unsigned j1 = 1) by (rewrite <- CI; exact (WI (or_intror RE))).
      destruct (OWN (re_fsm _ _ R) RS) as [DN|[S0 PO0]].
      * left. unfold says_done, seen. cbn [w_answer w_state]. rewrite RE, (WI (or_intror RE)). split; [reflexivity|]. cbn [andb kreg_index Z.eqb Pos.eqb].
        rewrite (SH e2 0 (fun _ _ _ => 0) PR), J1. destruct (port_idle kd BK (fun _ _ _ => 0) 1 0 e2 e ltac:(unfold ix; lia) PR) as [_ RD]. cbv zeta in RD.
        assert (ON: idx_on kd 1) by (intros r _ E; destruct r; try reflexivity; cbn [kreg_index] in E; lia).
        rewrite (RD (stB kd (s_u _ S) KRstatus) ON (st_get kd _ _ PS)). unfold UrsaBusNet.seen. rewrite (cmd_get kd _ _ PS), (proj1 RS), DN. reflexivity.
      * exfalso. apply (not_at_store base designs asm lib p1 RW a n rs1 m1 u j1 kd f e2 e S FA ATN AC1 DU P0 PR PS PO JW).
        split; [rewrite J1; reflexivity|]. rewrite P0. split; [apply (whole_ready _ _ _ PR); apply (rests_ready kd _ e PS); exact RS|].
        rewrite (whole_posted _ _ _ PR). unfold kposted, kgetu. cbn [projT1 projT2].
        rewrite (st_get kd _ _ PS), S0. pose proof PS as (st1 & R1 & R2). rewrite (kget_ctl kd st1 e KRpc R1 eq_refl eq_refl), <- (stB_eq kd st1 _ KRpc R2 eq_refl).
        unfold UrsaCT.posted in PO0. cbn in PO0 |- *. destruct (find _ _) as [[? [[? ?] ?]]|]; [discriminate | destruct (PO0 eq_refl)].
    + right. apply (GO _ WA (re_fsm _ _ R) X PS). intros RS. apply (rests_ready kd _ _ PS) in RS. destruct RS as [_ K]. unfold kgetu in K. cbn [projT1 projT2] in K.
      rewrite resumed_cmd in K. discriminate.
  - (* a write: the CPU makes none *)
    exfalso. pose proof (access_write p1 kk _ _ _ _ _ _ FS PC ARG) as AC2.
    destruct (fc_acc _ _ _ _ _ _ _ FA (rs, m) u j (Some v) kd f ltac:(rewrite EC; exact AT) AC2 DU) as [_ AC3]. destruct (AC3 ltac:(discriminate)) as [RDW _].
    destruct MODE as [Q|(rs1 & m1 & j1 & AT1 & AC1 & _ & PH)].
    + apply (WN (qu_wait _ _ _ Q) (qu_read _ _ _ Q)). apply (rests_ready kd _ e (qu_port _ _ _ Q)). rewrite P0 in RDW. apply (whole_ready _ _ _ PR). exact RDW.
    + destruct (fc_wait _ _ _ _ _ _ _ FA (rs, m) u j (Some v) kd f ltac:(rewrite EC; exact AT) AC2 DU) as [_|[X _]]; [|discriminate X].
      pose proof (sd_at_external_determ DT _ _ _ AT AT1) as EQ. injection EQ as <- <-. exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design designs _ _ DU) AC2 AC1).
Qed.

(** Other steps leave the wrapper as it is, but for the memory. *)
Lemma others_leave a x l b t b' u: bstep_in a x l b t b' -> (forall i, x <> Some (u, i)) -> b_dev asm b' u = b_dev asm b u.
Proof.
  intros ST N. inv ST; cbn [b_dev]; auto; apply bupd_other; intros E; subst; eapply N; reflexivity.
Qed.

(** The step in which the unit gets START. *)
Lemma gets_start a n l b t b' u kd f w i:
  facts a n -> brel n b -> dunit_of designs u = Some (kd, f) -> b_dev asm b u = existT _ kd w ->
  bstep_in a (Some (u, i)) l b t b' -> i_wr i = true -> i_widx i = kreg_index KRcmd -> mask (kreg_width kd KRcmd) (i_wdata i) = cmd_start ->
  forall n', brel n' b' ->
  exists w' e, b_dev asm b' u = existT _ kd w' /\ forall pm, let S := with_mem kd w' pm in
    at_begin kd S e /\ c_waiting (s_c _ S) = false /\ c_reading (s_c _ S) = false.
Proof.
  intros FA BR DU WU ST IW IX CM n' BR'. pose proof (in_designs designs _ _ _ DU) as INN. pose proof (BOK _ _ INN) as BK.
  destruct (brel_wrapper n b u kd f w BR DU WU) as (e2 & e & P0 & PR & MODE).
  inversion ST as [| |s W pm o u1 kd1 w1 i1 IU W1 CA RE AR|s rs m m' s' W pm o u1 kd1 w1 i1 kk bb j bits ASK IU W1 CA RE PL SE AF|s rs m s' W pm o u1 kd1 w1 i1 kk bb j v AT FS PC ARG IU W1 WIN WX IW1 IX1 IA FI EN AF]; subst;
    try (destruct CA as (_ & _ & X); congruence).
  cbn [b_dev b_pm b_cpu b_own] in *. rewrite WU in W1. pose proof (f_equal (@projT1 _ _) W1) as EK. cbn [projT1] in EK. subst kd1. apply Eqdep.EqdepTheory.inj_pair2 in W1. subst w1.
  set (S := with_mem kd w pm) in *. pose proof (access_write p1 kk _ _ _ _ _ _ FS PC ARG) as AC2.
  destruct MODE as [Q|(rs1 & m1 & j1 & AT1 & AC1 & _ & PH)].
  2: { exfalso. pose proof (sd_at_external_determ DT _ _ _ AT AT1) as EQ. injection EQ as <- <-. exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design designs _ _ DU) AC2 AC1). }
  destruct (calm_next kd i S (qu_wait _ _ _ Q)) as [C1 C2]. rewrite IA in C1. cbn [andb] in C1.
  assert (WU': b_dev asm (mkb s' (bupd W u (existT _ kd (parts_of kd (wcycle kd i S)))) (s_m _ (wcycle kd i S)) o) u = existT _ kd (parts_of kd (wcycle kd i S)))
    by (cbn [b_dev]; apply bupd_same).
  destruct (brel_wrapper n' _ u kd f _ BR' DU WU') as (e3 & e' & _ & _ & MODE'). cbn [b_pm b_cpu b_own] in MODE'. rewrite with_parts in MODE'.
  destruct MODE' as [Q'|(rs1 & m1 & j1 & _ & _ & _ & PH)]; [|destruct (phase_waits _ _ _ _ _ _ PH); congruence].
  exists (parts_of kd (wcycle kd i S)), e'. split; [exact WU'|]. intros pm0. set (S' := with_mem kd (parts_of kd (wcycle kd i S)) pm0). cbv zeta.
  assert (K: regs_of kd e' KRcmd = cmd_start).
  { destruct (rest_write _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i S (qu_rest _ _ _ Q) IW) as (_ & _ & U').
    assert (X0: ix (kreg_index KRcmd)) by (unfold ix; cbn; lia).
    assert (ON: idx_on kd (kreg_index KRcmd)) by (apply ctl_on; auto).
    pose proof (proj1 (port_write kd BK (given _ (uview_of kd) S) _ _ (i_wdata i) _ e X0 (qu_ix _ _ _ Q) ON (qu_port _ _ _ Q))) as P1.
    rewrite <- (stB_regs kd _ e' KRcmd (qu_port _ _ _ Q') eq_refl). change (s_u _ (wcycle kd i S)) with (s_u _ (step _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true i S)).
    rewrite U', IX. etransitivity; [exact (stB_regs kd _ _ KRcmd P1 eq_refl)|]. rewrite (regs_put kd _ KRcmd) by auto. destruct (kreg_eq KRcmd KRcmd); [exact CM | congruence]. }
  destruct Q' as [[F1 A1 A2 A3 BU D0 _] PO W0 R0 X0 PS (J1 & J2 & _)].
  assert (GK: kget kd e' (kreg_index KRcmd) = Some cmd_start) by (rewrite (cmd_get kd _ _ PS), (stB_regs kd _ e' KRcmd PS eq_refl), K; reflexivity).
  assert (GS: kget kd e' (kreg_index KRstatus) = Some (regs_of kd e' KRstatus)) by (rewrite (st_get kd _ _ PS), (stB_regs kd _ e' KRstatus PS eq_refl); reflexivity).
  split; [|split; [exact W0 | exact R0]]. constructor.
  - constructor; assumption.
  - exact PS.
  - split; [exact K|]. intros E. rewrite GS, E, GK in J1. specialize (J1 eq_refl). discriminate J1.
  - intros B E. rewrite GS, E, GK in J2. destruct (J2 B eq_refl) as [X _]. discriminate X.
  - exact X0.
  - intros [H|H]; [change (c_waiting (s_c _ (wcycle kd i S)) = true) in H | change (c_reading (s_c _ (wcycle kd i S)) = true) in H]; congruence.
  - intros H. change (c_reading (s_c _ (wcycle kd i S)) = true) in H. congruence.
Qed.

End BOARD.

(** ** What an observer of one wrapper sees of a run *)

(** A board, next to a strategy for its nondeterminism. *)
Record system : Type := mksystem {
  y_base: Values.block -> Z; y_designs: list (kdesign * RTL.function); y_asm: Asm.program;
  y_lib: ident -> option (String.string * signature); y_prog: Clight.program; y_pi: bstrategy y_asm
}.

Section WATCH.

(** The clock cycles that the status read waits, at most, for the wrapper. *)
Variable hold: Z.
Variable Y: system.
Notation bhist := (bhist (y_asm Y)).
Notation B := (board (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) hold (y_pi Y)).
Notation now h := (bnow (y_asm Y) h).
Notation step_in h := (bstep_in (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) hold (y_pi Y h)).

(** [h] is the history of a run from the start. *)
Definition reached (h: bhist) : Prop := exists h0 t, Closed.initial_state B h0 /\ star (Closed.step B) (Closed.globalenv B) h0 t h.

(** What can be seen of the wrapper of [u] in the state [h]. *)
Definition wires_at (u: int) (h: bhist) : bus_wires :=
  let w := b_dev _ (now h) u in seen (projT1 w) (with_mem _ (projT2 w) (b_pm _ (now h))) true.

(** The run goes on from [h] to [h'], and the wrapper of [u] has these clock
    cycles in it: what can be seen of each, and its inputs. *)
Inductive watched (u: int) : bhist -> list (bus_wires * inputs) -> bhist -> Prop :=
  | w_end h: watched u h nil h
  | w_other h x l t b h' cs:
      step_in h x l (now h) t b -> bplaced (y_base Y) _ (now h) b -> (forall i, x <> Some (u, i)) ->
      watched u (BThen _ h l t b) cs h' -> watched u h cs h'
  | w_cycle h i l t b h' cs:
      step_in h (Some (u, i)) l (now h) t b -> bplaced (y_base Y) _ (now h) b ->
      watched u (BThen _ h l t b) cs h' -> watched u h ((wires_at u h, i) :: cs) h'.

(** Every run can be watched. *)
Theorem watch u h t h': star (Closed.step B) (Closed.globalenv B) h t h' -> exists cs, watched u h cs h'.
Proof.
  induction 1 as [h|h1 t1 h2 t2 h3 t ST _ (cs & IH) _]; [exists nil; constructor|].
  cbn in ST. inv ST. match goal with X: bstep _ _ _ _ _ _ _ _ _ _ _ |- _ => apply bstep_inputs in X; destruct X as (x & X) end.
  destruct x as [[v i]|]; [destruct (Int.eq_dec v u) as [->|N]|].
  - eexists. eapply w_cycle; eauto.
  - exists cs. eapply w_other; eauto. intros j E. injection E. auto.
  - exists cs. eapply w_other; eauto. discriminate.
Qed.

(** The last step of [h] was the CPU's write of START to unit [u]. *)
Definition just_started (u: int) (h: bhist) : Prop := exists h0 i l t b, h = BThen _ h0 l t b /\ reached h0 /\
  step_in h0 (Some (u, i)) l (now h0) t b /\ bplaced (y_base Y) _ (now h0) b /\
  i_wr i = true /\ i_widx i = kreg_index KRcmd /\ mask ctl_width (i_wdata i) = cmd_start.

(** What a register of the unit holds. *)
Definition holds_reg (u: int) (h: bhist) (r: positive) : Z :=
  let w := b_dev _ (now h) u in stB (projT1 w) (fst (fst (fst (projT2 w)))) (KRpseudo r).

(** *** One wrapper in a run with invariants *)

Hypothesis BACK: forall h, reached h -> backed (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) (y_pi Y) h.
Hypothesis OKS: forall kd f, In (kd, f) (y_designs Y) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true.

Lemma reached_then h x l t b: reached h -> step_in h x l (now h) t b -> bplaced (y_base Y) _ (now h) b -> reached (BThen _ h l t b).
Proof.
  intros (h0 & t0 & I & ST) S P. exists h0, (t0 ** t). split; [exact I|]. eapply star_right; [exact ST | | reflexivity].
  constructor; [apply bstep_inputs; eauto | exact P].
Qed.

(** The wrapper of [u] in the state [h] is [w], and works. *)
Definition at_work (u: int) (kd: kdesign) (h: bhist) (w: parts kd) : Prop :=
  reached h /\ b_dev _ (now h) u = existT _ kd w /\ working kd (with_mem kd w (b_pm _ (now h))).

(** To its next cycle. *)
Lemma next_cycle u kd f c cs h h' w: dunit_of (y_designs Y) u = Some (kd, f) -> watched u h (c :: cs) h' -> at_work u kd h w ->
  exists pm h1 h2, at_work u kd h1 w /\ pm = b_pm _ (now h1) /\ watched u h2 cs h' /\ fst c = seen kd (with_mem kd w pm) true /\
    ((r_fsm (s_r _ (with_mem kd w pm)) = IDLE -> stops_own kd (s_u _ (with_mem kd w pm))) ->
     polls kd (snd c) (with_mem kd w pm) /\
     (says_done (fst c) \/ exists w', at_work u kd h2 w' /\ w' = parts_of kd (wcycle hold kd (snd c) (with_mem kd w pm)))).
Proof.
  intros DU WT. remember (c :: cs) as l eqn:EL. revert w. induction WT as [h|h x l t b h' cs0 ST PL N WT IH|h i l t b h' cs0 ST PL WT _]; intros w (RE & WU & WK); [discriminate EL| |].
  - specialize (IH EL). apply (IH w). split; [exact (reached_then _ _ _ _ _ RE ST PL)|]. cbn [bnow].
    rewrite (others_leave _ _ _ _ _ _ _ _ _ _ _ _ _ ST N). split; [exact WU | exact WK].
  - injection EL as <- <-. exists (b_pm _ (now h)), h, (BThen _ h l t b). split; [split; auto|]. split; [reflexivity|]. split; [exact WT|]. cbn [fst snd].
    assert (E: wires_at u h = seen kd (with_mem kd w (b_pm _ (now h))) true) by (unfold wires_at; rewrite WU; reflexivity).
    split; [exact E|]. intros OWN. destruct (BACK _ RE) as (RW & n & FA & BR).
    destruct (works_on _ _ _ _ _ hold (fun kd f IN => proj1 (OKS kd f IN)) RW _ _ _ _ _ _ _ _ _ _ _ FA BR DU WU ST WK OWN) as (P & (w' & WU' & W') & D).
    split; [exact P|]. destruct D as [D|D]; [left; rewrite E; exact D|]. right. exists w'.
    split; [split; [exact (reached_then _ _ _ _ _ RE ST PL)|]; split; [exact WU'|]; cbn [bnow]; rewrite <- W'; exact D|].
    rewrite W'. destruct w' as [[[? ?] ?] ?]. reflexivity.
Qed.

Lemma started_work u kd f h: dunit_of (y_designs Y) u = Some (kd, f) -> just_started u h ->
  exists w e, at_work u kd h w /\ forall pm, let S := with_mem kd w pm in at_begin kd S e /\ c_waiting (s_c _ S) = false /\ c_reading (s_c _ S) = false.
Proof.
  intros DU (h0 & i & l & t & b & -> & RE & ST & PL & IW & IX & CM). pose proof (reached_then _ _ _ _ _ RE ST PL) as RE'.
  destruct (BACK _ RE) as (RW & n & FA & BR). destruct (BACK _ RE') as (_ & n' & _ & BR').
  assert (WU: exists w, b_dev _ (now h0) u = existT _ kd w).
  { destruct BR as [_ [(_ & _ & _ & Q)|(u0 & kd1 & f1 & w1 & e2 & e & rs & m & j & D0 & W0 & _ & _ & _ & _ & _ & OT & _)]].
    - destruct (Q u kd f I DU) as (w0 & _ & _ & A & _). eauto.
    - destruct (Int.eq_dec u u0) as [->|NE]; [rewrite DU in D0; injection D0 as <- <-; eauto|]. destruct (OT u kd f NE DU) as (w0 & _ & _ & A & _). eauto. }
  destruct WU as (w & WU).
  destruct (gets_start _ _ _ _ _ hold (fun kd f IN => proj1 (OKS kd f IN)) RW _ _ _ _ _ _ _ _ _ _ _ FA BR DU WU ST IW IX CM n' BR') as (w' & e & WU' & A).
  exists w', e. split; [|exact A]. split; [exact RE'|]. split; [exact WU'|]. destruct (A (b_pm _ b)) as (AB & W0 & R0).
  split; [intros [X|X]; cbn [bnow] in X; congruence|]. intros _ _ [K _]. cbn [bnow] in K.
  rewrite (stB_regs kd _ e KRcmd (ab_port _ _ _ AB) eq_refl), (proj1 (ab_fresh _ _ _ AB)) in K. discriminate.
Qed.

End WATCH.

(** ** Two boards *)

(** What ursa-hwgen -constant-time accepts, for units that never stop for
    the CPU, and without the option [mem], which assumes something of the
    memory ([UrsaCTNet.same_loads]; for those there is [UrsaCTStart.ct_start]
    only): a design [kd] with the public registers [pub]. *)
Definition accepted (kd: kdesign) (pub: list positive) : Prop :=
  exists y c, y_loads y = nil /\ ct_check kd y c pub = true /\ no_cpu c = true /\ start_ok kd = true.

(** Two lists of clock cycles.  As long as the bus has had the same timing
    ([same_bus]), and the CPU has not got the answer DONE, the same is seen
    of the next cycle. *)
Definition alike (cs1 cs2: list (bus_wires * inputs)) : Prop :=
  forall n x1 i1 x2 i2, nth_error cs1 n = Some (x1, i1) -> nth_error cs2 n = Some (x2, i2) ->
    (forall k y1 j1 y2 j2, (k < n)%nat -> nth_error cs1 k = Some (y1, j1) -> nth_error cs2 k = Some (y2, j2) -> same_bus j1 j2 /\ ~ says_done y1) ->
    x1 = x2.

(** In a run of each board, the unit [u1] of the one and [u2] of the other
    have just got START, are of the same accepted design, and have the same
    in the public registers.  Then what is seen of them is alike.  Nothing
    is said of the runs before, nor of other registers and the memories. *)
Definition secret_free (hold: Z) (Y1 Y2: system) : Prop :=
  forall u1 u2 kd f1 f2 pub, dunit_of (y_designs Y1) u1 = Some (kd, f1) -> dunit_of (y_designs Y2) u2 = Some (kd, f2) -> accepted kd pub ->
  forall h1 h2, just_started hold Y1 u1 h1 -> just_started hold Y2 u2 h2 ->
    (forall r, In r pub -> holds_reg Y1 u1 h1 r = holds_reg Y2 u2 h2 r) ->
  forall cs1 h1' cs2 h2', watched hold Y1 u1 h1 cs1 h1' -> watched hold Y2 u2 h2 cs2 h2' -> alike cs1 cs2.

(** The invariants of [ursa_board] hold in all runs. *)
Definition sound (hold: Z) (Y: system) : Prop :=
  (forall h, reached hold Y h -> backed (y_base Y) (y_designs Y) (y_asm Y) (y_lib Y) (y_prog Y) (y_pi Y) h) /\
  (forall kd f, In (kd, f) (y_designs Y) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true).

(** Two units that have just got START are at the beginning of [ongoing]. *)
Lemma started_ongoing hold Y1 Y2:
  (forall h, reached hold Y1 h -> backed (y_base Y1) (y_designs Y1) (y_asm Y1) (y_lib Y1) (y_prog Y1) (y_pi Y1) h) ->
  (forall kd f, In (kd, f) (y_designs Y1) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  (forall h, reached hold Y2 h -> backed (y_base Y2) (y_designs Y2) (y_asm Y2) (y_lib Y2) (y_prog Y2) (y_pi Y2) h) ->
  (forall kd f, In (kd, f) (y_designs Y2) -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  forall u1 u2 kd f1 f2 c pub, dunit_of (y_designs Y1) u1 = Some (kd, f1) -> dunit_of (y_designs Y2) u2 = Some (kd, f2) ->
  forall h1 h2, just_started hold Y1 u1 h1 -> just_started hold Y2 u2 h2 ->
  (forall r, In r pub -> holds_reg Y1 u1 h1 r = holds_reg Y2 u2 h2 r) ->
  exists w1 w2, at_work hold Y1 u1 kd h1 w1 /\ at_work hold Y2 u2 kd h2 w2 /\
    (forall pm1 pm2, ongoing kd no_upcalls c pub (with_mem kd w1 pm1) (with_mem kd w2 pm2)) /\
    (forall pm, stB kd (s_u _ (with_mem kd w1 pm)) KRcmd <> cmd_none /\ exists e, port_rel kd (s_u _ (with_mem kd w1 pm)) e) /\
    (forall pm, stB kd (s_u _ (with_mem kd w2 pm)) KRcmd <> cmd_none /\ exists e, port_rel kd (s_u _ (with_mem kd w2 pm)) e).
Proof.
  intros K1 O1 K2 O2 u1 u2 kd f1 f2 c pub D1 D2 h1 h2 S1 S2 PB.
  destruct (started_work hold Y1 K1 O1 u1 kd f1 h1 D1 S1) as (w1 & e1 & A1 & B1).
  destruct (started_work hold Y2 K2 O2 u2 kd f2 h2 D2 S2) as (w2 & e2 & A2 & B2).
  assert (ON: forall pm1 pm2, ongoing kd no_upcalls c pub (with_mem kd w1 pm1) (with_mem kd w2 pm2)).
  { intros pm1 pm2. destruct (B1 pm1) as (X1 & X2 & X3), (B2 pm2) as (Z1 & Z2 & Z3). left. constructor; [|congruence..].
    exists e1, e2. split; [exact X1|]. split; [exact Z1|]. intros r IN. specialize (PB r IN). unfold holds_reg in PB.
    destruct A1 as (_ & E1 & _), A2 as (_ & E2 & _). rewrite E1, E2 in PB. cbn [projT1 projT2] in PB.
    pose proof (ab_port _ _ _ X1) as P1. pose proof (ab_port _ _ _ Z1) as P2.
    assert (M: forall u e, port_rel kd u e -> regs_of kd e (KRpseudo r) = if kd_mapped kd (KRpseudo r) then stB kd u (KRpseudo r) else 0).
    { intros u e P. destruct (kd_mapped kd (KRpseudo r)) eqn:MP; [symmetry; exact (stB_regs kd u e _ P MP)|].
      unfold regs_of. destruct (kmap kd (KRpseudo r)) as [i|] eqn:KM; [|reflexivity]. rewrite (kmap_is_mapped _ _ _ KM) in MP. discriminate. }
    rewrite (M _ _ P1), (M _ _ P2). destruct (kd_mapped kd (KRpseudo r)); [exact PB | reflexivity]. }
  assert (CM: forall w e, (forall pm, let S := with_mem kd w pm in at_begin kd S e /\ c_waiting (s_c _ S) = false /\ c_reading (s_c _ S) = false) ->
            forall pm, stB kd (s_u _ (with_mem kd w pm)) KRcmd <> cmd_none /\ exists e, port_rel kd (s_u _ (with_mem kd w pm)) e).
  { intros w e H pm. destruct (H pm) as (AB & _). split; [|exists e; exact (ab_port _ _ _ AB)].
    rewrite (stB_regs kd _ e KRcmd (ab_port _ _ _ AB) eq_refl), (proj1 (ab_fresh _ _ _ AB)). discriminate. }
  exists w1, w2. split; [exact A1|]. split; [exact A2|]. split; [exact ON|]. split; [exact (CM w1 e1 B1) | exact (CM w2 e2 B2)].
Qed.

Theorem boards_secret_free hold Y1 Y2: sound hold Y1 -> sound hold Y2 -> secret_free hold Y1 Y2.
Proof.
  intros [K1 O1] [K2 O2] u1 u2 kd f1 f2 pub D1 D2 (y & c & NL & CK & NC & SO) h1 h2 S1 S2 PB cs1 h1' cs2 h2' W1 W2.
  pose proof (check_no_upcalls _ _ _ _ NL CK NC) as OK. destruct (O1 _ _ (in_designs _ _ _ _ D1)) as (BO & RO & NF).
  destruct (started_ongoing hold Y1 Y2 K1 O1 K2 O2 u1 u2 kd f1 f2 c pub D1 D2 h1 h2 S1 S2 PB) as (w1 & w2 & A1 & A2 & ON & _ & _).
  clear S1 S2 PB CK. intros n. revert cs1 cs2 h1 h2 w1 w2 W1 W2 A1 A2 ON.
  induction n as [|n IH]; intros [|c1 cs1] [|c2 cs2] h1 h2 w1 w2 W1 W2 A1 A2 ON x1 i1 x2 i2 N1 N2 T; try discriminate;
    destruct (next_cycle hold Y1 K1 O1 u1 kd f1 _ _ _ _ _ D1 W1 A1) as (pm1 & g1 & g1' & G1 & _ & W1' & E1 & X1);
    destruct (next_cycle hold Y2 K2 O2 u2 kd f2 _ _ _ _ _ D2 W2 A2) as (pm2 & g2 & g2' & G2 & _ & W2' & E2 & X2);
    pose proof (ongoing_seen kd no_upcalls c pub SO RO NF true _ _ (ON pm1 pm2)) as SE.
  - cbn in N1, N2. injection N1 as ->. injection N2 as ->. cbn [fst] in *. congruence.
  - cbn [nth_error] in N1, N2. destruct c1 as [y1 j1], c2 as [y2 j2]. cbn [fst snd] in *.
    destruct (T O y1 j1 y2 j2 ltac:(lia) eq_refl eq_refl) as [T0 ND].
    pose proof (ongoing_fsm kd c pub _ _ (ON pm1 pm2)) as FF.
    destruct (X1 (fun F => proj1 (ongoing_own kd c pub _ _ (ON pm1 pm2) F))) as [P1 [D|(w1' & A1' & Q1)]]; [contradiction|].
    destruct (X2 (fun F => proj2 (ongoing_own kd c pub _ _ (ON pm1 pm2) (eq_trans FF F)))) as [P2 [D|(w2' & A2' & Q2)]]; [exfalso; apply ND; rewrite E1, SE, <- E2; exact D|].
    pose proof (ongoing_step kd no_upcalls c pub OK SO BO RO NF hold true j1 j2 _ _ (ON pm1 pm2) T0 P1 P2 (no_data kd no_upcalls true _ _ eq_refl)) as ON'.
    apply (IH cs1 cs2 g1' g2' w1' w2' W1' W2' A1' A2') with (i1 := i1) (i2 := i2); auto.
    + intros q1 q2. rewrite Q1, Q2. exact (ongoing_mem kd c pub _ _ q1 q2 ON').
    + intros k z1 k1 z2 k2 L M1 M2. exact (T (S k) z1 k1 z2 k2 ltac:(lia) M1 M2).
Qed.

(** ** The theorems to read *)

(** A program compiled with -fhw-fast, next to its units: there is a
    strategy under which each run does what the source does
    ([faithful_board]), and any two runs are [secret_free].  Another such
    program, or the same one compiled in another way, can be the second:
    [ursa_boards_ct]. *)
Lemma sound_board opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board src base designs asm lib p1 hold pi t h) /\
        sound hold (mksystem base designs asm lib p1 pi).
Proof.
  intros PV T OKS. destruct (ursa_board_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE. destruct (X base lib hold SAFE) as (pi & Y). exists pi. intros B. split.
  - intros h0 t h I ST. exact (proj1 (Y h0 t h I ST)).
  - split; [|exact OKS]. intros h (h0 & t & I & ST). exact (proj2 (Y h0 t h I ST)).
Qed.

Theorem ursa_board_ct opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: bstrategy asm, let B := board base designs asm lib p1 hold pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board src base designs asm lib p1 hold pi t h) /\
        secret_free hold (mksystem base designs asm lib p1 pi) (mksystem base designs asm lib p1 pi).
Proof.
  intros PV T OKS. destruct (sound_board opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold src SAFE. destruct (X base lib hold SAFE) as (pi & F & S). exists pi. split; [exact F | exact (boards_secret_free _ _ _ S S)].
Qed.

Theorem ursa_boards_ct opts p asm designs opts' p' asm' designs':
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  proved (Some opts') -> compile (Some opts') p' = OK (asm', designs') ->
  (forall kd f, In (kd, f) (designs ++ designs') -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1 p1',
    SimplExpr.transl_program p = OK p1 /\ SimplExpr.transl_program p' = OK p1' /\
    forall base lib base' lib' hold,
      (forall beh, program_behaves (source_c lib p) beh -> not_wrong beh) ->
      (forall beh, program_behaves (source_c lib' p') beh -> not_wrong beh) ->
      exists (pi: bstrategy asm) (pi': bstrategy asm'),
        (forall h0 t h, let B := board base designs asm lib p1 hold pi in
           Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board (source_c lib p) base designs asm lib p1 hold pi t h) /\
        (forall h0 t h, let B := board base' designs' asm' lib' p1' hold pi' in
           Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_board (source_c lib' p') base' designs' asm' lib' p1' hold pi' t h) /\
        secret_free hold (mksystem base designs asm lib p1 pi) (mksystem base' designs' asm' lib' p1' pi').
Proof.
  intros PV T PV' T' OKS.
  destruct (sound_board opts p asm designs PV T (fun kd f IN => OKS kd f (in_or_app _ _ _ (or_introl IN)))) as (p1 & P1 & X).
  destruct (sound_board opts' p' asm' designs' PV' T' (fun kd f IN => OKS kd f (in_or_app _ _ _ (or_intror IN)))) as (p1' & P1' & X').
  exists p1, p1'. split; [exact P1|]. split; [exact P1'|]. intros base lib base' lib' hold SAFE SAFE'.
  destruct (X base lib hold SAFE) as (pi & F & S). destruct (X' base' lib' hold SAFE') as (pi' & F' & S').
  exists pi, pi'. split; [exact F|]. split; [exact F' | exact (boards_secret_free _ _ _ S S')].
Qed.

End ORDER.
