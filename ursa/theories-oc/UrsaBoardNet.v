(** * Ursa Major: the program next to the netlists of the units and of their wrappers

    [UrsaBoard.board] has, for a wrapper, the state machine
    [UrsaAdapterFsm.step].  Here is the board with the netlists that ursa-hwgen
    prints: the registers of the unit's and of the wrapper's, and for a clock
    cycle one of both, with the wires between them
    ([UrsaWrapperWires.net_cycle]).  Not hardware of ours: the CPU, the flat
    memory, and the model of the other side of the memory's bus.

    [net_follows]: each step of this board is one of [board].
    [ursa_board_net]: the theorem [ursa_board], for this board.  It is for
    wrappers with an answer per load and with one answer ([single], which
    ursa-hwgen decides with [single_ok]), and for the loads in the order of the
    printed text ([load_order]).

    The CPU's side is that of the wires.  A read is over with the cycle that
    raises [s_rvalid], and the CPU gets what [s_rdata] then holds; it may take
    it later.  A write is over with the cycle in which [s_awready] is on. *)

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
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts.
Require Import UrsaBoard UrsaOneReq UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires.
Import ListNotations.
Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

(** ** One wrapper *)

Lemma rd_plat kd u: plat (existT _ kd u) = Some (bus_rd kd u).
Proof.
  pose proof (krel_stB kd u) as R. unfold plat, bus_rd. cbn [projT1 projT2]. rewrite (rd_get kd _ u R). reflexivity.
Qed.

(** A write that the wrapper does not take is none. *)
Definition unwrite (i: inputs) : inputs :=
  mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) false (i_widx i) (i_wdata i) (i_ar i) (i_aridx i).

Lemma unwrite_step U uc vw stores hold reread i S: wr U i S = false -> step U uc vw stores hold reread (unwrite i) S = step U uc vw stores hold reread i S.
Proof.
  intros W. assert (W2: wr U (unwrite i) S = false) by reflexivity. unfold step. f_equal.
  - unfold w_ctl, we, widx. rewrite W, W2. unfold w_dat. reflexivity.
  - unfold regs_next. rewrite W, W2. reflexivity.
Qed.

(** ** The system *)

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
(** Which wrappers keep one answer. *)
Variable single: kdesign -> bool.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation access := (access p1).
Notation asks := (asks asm p1).
Notation netdev kd := (netdev hold kd (single kd)).
Notation net_cycle kd := (net_cycle hold kd (single kd)).
Notation rvalid kd := (s_rvalid hold kd (single kd)).
Notation awready kd := (s_awready hold kd (single kd)).

Definition ndev : Type := int -> { kd: kdesign & netdev kd }.
Definition nupd (W: ndev) (u: int) (x: { kd: kdesign & netdev kd }) : ndev := fun v => if Int.eq_dec v u then x else W v.

(** [n_own]: as [b_own]. *)
Record nbstate : Type := mkn { n_cpu: cpu; n_dev: ndev; n_pm: Z -> Z; n_own: option (memory_chunk * Z * Z) }.

(** The numbers on the CPU's bus fit their wires. *)
Definition fits_bus (x: outside) : Prop := window (x_awidx x) /\ window (x_aridx x) /\ 0 <= x_wdata x < 2 ^ 64.

(** The CPU asks for a read only if it is at one. *)
Definition reads_if_asked (s: cpu) (u: int) (x: outside) : Prop :=
  x_arvalid x = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ x_aridx x = Int.unsigned j.

Inductive net_step (a: prov) : label -> nbstate -> trace -> nbstate -> Prop :=
  (* the CPU, as in [bstep] *)
  | n_prog s t s' W pm pm' o:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> image base (asm_mem (snd s')) pm' -> bytes pm' ->
      net_step a Cpu (mkn s W pm o) t (mkn s' W pm' o)
  | n_lib s q t r s' W pm pm' o:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      image base (asm_mem (snd s')) pm' -> bytes pm' ->
      net_step a Cpu (mkn s W pm o) t (mkn s' W pm' o)
  (* a clock cycle of a unit and its wrapper, whatever comes from the memory's
     bus; no write is taken, and no answer comes *)
  | n_cycle s W pm o u kd w x w' pm':
      is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
      reads_if_asked s u x -> awready kd x w pm = false -> (rvalid kd w' = true -> rvalid kd w = true) ->
      net_step a (Clock u) (mkn s W pm o) E0
        (mkn s (nupd W u (existT _ kd w')) pm' (match net_posting hold kd (single kd) w with Some p => Some p | None => o end))
  (* the cycle that raises [s_rvalid]: the CPU gets [s_rdata] *)
  | n_answer s rs m m' s' W pm o u kd w x w' pm' kk b j bits:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
      awready kd x w pm = false -> rvalid kd w = false -> rvalid kd w' = true ->
      bits = s_rdata hold kd (single kd) w' -> cpu_sees base a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      net_step a (read_label u j bits) (mkn s W pm o) E0 (mkn s' (nupd W u (existT _ kd w')) pm' None)
  (* the cycle in which a write is taken *)
  | n_write s rs m s' W pm o u kd w x w' pm' kk b j v:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      fits_bus x -> net_cycle kd x w pm = (w', pm') -> x_awidx x = Int.unsigned j -> encodes (penc base) v (x_wdata x) ->
      x_arvalid x = false -> awready kd x w pm = true ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      net_step a Cpu (mkn s W pm o) E0 (mkn s' (nupd W u (existT _ kd w')) pm' o).

(** The start: the CPU at [main], and both netlists after a reset. *)
Definition net_init (b: nbstate) : Prop :=
  (exists q, start_asm (erased p1) q /\ Smallstep.initial_state L q (n_cpu b)) /\ layout base (asm_mem (snd (n_cpu b))) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, n_dev b u = existT _ kd w /\ net_reset hold kd (single kd) w) /\
  image base (asm_mem (snd (n_cpu b))) (n_pm b) /\ bytes (n_pm b) /\ n_own b = None.
Definition net_final (b: nbstate) (i: int) : Prop := exists r, finish_asm r i /\ Smallstep.final_state L (n_cpu b) r.
Definition net_placed (b b': nbstate) : Prop := placed base (asm_mem (snd (n_cpu b))) (asm_mem (snd (n_cpu b'))).

(** ** It is the board of [UrsaBoard] *)

(** ursa-hwgen checks these. *)
Definition checked : Prop := forall kd f, In (kd, f) designs ->
  (bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) /\
  wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true).
Hypothesis CK: checked.

Notation stands kd := (stands hold kd (single kd)).
Notation bstate := (bstate asm).

(** The wrapper [wb] of [board] is what the netlists [w] hold. *)
Definition same_dev (W: ndev) (Wb: bdev) (pm: Z -> Z) : Prop :=
  forall u kd g, dunit_of designs u = Some (kd, g) -> exists w wb f, W u = existT _ kd w /\ Wb u = existT _ kd wb /\ stands kd w (with_mem kd wb pm) f.
Record nrel (b: nbstate) (c: bstate) : Prop := {
  nr_cpu: b_cpu asm c = n_cpu b; nr_pm: b_pm asm c = n_pm b; nr_own: b_own asm c = n_own b;
  nr_bytes: bytes (n_pm b); nr_dev: same_dev (n_dev b) (b_dev asm c) (n_pm b)
}.

(** What is known of the wrapper of [u]. *)
Lemma dev_of W Wb pm u kd w: same_dev W Wb pm -> is_unit designs u -> W u = existT _ kd w ->
  (exists g, In (kd, g) designs) /\ exists wb f, Wb u = existT _ kd wb /\ stands kd w (with_mem kd wb pm) f.
Proof.
  intros D [[kd1 g] IU] E. destruct (D u kd1 g IU) as (w1 & wb & f & A & B & C). rewrite E in A. pose proof (f_equal (@projT1 _ _) A) as K. cbn [projT1] in K. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in A. subst w1. split; [exists g; exact (dunit_of_in _ _ _ _ IU) | eauto].
Qed.

(** After a cycle of the wrapper of [u], and with the memory [pm']. *)
Lemma same_upd W Wb pm u kd w' S' f' g: same_dev W Wb pm -> dunit_of designs u = Some (kd, g) -> bytes (s_m _ S') -> stands kd w' S' f' ->
  same_dev (nupd W u (existT _ kd w')) (bupd Wb u (existT _ kd (parts_of kd S'))) (s_m _ S').
Proof.
  intros D DU BY ST v kd1 g1 DV. unfold nupd, bupd. destruct (Int.eq_dec v u) as [->|N].
  - rewrite DU in DV. injection DV as <- <-. exists w', (parts_of kd S'), f'. rewrite with_parts. auto.
  - destruct (D v kd1 g1 DV) as (w & wb & f & A & B & C). exists w, wb, f. split; [exact A|]. split; [exact B|]. exact (stands_mem hold kd1 (single kd1) w _ f _ C BY).
Qed.

Lemma same_mem W Wb pm pm': same_dev W Wb pm -> bytes pm' -> same_dev W Wb pm'.
Proof. intros D BY v kd1 g1 DV. destruct (D v kd1 g1 DV) as (w & wb & f & A & B & C). exists w, wb, f. split; [exact A|]. split; [exact B|]. exact (stands_mem hold kd1 (single kd1) w _ f _ C BY). Qed.

Lemma posting_same kd w S f: stands kd w S f -> net_posting hold kd (single kd) w = posting kd S.
Proof.
  intros ST. destruct (shown_ok hold kd (single kd) w S f ST) as (_ & _ & _ & BU & FS & _). destruct ST as [SU _ _ _ _]. destruct w as [[u e] b]. cbn [fst snd] in *. subst u.
  unfold net_posting, posting, posted. rewrite BU, FS. reflexivity.
Qed.

Lemma fits_windows x: fits_bus x -> windows x.
Proof. intros (A & B & C). split; [|split; [|exact C]]; unfold window, ix in *; lia. Qed.

(** One cycle of the netlists of [u], and what the CPU sees of it. *)
Lemma net_one W Wb pm u kd w x w' pm': same_dev W Wb pm -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
  exists wb f, Wb u = existT _ kd wb /\ let S := with_mem kd wb pm in let i := in_of x f in let S' := wcycle hold kd i S in
    s_m _ S' = pm' /\ bytes pm' /\ same_dev (nupd W u (existT _ kd w')) (bupd Wb u (existT _ kd (parts_of kd S'))) pm' /\
    net_posting hold kd (single kd) w = posting kd S /\ awready kd x w pm = wr _ i S /\
    rvalid kd w = f_rvalid f /\ s_bvalid hold kd (single kd) w = f_bvalid f /\ rvalid kd w' = c_reading (s_c _ S) || (f_rvalid f && negb (x_rready x)) /\
    s_bvalid hold kd (single kd) w' = wr _ i S || (f_bvalid f && negb (x_bready x)) /\
    (c_reading (s_c _ S) = true -> f_rvalid f = false /\ c_waiting (s_c _ S) = false /\ s_rdata hold kd (single kd) w' = bus_rd kd (fst (fst w))) /\
    s_u _ S = fst (fst w) /\ stands kd w S f /\ stands kd w' S' (front_next (wr _ i S) (c_reading (s_c _ S)) (pins_of kd x (fst (fst w))) f).
Proof.
  intros D IU E FB NC. destruct (dev_of W Wb pm u kd w D IU E) as ((g0 & IN) & wb & f & EB & ST). destruct (CK _ _ IN) as ((OK & RQ & NF) & WK & SK).
  exists wb, f. split; [exact EB|]. intros S i S'. pose proof (fits_windows x FB) as WX.
  destruct (net_cycle_ok hold kd (single kd) OK RQ NF WK SK x w S f WX ST) as [ST' M']. change (s_m _ S) with pm in ST', M'. rewrite NC in ST', M'. cbn [fst snd] in ST', M'.
  destruct (shown_ok hold kd (single kd) _ _ _ ST') as (BV & RV & RD & _ & _ & BY). destruct (shown_ok hold kd (single kd) _ _ _ ST) as (BV0 & RV0 & _).
  pose proof (awready_ok hold kd (single kd) OK RQ NF WK SK x w S f WX ST) as AW. change (s_m _ S) with pm in AW.
  change (step _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold true (in_of x f) S) with S' in *.
  destruct IU as [[kd1 g] DU]. assert (kd1 = kd) as ->.
  { destruct (D u kd1 g DU) as (w1 & _ & _ & A & _). rewrite E in A. pose proof (f_equal (@projT1 _ _) A) as K. symmetry. exact K. }
  split; [symmetry; exact M'|]. rewrite M'. split; [exact BY|]. split; [exact (same_upd W Wb pm u kd w' S' _ g D DU BY ST')|].
  split; [exact (posting_same kd w S f ST)|]. split; [exact AW|]. split; [exact RV0|]. split; [exact BV0|]. split; [rewrite RV; reflexivity|]. split; [rewrite BV; reflexivity|].
  split; [|split; [exact (sd_u _ _ _ _ _ _ ST) | split; [exact ST | exact ST']]]. intros R. pose proof (sd_free _ _ _ _ _ _ ST) as F. pose proof (sd_one _ _ _ _ _ _ ST) as O. fold S in F, O. rewrite R in F, O. rewrite orb_true_r in F. rewrite andb_true_r in O.
  split; [auto|]. split; [exact O|]. rewrite RD. cbn [front_next f_rdata]. rewrite R. reflexivity.
Qed.

Lemma in_calm x f: fits_bus x -> calm (unwrite (in_of x f)).
Proof. intros (A & B & _). repeat split; try apply A; apply B. Qed.

Lemma unwrite_cycle kd i S: wr _ i S = false -> wcycle hold kd (unwrite i) S = wcycle hold kd i S.
Proof. apply unwrite_step. Qed.

(** ** Each step is one of [board] *)

Theorem net_follows a l b t b' c: nrel b c -> net_step a l b t b' ->
  exists c', bstep base designs asm lib p1 hold a l c t c' /\ nrel b' c'.
Proof.
  intros [EC EP EO BY D] ST. destruct c as [cs Wb cpm co]. cbn [b_cpu b_dev b_pm b_own] in *. subst cs cpm co.
  inversion ST as [s t0 s' W pm pm' o S1 IM BY'|s q t0 r s' W pm pm' o A N E F IM BY'|s W pm o u kd w x w' pm' IU WU FB NC RA AW NA|s rs m m' s' W pm o u kd w x w' pm' kk bb j bits ASK IU WU FB NC AW RV RV' EB SE AF|s rs m s' W pm o u kd w x w' pm' kk bb j v AT FS PC ARG IU WU FB NC XI EN XA AW AF]; subst; cbn [n_cpu n_dev n_pm n_own] in *.
  - eexists. split; [apply b_prog; eassumption|]. constructor; try reflexivity; [exact BY' | exact (same_mem _ _ _ _ D BY')].
  - eexists. split; [eapply b_lib; eassumption|]. constructor; try reflexivity; [exact BY' | exact (same_mem _ _ _ _ D BY')].
  - destruct (net_one _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & RR & _). rewrite AW in W0. symmetry in W0.
    assert (RD: c_reading (snd (fst wb)) = false).
    { destruct (c_reading (snd (fst wb))) eqn:C; [|reflexivity]. destruct (RR C) as (F0 & _). rewrite R1 in NA. change (c_reading (s_c _ (with_mem kd wb pm))) with (c_reading (snd (fst wb))) in NA. rewrite C in NA. rewrite R0, F0 in NA. discriminate (NA eq_refl). }
    pose proof (b_cycle base designs asm lib p1 hold a s Wb pm o u kd wb (unwrite (in_of x f)) IU EB (in_calm x f FB) RD (fun H => RA (proj1 (andb_prop _ _ H)))) as B.
    cbv zeta in B, M, D', PG, W0. rewrite (unwrite_cycle kd _ _ W0), M, <- PG in B. eexists. split; [exact B|]. constructor; try reflexivity; assumption.
  - destruct (net_one _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & RR & SU & _). rewrite AW in W0. symmetry in W0.
    assert (RD: c_reading (snd (fst wb)) = true) by (rewrite R0 in RV; rewrite RV' in R1; rewrite RV in R1; symmetry in R1; rewrite andb_false_l, orb_false_r in R1; exact R1).
    destruct (RR RD) as (_ & _ & DT). rewrite DT in *.
    assert (PL: plat (existT _ kd (fst (fst (fst wb)))) = Some (bus_rd kd (fst (fst w)))) by (change (fst (fst (fst wb))) with (s_u _ (with_mem kd wb pm)); rewrite SU; apply rd_plat).
    pose proof (b_answer base designs asm lib p1 hold a s rs m m' s' Wb pm o u kd wb (unwrite (in_of x f)) kk bb j _ ASK IU EB (in_calm x f FB) RD PL SE AF) as B.
    cbv zeta in B, M, D', W0. rewrite (unwrite_cycle kd _ _ W0), M in B. eexists. split; [exact B|]. constructor; try reflexivity; assumption.
  - destruct (net_one _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & RR & _). rewrite AW in W0. symmetry in W0. unfold wr in W0. apply andb_prop in W0 as [W1 W2]. apply isst_iff in W2.
    pose proof FB as (F1 & F2 & _). assert (IA: i_ar (in_of x f) = false) by (cbn [i_ar in_of]; rewrite XA; reflexivity). rewrite XI in F1.
    pose proof (b_write base designs asm lib p1 hold a s rs m s' Wb pm o u kd wb (in_of x f) kk bb j v AT FS PC ARG IU EB F1 F2 W1 XI IA W2 EN AF) as B.
    cbv zeta in B, M, D'. rewrite M in B. eexists. split; [exact B|]. constructor; try reflexivity; assumption.
Qed.

Lemma init_rel b: net_init b -> exists c, binit base designs asm p1 c /\ nrel b c.
Proof.
  intros (Q & LA & D & IM & BY & OW).
  set (Wb := fun u => existT parts (projT1 (n_dev b u)) (kreset (bus_design (projT1 (n_dev b u))), regs0, cregs0, mkslave None None None) : wrapper).
  assert (X: forall u kd g, dunit_of designs u = Some (kd, g) -> exists w, n_dev b u = existT _ kd w /\ net_reset hold kd (single kd) w /\ Wb u = existT _ kd (kreset (bus_design kd), regs0, cregs0, mkslave None None None)).
  { intros u kd g DU. destruct (D u kd g DU) as (w & E & R). exists w. split; [exact E|]. split; [exact R|]. unfold Wb. rewrite E. reflexivity. }
  exists (mkb asm (n_cpu b) Wb (n_pm b) None). split.
  - split; [exact Q|]. split; [exact LA|]. split; [|auto]. intros u kd g DU. destruct (X u kd g DU) as (w & _ & _ & E). eexists. split; [exact E|].
    split; [reflexivity|]. split; [intros pm; constructor; reflexivity|]. repeat split; reflexivity.
  - constructor; [reflexivity | reflexivity | symmetry; exact OW | exact BY|]. intros u kd g DU. destruct (X u kd g DU) as (w & E & R & EB). eexists w, _, front0. split; [exact E|]. split; [exact EB|].
    exact (reset_stands hold kd (single kd) w (n_pm b) R BY).
Qed.

(** Every start of [board] is one of this board. *)
Theorem net_starts c: binit base designs asm p1 c -> exists b, net_init b /\ n_cpu b = b_cpu asm c /\ n_pm b = b_pm asm c.
Proof.
  intros (Q & LA & _ & IM & BY & OW).
  exists (mkn (b_cpu asm c) (fun u => match dunit_of designs u with
      | Some (kd, _) => existT _ kd (kreset (bus_design kd), kreset (wrap (load_codes kd) (kd_stores kd) hold true true (single kd)), mkslave None None None)
      | None => let kd := projT1 (b_dev asm c u) in existT _ kd (kreset (bus_design kd), kreset (wrap (load_codes kd) (kd_stores kd) hold true true (single kd)), mkslave None None None) end) (b_pm asm c) None).
  split; [|auto]. split; [exact Q|]. split; [exact LA|]. split; [|auto]. intros u kd g DU. cbn [n_dev]. rewrite DU. eexists. split; reflexivity.
Qed.

(** ** Its runs *)

Inductive nhist : Type :=
  | NStart (b: nbstate)
  | NThen (h: nhist) (l: label) (t: trace) (b: nbstate).
Definition nnow (h: nhist) : nbstate := match h with NStart b => b | NThen _ _ _ b => b end.

Inductive nhstep (pi: nhist -> prov) : nhist -> trace -> nhist -> Prop :=
  | nhstep_intro h l t b: net_step (pi h) l (nnow h) t b -> net_placed (nnow h) b -> nhstep pi h t (NThen h l t b).

Definition net_board (pi: nhist -> prov) : Closed.semantics :=
  {| Closed.state := nhist;
     Closed.genvtype := unit;
     Closed.step _ := nhstep pi;
     Closed.initial_state h := exists b, h = NStart b /\ net_init b;
     Closed.final_state h i := net_final (nnow h) i;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

(** The run of [board] that a run of this board stands for. *)
Section SHADOW.
Variable pi: bstrategy asm.
Notation B := (board base designs asm lib p1 hold pi).

(** The same step, with its label. *)
Definition next_board (l: label) (t: trace) (w w': bhist asm) : Prop :=
  exists c, bstep base designs asm lib p1 hold (pi w) l (bnow asm w) t c /\ bplaced base asm (bnow asm w) c /\ w' = BThen asm w l t c.

Fixpoint behind (h: nhist) : option (bhist asm) :=
  match h with
  | NStart b => choose (fun w => Closed.initial_state B w /\ nrel b (bnow asm w))
  | NThen h l t b => match behind h with
      | Some w => choose (fun w' => next_board l t w w' /\ nrel b (bnow asm w'))
      | None => None
      end
  end.
Definition on_nets : nhist -> prov := fun h => match behind h with Some w => pi w | None => None end.

Lemma behind_start b: net_init b -> exists w, behind (NStart b) = Some w /\ Closed.initial_state B w /\ nrel b (bnow asm w).
Proof. intros I. destruct (init_rel b I) as (c & IC & RC). apply choose_some. exists (BStart asm c). split; [exists c; auto | exact RC]. Qed.

Lemma behind_next h w l t b: behind h = Some w -> nrel (nnow h) (bnow asm w) -> net_step (on_nets h) l (nnow h) t b -> net_placed (nnow h) b ->
  exists w', behind (NThen h l t b) = Some w' /\ next_board l t w w' /\ nrel b (bnow asm w').
Proof.
  intros BH R S PL. unfold on_nets in S. rewrite BH in S. destruct (net_follows _ _ _ _ _ _ R S) as (c & BS & R').
  cbn [behind]. rewrite BH. apply choose_some. exists (BThen asm w l t c). split; [|exact R']. exists c. split; [exact BS|]. split; [|reflexivity].
  unfold bplaced, b_mem. rewrite (nr_cpu _ _ R), (nr_cpu _ _ R'). exact PL.
Qed.

Lemma next_step l t w w': next_board l t w w' -> Closed.step B tt w t w'.
Proof. intros (c & A & P & ->). constructor; assumption. Qed.

Theorem net_run h0 t h: Closed.initial_state (net_board on_nets) h0 -> star (Closed.step (net_board on_nets)) tt h0 t h ->
  exists w0 w, Closed.initial_state B w0 /\ star (Closed.step B) tt w0 t w /\ behind h = Some w /\ nrel (nnow h) (bnow asm w).
Proof.
  intros (b & -> & I) ST. destruct (behind_start b I) as (w0 & C0 & I0 & R). exists w0.
  cut (exists w, star (Closed.step B) tt w0 t w /\ behind h = Some w /\ nrel (nnow h) (bnow asm w)); [intros (w & X); exists w; auto|].
  change b with (nnow (NStart b)) in R. clear I0 I. revert ST C0 R. generalize (NStart b). intros h1 ST. revert w0.
  induction ST as [h2|h2 t1 h3 t2 h4 t3 S1 _ IH ->]; intros w0 C0 R; [exists w0; split; [apply star_refl | auto]|].
  cbn in S1. inversion S1 as [h' l t' b' S2 PL]; subst. destruct (behind_next _ _ _ _ _ C0 R S2 PL) as (w1 & C1 & S3 & R1).
  destruct (IH w1 C1 R1) as (w & S4 & X4). exists w. split; [eapply star_step; [exact (next_step _ _ _ _ S3) | exact S4 | reflexivity] | exact X4].
Qed.
End SHADOW.

(** *** Nothing holds it up *)

(** Each wrapper can have its next cycle, whatever comes from the memory's bus.
    If it raises [s_rvalid], the CPU can take the answer. *)
Lemma net_clocks a n b c u kd w x: facts base designs asm lib p1 a n -> brel base designs asm p1 n c -> nrel b c ->
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  is_unit designs u -> n_dev b u = existT _ kd w -> fits_bus x -> reads_if_asked (n_cpu b) u x -> awready kd x w (n_pm b) = false ->
  exists l b', net_step a l b E0 b' /\ n_dev b' u = existT _ kd (fst (net_cycle kd x w (n_pm b))) /\ n_pm b' = snd (net_cycle kd x w (n_pm b)) /\
    (l = Clock u \/ exists j bits, l = read_label u j bits).
Proof.
  intros FA BR [EC EP EO BY D] RW IU WU FB RA AW. destruct b as [s W pm o]. cbn [n_cpu n_dev n_pm n_own] in *. destruct (net_cycle kd x w pm) as [w' pm'] eqn:NC. cbn [fst snd].
  destruct (net_one _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & RR & SU & _). cbv zeta in *.
  assert (UP: forall y, nupd W u y u = y) by (intros y; unfold nupd; destruct (Int.eq_dec u u); congruence).
  destruct (c_reading (s_c _ (with_mem kd wb pm))) eqn:RD.
  - destruct (RR eq_refl) as (F0 & _ & DT). rewrite F0 in *. rewrite orb_true_l in R1.
    destruct (board_answers base designs asm lib p1 RW a n c u kd wb FA BR IU EB RD) as (rs & m & kk & bb & j & bits & m' & s' & ASK & PL & SE & AF).
    rewrite EC, EO in *. change (fst (fst (fst wb))) with (s_u _ (with_mem kd wb pm)) in PL. rewrite SU, rd_plat in PL. injection PL as <-. rewrite <- DT in AF.
    eexists _, _. split; [eapply n_answer; eauto|]. cbn [n_dev n_pm]. rewrite UP. eauto 8.
  - eexists _, _. split; [eapply n_cycle; eauto; rewrite R1, R0; cbn [orb]; intros H; exact (proj1 (andb_prop _ _ H))|]. cbn [n_dev n_pm]. rewrite UP. auto.
Qed.

(** The CPU can take its next step, or waits. *)
Lemma net_cpu a n b c: facts base designs asm lib p1 a n -> brel base designs asm p1 n c -> nrel b c ->
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  (forall q u j v, Smallstep.at_external L (n_cpu b) q -> access q u j (Some v) -> window (Int.unsigned j)) ->
  (exists i, net_final b i) \/ (exists t b', net_step a Cpu b t b' /\ net_placed b b') \/
  (exists rs m kk bb u j, asks (n_cpu b) rs m kk bb u j /\ is_unit designs u) \/
  (exists q u j v kd w, Smallstep.at_external L (n_cpu b) q /\ access q u j (Some v) /\ is_unit designs u /\
     n_dev b u = existT _ kd w /\ s_bvalid hold kd (single kd) w = true) \/
  no_space base designs false asm lib p1 a n.
Proof.
  intros FA BR [EC EP EO BY D] RW WIN. destruct b as [s W pm o], c as [cs Wb cpm co]. cbn [n_cpu n_dev n_pm n_own b_cpu b_dev b_pm b_own] in *. subst cs cpm co.
  destruct (board_cpu base designs asm lib p1 hold RW a n _ FA BR WIN) as [F|[(t & c' & ST & PL)|[A|N]]]; [left; exact F | | right; right; left; exact A | auto 6].
  right. unfold net_placed. unfold bplaced, b_mem in PL. cbn [b_cpu n_cpu] in *.
  inversion ST as [s1 t0 s' W1 pm1 pm' o1 S1 IM BY'|s1 q t0 r s' W1 pm1 pm' o1 A N E F IM BY'|s1 W1 pm1 o1 u kd wb i IU WU CA RD AR|s1 rs m m' s' W1 pm1 o1 u kd wb i kk bb j bits ASK IU WU CA RD PLT SE AF|s1 rs m s' W1 pm1 o1 u kd wb i kk bb j v AT FS PC ARG IU WU WN WX IW IX IA FI EN AF]; subst; cbn [b_cpu] in PL.
  - left. eexists _, _. split; [apply n_prog; eassumption | exact PL].
  - left. eexists _, _. split; [eapply n_lib; eassumption | exact PL].
  - right. left. exists rs, m, kk, bb, u, j. auto.
  - pose proof IU as [[kd1 g] DU]. destruct (D u kd1 g DU) as (w & wb1 & f & EW & EB & SD). rewrite WU in EB. pose proof (f_equal (@projT1 _ _) EB) as K. cbn [projT1] in K. subst kd1.
    apply Eqdep.EqdepTheory.inj_pair2 in EB. subst wb1. destruct (s_bvalid hold kd (single kd) w) eqn:BV.
    + right. right. left. exists (rs, m), u, j, v, kd, w. split; [exact AT|]. split; [|auto]. exact (access_write p1 _ _ _ _ _ _ _ FS PC ARG).
    + left. set (x := mkout false false false false false true true (Int.unsigned j) (mask 64 (i_wdata i)) false false 0 false).
      assert (FB: fits_bus x). { split; [exact WN|]. split; [split; reflexivity || lia|]. exact (mask_fit 64 _). }
      destruct (net_cycle kd x w pm) as [w' pm'] eqn:NC. destruct (net_one _ _ _ _ _ _ _ _ _ D IU EW FB NC) as (wb1 & f1 & EB & _ & _ & _ & _ & AW & _ & BV1 & _). cbv zeta in AW.
      rewrite WU in EB. apply Eqdep.EqdepTheory.inj_pair2 in EB. subst wb1. rewrite BV in BV1.
      eexists _, _. split; [eapply n_write with (x := x); try eassumption; try reflexivity|exact PL].
      * apply enc_mask. exact EN.
      * rewrite AW. unfold wr. cbn [i_wr in_of x_awvalid x_wvalid x]. rewrite <- BV1. cbn [andb negb]. apply isst_iff. exact FI.
Qed.
End BOARD.

(** ** The theorem *)

(** What one can say of a run, after events [t], at [h]: [faithful_board], for
    the netlists. *)
Record faithful_net (src: Closed.semantics) base designs asm lib p1 hold (single: kdesign -> bool) (pi: nhist asm hold single -> prov) (t: trace) (h: nhist asm hold single) : Prop := {
  (** the events so far are the source's *)
  fn_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  fn_end: forall r, net_final asm p1 hold single (nnow _ _ _ h) r -> program_behaves src (Terminates t r);
  (** if not, the CPU can go on; or waits for the answer of a wrapper; or for
      a wrapper to take back [s_bvalid], from its last write; or needs a block
      of memory for which there is no room *)
  fn_cpu: (forall q u j v, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (n_cpu _ _ _ (nnow _ _ _ h)) q ->
             access p1 q u j (Some v) -> window (Int.unsigned j)) ->
    (exists i, net_final asm p1 hold single (nnow _ _ _ h) i) \/
    (exists t' b', net_step base designs asm lib p1 hold single (pi h) Cpu (nnow _ _ _ h) t' b' /\ net_placed base asm hold single (nnow _ _ _ h) b') \/
    (exists rs m kk bb u j, asks asm p1 (n_cpu _ _ _ (nnow _ _ _ h)) rs m kk bb u j /\ is_unit designs u) \/
    (exists q u j v kd w, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (n_cpu _ _ _ (nnow _ _ _ h)) q /\
       access p1 q u j (Some v) /\ is_unit designs u /\ n_dev _ _ _ (nnow _ _ _ h) u = existT _ kd w /\ s_bvalid hold kd (single kd) w = true) \/
    exists a n, fst n = n_cpu _ _ _ (nnow _ _ _ h) /\ no_space base designs false asm lib p1 a n;
  (** each wrapper can always have its next clock cycle, whatever the memory's
      bus does: the one that the netlists compute; if a write waits, see [fn_cpu] *)
  fn_clock: forall u kd w x, is_unit designs u -> n_dev _ _ _ (nnow _ _ _ h) u = existT _ kd w -> fits_bus x ->
    reads_if_asked asm p1 (n_cpu _ _ _ (nnow _ _ _ h)) u x -> s_awready hold kd (single kd) x w (n_pm _ _ _ (nnow _ _ _ h)) = false ->
    let r := net_cycle hold kd (single kd) x w (n_pm _ _ _ (nnow _ _ _ h)) in
    exists l b', net_step base designs asm lib p1 hold single (pi h) l (nnow _ _ _ h) E0 b' /\ n_dev _ _ _ b' u = existT _ kd (fst r) /\ n_pm _ _ _ b' = snd r;
  (** [s_bvalid] goes down when the CPU takes the response *)
  fn_response: forall u kd w x, is_unit designs u -> n_dev _ _ _ (nnow _ _ _ h) u = existT _ kd w -> fits_bus x ->
    s_awready hold kd (single kd) x w (n_pm _ _ _ (nnow _ _ _ h)) = false -> x_bready x = true ->
    s_bvalid hold kd (single kd) (fst (net_cycle hold kd (single kd) x w (n_pm _ _ _ (nnow _ _ _ h)))) = false;
  (** when no store of a unit is on its way, the flat memory holds the CPU's *)
  fn_memory: n_own _ _ _ (nnow _ _ _ h) = None -> image base (asm_mem (snd (n_cpu _ _ _ (nnow _ _ _ h)))) (n_pm _ _ _ (nnow _ _ _ h))
}.

(** If each finite run of [board] is so, each run of the netlists is. *)
Lemma net_faithful src base designs asm lib p1 hold (single: kdesign -> bool) (pi: bstrategy asm): checked designs hold single ->
  (forall h0 t h, Closed.initial_state (board base designs asm lib p1 hold pi) h0 -> star (Closed.step (board base designs asm lib p1 hold pi)) tt h0 t h ->
     faithful_board src base designs asm lib p1 hold pi t h /\ backed base designs asm lib p1 pi h) ->
  let pn := on_nets base designs asm lib p1 hold single pi in
  forall h0 t h, Closed.initial_state (net_board base designs asm lib p1 hold single pn) h0 -> star (Closed.step (net_board base designs asm lib p1 hold single pn)) tt h0 t h ->
    faithful_net src base designs asm lib p1 hold single pn t h.
Proof.
  intros CK Y pn h0 t h I ST.
  destruct (net_run base designs asm lib p1 hold single CK pi h0 t h I ST) as (w0 & w & I0 & S0 & BH & NR).
  destruct (Y w0 t w I0 S0) as [[E F _ _ M] (RW & n & FA & BR)].
  assert (PI: pn h = pi w) by (unfold pn, on_nets; rewrite BH; reflexivity).
  pose proof NR as [EC EP EO BY D]. constructor.
  - exact E.
  - intros r (rr & F1 & F2). apply F. exists rr. rewrite EC. auto.
  - intros WIN. rewrite PI. destruct (net_cpu base designs asm lib p1 hold single CK (pi w) n _ _ FA BR NR RW WIN) as [C|[C|[C|[C|C]]]]; auto 6.
    right. right. right. right. exists (pi w), n. split; [|exact C]. rewrite <- EC. exact (proj1 BR).
  - intros u kd ww x IU WU FB RA AW r. rewrite PI. destruct (net_clocks base designs asm lib p1 hold single CK (pi w) n _ _ u kd ww x FA BR NR RW IU WU FB RA AW) as (l & b' & A1 & A2 & A3 & _). exists l, b'. auto.
  - intros u kd ww x IU WU FB AW BRD. destruct (net_cycle hold kd (single kd) x ww _) as [w' pm'] eqn:NC.
    destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & _ & _ & _ & _ & _ & A1 & _ & _ & _ & A2 & _). cbv zeta in *. cbn [fst].
    rewrite A2, <- A1, AW, BRD. apply andb_false_r.
  - intros O. rewrite <- EP. unfold b_mem in M. rewrite <- EC. apply M. rewrite EO. exact O.
Qed.

(** The program next to the netlists of its units and their wrappers. *)
Theorem ursa_board_net opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (* and these, before it prints the wrapper *)
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: nhist asm hold single -> prov, let B := net_board base designs asm lib p1 hold single pi in
        forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
          faithful_net src base designs asm lib p1 hold single pi t h.
Proof.
  intros PV T OKS. destruct (ursa_board_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK SAFE. destruct (X base lib hold SAFE) as (pi & Y). exists (on_nets base designs asm lib p1 hold single pi).
  apply net_faithful; [|exact Y]. intros kd f IN. split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)].
Qed.

End ORDER.
