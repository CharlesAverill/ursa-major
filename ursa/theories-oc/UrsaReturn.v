(** * Ursa Major: return addresses in the memory of a real processor

    [implements] says that a processor's view of the memory ([p_view]) is the image of the
    memory of CompCert's assembly.  A saved return address is a pointer there whose offset counts instructions,
    so its image is the function's address plus this number.  A real processor has the address of a byte in that place.
    (Found by running the semantics next to RISC-V's official simulator.)

    There is a second such place on RISC-V.  A register that holds a number of 32 bits has its sign above, and a function
    that saves the register writes all 64 bits.  The image has zeros there.

    So [p_view] can be the memory of a real processor only up to the bytes of saved return addresses.  Here is the system
    in which the units work on the real memory ([rm]), and a processor knows which bytes hold a return
    address ([ret], which can be any set: it can have the upper halves of saved numbers as well).  [ursa_processor_real]: the conclusions of [ursa_processor] hold for it, up
    to where a unit has an access to such a byte open ([touches]). *)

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
Require Import UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaOneReq UrsaBoardNet UrsaBoardNetEndless UrsaProcessor.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The real memory of a processor *)

(** [ret p a]: the byte at [a] is one that the view has in another form: of a saved return address, or above a saved number of 32 bits. *)
Record real_memory (P: processor) : Type := mkreal {
  rm: pstate P -> Z -> Z;
  ret: pstate P -> Z -> bool;
  rm_bytes: forall p, bytes (rm p);
  rm_view: forall p, bytes (p_view P p);
  rm_same: forall p a, ret p a = false -> rm p a = p_view P p a;
  (** an access to a unit does not change which they are; after a read the view is what was given *)
  rm_read: forall p z pm p', p_read P p z pm p' -> ret p' = ret p /\ p_view P p' = pm;
  rm_wrote: forall p p', p_wrote P p p' -> ret p' = ret p /\ p_view P p' = p_view P p
}.

(** The memory [r], but where [q] says so [v]. *)
Definition patch (q: Z -> bool) (v r: Z -> Z) : Z -> Z := fun a => if q a then v a else r a.

Lemma patch_bytes q v r: bytes v -> bytes r -> bytes (patch q v r).
Proof. intros V R a. unfold patch. destruct (q a); auto. Qed.

(** The word at [a] has no byte of [q]. *)
Definition clear (q: Z -> bool) (a: Z) : Prop := forall i, 0 <= i < 8 -> q (a + i) = false.

Lemma flat_clear q v r a n: (forall i, 0 <= i < Z.of_nat n -> q (a + i) = false) -> flat (patch q v r) a n = flat r a n.
Proof.
  revert a. induction n as [|n IH]; intros a C; [reflexivity|]. cbn [flat]. rewrite IH.
  - unfold patch at 1. replace (q a) with false; [reflexivity|]. symmetry. rewrite <- (Z.add_0_r a). apply C. lia.
  - intros i B. rewrite <- Z.add_assoc. apply C. lia.
Qed.

Lemma patch_view P (M: real_memory P) p: patch (ret P M p) (p_view P p) (rm P M p) = p_view P p.
Proof. apply Axioms.functional_extensionality. intros a. unfold patch. destruct (ret P M p a) eqn:E; [reflexivity | exact (rm_same P M p a E)]. Qed.

Section ORDER.
Context {ORD: load_order}.

(** ** One clock cycle *)

(** The words that the memory's bus has under way have no byte of [q]. *)
Definition bus_clear (q: Z -> bool) (b: slave) : Prop :=
  (forall a, sl_rd b = Some a -> clear q a) /\ (forall a, sl_aw b = Some a -> clear q a).

Lemma inputs_patch kd x u b q v r: bus_clear q b -> inputs_of kd x u b (patch q v r) = inputs_of kd x u b r.
Proof.
  intros [C _]. unfold inputs_of. replace (match sl_rd b with Some w => rd_word (patch q v r) w | None => 0 end) with (match sl_rd b with Some w => rd_word r w | None => 0 end); [reflexivity|].
  destruct (sl_rd b) as [a|]; [|reflexivity]. symmetry. unfold rd_word. apply flat_clear. exact (C a eq_refl).
Qed.

Lemma write_patch q v r a d st: clear q a -> wr_word (patch q v r) a d st = patch q v (wr_word r a d st).
Proof.
  intros C. apply Axioms.functional_extensionality. intros z. unfold wr_word, patch. destruct (zle a z && zlt z (a + 8) && Z.testbit st (z - a)) eqn:E; [|reflexivity].
  rewrite !andb_true_iff in E. destruct E as [[E1 E2] _]. destruct (zle a z); [|discriminate]. destruct (zlt z (a + 8)); [|discriminate].
  replace (q z) with false; [reflexivity|]. symmetry. replace z with (a + (z - a)) by lia. apply C. lia.
Qed.

Lemma cycle_patch hold kd single x w q v r: bus_clear q (snd w) ->
  net_cycle hold kd single x w (patch q v r) = (fst (net_cycle hold kd single x w r), patch q v (snd (net_cycle hold kd single x w r))) /\
  s_awready hold kd single x w (patch q v r) = s_awready hold kd single x w r.
Proof.
  intros C. destruct w as [[u e] b]. cbn [snd] in C. unfold net_cycle, s_awready. rewrite (inputs_patch kd x u b q v r C). split; [|reflexivity]. cbn [fst snd]. f_equal.
  unfold bus_mem. destruct (_ && _); [|reflexivity]. destruct C as [_ C]. destruct (sl_aw b) as [a|]; [|reflexivity]. destruct (sl_w b) as [[d st]|]; [|reflexivity]. exact (write_patch q v r a d st (C a eq_refl)).
Qed.

(** ** The system *)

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
Variable M: real_memory P.
Notation rmem := (rm P M).
Notation retb := (ret P M).
Notation netdev kd := (netdev hold kd (single kd)).
Notation nupd := (nupd hold single).
Notation state := (pr_state hold single P).
Notation mk := (mkpr hold single P).
Notation cpu := (pr_cpu hold single P).
Notation dev := (pr_dev hold single P).
Notation port := (pr_pm hold single P).
Notation cycle kd := (net_cycle hold kd (single kd)).
Notation rvalid kd := (s_rvalid hold kd (single kd)).
Notation rdata kd := (s_rdata hold kd (single kd)).
Notation awready kd := (s_awready hold kd (single kd)).

(** As [pr_step]; [port] is the real memory behind the units' port, and equal to the processor's when that
    is at a register of a unit. *)
Definition synced_real (p: pstate P) (r: Z -> Z) : Prop := bytes r /\ (p_bus P p <> None -> r = rmem p).

Inductive rl_step : label -> state -> trace -> state -> Prop :=
  | rl_cpu p t p' W r r':
      p_done P p = None -> p_bus P p = None -> p_step P p t p' -> synced_real p' r' ->
      rl_step Cpu (mk p W r) t (mk p' W r')
  | rl_cycle p W r u kd w x w' r':
      is_unit designs u -> W u = existT _ kd w -> fits_bus x -> cycle kd x w r = (w', r') ->
      read_wires P p u x -> awready kd x w r = false -> (rvalid kd w' = true -> rvalid kd w = true) ->
      rl_step (Clock u) (mk p W r) E0 (mk p (nupd W u (existT _ kd w')) r')
  (* the processor gets the word; its memory is the port's then, and its view is that, but for the return addresses *)
  | rl_answer p p' W r u kd w x w' r' kk j:
      p_done P p = None -> p_bus P p = Some (BRead kk u j) -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> cycle kd x w r = (w', r') ->
      awready kd x w r = false -> rvalid kd w = false -> rvalid kd w' = true ->
      p_read P p (rdata kd w') (patch (retb p) (p_view P p) r') p' -> rmem p' = r' ->
      rl_step (read_label u j (rdata kd w')) (mk p W r) E0 (mk p' (nupd W u (existT _ kd w')) r')
  | rl_write p p' W r u kd w x w' r' kk j z:
      p_done P p = None -> p_bus P p = Some (BWrite kk u j z) -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> cycle kd x w r = (w', r') ->
      x_awidx x = Int.unsigned j -> x_wdata x = z -> x_arvalid x = false -> awready kd x w r = true ->
      p_wrote P p p' ->
      rl_step Cpu (mk p W r) E0 (mk p' (nupd W u (existT _ kd w')) r').

Definition rl_init (y: state) : Prop :=
  (exists s q, R (cpu y) s /\ start_asm (erased p1) q /\ Smallstep.initial_state (Asm.semantics asm (Genv.symboltbl (erased p1))) q s /\ layout base (c_mem asm s)) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, dev y u = existT _ kd w /\ net_reset hold kd (single kd) w) /\
  synced_real (cpu y) (port y).

Definition rl_system : Closed.semantics :=
  {| Closed.state := state;
     Closed.genvtype := unit;
     Closed.step _ y t y' := exists l, rl_step l y t y';
     Closed.initial_state := rl_init;
     Closed.final_state y i := p_done P (cpu y) = Some i;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

(** A unit has an access open to a word with a byte of a return address. *)
Definition touches (y: state) : Prop :=
  exists u kd w, is_unit designs u /\ dev y u = existT _ kd w /\ ~ bus_clear (retb (cpu y)) (snd w).

(** *** It is the system of [ursa_processor] *)

(** The state [z] of that system: the same, but for the return addresses in memory. *)
Definition ideal (y z: state) : Prop :=
  cpu z = cpu y /\ dev z = dev y /\ bytes (port y) /\ exists q v, port z = patch q v (port y) /\ bytes v /\ (forall a, q a = true -> retb (cpu y) a = true) /\
    (p_bus P (cpu y) <> None -> q = retb (cpu y) /\ v = p_view P (cpu y)).

Lemma clear_less q q' a: (forall i, q i = true -> q' i = true) -> clear q' a -> clear q a.
Proof. intros H C i B. specialize (C i B). destruct (q (a + i)) eqn:E; [rewrite (H _ E) in C; discriminate | reflexivity]. Qed.

Lemma untouched y u kd w q: ~ touches y -> is_unit designs u -> dev y u = existT _ kd w -> (forall i, q i = true -> retb (cpu y) i = true) -> bus_clear q (snd w).
Proof.
  intros T IU E H. assert (C: bus_clear (retb (cpu y)) (snd w)) by (apply NNPP; intros N; apply T; exists u, kd, w; auto).
  destruct C as [C1 C2]. split; intros a A; eapply clear_less; eauto.
Qed.

Lemma cycle_bytes kd x w r: bytes r -> bytes (snd (cycle kd x w r)).
Proof.
  intros B. destruct w as [[u e] b]. unfold net_cycle. cbn [snd]. unfold bus_mem. destruct (_ && _); [|exact B]. destruct (sl_aw b) as [a|]; [|exact B]. destruct (sl_w b) as [[d st]|]; [|exact B].
  intros z. unfold wr_word. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply B].
Qed.

Theorem rl_sim l y t y' z: rl_step l y t y' -> ideal y z -> ~ touches y -> exists z', pr_step designs hold single P l z t z' /\ ideal y' z'.
Proof.
  intros ST (E1 & E2 & B & q & v & E3 & BV & Q & AT) T. destruct z as [p0 W0 pm]. cbn [pr_cpu pr_dev pr_pm] in *. subst p0 W0 pm. inv ST; cbn [pr_cpu pr_dev pr_pm] in *.
  - destruct H2 as [B' SY]. exists (mk p' W (patch (retb p') (p_view P p') r')). split.
    + apply pr_cpu_step; auto. split; [apply patch_bytes; [apply (rm_view P M) | exact B']|]. intros BU. rewrite (SY BU). apply patch_view.
    + repeat (split; [solve [auto]|]). exists (retb p'), (p_view P p'). split; [reflexivity|]. split; [apply (rm_view P M)|]. auto.
  - pose proof (untouched _ u kd w q T H H0 Q) as C. destruct (cycle_patch hold kd (single kd) x w q v r C) as [NC AW]. rewrite H2 in NC. cbn [fst snd] in NC.
    exists (mk p (nupd W u (existT _ kd w')) (patch q v r')). split; [eapply pr_cycle; eauto; congruence|].
    split; [reflexivity|]. split; [reflexivity|]. split; [pose proof (cycle_bytes kd x w r B) as X; rewrite H2 in X; exact X|]. exists q, v. auto.
  - pose proof (untouched _ u kd w q T H1 H2 Q) as C. destruct (cycle_patch hold kd (single kd) x w q v r C) as [NC AW]. rewrite H4 in NC. cbn [fst snd] in NC.
    destruct AT as [-> ->]; [congruence|]. destruct (rm_read P M _ _ _ _ H8) as [RT VW].
    exists (mk p' (nupd W u (existT _ kd w')) (patch (retb p) (p_view P p) (rmem p'))). split; [eapply pr_answer; eauto; congruence|].
    split; [reflexivity|]. split; [reflexivity|]. split; [apply (rm_bytes P M)|]. exists (retb p'), (p_view P p'). cbn [pr_pm pr_cpu].
    split; [rewrite patch_view; symmetry; exact VW|]. split; [apply (rm_view P M)|]. auto.
  - pose proof (untouched _ u kd w q T H1 H2 Q) as C. destruct (cycle_patch hold kd (single kd) x w q v r C) as [NC AW]. rewrite H4 in NC. cbn [fst snd] in NC.
    destruct AT as [-> ->]; [congruence|]. destruct (rm_wrote P M _ _ H9) as [RT VW].
    exists (mk p' (nupd W u (existT _ kd w')) (patch (retb p) (p_view P p) r')). split; [eapply pr_write; eauto; congruence|].
    split; [reflexivity|]. split; [reflexivity|]. split; [pose proof (cycle_bytes kd x w r B) as X; rewrite H4 in X; exact X|]. exists (retb p), (p_view P p). cbn [pr_pm pr_cpu].
    split; [reflexivity|]. split; [apply (rm_view P M)|]. rewrite RT, VW. auto.
Qed.

Lemma rl_start y: rl_init y -> exists z, pr_init base designs asm p1 hold single P R z /\ ideal y z.
Proof.
  intros (A & D & B & SY). exists (mk (cpu y) (dev y) (patch (retb (cpu y)) (p_view P (cpu y)) (port y))). split.
  - split; [exact A|]. split; [exact D|]. cbn [pr_cpu pr_pm]. split; [apply patch_bytes; [apply (rm_view P M) | exact B]|]. intros BU. rewrite (SY BU). apply patch_view.
  - repeat (split; [solve [auto]|]). exists (retb (cpu y)), (p_view P (cpu y)). split; [reflexivity|]. split; [apply (rm_view P M)|]. auto.
Qed.

(** ** Finite runs *)

Section RUNS.
Notation se := (Genv.symboltbl (erased p1)).
Variable fine: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop.
Hypothesis IMP: implements base asm lib p1 P fine R.
Hypothesis CK: checked designs hold single.
Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B := (board base designs asm lib p1 hold pi0).
Hypothesis FIN: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.
Notation gets := (gets_to base designs asm lib p1 hold single pi0).
Notation prel := (prel asm hold single P R).
Notation full z := (stops base designs asm lib p1 hold single P R fine z).
Notation S1 := (Closed.step rl_system).

(** Where one can't say more: there is no room for a block, or a unit has an access to a return address open. *)
Definition ends_here (y z: state) : Prop := full z \/ touches y.

Theorem rl_goes y t y': star S1 tt y t y' -> forall z t1 h, ideal y z -> gets t1 h -> prel z h ->
  (exists z' t2 h', ideal y' z' /\ gets (t1 ** t2) h' /\ prel z' h' /\ same_trace base se t2 t) \/
  exists ta x tb zx t2 h', star S1 tt y ta x /\ star S1 tt x tb y' /\ t = ta ** tb /\ ideal x zx /\ ends_here x zx /\ gets (t1 ** t2) h' /\ prel zx h' /\ same_trace base se t2 ta.
Proof.
  induction 1 as [y|y ta y1 tb y2 t ST1 ST2 IH ->]; intros z t1 h ID G PR; [left; exists z, E0, h; rewrite E0_right; split; [exact ID|]; split; [exact G|]; split; [exact PR | apply same_trace_refl]|].
  assert (STOP: ends_here y z -> exists ta' x tb' zx t2 h', star S1 tt y ta' x /\ star S1 tt x tb' y2 /\ ta ** tb = ta' ** tb' /\ ideal x zx /\ ends_here x zx /\ gets (t1 ** t2) h' /\ prel zx h' /\ same_trace base se t2 ta').
  { intros EH. exists E0, y, (ta ** tb), z, E0, h. split; [apply star_refl|]. split; [eapply star_step; [exact ST1 | exact ST2 | reflexivity]|]. rewrite E0_right. split; [reflexivity|]. split; [exact ID|]. split; [exact EH|]. split; [exact G|]. split; [exact PR | apply same_trace_refl]. }
  destruct (classic (touches y)) as [T|T]; [right; apply STOP; right; exact T|].
  destruct ST1 as (l & ST1). destruct (rl_sim _ _ _ _ _ ST1 ID T) as (z1 & PS & ID1).
  destruct (pr_follows base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ _ _ G PR PS) as [NR|(t' & b & NS & PL & TR & PR')]; [right; apply STOP; left; exact NR|].
  destruct (IH z1 _ _ ID1 (gets_next base designs asm lib p1 hold single pi0 _ _ _ _ _ G NS PL) PR') as [(z' & t2 & h' & I2 & G' & PR2 & T2)|(tc & x & td & zx & t2 & h' & X & Y & -> & I2 & EH & G' & PR2 & T2)]; rewrite Eapp_assoc in G'.
  - left. exists z', (t' ** t2), h'. split; [exact I2|]. split; [exact G'|]. split; [exact PR2 | exact (same_trace_app _ _ _ _ _ _ TR T2)].
  - right. exists (ta ** tc), x, td, zx, (t' ** t2), h'. split; [eapply star_step; [exists l; exact ST1 | exact X | reflexivity]|]. split; [exact Y|]. rewrite Eapp_assoc. split; [reflexivity|]. split; [exact I2|]. split; [exact EH|]. split; [exact G'|]. split; [exact PR2 | exact (same_trace_app _ _ _ _ _ _ TR T2)].
Qed.
End RUNS.

(** ** Infinite runs *)

(** The run of that system behind an infinite one. *)
Lemma rl_behind (y: nat -> state) tr lb z0: ideal (y O) z0 -> (forall i, rl_step (lb i) (y i) (tr i) (y (S i))) -> (forall i, ~ touches (y i)) ->
  exists z: nat -> state, z O = z0 /\ (forall i, pr_step designs hold single P (lb i) (z i) (tr i) (z (S i))) /\ forall i, ideal (y i) (z i).
Proof.
  intros I0 ST T. assert (NEXT: forall i z, ideal (y i) z -> exists z', pr_step designs hold single P (lb i) z (tr i) z' /\ ideal (y (S i)) z') by (intros i z I; exact (rl_sim _ _ _ _ _ (ST i) I (T i))).
  set (nx := fun i (s: {z | ideal (y i) z}) => constructive_indefinite_description _ (NEXT i (proj1_sig s) (proj2_sig s))).
  set (zs := fix f i : {z | ideal (y i) z} := match i with O => exist _ z0 I0 | S i => exist _ (proj1_sig (nx i (f i))) (proj2 (proj2_sig (nx i (f i)))) end).
  exists (fun i => proj1_sig (zs i)). split; [reflexivity|]. split; [intros i; exact (proj1 (proj2_sig (nx i (zs i)))) | intros i; exact (proj2_sig (zs i))].
Qed.

Lemma fair_ideal y z lb: (forall i, ideal (y i) (z i)) -> fair_pr designs hold single P y lb -> fair_pr designs hold single P z lb.
Proof.
  intros I [F1 F2 F3 F4 F5]. assert (C: forall i, cpu (z i) = cpu (y i)) by (intros i; apply I). assert (D: forall i, dev (z i) = dev (y i)) by (intros i; apply I).
  assert (AR: forall i u, at_read designs hold single P (z i) u = at_read designs hold single P (y i) u) by (intros; unfold at_read; rewrite C; reflexivity).
  assert (AW: forall i u, at_write designs hold single P (z i) u = at_write designs hold single P (y i) u) by (intros; unfold at_write; rewrite C; reflexivity).
  assert (IR: forall i, in_reach hold single P (z i) = in_reach hold single P (y i)) by (intros; unfold in_reach; rewrite C; reflexivity).
  constructor.
  - intros i. destruct (F1 i) as (j & LE & X). exists j. split; [exact LE|]. rewrite C, D, IR. destruct X as [X|[(X & u & Y)|(X & u & Y & Z & W)]]; [auto | right; left; split; [exact X|]; exists u; rewrite AR; exact Y | right; right; split; [exact X|]; exists u; rewrite AW; auto].
  - intros u i. destruct (F2 u i) as (j & LE & X). exists j. split; [exact LE|]. rewrite AW, D. exact X.
  - intros u i. destruct (F3 u i) as (j & LE & X). exists j. split; [exact LE|]. rewrite AR, D. exact X.
  - intros u IU i. destruct (F4 u IU i) as (j & LE & X). exists j. split; [exact LE|]. rewrite D. exact X.
  - intros u c IU i. destruct (F5 u c IU i) as (j & LE & X). exists j. split; [exact LE|]. rewrite D. exact X.
Qed.

End SYSTEM.

(** ** The theorem *)

(** [ursa_processor], for a processor whose real memory has return addresses of its own.  The state [z] of [pr_faithful] has
    the same processor and the same units as [y]. *)
Theorem ursa_processor_real opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      forall (P: processor) (R: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop) (fine: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop) (M: real_memory P), implements base asm lib p1 P fine R ->
        let S := rl_system base designs asm p1 hold single P R M in
        let good t y := exists z, ideal hold single P M y z /\ pr_faithful base designs asm lib p1 hold single P R fine src t z in
        (forall y0 t y, Closed.initial_state S y0 -> star (Closed.step S) (Closed.globalenv S) y0 t y ->
           good t y \/ exists t1 y1 t2, star (Closed.step S) (Closed.globalenv S) y0 t1 y1 /\ star (Closed.step S) (Closed.globalenv S) y1 t2 y /\ t = t1 ** t2 /\
             good t1 y1 /\ ((exists z, ideal hold single P M y1 z /\ stops base designs asm lib p1 hold single P R fine z) \/ touches designs hold single P M y1)) /\
        (forall (y: nat -> pr_state hold single P) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state S (y O) ->
           (forall i, rl_step designs hold single P M (lb i) (y i) (tr i) (y (Datatypes.S i))) ->
           (forall i z, ideal hold single P M (y i) z -> ~ stops base designs asm lib p1 hold single P R fine z) ->
           (forall i, ~ touches designs hold single P M (y i)) -> fair_pr designs hold single P y lb ->
           exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh').
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src se WOK SAFE HOLD P R fine M IMP. destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & _ & _). cbv zeta in FIN.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  split.
  - intros y0 t y I ST. destruct (rl_start base designs asm p1 hold single P R M y0 I) as (z0 & I' & ID). destruct (pr_start base designs asm lib p1 hold single P R fine IMP pi0 _ I') as (h & I0 & PR).
    assert (G: gets_to base designs asm lib p1 hold single pi0 E0 h) by (exists h; split; [exact I0 | apply star_refl]).
    destruct (rl_goes base designs asm lib p1 hold single P R M fine IMP CK src pi0 FIN y0 t y ST z0 E0 h ID G PR) as [(z & t2 & h' & I2 & G' & PR' & T2)|(ta & x & tb & zx & t2 & h' & U & V & E & I2 & EH & G' & PR' & T2)].
    + left. exists z. split; [exact I2|]. exact (pr_good base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ G' PR' T2).
    + right. exists ta, x, tb. split; [exact U|]. split; [exact V|]. split; [exact E|]. split.
      * exists zx. split; [exact I2|]. exact (pr_good base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ G' PR' T2).
      * destruct EH as [EH|EH]; [left; exists zx; auto | right; exact EH].
  - intros y tr lb I ST ROOM TO FAIR. destruct (rl_start base designs asm p1 hold single P R M _ I) as (z0 & I' & ID).
    destruct (rl_behind designs hold single P M y tr lb z0 ID ST TO) as (z & Z0 & SZ & IZ).
    destruct (ursa_processor opts p asm designs PV T OKS) as (p2 & P2 & Y). rewrite P1 in P2. injection P2 as <-.
    destruct (Y base lib hold single WOK SAFE HOLD P R fine IMP) as [_ INF]. cbv zeta in INF.
    apply (INF z tr lb); [rewrite Z0; exact I' | exact SZ | intros i; exact (ROOM i _ (IZ i)) | exact (fair_ideal designs hold single P M y z lb IZ FAIR)].
Qed.

End ORDER.
