(** * Ursa Major: the program next to its hardware

    One system with what the other theorems have separately, for the
    default compiler ([hardware]):
    - the units are the netlists that Kôika makes of the designs with their
      bus port ([UrsaBusPort.bus_design]), which ursa-hwgen prints;
    - they run on their own clock: any unit can have a clock cycle at any
      moment, whether it is working or not;
    - the CPU reads and writes them only by putting words on the port for a
      cycle, and reads what the port has latched;
    - the source is CompCert C.

    [ursa_hardware]: if the source program does not go wrong, whatever a
    finite run of this system does, the source does too, and the run does
    not get stuck, but for lack of room in memory. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require Import Maps CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import Compopts CallConv Compiler RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra.
Require Clight RTL Asm RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require Import HWFast UrsaFastLift UrsaSplitFastproof.
Require Import Maps Op Registers RTL Locations Conventions Events CKLR Inject InjectFootprint Extends Injp Ext CAnew CA.
Require Import ValueAnalysis.
Require Import KIRwf RTLtoKIR UrsaCircuit UrsaUnit UrsaVRel UrsaKAsmStore HWFast HWFast0 HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaValues UrsaValuesDev UrsaFastEnd.
Require HWAddrproof.
Require Import Linking.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit.
Require Import UrsaClosed UrsaFromC.
Require Import UrsaLayout UrsaAdapterRef UrsaFlat UrsaPoll UrsaBus UrsaBusAsm UrsaBusWhole.
Require KoikaUnit UrsaNetlist.
From Stdlib Require Import Classical.

Require Import UrsaCircuitsWhole.
Require UrsaNoExt.
From Stdlib Require Import FunctionalExtensionality.

Require Import RTLtoKIRproof UrsaBusPort UrsaBusNet UrsaPorts UrsaClock.
From Stdlib Require Import FunctionalExtensionality.
Import KoikaUnit.

Local Open Scope Z_scope.

(** ** The rule of a default unit never aborts *)

Lemma one_write W st r e w s: ~ In r w -> exec_kaction W st w s (KAwrite r e) <> None.
Proof. intros N. cbn [exec_kaction]. destruct (in_dec kreg_eq r w); [contradiction | discriminate]. Qed.

Lemma two_writes W st r1 e1 r2 e2 w s: ~ In r1 w -> ~ In r2 w -> r1 <> r2 ->
  exec_kaction W st w s (KAseq (KAwrite r1 e1) (KAwrite r2 e2)) <> None.
Proof.
  intros N1 N2 NE. cbn [exec_kaction]. destruct (in_dec kreg_eq r1 w); [contradiction|].
  destruct (in_dec kreg_eq r2 (r1 :: w)) as [[E|E]|]; [contradiction | contradiction | discriminate].
Qed.

Lemma tr_instr_runs W st pcw i s: exec_kaction W st nil s (tr_instr pcw i) <> None.
Proof.
  destruct i; cbn [tr_instr]; try destruct (tr_operation _ _); try destruct (tr_condition _ _); try destruct o;
    unfold set_pc, set_status; first [apply one_write; cbn; tauto | apply two_writes; [cbn; tauto | cbn; tauto | discriminate]].
Qed.

Lemma tr_leaf_runs W st pcw n i rest s: exec_kaction W st nil s rest <> None -> exec_kaction W st nil s (tr_leaf pcw n i rest) <> None.
Proof.
  intros R. unfold tr_leaf. cbn [exec_kaction]. destruct (Z.eqb _ 0); [exact R | apply tr_instr_runs].
Qed.

Lemma tr_range_runs W st pcw s fuel: forall lo hi l, exec_kaction W st nil s (tr_range pcw fuel lo hi l) <> None.
Proof.
  assert (F: forall l, exec_kaction W st nil s (List.fold_right (fun ni acc => tr_leaf pcw (fst ni) (snd ni) acc) KAskip l) <> None).
  { induction l as [|x l IH]; [cbn; discriminate|]. apply tr_leaf_runs. exact IH. }
  induction fuel as [|fuel IH]; intros lo hi l; cbn [tr_range].
  - destruct l as [|[n i] l]; [cbn; discriminate|]. destruct l; [apply tr_leaf_runs; cbn; discriminate | exact (F ((n, i) :: p :: l))].
  - destruct l as [|[n i] l]; [cbn; discriminate|]. destruct l; [apply tr_leaf_runs; cbn; discriminate|].
    cbn [exec_kaction]. destruct (Z.eqb _ 0); apply IH.
Qed.

Theorem default_runs id f W st: kcycle W (kd_rule (RTLtoKIR.transl_function id f)) st <> None.
Proof.
  unfold kcycle. cbn [kd_rule RTLtoKIR.transl_function]. unfold unit_rule. cbn [exec_kaction].
  destruct (Z.eqb _ 0).
  - unfold cmd_is, bin. destruct (Z.eqb _ 0); [destruct (Z.eqb _ 0)|]; unfold set_pc, set_status, clear_cmd; cbn [exec_kaction in_dec kreg_eq]; vm_compute; discriminate.
  - unfold tr_code. pose proof (tr_range_runs W st (pc_width f) st (Datatypes.S (pc_width f)) 0 (two_power_nat (pc_width f)) (PTree.elements (fn_code f))) as X.
    destruct (exec_kaction W st nil st _) as [[? ?]|]; [discriminate | congruence].
Qed.

(** ** The hardware *)

(** A unit: the registers of its netlist with the port. *)
Definition punit_t : Type := { kd: kdesign & kenv (bus_design kd) }.
Definition pdev : Type := int -> punit_t.
Definition pupd (p: pdev) (u: int) (x: punit_t) : pdev := fun v => if Int.eq_dec v u then x else p v.

(** A clock cycle: control word [c] and data [z] on the port; [xt], what
    the inputs for the adapter's answers carry (a default unit ignores
    them). *)
Definition pcyc (c z: Z) (xt: Z -> Z -> Z -> Z) (x: punit_t) : punit_t :=
  existT _ (projT1 x) (UrsaNetlist.ncyc (bus_design (projT1 x)) (words c z xt) (projT2 x)).

(** What the port shows the CPU. *)
Definition plat (x: punit_t) : option Z := latched (projT1 x) (projT2 x).

(** The wires carry 31 bits of a register's index. *)
Definition wire (i: int) : Z := Int.unsigned i mod 2 ^ 31.

Lemma wire_ix i: ix (wire i).
Proof. unfold ix, wire. apply Z.mod_pos_bound. reflexivity. Qed.

Section HARDWARE.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Notation H := (units_of designs).
Notation tick2 := (vtick_q H).
Notation ans2 := (vanswer H).

Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation F := (circuits_free base designs asm lib p1).
Notation R := (kdev_rel base designs).

(** The registers of the unit [p u], without the port's, are [k u]. *)
Definition holds (p: pdev) (k: kdev) (u: int) : Prop :=
  exists kd e e', p u = existT _ kd e' /\ k u = existT _ kd e /\ port_rel kd e' e.

(** The CPU, the registers' values as it has last seen them, and the
    hardware. *)
Definition hstate : Type := (Smallstep.state (Asm.semantics asm) * gdev * pdev)%type.

(** The access of an MMIO call: which unit, which register, and the word to
    write, if it is a write. *)
Inductive access : query Asm.li_asm -> int -> int -> option val -> Prop :=
  | access_read kk b rs m u i:
      Genv.find_symbol se (mmio_read_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_read_sig kk) rs m = Vint u :: Vint i :: nil -> access (rs, m) u i None
  | access_write kk b rs m u i v:
      Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint i :: v :: nil -> access (rs, m) u i (Some v).

Inductive hstep : hstate -> trace -> hstate -> Prop :=
  (* the CPU *)
  | h_prog s t s' g p:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> hstep (s, g, p) t (s', g, p)
  | h_lib s q t r s' g p:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      hstep (s, g, p) t (s', g, p)
  (* a clock cycle of any unit, at any moment; [r], [z]: whatever is on the
     other wires *)
  | h_clock s g p u kd f r z xt:
      dunit_of designs u = Some (kd, f) -> ix r ->
      hstep (s, g, p) E0 (s, g, pupd p u (pcyc (w_tick r) z xt (p u)))
  (* a read of the status shows BUSY *)
  | h_busy s q rs m b s' g p u i kd f z xt:
      Smallstep.at_external L s q -> q = (rs, m) -> access q u i None -> Int.unsigned i = kreg_index KRstatus ->
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      dunit_of designs u = Some (kd, f) ->
      plat (pcyc (w_idle (wire i)) z xt (p u)) = Some st_busy ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig MK_i64) busy_reply rs, m) s' ->
      hstep (s, g, p) E0 (s', g, pupd p u (pcyc (w_idle (wire i)) z xt (p u)))
  (* another read: the CPU gets the value, among those that the latched bits
     encode, that the register stands for ([g]) *)
  | h_read s q r s' g d k d' k' p u i z xt:
      Smallstep.at_external L s q -> access q u i None ->
      catch_up base designs p1 q g (d, k) -> holds p k u ->
      gans_asm base designs ans2 se (d, k) q r (d', k') -> k' = k ->
      (forall bits, kgetu (k u) (Int.unsigned i) = Some bits -> plat (pcyc (w_idle (wire i)) z xt (p u)) = Some bits) ->
      Smallstep.after_external L s r s' ->
      hstep (s, g, p) E0 (s', (d', k'), pupd p u (pcyc (w_idle (wire i)) z xt (p u)))
  (* a write: the bits [z] of the value on the port *)
  | h_write s q r s' g d k d' k' p u i v z xt:
      Smallstep.at_external L s q -> access q u i (Some v) -> encodes (penc base) v z ->
      catch_up base designs p1 q g (d, k) -> holds p k u ->
      gans_asm base designs ans2 se (d, k) q r (d', k') -> k' = kupd k u (kputu (k u) (Int.unsigned i) z) -> 0 <= Int.unsigned i < 2 ^ 31 ->
      Smallstep.after_external L s r s' ->
      hstep (s, g, p) E0 (s', (d', k'), pupd p u (pcyc (w_write (wire i) 0) z xt (p u))).

Definition h_mem (s: hstate) : mem := asm_mem (snd (fst (fst s))).

(** Every unit starts in its reset state. *)
Definition preset (p: pdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> p u = existT _ kd (kreset (bus_design kd)).

Definition hardware : Closed.semantics :=
  {| Closed.state := hstate;
     Closed.genvtype := unit;
     Closed.step _ s t s' := hstep s t s' /\ placed base (h_mem s) (h_mem s');
     Closed.initial_state s := exists b, Closed.initial_state F (fst s, b) /\ preset (snd s);
     Closed.final_state s i := exists r, finish_asm r i /\ Smallstep.final_state L (fst (fst s)) r;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** ** The ports hold what the units of [circuits_free] do *)

Definition prel (p: pdev) (b: kdev) : Prop := forall u kd f, dunit_of designs u = Some (kd, f) ->
  exists e e', p u = existT _ kd e' /\ b u = existT _ kd e /\ port_rel kd e' e.

Lemma prel_upd p b u kd f e e':
  prel p b -> dunit_of designs u = Some (kd, f) -> port_rel kd e' e ->
  prel (pupd p u (existT _ kd e')) (kupd b u (existT _ kd e)).
Proof.
  intros PR D X v kd' f' D'. unfold pupd, kupd. destruct (Int.eq_dec v u) as [->|]; [|eauto].
  rewrite D in D'. inv D'. eauto.
Qed.

Lemma prel_wait p b u kd f e e':
  prel p b -> dunit_of designs u = Some (kd, f) -> b u = existT _ kd e -> port_rel kd e' e ->
  prel (pupd p u (existT _ kd e')) b.
Proof.
  intros PR D E X v kd' f' D'. unfold pupd. destruct (Int.eq_dec v u) as [->|]; [|eauto].
  rewrite D in D'. inv D'. eauto.
Qed.

(** A clock cycle of a unit with a port is one of the unit. *)
Lemma clock_ok p b u kd f r z xt:
  prel p b -> dunit_of designs u = Some (kd, f) -> ix r ->
  prel (pupd p u (pcyc (w_tick r) z xt (p u))) (kupd b u (ncycu xt (b u))).
Proof.
  intros PR D IX. destruct (PR _ _ _ D) as (e & e' & P & B & X). rewrite P, B. unfold pcyc, ncycu. cbn [projT1 projT2].
  eapply prel_upd; eauto. destruct X as (st & RD & RB).
  refine (proj1 (port_tick kd (BOK _ _ (dunit_of_in _ _ _ _ D)) xt st e' e r z IX RD _ (ex_intro _ st (conj RD RB)))).
  destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. rewrite KD. apply default_runs.
Qed.

(** ** What it does, [circuits_free] does *)

Lemma port_rel_inj kd f u e' e1 e2: dunit_of designs u = Some (kd, f) -> port_rel kd e' e1 -> port_rel kd e' e2 -> e1 = e2.
Proof.
  intros D (st1 & A1 & B1) (st2 & A2 & B2). apply Environments.equiv_eq. intros i.
  destruct (kmap_onto kd i) as (r & M).
  { destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. rewrite KD. cbn [kd_regs RTLtoKIR.transl_function].
    unfold used_regs. apply PTree.elements_keys_norepet. }
  apply UrsaBits.bz_inj. rewrite (A1 _ _ M), (A2 _ _ M).
  destruct (kmap (bus_design kd) r) as [j|] eqn:J.
  - rewrite <- (B1 _ _ J), <- (B2 _ _ J). reflexivity.
  - destruct (kmap_mapped _ _ (mapped_mono kd r (kmap_is_mapped _ _ _ M)) J).
Qed.

Lemma holds_eq p b k u kd f: prel p b -> dunit_of designs u = Some (kd, f) -> holds p k u -> k u = b u.
Proof.
  intros PR D (kd1 & e1 & e1' & P1 & K1 & X1). destruct (PR _ _ _ D) as (e & e' & P2 & B2 & X2).
  rewrite P1 in P2. pose proof (f_equal (@projT1 _ _) P2) as EK. cbn [projT1] in EK. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in P2. subst e1'. rewrite K1, B2. f_equal. eapply port_rel_inj; eauto.
Qed.

Lemma eq_holds p b k u kd f: prel p b -> dunit_of designs u = Some (kd, f) -> k u = b u -> holds p k u.
Proof. intros PR D E. destruct (PR _ _ _ D) as (e & e' & P & B & X). exists kd, e, e'. rewrite E. auto. Qed.

(** What an answer is about. *)
Lemma bounds_reg f: stub_bounds_ok f = true -> Zpos (max_reg_function f) < two_p 30.
Proof.
  unfold stub_bounds_ok, stub_bounds_ok_with. intros B. apply Z.ltb_lt.
  repeat (match type of B with _ && _ = true => apply andb_prop in B; destruct B as [B ?] end); try assumption.
Qed.

Lemma pow_facts: two_p 30 + 16 < 2 ^ 31 /\ 2 < 2 ^ 31.
Proof. split; reflexivity. Qed.

Lemma vwrite_small f x i v x': stub_bounds_ok f = true -> vwrite f x i v = Some x' -> 0 <= i < 2 ^ 31.
Proof.
  intros B W. apply bounds_reg in B. pose proof pow_facts as [P1 P2]. revert B P1 P2.
  generalize (two_p 30) (2 ^ 31). intros a c B P1 P2.
  unfold vwrite in W. cbn [kreg_index] in W.
  destruct (zeq i 0); [lia|]. destruct (zeq i 2); [lia|]. destruct (zlt 16 i); [|discriminate].
  destruct (zle _ _); [lia | discriminate].
Qed.

Lemma read_two kk rs m: exists a b, asm_args (mmio_read_sig kk) rs m = a :: b :: nil.
Proof.
  unfold asm_args, loc_arguments. change Archi.ptr64 with true. cbv iota. destruct kk, Archi.win64; do 2 eexists; reflexivity.
Qed.

Lemma write_three kk rs m: exists a b c, asm_args (mmio_write_sig kk) rs m = a :: b :: c :: nil.
Proof.
  unfold asm_args, loc_arguments. change Archi.ptr64 with true. cbv iota. destruct kk, Archi.win64; do 3 eexists; reflexivity.
Qed.

Lemma no_store d k u kd f x: R d k -> dunit_of designs u = Some (kd, f) -> kposted (k u) = Some x -> False.
Proof.
  intros REL D P. destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. destruct (REL _ _ _ D) as (e & st & KU & _).
  rewrite KU in P. unfold kposted in P. cbn [projT1] in P.
  replace (kd_stores kd) with (@nil (positive * (memory_chunk * positive * positive))) in P by (rewrite KD; reflexivity).
  cbn [List.find] in P. repeat match type of P with match ?y with _ => _ end = Some _ => destruct y; try discriminate end.
Qed.

Lemma gans_access d k q r d' k': R d k -> gans_asm base designs ans2 se (d, k) q r (d', k') ->
  exists u i kd f, dunit_of designs u = Some (kd, f) /\ kready (k u) /\
    ((access q u i None /\ k' = k) \/
     (exists v z, access q u i (Some v) /\ encodes (penc base) v z /\ k' = kupd k u (kputu (k u) (Int.unsigned i) z) /\ 0 <= Int.unsigned i < 2 ^ 31)).
Proof.
  intros REL A. inv A; unfold cview in *;
    match goal with X: vanswer _ _ _ _ _ _ |- _ => rename X into AN end; match goal with X: kanswer _ _ _ _ _ _ _ |- _ => rename X into KA end.
  - destruct (read_two kk rs m) as (a & c & E). rewrite E in AN, KA. inversion AN; subst. inversion KA; subst.
    + match goal with D: dunit_of _ ?u0 = Some (?kd0, ?f0) |- _ => exists u0, i, kd0, f0; split; [exact D|];
        split; [apply (rel_ready base designs _ _ _ _ _ REL D); assumption|] end.
      left. split; [apply (access_read kk b); assumption | reflexivity].
    + exfalso. eapply no_store; eauto.
  - destruct (write_three kk rs m) as (a & c & v1 & E). rewrite E in AN, KA. inversion AN; subst. inversion KA; subst.
    match goal with X: dunit_of _ _ = Some _ |- _ => rename X into D end.
    match goal with X: vwrite _ _ _ _ = Some _ |- _ => rename X into VW end.
    match goal with X: encodes _ _ _ |- _ => rename X into EN end.
    match goal with X: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in X; injection X as X end.
    subst.
    pose proof (proj1 (rel_ready base designs _ _ _ _ _ REL D) ltac:(assumption)) as RDY.
    pose proof (vwrite_small _ _ _ _ _ (proj2 (OK _ _ (dunit_of_in _ _ _ _ D))) VW) as SM.
    match type of D with _ = Some (?kd0, ?f0) => exists u, i, kd0, f0 end. split; [exact D|]. split; [exact RDY|]. right. exists v1, z.
    split; [apply (access_write kk b); assumption|]. split; [exact EN|]. split; [reflexivity | exact SM].
Qed.

Lemma wire_small i: 0 <= Int.unsigned i < 2 ^ 31 -> wire i = Int.unsigned i.
Proof. intros S. apply Z.mod_small. exact S. Qed.

(** Reading a register: the unit stays as it is, and the port shows it. *)
Lemma read_ok p b u kd f i z xt:
  prel p b -> dunit_of designs u = Some (kd, f) ->
  prel (pupd p u (pcyc (w_idle (wire i)) z xt (p u))) b /\
  (kready (b u) -> forall bits, kgetu (b u) (Int.unsigned i) = Some bits -> plat (pcyc (w_idle (wire i)) z xt (p u)) = Some bits) /\
  (~ kready (b u) -> Int.unsigned i = kreg_index KRstatus -> plat (pcyc (w_idle (wire i)) z xt (p u)) = Some st_busy).
Proof.
  intros PR D. destruct (PR _ _ _ D) as (e & e' & P & B & X). rewrite P, B. unfold pcyc, plat, kgetu. cbn [projT1 projT2].
  pose proof (BOK _ _ (dunit_of_in _ _ _ _ D)) as BK.
  destruct (port_idle kd BK xt (wire i) z e' e (wire_ix i) X) as [X2 RG].
  split; [eapply prel_wait; eauto|]. split.
  - intros RDY bits G. assert (SM: wire i = Int.unsigned i).
    { apply wire_small. destruct (Z_lt_le_dec (Int.unsigned i) (2 ^ 31)) as [|FAR]; [pose proof (Int.unsigned_range i); lia|]. exfalso.
      unfold kget in G. destruct (kreg_of_idx (Int.unsigned i)) as [r|] eqn:K; [|discriminate].
      destruct (kmap kd r) as [j|] eqn:M; [|discriminate]. unfold kreg_of_idx in K.
      repeat match type of K with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
      destruct (Z_lt_dec 16 (Int.unsigned i)); [|discriminate]. injection K as <-.
      apply kmap_is_mapped in M. cbn in M. apply existsb_exists in M. destruct M as (q & IN & E). apply Pos.eqb_eq in E.
      pose proof (ok_small kd BK q IN) as SL. unfold small in SL. rewrite two_power_nat_equiv in SL. cbn [kreg_index] in SL.
      change (Z.of_nat 31) with 31 in SL. subst q. lia. }
    rewrite SM in *. eapply ports_read; eauto. eapply default_on; eauto. eapply dunit_of_in; eauto.
  - intros NR ST. assert (SM: wire i = kreg_index KRstatus) by (rewrite wire_small; rewrite ST; [reflexivity | cbn; lia]).
    rewrite SM in *. eapply ports_read_busy; eauto.
Qed.

(** Writing one. *)
Lemma write_ok p b u kd f i z xt:
  prel p b -> dunit_of designs u = Some (kd, f) -> 0 <= Int.unsigned i < 2 ^ 31 ->
  prel (pupd p u (pcyc (w_write (wire i) 0) z xt (p u))) (kupd b u (kputu (b u) (Int.unsigned i) z)).
Proof.
  intros PR D SM. destruct (PR _ _ _ D) as (e & e' & P & B & X). rewrite P, B, (wire_small _ SM). unfold pcyc, kputu. cbn [projT1 projT2].
  eapply prel_upd; eauto. apply (port_write kd (BOK _ _ (dunit_of_in _ _ _ _ D)) xt (Int.unsigned i) 0 z e' e); auto; [unfold ix; lia | eapply default_on; eauto; eapply dunit_of_in; eauto].
Qed.

(** *** Steps *)

Notation fstep := (fstep base designs asm lib p1).

Lemma access_arg q u i o: access q u i o -> names_unit q u.
Proof.
  intros A. unfold names_unit. inv A; cbn [fst snd].
  - destruct (read_args kk rs m) as (l & E). congruence.
  - destruct (write_args kk rs m) as (l & E). congruence.
Qed.

Lemma names_same q u v: names_unit q u -> names_unit q v -> u = v.
Proof. unfold names_unit. congruence. Qed.

(** The free system's invariant ([UrsaClock]) and the relation of the
    ports to it. *)
Definition hinv (s: hstate) (b: kdev) : Prop :=
  ginv base designs tick2 ans2 asm lib p1 zeros (fst s, zeros) /\ lagged designs (snd (snd (fst s))) b /\ prel (snd s) b.

Lemma catch_rel q g g' s: ginv base designs tick2 ans2 asm lib p1 zeros ((s, g), zeros) ->
  Smallstep.at_external L s q -> catch_up base designs p1 q g g' -> R (fst g') (snd g').
Proof.
  intros I AT C. exact (proj2 (prun_inv base designs OK WF asm lib p1 _ _ _ (catch_prun base designs asm lib p1 s q g g' AT C) I)).
Qed.

(** What the hardware does, the free system does. *)
Theorem hstep_sim s t s' b:
  Closed.step hardware tt s t s' -> hinv s b ->
  exists b', star (Closed.step F) tt (fst s, b) t (fst s', b') /\ prel (snd s') b'.
Proof.
  intros [ST PL] (I & LAG & PR). destruct s as [[s g] p], s' as [[s' g'] p']. cbn [fst snd] in *. inv ST.
  - exists b. split; [|exact PR]. apply star_one. split; [apply f_prog; assumption | exact PL].
  - exists b. split; [|exact PR]. apply star_one. split; [eapply f_lib; eauto | exact PL].
  - (* a clock cycle: of a unit that works, or of one that is ready *)
    match goal with D: dunit_of _ _ = Some _ |- _ => rename D into D0 end.
    exists (kupd b u (ncycu xt (b u))). split; [|eapply clock_ok; eauto].
    destruct (classic (kready (b u))) as [RDY|NR].
    + destruct (PR _ _ _ D0) as (e & e' & P & B & X).
      rewrite (ready_idle designs OK WF u kd f (b u) xt D0 ltac:(rewrite B; reflexivity) RDY).
      replace (kupd b u (b u)) with b by (apply functional_extensionality; intros v; unfold kupd; destruct (Int.eq_dec v u); congruence).
      apply star_refl.
    + apply star_one. split; [eapply f_clock; eauto | exact PL].
  - (* BUSY *)
    match goal with D: dunit_of _ _ = Some _ |- _ => rename D into D0 end.
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    destruct (read_ok p b u kd f i z xt PR D0) as (PR' & RR & _).
    exists b. split; [|exact PR']. apply star_one. split; [|exact PL]. eapply f_busy; [eassumption | | eassumption].
    assert (NR: ~ kready (b u)).
    { intros RDY. destruct RDY as [NB NC]. destruct (PR _ _ _ D0) as (e & e' & P & B & X).
      destruct X as (st & RD & RB). assert (G: kgetu (b u) (Int.unsigned i) = Some (st KRstatus)).
      { rewrite B. unfold kgetu. cbn [projT1 projT2]. replace (Int.unsigned i) with (kreg_index KRstatus) by congruence. exact (kget_ctl kd st e KRstatus RD eq_refl eq_refl). }
      rewrite (RR (conj NB NC) _ G) in *. match goal with E: Int.unsigned i = _ |- _ => rewrite E in G end. congruence. }
    inv AC. match goal with E: asm_args (mmio_read_sig ?kk) _ _ = _ |- _ =>
      assert (A2: asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil) by
        (rewrite <- E; unfold asm_args, loc_arguments; change Archi.ptr64 with true; cbv iota; destruct kk, Archi.win64; reflexivity) end.
    econstructor; [eassumption | assumption |]. unfold cview. rewrite A2. econstructor; eauto.
  - (* a read *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    destruct (gans_access _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | (v & z1 & A & _)]; eapply names_same; eapply access_arg; eauto). subst u1.
    pose proof (holds_eq _ _ _ _ _ _ PR D0 HO) as KB.
    exists (kupd b u (k u)). split.
    + apply star_one. split; [eapply f_access; eauto using access_arg | exact PL].
    + rewrite KB. replace (kupd b u (b u)) with b by (apply functional_extensionality; intros v; unfold kupd; destruct (Int.eq_dec v u); congruence).
      exact (proj1 (read_ok p b u kd f i z xt PR D0)).
  - (* a write *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    destruct (gans_access _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | (v0 & z1 & A & _)]; eapply names_same; eapply access_arg; eauto). subst u1.
    pose proof (holds_eq _ _ _ _ _ _ PR D0 HO) as KB.
    eexists. split.
    + apply star_one. split; [eapply f_access; eauto using access_arg | exact PL].
    + rewrite kupd_same, KB. eapply write_ok; eauto.
Qed.

(** What the free system can do, the hardware can, or something else. *)
Theorem hstep_progress s b t fs':
  hinv s b -> Closed.step F tt (fst s, b) t fs' -> exists t' s', Closed.step hardware tt s t' s'.
Proof.
  intros (I & LAG & PR) [ST PL]. destruct s as [[s g] p], fs' as [[s' g'] b']. cbn [fst snd] in *. inv ST.
  - exists t, (s', g', p). split; [apply h_prog; assumption | exact PL].
  - exists t, (s', g', p). split; [eapply h_lib; eauto | exact PL].
  - eexists E0, (s', g', _). split; [eapply (h_clock _ _ _ u kd f 0 0 xt); eauto; unfold ix; lia | apply (placed_refl base)].
  - match goal with X: UrsaClock.fbusy _ _ _ _ _ |- _ => inv X end. unfold cview in *.
    match goal with X: kbusy _ _ _ _ _ |- _ => inv X end.
    match goal with D: dunit_of _ ?u = Some (?kd, ?f), NR: ~ kready _, E: _ = asm_args _ _ _, SI: Int.unsigned ?i = _ |- _ =>
      destruct (read_ok p b' u kd f i 0 (fun _ _ _ => 0) PR D) as (_ & _ & BU); specialize (BU NR SI) end.
    eexists E0, (s', g', _). split; [|exact PL].
    eapply h_busy; [eassumption | reflexivity | eapply (access_read MK_i64); [eassumption | assumption | symmetry; eassumption]
                    | assumption | eassumption | assumption | eassumption | exact BU | assumption].
  - match goal with C: catch_up _ _ _ _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    destruct (gans_access _ _ _ _ _ _ REL GA) as (u1 & i & kd & f & D0 & RDY & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | (v & z1 & A & _)]; eapply names_same; eauto using access_arg). subst u1.
    match goal with E: k u = b u |- _ => rename E into KB end. pose proof (eq_holds _ _ _ _ _ _ PR D0 KB) as HO.
    destruct CASE as [[A E] | (v & z & A & EN & E & SM)].
    + eexists E0, (s', (d', k'), _). split; [|exact PL].
      eapply (h_read _ _ _ _ _ _ _ _ _ _ _ _ 0 (fun _ _ _ => 0)); eauto.
      intros bits G. rewrite KB in *. exact (proj1 (proj2 (read_ok p b u kd f i 0 (fun _ _ _ => 0) PR D0)) RDY bits G).
    + eexists E0, (s', (d', k'), _). split; [|exact PL].
      eapply (h_write _ _ _ _ _ _ _ _ _ _ _ _ _ z (fun _ _ _ => 0)); eauto.
Qed.

(** *** Runs *)

Lemma hinv_star fs t fs' s s' b b':
  star (Closed.step F) tt fs t fs' -> fs = (fst s, b) -> fs' = (fst s', b') -> prel (snd s') b' ->
  hinv s b -> hinv s' b'.
Proof.
  intros ST -> -> PR (I & LAG & _).
  destruct (fstar_match base designs OK WF asm lib p1 _ _ _ ST I LAG) as (_ & I2 & LAG2). split; [exact I2|]. split; [exact LAG2 | exact PR].
Qed.

Lemma hrun s t s': star (Closed.step hardware) tt s t s' -> forall b, hinv s b ->
  exists b', star (Closed.step F) tt (fst s, b) t (fst s', b') /\ hinv s' b'.
Proof.
  induction 1 as [s|s1 t1 s2 t2 s3 t ST _ IH E]; intros b HI.
  - exists b. split; [apply star_refl | exact HI].
  - destruct (hstep_sim _ _ _ _ ST HI) as (b2 & ST2 & PR2).
    pose proof (hinv_star _ _ _ _ _ _ _ ST2 eq_refl eq_refl PR2 HI) as HI2.
    destruct (IH _ HI2) as (b3 & ST3 & HI3). exists b3. split; [eapply star_trans; eauto | exact HI3].
Qed.

Lemma hinit s: Closed.initial_state hardware s -> exists b, Closed.initial_state F (fst s, b) /\ hinv s b.
Proof.
  intros (b & IF & PS). exists b. split; [exact IF|]. destruct IF as (s0 & I0 & E). injection E as E1 E2. subst.
  split; [|split].
  - exact (ginv_init base designs tick2 ans2 asm lib p1 zeros (fun k => init_ok_d base designs OK k) _ I0).
  - intros u kd f D. exists O. split; [reflexivity | intros j J; lia].
  - intros u kd f D. destruct I0 as [(q & (_ & _ & K) & (_ & EG & _)) _]. cbn [fst snd] in *.
    exists (kreset kd), (kreset (bus_design kd)). split; [exact (PS _ _ _ D)|]. split; [exact (eq_trans (f_equal (fun g : gdev => snd g u) EG) (K _ _ _ D))|].
    apply port_reset. destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. rewrite KD. apply pc_width_pos.
Qed.

End HARDWARE.

(** ** The theorem *)

Theorem ursa_hardware {ADP: Adapter} p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  (* ursa-hwgen checks this, and refuses the program otherwise *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let HW := hardware base designs asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall s0 t s, Closed.initial_state HW s0 -> star (Closed.step HW) (Closed.globalenv HW) s0 t s ->
        (* the events so far are the source's *)
        (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
        (* if the program has ended, the source ends so *)
        (forall r, Closed.final_state HW s r -> program_behaves src (Terminates t r)) /\
        (* if not, it can go on, or there is no room for a new block *)
        ((exists r, Closed.final_state HW s r) \/ (exists t' s', Closed.step HW (Closed.globalenv HW) s t' s') \/
         (exists o, no_room base designs (vtick_q (units_of designs)) (vanswer (units_of designs)) asm lib p1 o t)).
Proof.
  intros T BOK. destruct (ursa_free_clock p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib src HW SAFE s0 t s I ST.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  destruct (hinit base designs OKD asm lib p1 s0 I) as (b0 & I0 & HI0).
  destruct (hrun base designs OKD WF BOK asm lib p1 _ _ _ ST _ HI0) as (b & ST2 & HI).
  destruct (X base lib SAFE _ _ _ I0 ST2) as (A & B & C).
  split; [exact A|]. split; [exact B|].
  destruct C as [F | [(t' & s' & N) | NR]]; [left; exact F | right; left | right; right; exact NR].
  exact (hstep_progress base designs OKD WF BOK asm lib p1 _ _ _ _ HI N).
Qed.
