(** * Ursa Major: the program next to its hardware

    One theorem, [ursa_hardware], for every setting of the compiler, about
    one system with what the other theorems have separately ([hardware]):
    - the units are the netlists that Kôika makes of the designs with their
      bus port ([UrsaBusPort.bus_design]), which ursa-hwgen prints;
    - the CPU reads and writes them only by putting words on the port for a
      cycle, and reads what the port has latched;
    - the source is CompCert C.

    The clock of the units has two modes, as in the wrapper that ursa-hwgen
    prints.  A default unit runs on its own clock: it can have a cycle at
    any moment, whether it is working or not.  A unit of [-fhw-fast] reads
    memory in its cycles, so it has them only while the CPU waits for its
    status: the memory is then the CPU's, and nothing else changes it.
    What it reads is right about that memory; undefined bytes can be
    anything ([UrsaAdapter.adapter_ok]).

    [ursa_hardware]: if the source program does not go wrong, whatever a
    finite run of this system does, the source does too, and the run does
    not get stuck, but for lack of room in memory.

    [ursa_hardware_endless]: and if the hardware runs for ever, with fair
    clocks, so does the source. *)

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

Require Import RTLtoKIRproof UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem.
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

(** ** The system *)

Section SYSTEM.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
(** Whether the units run all the time. *)
Variable free: bool.
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation R := (kdev_rel base designs).
Notation catch_up := (catch_up base designs tick2 p1).
Notation prun := (prun base designs tick2 ans2 asm lib p1).
Notation goes_on := (goes_on base designs tick2 ans2 asm lib p1).
Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).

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

Inductive hstep : label -> hstate -> trace -> hstate -> Prop :=
  (* the CPU *)
  | h_prog s t s' g p:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> hstep Cpu (s, g, p) t (s', g, p)
  | h_lib s q t r s' g p:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      hstep Cpu (s, g, p) t (s', g, p)
  (* a clock cycle of any unit, at any moment; [r], [z]: whatever is on the
     other wires; [xt]: the inputs from the adapter, which such a unit does
     not use *)
  | h_clock s g p u kd f r z xt:
      free = true -> dunit_of designs u = Some (kd, f) -> ix r ->
      hstep (Clock u) (s, g, p) E0 (s, g, pupd p u (pcyc (w_tick r) z xt (p u)))
  (* a clock cycle of a unit whose status the CPU waits for; [xt]: the
     answers of its adapter, any that are right about the CPU's memory at
     this moment, [snd q] *)
  | h_clock_wait s q g g' p u r z xt:
      free = false -> Smallstep.at_external L s q -> names_unit q u -> ix r ->
      adapter_ok base (snd q) xt ->
      gtick_asm base designs tick2 se g q g' -> snd g' = kupd (snd g) u (ncycu xt (snd g u)) -> holds p (snd g) u ->
      hstep (Clock u) (s, g, p) E0 (s, g', pupd p u (pcyc (w_tick r) z xt (p u)))
  (* a read of the status shows BUSY *)
  | h_busy s q rs m b s' g p u i kd f z xt:
      Smallstep.at_external L s q -> q = (rs, m) -> access q u i None -> Int.unsigned i = kreg_index KRstatus ->
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      dunit_of designs u = Some (kd, f) ->
      plat (pcyc (w_idle (wire i)) z xt (p u)) = Some st_busy ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig MK_i64) busy_reply rs, m) s' ->
      hstep (Busy u) (s, g, p) E0 (s', g, pupd p u (pcyc (w_idle (wire i)) z xt (p u)))
  (* another read: the CPU gets the value, among those that the latched bits
     encode, that the register stands for ([g]) *)
  | h_read s q r s' g d k d' k' p u i z xt:
      Smallstep.at_external L s q -> access q u i None ->
      catch_up q g (d, k) -> holds p k u ->
      gans_asm base designs ans2 se (d, k) q r (d', k') -> k' = k ->
      (forall bits, kgetu (k u) (Int.unsigned i) = Some bits -> plat (pcyc (w_idle (wire i)) z xt (p u)) = Some bits) ->
      Smallstep.after_external L s r s' ->
      hstep Cpu (s, g, p) E0 (s', (d', k'), pupd p u (pcyc (w_idle (wire i)) z xt (p u)))
  (* a write: the bits [z] of the value on the port *)
  | h_write s q r s' g d k d' k' p u i v w z xt:
      Smallstep.at_external L s q -> access q u i (Some v) -> encodes (penc base) v z ->
      catch_up q g (d, k) -> holds p k u ->
      gans_asm base designs ans2 se (d, k) q r (d', k') -> k' = kupd k u (kputu (k u) (Int.unsigned i) z) -> 0 <= Int.unsigned i < 2 ^ 31 -> ix w ->
      Smallstep.after_external L s r s' ->
      hstep Cpu (s, g, p) E0 (s', (d', k'), pupd p u (pcyc (w_write (wire i) w) z xt (p u)))
  (* a read of the status of a unit that stopped at a store: the adapter
     stores, writes the next node to [pc], and RESUME to [cmd] *)
  | h_store s q r s' g d k d' k' p u i ch src n w1 z1 xt1 w2 xt2:
      Smallstep.at_external L s q -> access q u i None -> Int.unsigned i = kreg_index KRstatus ->
      catch_up q g (d, k) -> holds p k u -> kposted (k u) = Some (ch, src, n) ->
      gans_asm base designs ans2 se (d, k) q r (d', k') ->
      k' = kupd k u (kputu (kputu (k u) (kreg_index KRpc) z1) (kreg_index KRcmd) cmd_resume) -> z1 = Zpos n -> ix w1 -> ix w2 ->
      Smallstep.after_external L s r s' ->
      hstep Cpu (s, g, p) E0 (s', (d', k'), pupd p u (pcyc (w_write (kreg_index KRcmd) w2) cmd_resume xt2
                                                    (pcyc (w_write (kreg_index KRpc) w1) z1 xt1 (p u)))).

Definition h_mem (s: hstate) : mem := asm_mem (snd (fst (fst s))).

(** Every unit starts in its reset state. *)
Definition preset (p: pdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> p u = existT _ kd (kreset (bus_design kd)).

Definition hardware : Closed.semantics :=
  {| Closed.state := hstate;
     Closed.genvtype := unit;
     Closed.step _ s t s' := (exists l, hstep l s t s') /\ placed base (h_mem s) (h_mem s');
     Closed.initial_state s := Closed.initial_state (P zeros) (fst s, zeros) /\ preset (snd s);
     Closed.final_state s i := exists r, finish_asm r i /\ Smallstep.final_state L (fst (fst s)) r;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** The CPU can go on, with an instruction, a library function, or an
    answer from a unit, if only BUSY.  A clock cycle of some unit is not
    enough. *)
Definition cpu_goes_on (s: hstate) : Prop :=
  exists l t s', (forall u, l <> Clock u) /\ hstep l s t s' /\ placed base (h_mem s) (h_mem s').

(** A unit that the CPU waits for, and that has not stopped, can have its
    clock cycle: nothing in the system holds it up. *)
Definition clocked (s: hstate) : Prop :=
  forall q u i kd f e e' r z xt,
    Smallstep.at_external L (fst (fst s)) q -> adapter_ok base (snd q) xt -> access q u i None -> Int.unsigned i = kreg_index KRstatus ->
    dunit_of designs u = Some (kd, f) ->
    snd s u = existT _ kd e' -> port_rel kd e' e -> ~ kready (existT _ kd e) -> ix r ->
    exists g', Closed.step hardware tt s E0 (fst (fst s), g', pupd (snd s) u (pcyc (w_tick r) z xt (snd s u))).

(** ** The ports hold what the units do *)

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat.
(** What an answer is about. *)
Hypothesis ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
  vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31).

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

Lemma port_rel_inj kd f u e' e1 e2: dunit_of designs u = Some (kd, f) -> port_rel kd e' e1 -> port_rel kd e' e2 -> e1 = e2.
Proof.
  intros D (st1 & A1 & B1) (st2 & A2 & B2). apply Environments.equiv_eq. intros i.
  destruct (kmap_onto kd i) as (r & M).
  { exact (NREP _ _ (dunit_of_in _ _ _ _ D)). }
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

Lemma read_two kk rs m: exists a b, asm_args (mmio_read_sig kk) rs m = a :: b :: nil.
Proof.
  unfold asm_args, loc_arguments; loc_arguments_abi; destruct kk; do 2 eexists; reflexivity.
Qed.

Lemma write_three kk rs m: exists a b c, asm_args (mmio_write_sig kk) rs m = a :: b :: c :: nil.
Proof.
  unfold asm_args, loc_arguments; loc_arguments_abi; destruct kk; do 3 eexists; reflexivity.
Qed.

Lemma rel_ready_g d k u kd f: R d k -> dunit_of designs u = Some (kd, f) -> (vready (d u) <-> kready (k u)).
Proof. intros REL D. destruct (REL _ _ _ D) as (e & st & KU & E & KR). rewrite KU. exact (kready_iff _ _ _ _ _ _ E KR). Qed.

Lemma gans_access d k q r d' k': R d k -> gans_asm base designs ans2 se (d, k) q r (d', k') ->
  exists u i kd f, dunit_of designs u = Some (kd, f) /\ kready (k u) /\ idx_on kd (Int.unsigned i) /\
    ((access q u i None /\ k' = k) \/
     (exists v z, access q u i (Some v) /\ encodes (penc base) v z /\ k' = kupd k u (kputu (k u) (Int.unsigned i) z) /\ 0 <= Int.unsigned i < 2 ^ 31) \/
     (exists ch src n, access q u i None /\ Int.unsigned i = kreg_index KRstatus /\ kposted (k u) = Some (ch, src, n) /\
        k' = kupd k u (kputu (kputu (k u) (kreg_index KRpc) (Zpos n)) (kreg_index KRcmd) cmd_resume))).
Proof.
  intros REL A. inv A; unfold cview in *;
    match goal with X: ans2 _ _ _ _ _ |- _ => rename X into AN end; match goal with X: kanswer _ _ _ _ _ _ _ |- _ => rename X into KA end.
  - destruct (read_two kk rs m) as (a & c & E). rewrite E in AN, KA. inversion KA; subst;
      match goal with D: dunit_of _ ?u0 = Some (?kd0, ?f0) |- _ => rename D into D0; destruct (ANSW _ _ _ _ _ _ _ _ _ _ _ D0 AN) as (VR & ON & _);
        exists u0, i, kd0, f0; split; [exact D0|]; split; [apply (rel_ready_g _ _ _ _ _ REL D0); exact VR|]; split; [exact ON|] end.
    + left. split; [apply (access_read kk b); assumption | reflexivity].
    + right. right. exists ch, src, s. split; [apply (access_read kk b); assumption | auto].
  - destruct (write_three kk rs m) as (a & c & v1 & E). rewrite E in AN, KA. inversion KA; subst.
    match goal with D: dunit_of _ ?u0 = Some (?kd0, ?f0) |- _ => rename D into D0; destruct (ANSW _ _ _ _ _ _ _ _ _ _ _ D0 AN) as (VR & ON & SM);
      exists u0, i, kd0, f0; split; [exact D0|]; split; [apply (rel_ready_g _ _ _ _ _ REL D0); exact VR|]; split; [exact ON|] end.
    right. left. exists v1, z. split; [apply (access_write kk b); assumption|]. split; [assumption|]. split; [reflexivity | apply SM; discriminate].
Qed.

Lemma wire_small i: 0 <= Int.unsigned i < 2 ^ 31 -> wire i = Int.unsigned i.
Proof. intros S. apply Z.mod_small. exact S. Qed.

(** Reading a register: the unit stays as it is, and the port shows it. *)
Lemma read_ok p b u kd f i z xt:
  prel p b -> dunit_of designs u = Some (kd, f) ->
  prel (pupd p u (pcyc (w_idle (wire i)) z xt (p u))) b /\
  (idx_on kd (Int.unsigned i) -> kready (b u) -> forall bits, kgetu (b u) (Int.unsigned i) = Some bits -> plat (pcyc (w_idle (wire i)) z xt (p u)) = Some bits) /\
  (~ kready (b u) -> Int.unsigned i = kreg_index KRstatus -> plat (pcyc (w_idle (wire i)) z xt (p u)) = Some st_busy).
Proof.
  intros PR D. destruct (PR _ _ _ D) as (e & e' & P & B & X). rewrite P, B. unfold pcyc, plat, kgetu. cbn [projT1 projT2].
  pose proof (BOK _ _ (dunit_of_in _ _ _ _ D)) as BK.
  destruct (port_idle kd BK xt (wire i) z e' e (wire_ix i) X) as [X2 RG].
  split; [eapply prel_wait; eauto|]. split.
  - intros ON RDY bits G. assert (SM: wire i = Int.unsigned i).
    { apply wire_small. destruct (Z_lt_le_dec (Int.unsigned i) (2 ^ 31)) as [|FAR]; [pose proof (Int.unsigned_range i); lia|]. exfalso.
      unfold kget in G. destruct (kreg_of_idx (Int.unsigned i)) as [r|] eqn:K; [|discriminate].
      destruct (kmap kd r) as [j|] eqn:M; [|discriminate]. unfold kreg_of_idx in K.
      repeat match type of K with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
      destruct (Z_lt_dec 16 (Int.unsigned i)); [|discriminate]. injection K as <-.
      apply kmap_is_mapped in M. cbn in M. apply existsb_exists in M. destruct M as (q & IN & E). apply Pos.eqb_eq in E.
      pose proof (ok_small kd BK q IN) as SL. unfold small in SL. rewrite two_power_nat_equiv in SL. cbn [kreg_index] in SL.
      change (Z.of_nat 31) with 31 in SL. subst q. lia. }
    rewrite SM in *. eapply ports_read; eauto.
  - intros NR ST. assert (SM: wire i = kreg_index KRstatus) by (rewrite wire_small; rewrite ST; [reflexivity | cbn; lia]).
    rewrite SM in *. eapply ports_read_busy; eauto.
Qed.

(** Writing one. *)
Lemma write_ok p b u kd f i w z xt:
  prel p b -> dunit_of designs u = Some (kd, f) -> idx_on kd (Int.unsigned i) -> ix w -> 0 <= Int.unsigned i < 2 ^ 31 ->
  prel (pupd p u (pcyc (w_write (wire i) w) z xt (p u))) (kupd b u (kputu (b u) (Int.unsigned i) z)).
Proof.
  intros PR D ON IW SM. destruct (PR _ _ _ D) as (e & e' & P & B & X). rewrite P, B, (wire_small _ SM). unfold pcyc, kputu. cbn [projT1 projT2].
  eapply prel_upd; eauto. apply (port_write kd (BOK _ _ (dunit_of_in _ _ _ _ D)) xt (Int.unsigned i) w z e' e); auto.
Qed.

Lemma access_arg q u i o: access q u i o -> names_unit q u.
Proof.
  intros A. unfold names_unit. inv A; cbn [fst snd].
  - destruct (read_args kk rs m) as (l & E). congruence.
  - destruct (write_args kk rs m) as (l & E). congruence.
Qed.

Lemma names_same q u v: names_unit q u -> names_unit q v -> u = v.
Proof. unfold names_unit. congruence. Qed.

(** An MMIO call is about one register. *)
Lemma access_idx q u i j o1 o2: access q u i o1 -> access q u j o2 -> i = j.
Proof.
  assert (X: forall k1 k2 rs m l1 l2, asm_args (mmio_read_sig k1) rs m = l1 -> asm_args (mmio_write_sig k2) rs m = l2 -> List.firstn 2 l1 = List.firstn 2 l2).
  { intros k1 k2 rs m l1 l2 <- <-. unfold asm_args, loc_arguments; loc_arguments_abi; destruct k1, k2; reflexivity. }
  assert (Y: forall k1 k2 rs m, asm_args (mmio_read_sig k1) rs m = asm_args (mmio_read_sig k2) rs m).
  { intros k1 k2 rs m. unfold asm_args, loc_arguments; loc_arguments_abi; destruct k1, k2; reflexivity. }
  intros A B. inv A; inv B; repeat match goal with
    | E1: asm_args (mmio_read_sig ?k1) ?rs ?m = _, E2: asm_args (mmio_write_sig ?k2) ?rs ?m = _ |- _ => pose proof (X _ _ _ _ _ _ E1 E2) as Z; clear E1 end;
    try (cbn in Z; congruence).
  - rewrite (Y kk kk0) in *. congruence.
  - match goal with E1: asm_args (mmio_write_sig kk) rs m = ?l1, E2: asm_args (mmio_write_sig kk0) rs m = ?l2 |- _ =>
      pose proof (X MK_i64 _ _ _ _ _ eq_refl E1) as Z1; pose proof (X MK_i64 _ _ _ _ _ eq_refl E2) as Z2; rewrite Z1 in Z2; cbn in Z2; congruence end.
Qed.

Lemma prel_init g p: Closed.initial_state (P zeros) (g, zeros) -> preset p -> prel p (snd (snd g)).
Proof.
  intros I0 PS u kd f D. destruct I0 as [(q & (_ & _ & K) & (_ & EG & _)) _]. cbn [fst snd] in *.
  exists (kreset kd), (kreset (bus_design kd)). split; [exact (PS _ _ _ D)|]. split; [exact (eq_trans (f_equal (fun g : gdev => snd g u) EG) (K _ _ _ D))|].
  apply port_reset. exact (PCW _ _ (dunit_of_in _ _ _ _ D)).
Qed.

End SYSTEM.

(** ** Default units: their own clock *)

Section FREE.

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
Notation hardware := (hardware base designs true tick2 ans2 asm lib p1).
Notation prel := (prel designs).
Notation access := (access p1).
Notation hstate := (hstate asm).
Notation catch_up := (catch_up base designs tick2 p1).

Lemma d_norepet kd f: In (kd, f) designs -> list_norepet (kd_regs kd).
Proof.
  intros IN. destruct (OK _ _ IN) as [KD _]. rewrite KD. cbn [kd_regs RTLtoKIR.transl_function].
  unfold used_regs. apply PTree.elements_keys_norepet.
Qed.

Lemma d_width kd f: In (kd, f) designs -> (1 <= kd_pc_width kd)%nat.
Proof. intros IN. destruct (OK _ _ IN) as [KD _]. rewrite KD. apply pc_width_pos. Qed.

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

Lemma d_answ d u i b sg l m r d' kd f: dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
  vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31).
Proof.
  intros D AN. pose proof (dunit_of_in _ _ _ _ D) as IN. pose proof (default_on designs kd f (Int.unsigned i) OK IN) as ON.
  inv AN; (split; [assumption|]); (split; [exact ON|]); intros NN; [congruence|].
  match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as -> end.
  eapply vwrite_small; [exact (proj2 (OK _ _ IN)) | eassumption].
Qed.

Let clock_rel := prel_upd designs.
Let read_ok := read_ok designs BOK.
Let write_ok := write_ok designs BOK.
Let gans_access := gans_access base designs ans2 p1 d_answ.
Let holds_eq := holds_eq designs d_norepet.
Let eq_holds := eq_holds designs.

(** A clock cycle of a unit with a port is one of the unit. *)
Lemma clock_ok p b u kd f r z xt:
  prel p b -> dunit_of designs u = Some (kd, f) -> ix r ->
  prel (pupd p u (pcyc (w_tick r) z xt (p u))) (kupd b u (ncycu xt (b u))).
Proof.
  intros PR D IX. destruct (PR _ _ _ D) as (e & e' & P & B & X). rewrite P, B. unfold pcyc, ncycu. cbn [projT1 projT2].
  apply (prel_upd designs p b u kd f _ _ PR D). destruct X as (st & RD & RB).
  refine (proj1 (port_tick kd (BOK _ _ (dunit_of_in _ _ _ _ D)) xt st e' e r z IX RD _ (ex_intro _ st (conj RD RB)))).
  destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. rewrite KD. apply default_runs.
Qed.

(** *** What it does, [circuits_free] does *)

Lemma no_store d k u kd f x: R d k -> dunit_of designs u = Some (kd, f) -> kposted (k u) = Some x -> False.
Proof.
  intros REL D P. destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. destruct (REL _ _ _ D) as (e & st & KU & _).
  rewrite KU in P. unfold kposted in P. cbn [projT1] in P.
  replace (kd_stores kd) with (@nil (positive * (memory_chunk * positive * positive))) in P by (rewrite KD; reflexivity).
  cbn [List.find] in P. repeat match type of P with match ?y with _ => _ end = Some _ => destruct y; try discriminate end.
Qed.

(** The free system's invariant ([UrsaClock]) and the relation of the
    ports to it. *)
Definition hinv (s: hstate) (b: kdev) : Prop :=
  ginv base designs tick2 ans2 asm lib p1 zeros (fst s, zeros) /\ lagged designs (snd (snd (fst s))) b /\ prel (snd s) b.

Lemma catch_rel q g g' s: ginv base designs tick2 ans2 asm lib p1 zeros ((s, g), zeros) ->
  Smallstep.at_external L s q -> catch_up q g g' -> R (fst g') (snd g').
Proof.
  intros I AT C. exact (proj2 (prun_inv base designs OK WF asm lib p1 _ _ _ (catch_prun base designs tick2 ans2 asm lib p1 s q g g' AT C) I)).
Qed.

(** What the hardware does, the free system does. *)
Theorem hstep_lab l s t s' b:
  hstep base designs true tick2 ans2 asm lib p1 l s t s' -> placed base (h_mem asm s) (h_mem asm s') -> hinv s b ->
  exists b', lstep base designs asm lib p1 l (fst s, b) t (fst s', b') /\ prel (snd s') b'.
Proof.
  intros ST PL (I & LAG & PR). destruct s as [[s g] p], s' as [[s' g'] p']. cbn [fst snd] in *. inv ST.
  - exists b. split; [|exact PR]. right. split; [apply f_prog; assumption | exact PL].
  - exists b. split; [|exact PR]. right. split; [eapply f_lib; eauto | exact PL].
  - (* a clock cycle: of a unit that works, or of one that is ready *)
    match goal with D: dunit_of _ _ = Some _ |- _ => rename D into D0 end.
    exists (kupd b u (ncycu xt (b u))). split; [|eapply clock_ok; eauto].
    destruct (classic (kready (b u))) as [RDY|NR].
    + destruct (PR _ _ _ D0) as (e & e' & P & B & X).
      rewrite (ready_idle designs OK WF u kd f (b u) xt D0 ltac:(rewrite B; reflexivity) RDY).
      replace (kupd b u (b u)) with b by (apply functional_extensionality; intros v; unfold kupd; destruct (Int.eq_dec v u); congruence).
      left. exists u. split; [reflexivity|]. split; [exact RDY | auto].
    + right. split; [eapply f_clock; eauto | exact PL].
  - discriminate.
  - (* BUSY *)
    match goal with D: dunit_of _ _ = Some _ |- _ => rename D into D0 end.
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    destruct (read_ok p b u kd f i z xt PR D0) as (PR' & RR & _).
    exists b. split; [|exact PR']. right. split; [|exact PL]. eapply f_busy; [eassumption | exact (access_arg p1 _ _ _ _ AC) | | eassumption].
    assert (NR: ~ kready (b u)).
    { intros RDY. destruct RDY as [NB NC]. destruct (PR _ _ _ D0) as (e & e' & P & B & X).
      destruct X as (st & RD & RB). assert (G: kgetu (b u) (Int.unsigned i) = Some (st KRstatus)).
      { rewrite B. unfold kgetu. cbn [projT1 projT2]. replace (Int.unsigned i) with (kreg_index KRstatus) by congruence. exact (kget_ctl kd st e KRstatus RD eq_refl eq_refl). }
      rewrite (RR ltac:(apply (default_on designs kd f); [exact OK | eapply dunit_of_in; eauto]) (conj NB NC) _ G) in *. match goal with E: Int.unsigned i = _ |- _ => rewrite E in G end. congruence. }
    inv AC. match goal with E: asm_args (mmio_read_sig ?kk) _ _ = _ |- _ =>
      assert (A2: asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil) by
        (rewrite <- E; unfold asm_args, loc_arguments; loc_arguments_abi; destruct kk; reflexivity) end.
    econstructor; [eassumption | assumption |]. unfold cview. rewrite A2. econstructor; eauto.
  - (* a read *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    destruct (gans_access _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & ON & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | [(v & z1 & A & _) | (ch & src & n & A & _)]]; eapply names_same; eapply (access_arg p1); eauto). subst u1.
    pose proof (holds_eq _ _ _ _ _ _ PR D0 HO) as KB.
    exists (kupd b u (k u)). split.
    + right. split; [eapply f_access; eauto; eapply (access_arg p1); eassumption | exact PL].
    + rewrite KB. replace (kupd b u (b u)) with b by (apply functional_extensionality; intros v; unfold kupd; destruct (Int.eq_dec v u); congruence).
      exact (proj1 (read_ok p b u kd f i z xt PR D0)).
  - (* a write *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    destruct (gans_access _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & ON & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | [(v0 & z1 & A & _) | (ch & src & n & A & _)]]; eapply names_same; eapply (access_arg p1); eauto). subst u1.
    pose proof (holds_eq _ _ _ _ _ _ PR D0 HO) as KB.
    eexists. split.
    + right. split; [eapply f_access; eauto; eapply (access_arg p1); eassumption | exact PL].
    + rewrite kupd_same, KB. assert (EI: i1 = i \/ True) by auto. eapply write_ok; eauto. apply (default_on designs kd f); [exact OK | eapply dunit_of_in; eauto].
  - (* a store: default units make none *)
    exfalso. match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_access _ _ _ _ _ _ REL A) as (u1 & i1 & kd & f & D0 & _ & _ & CASE) end.
    assert (u1 = u) by (destruct CASE as [[A E] | [(v0 & z0 & A & _) | (ch0 & src0 & n0 & A & _)]]; eapply names_same; eapply (access_arg p1); eauto). subst u1.
    eapply no_store; eauto.
Qed.

Theorem hstep_sim s t s' b:
  Closed.step hardware tt s t s' -> hinv s b ->
  exists b', star (Closed.step F) tt (fst s, b) t (fst s', b') /\ prel (snd s') b'.
Proof.
  intros [[l ST] PL] HI. destruct (hstep_lab _ _ _ _ _ ST PL HI) as (b' & X & PR). exists b'. split; [|exact PR].
  destruct X as [(u & _ & _ & E & ->)|[X PL2]]; [rewrite E; apply star_refl|]. apply star_one. split; [eexists; exact X | exact PL2].
Qed.

(** What the free system can do, the hardware can, or something else. *)
Theorem hstep_progress s b l0 t fs':
  hinv s b -> (forall u, l0 <> Clock u) -> fstep base designs asm lib p1 l0 (fst s, b) t fs' -> placed base (f_mem asm (fst s, b)) (f_mem asm fs') ->
  cpu_goes_on base designs true tick2 ans2 asm lib p1 s.
Proof.
  intros (I & LAG & PR) NCL ST PL. destruct s as [[s g] p], fs' as [[s' g'] b']. cbn [fst snd] in *. inv ST.
  - exists Cpu, t, (s', g', p). split; [discriminate|]. split; [apply h_prog; assumption | exact PL].
  - exists Cpu, t, (s', g', p). split; [discriminate|]. split; [eapply h_lib; eauto | exact PL].
  - destruct (NCL u eq_refl).
  - match goal with X: UrsaClock.fbusy _ _ _ _ _ |- _ => inv X end. unfold cview in *.
    match goal with X: kbusy _ _ _ _ _ |- _ => inv_args X end.
    match goal with D: dunit_of _ ?u = Some (?kd, ?f), NR: ~ kready _, E: _ = asm_args _ _ _, SI: Int.unsigned ?i = _ |- _ =>
      destruct (read_ok p b' u kd f i 0 (fun _ _ _ => 0) PR D) as (_ & _ & BU); specialize (BU NR SI) end.
    eexists (Busy _), E0, (s', g', _). split; [discriminate|]. split; [|exact PL].
    eapply h_busy; [eassumption | reflexivity | eapply (access_read p1 MK_i64); [eassumption | assumption | symmetry; eassumption]
                    | assumption | eassumption | assumption | eassumption | exact BU | assumption].
  - match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    pose proof (catch_rel _ _ _ _ I AT CU) as REL. cbn [fst snd] in REL.
    destruct (gans_access _ _ _ _ _ _ REL GA) as (u1 & i & kd & f & D0 & RDY & ON & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | [(v & z1 & A & _) | (ch & src & n & A & _)]]; eapply names_same; eauto; eapply (access_arg p1); eauto). subst u1.
    match goal with E: k u = b u |- _ => rename E into KB end. pose proof (eq_holds _ _ _ _ _ _ PR D0 KB) as HO.
    destruct CASE as [[A E] | [(v & z & A & EN & E & SM) | (ch & src & n & A & _ & PO & _)]]; [| | exfalso; eapply no_store; eauto].
    + eexists Cpu, E0, (s', (d', k'), _). split; [discriminate|]. split; [|exact PL].
      eapply h_read with (z := 0) (xt := fun _ _ _ => 0); eauto.
      intros bits G. rewrite KB in *. exact (proj1 (proj2 (read_ok p b u kd f i 0 (fun _ _ _ => 0) PR D0)) ON RDY bits G).
    + eexists Cpu, E0, (s', (d', k'), _). split; [discriminate|]. split; [|exact PL].
      eapply h_write with (z := z) (w := 0) (xt := fun _ _ _ => 0); eauto; unfold ix; lia.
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
  intros [I0 PS]. exists (snd (snd (fst s))). split; [exists (fst s); split; [exact I0 | reflexivity]|]. split; [|split].
  - exact (ginv_init base designs tick2 ans2 asm lib p1 zeros (fun k => init_ok_d base designs OK k) _ I0).
  - intros u kd f D. exists O. split; [reflexivity | intros j J; lia].
  - exact (prel_init base designs tick2 ans2 asm lib p1 d_width _ _ I0 PS).
Qed.

(** An infinite run. *)
Theorem free_forever (y: nat -> hstate) (tr: nat -> trace) (lb: nat -> label):
  (forall i, hstep base designs true tick2 ans2 asm lib p1 (lb i) (y i) (tr i) (y (Datatypes.S i)) /\ placed base (h_mem asm (y i)) (h_mem asm (y (Datatypes.S i)))) ->
  fair_run lb -> (forall i, never_stuck base designs tick2 ans2 asm lib p1 (fst (y i))) -> (exists b, hinv (y O) b) ->
  (exists o b, state_behaves (circuits_placed base designs tick2 ans2 asm lib p1 zeros) (fst (y O), o) b /\ is_run tr b) \/
  (forall n, exists j o, (n <= j)%nat /\ state_behaves (circuits_placed base designs tick2 ans2 asm lib p1 zeros) (fst (y O), o) (Diverges (seg tr O j))).
Proof.
  intros ST FAIR GO HI0.
  assert (NEXT: forall i b, hinv (y i) b -> exists b', hinv (y (Datatypes.S i)) b' /\ lstep base designs asm lib p1 (lb i) (fst (y i), b) (tr i) (fst (y (Datatypes.S i)), b')).
  { intros i b HI. destruct (ST i) as [S1 PL]. destruct (hstep_lab _ _ _ _ _ S1 PL HI) as (b' & X & PR). exists b'. split; [|exact X].
    assert (SF: star (Closed.step F) tt (fst (y i), b) (tr i) (fst (y (Datatypes.S i)), b')).
    { destruct X as [(u & _ & _ & E & ->)|[X PL2]]; [rewrite E; apply star_refl|]. apply star_one. split; [eexists; exact X | exact PL2]. }
    exact (hinv_star _ _ _ _ _ _ _ SF eq_refl eq_refl PR HI). }
  set (first := let (b, H) := ClassicalEpsilon.constructive_indefinite_description _ HI0 in exist (hinv (y O)) b H).
  set (bs := fix bs (i: nat) : { b | hinv (y i) b } :=
    match i with
    | O => first
    | Datatypes.S i => let (b, H) := bs i in
        let (b', H') := ClassicalEpsilon.constructive_indefinite_description _ (NEXT i b H) in exist _ b' (proj1 H')
    end).
  assert (BS: forall i, lstep base designs asm lib p1 (lb i) (fst (y i), proj1_sig (bs i)) (tr i) (fst (y (Datatypes.S i)), proj1_sig (bs (Datatypes.S i)))).
  { intros i. cbn [bs]. fold bs. destruct (bs i) as [b H]. destruct (ClassicalEpsilon.constructive_indefinite_description _ (NEXT i b H)) as (b' & H' & X). exact X. }
  destruct (proj2_sig (bs O)) as (I & LAG & _).
  exact (free_endless base designs OK WF asm lib p1 (fun i => (fst (y i), proj1_sig (bs i))) tr lb BS FAIR I LAG GO).
Qed.

Lemma free_clocked s: clocked base designs true tick2 ans2 asm lib p1 s.
Proof.
  intros q u i kd f e e' r z xt AT _ AC IX D PU PR NR XR. exists (snd (fst s)). destruct s as [[s g] p]. cbn [fst snd].
  split; [eexists; eapply h_clock; eauto | apply (placed_refl base)].
Qed.

End FREE.

(** ** Units with memory: a clock while the CPU waits *)

(** The half of [fair_run] that is about BUSY.  A unit of -fhw-fast has its
    clock only while the CPU waits for it, so a CPU that is stopped for ever
    there is one whose unit runs for ever, as its source does. *)
Definition fair_busy (lb: nat -> label) : Prop :=
  forall u i, (exists j, (i <= j)%nat /\ lb j = Clock u) \/ (exists n, forall j, (n <= j)%nat -> lb j <> Busy u).

Section WAIT.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation R := (kdev_rel base designs).
Notation hardware := (hardware base designs false tick2 ans2 asm lib p1).
Notation prel := (prel designs).
Notation access := (access p1).
Notation hstate := (hstate asm).
Notation catch_up := (catch_up base designs tick2 p1).
Notation prun := (prun base designs tick2 ans2 asm lib p1).
Notation goes_on := (goes_on base designs tick2 ans2 asm lib p1).
Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat.
Hypothesis ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
  vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31).
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Hypothesis tick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> realizes base (cq_mem q) ->
  (exists k', ktick_x base designs se k q k') /\ (forall k', ktick_x base designs se k q k' -> R d' k').
Hypothesis ans_keeps: forall d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Hypothesis init_ok: forall k, UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.
Hypothesis tick_runs: forall d d' k b sg u i m kd f e xt, adapter_ok base m xt ->
  tick2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' -> R d k -> realizes base m ->
  dunit_of designs u = Some (kd, f) -> k u = existT _ kd e ->
  exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None.

Lemma w_inv_star s t s': star (Closed.step (P zeros)) tt s t s' -> INV s -> INV s'.
Proof.
  intros ST I. exact (ginv_star base designs tick2 ans2 asm lib p1 zeros (realizes base) (fun m X => X) ans_shrinks tick_ok ans_keeps _ _ _ ST I).
Qed.

Lemma w_prun_inv s t s': prun s t s' -> INV (s, zeros) -> INV (s', zeros).
Proof. intros PR I. destruct (PR zeros) as (o1 & ST). eapply w_inv_star; [exact ST | exact I]. Qed.

(** The registers behind the ports are those that the CPU has seen. *)
Definition winv (s: hstate) : Prop := INV (fst s, zeros) /\ prel (snd s) (snd (snd (fst s))).

(** A clock cycle that the system allows. *)
Lemma gtick_unit d k q g': gtick_asm base designs tick2 se (d, k) q g' ->
  exists u i kd f b sg xt, adapter_ok base (snd q) xt /\ access q u i None /\ Int.unsigned i = kreg_index KRstatus /\ dunit_of designs u = Some (kd, f) /\ ~ kready (k u) /\
    snd g' = kupd k u (ncycu xt (k u)) /\
    tick2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) (snd q)) (fst g').
Proof.
  intros T. inv T. unfold cview in *. cbn [fst snd].
  match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv_args X end.
  match goal with A: _ :: _ = asm_args _ _ _ |- _ => rename A into E end.
  exists u, i, kd, f, b, (mmio_read_sig kk), xt. split; [assumption|]. split; [apply (access_read p1 kk b); auto|]. rewrite E. auto 6.
Qed.

Lemma w_clock_ok p d k q g' u r z s xt:
  INV ((s, (d, k)), zeros) -> Smallstep.at_external L s q -> prel p k -> ix r -> names_unit q u ->
  gtick_asm base designs tick2 se (d, k) q g' -> adapter_ok base (snd q) xt -> snd g' = kupd k u (ncycu xt (k u)) ->
  prel (pupd p u (pcyc (w_tick r) z xt (p u))) (snd g').
Proof.
  intros [LAY REL] AT PR IX NU T AO EK. cbn [fst snd] in REL.
  destruct (gtick_unit _ _ _ _ T) as (u1 & i & kd & f & b & sg & xt1 & _ & AC & _ & D & _ & _ & TK).
  pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC) NU). subst u1. rewrite EK.
  destruct (PR _ _ _ D) as (e & e' & EP & B & X). destruct q as [rs m]. cbn [snd] in *.
  pose proof (layout_fits base designs tick2 ans2 asm lib p1 zeros (realizes base) (fun m X => X) _ _ _ _ _ LAY AT) as REAL.
  destruct (tick_runs _ _ _ _ _ _ _ _ _ _ _ xt AO TK REL REAL D B) as (st & RD & NA).
  rewrite EP, B. unfold pcyc, ncycu. cbn [projT1 projT2].
  apply (prel_upd designs p k u kd f _ _ PR D).
  exact (proj1 (port_tick kd (BOK _ _ (dunit_of_in _ _ _ _ D)) xt st e' e r z IX RD NA X)).
Qed.

(** Catching up leaves the other units alone; this one is as on the port. *)
Lemma w_tick_other d k q d' k' u v: gtick_asm base designs tick2 se (d, k) q (d', k') -> names_unit q u -> v <> u -> k' v = k v.
Proof.
  intros T N NE. destruct (gtick_unit _ _ _ _ T) as (u1 & i & kd & f & b & sg & xt & _ & AC & _ & _ & _ & EK & _).
  pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC) N). subst u1. cbn [snd] in EK. rewrite EK.
  unfold kupd. destruct (Int.eq_dec v u); [contradiction | reflexivity].
Qed.

Lemma w_catch_other q u v: forall g g', catch_up q g g' -> names_unit q u -> v <> u -> snd g' v = snd g v.
Proof.
  induction 1 as [g|[d1 k1] [d2 k2] g3 T C IH]; intros N NE; [reflexivity|].
  rewrite (IH N NE). cbn [snd]. eapply w_tick_other; eauto.
Qed.

Lemma w_caught p q g d k u kd f:
  prel p (snd g) -> catch_up q g (d, k) -> names_unit q u -> dunit_of designs u = Some (kd, f) -> holds p k u -> prel p k.
Proof.
  intros PR C N D HO v kd' f' D'. destruct (Int.eq_dec v u) as [->|NE].
  - pose proof (holds_eq designs NREP _ _ _ _ _ _ PR D HO) as E. rewrite E. exact (PR _ _ _ D').
  - pose proof (w_catch_other _ _ v _ _ C N NE) as E. cbn [snd] in E. rewrite E. exact (PR _ _ _ D').
Qed.

(** What the hardware does, the waiting system does, for some timing. *)
Definition kind_ok (l: label) (k: kind) : Prop :=
  match l with Cpu => exists n, k = Ticks n | Clock _ => k = Ticks 1 | Busy _ => k = Waits end.

Theorem wstep_kind l s t s': hstep base designs false tick2 ans2 asm lib p1 l s t s' -> placed base (h_mem asm s) (h_mem asm s') -> winv s ->
  (exists k, kind_ok l k /\ kplus base designs tick2 ans2 asm lib p1 k (fst s) t (fst s')) /\ winv s'.
Proof.
  intros ST PL (I & PR).
  assert (X: (exists k, kind_ok l k /\ kplus base designs tick2 ans2 asm lib p1 k (fst s) t (fst s')) /\ prel (snd s') (snd (snd (fst s')))).
  2: { destruct X as [X1 X2]. split; [exact X1|]. destruct X1 as (k & _ & X1). split; [exact (w_prun_inv _ _ _ (kplus_prun _ _ _ _ _ _ _ _ _ _ _ X1) I) | exact X2]. }
  destruct s as [[s g] p], s' as [[s' g'] p']. cbn [fst snd] in *. inv ST.
  - split; [|exact PR]. exists (Ticks O). split; [exists O; reflexivity|]. apply kplus_one; [|exact PL]. intros o. apply gstep_internal. assumption.
  - split; [|exact PR]. exists (Ticks O). split; [exists O; reflexivity|]. intros o2. rewrite before_0. apply plus_one. split; [|exact PL].
    eapply (@cstep_env (li_dev Asm.li_asm gdev) _ _ _ _ _ (q, g') t (r, g')).
    + repeat split; auto.
    + constructor; auto.
    + repeat split; auto.
  - discriminate.
  - (* a clock cycle *)
    match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => rename T into TK end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    split.
    + exists (Ticks 1). split; [reflexivity|]. eapply kplus_tick; eauto.
    + destruct g as [d k]. eapply w_clock_ok; eauto.
  - (* BUSY *)
    match goal with D: dunit_of _ _ = Some _ |- _ => rename D into D0 end.
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    destruct (read_ok designs BOK p (snd g') u kd f i z xt PR D0) as (PR' & RR & _).
    split; [|exact PR'].
    assert (NR: ~ kready (snd g' u)).
    { intros RDY. destruct RDY as [NB NC]. destruct (PR _ _ _ D0) as (e & e' & EP & B & X).
      destruct X as (st & RD & RB). assert (G: kgetu (snd g' u) (Int.unsigned i) = Some (st KRstatus)).
      { rewrite B. unfold kgetu. cbn [projT1 projT2]. replace (Int.unsigned i) with (kreg_index KRstatus) by congruence. exact (kget_ctl kd st e KRstatus RD eq_refl eq_refl). }
      rewrite (RR ltac:(apply low_on; match goal with E: Int.unsigned i = _ |- _ => rewrite E; cbn; lia end) (conj NB NC) _ G) in *.
      match goal with E: Int.unsigned i = _ |- _ => rewrite E in G end. congruence. }
    exists Waits. split; [reflexivity|].
    inv AC. match goal with E: asm_args (mmio_read_sig ?kk) _ _ = _ |- _ =>
      assert (A2: asm_args (mmio_read_sig MK_i64) rs m = Vint u :: Vint i :: nil) by
        (rewrite <- E; unfold asm_args, loc_arguments; loc_arguments_abi; destruct kk; reflexivity) end.
    destruct g' as [d k]. cbn [fst snd] in *. destruct I as [_ REL]. cbn [fst snd] in REL.
    match goal with A: Smallstep.at_external _ _ ?q0, F: Smallstep.after_external _ _ ?r0 _ |- _ =>
      assert (GB: gbusy_asm designs se (d, k) q0 r0) end.
    { eapply gbusy_asm_intro; [eassumption | assumption | |]; unfold cview; rewrite A2.
      - econstructor; eauto.
      - econstructor; eauto; [eapply dunit_units; eauto|]. rewrite (rel_ready_g base designs _ _ _ _ _ REL D0). exact NR. }
    eapply kplus_busy; [eassumption | exact GB | eassumption | exact PL].
  - (* a read *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_prun base designs tick2 ans2 asm lib p1 _ _ _ _ AT CU) as PR1.
    pose proof (w_prun_inv _ _ _ PR1 I) as [_ REL]. cbn [fst snd] in REL.
    destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & ON & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | [(v & z1 & A & _) | (ch & src & n & A & _)]]; eapply names_same; eapply (access_arg p1); eauto). subst u1.
    pose proof (w_caught _ _ _ _ _ _ _ _ PR CU (access_arg p1 _ _ _ _ AC) D0 HO) as PR2.
    split; [|exact (proj1 (read_ok designs BOK p k u kd f i z xt PR2 D0))].
    destruct (catch_count _ _ _ _ _ _ _ CU) as (n0 & CN). exists (Ticks n0). split; [exists n0; reflexivity|].
    eapply kplus_catch; [exact AT | exact CN |]. apply kplus_one; [|exact PL]. intros o. eapply gstep_mmio; eauto.
  - (* a write *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_prun base designs tick2 ans2 asm lib p1 _ _ _ _ AT CU) as PR1.
    pose proof (w_prun_inv _ _ _ PR1 I) as [_ REL]. cbn [fst snd] in REL.
    destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & ON & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | [(v0 & z1 & A & _) | (ch & src & n & A & _)]]; eapply names_same; eapply (access_arg p1); eauto). subst u1.
    pose proof (w_caught _ _ _ _ _ _ _ _ PR CU (access_arg p1 _ _ _ _ AC) D0 HO) as PR2.
    assert (EI: i1 = i).
    { destruct CASE as [[A E] | [(v0 & z1 & A & _) | (ch & src & n & A & _)]]; eapply access_idx; eauto. }
    subst i1. split; [|eapply (write_ok designs BOK); eauto].
    destruct (catch_count _ _ _ _ _ _ _ CU) as (n0 & CN). exists (Ticks n0). split; [exists n0; reflexivity|].
    eapply kplus_catch; [exact AT | exact CN |]. apply kplus_one; [|exact PL]. intros o. eapply gstep_mmio; eauto.
  - (* a store *)
    match goal with A: access _ _ _ _ |- _ => rename A into AC end.
    match goal with C: catch_up _ _ _ |- _ => rename C into CU end.
    match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
    match goal with A: Smallstep.at_external _ _ _ |- _ => rename A into AT end.
    match goal with A: holds _ _ _ |- _ => rename A into HO end.
    pose proof (catch_prun base designs tick2 ans2 asm lib p1 _ _ _ _ AT CU) as PR1.
    pose proof (w_prun_inv _ _ _ PR1 I) as [_ REL]. cbn [fst snd] in REL.
    destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ REL GA) as (u1 & i1 & kd & f & D0 & RDY & ON & CASE).
    assert (u1 = u) by (destruct CASE as [[A E] | [(v0 & z0 & A & _) | (ch0 & src0 & n0 & A & _)]]; eapply names_same; eapply (access_arg p1); eauto). subst u1.
    pose proof (w_caught _ _ _ _ _ _ _ _ PR CU (access_arg p1 _ _ _ _ AC) D0 HO) as PR2.
    split.
    + destruct (catch_count _ _ _ _ _ _ _ CU) as (n0 & CN). exists (Ticks n0). split; [exists n0; reflexivity|].
      eapply kplus_catch; [exact AT | exact CN |]. apply kplus_one; [|exact PL]. intros o. eapply gstep_mmio; eauto.
    + destruct (PR2 _ _ _ D0) as (e & e' & EP & B & X). rewrite EP, B. unfold pcyc, kputu. cbn [projT1 projT2].
      pose proof (BOK _ _ (dunit_of_in _ _ _ _ D0)) as BK.
      apply (prel_upd designs p k u kd f _ _ PR2 D0).
      apply (port_write kd BK xt2 (kreg_index KRcmd) w2 cmd_resume); [unfold ix; cbn; lia | assumption | apply low_on; cbn; lia |].
      apply (port_write kd BK xt1 (kreg_index KRpc) w1 (Zpos n)); [unfold ix; cbn; lia | assumption | apply low_on; cbn; lia | exact X].
Qed.

Theorem wstep_sim s t s': Closed.step hardware tt s t s' -> winv s -> prun (fst s) t (fst s') /\ winv s'.
Proof.
  intros [[l ST] PL] I. destruct (wstep_kind _ _ _ _ ST PL I) as [(k & _ & K) I2]. split; [exact (kplus_prun _ _ _ _ _ _ _ _ _ _ _ K) | exact I2].
Qed.

Hypothesis ans_ok: forall d q r d' k,
  ans2 se d q r d' -> R d k -> exists k', kanswer base designs se k q r k' /\ R d' k'.

Lemma w_follows s t v': INV s ->
  Closed.step (compiled_whole lib p1 (nbproduct_asm (units_of designs) tick2 ans2 (Asm.semantics asm) zeros)) tt (erase base designs tick2 ans2 asm lib p1 zeros s) t v' ->
  exists s', Closed.step (circuits_whole base designs tick2 ans2 asm lib p1 zeros) tt s t s'.
Proof.
  intros I ST. edestruct (step_follow base designs tick2 ans2 asm lib p1 zeros (realizes base)) as (s' & X & _); [| | | exact I | exact ST | eauto]; auto.
Qed.

Lemma wrun s t s': star (Closed.step hardware) tt s t s' -> winv s -> prun (fst s) t (fst s') /\ winv s'.
Proof.
  induction 1 as [s|s1 t1 s2 t2 s3 t ST _ IH E]; intros I; [split; [apply prun_refl | exact I]|].
  destruct (wstep_sim _ _ _ ST I) as [P1 I2]. destruct (IH I2) as [P2 I3]. split; [subst t; eapply prun_trans; eauto | exact I3].
Qed.

Lemma winit s: Closed.initial_state hardware s -> winv s.
Proof.
  intros [I0 PS]. split; [|exact (prel_init base designs tick2 ans2 asm lib p1 PCW _ _ I0 PS)].
  exact (ginv_init base designs tick2 ans2 asm lib p1 zeros init_ok _ I0).
Qed.

Theorem wait_forever_busy (y: nat -> hstate) (tr: nat -> trace) (lb: nat -> label):
  (forall i, hstep base designs false tick2 ans2 asm lib p1 (lb i) (y i) (tr i) (y (Datatypes.S i)) /\ placed base (h_mem asm (y i)) (h_mem asm (y (Datatypes.S i)))) ->
  fair_busy lb -> winv (y O) ->
  exists o b, state_behaves (P zeros) (fst (y O), o) b /\ is_run tr b.
Proof.
  intros ST F2 I0.
  assert (IA: forall i, winv (y i)).
  { induction i as [|i IH]; [exact I0|]. destruct (ST i) as [S1 PL]. exact (proj2 (wstep_kind _ _ _ _ S1 PL IH)). }
  assert (KE: forall i, exists k, kind_ok (lb i) k /\ kplus base designs tick2 ans2 asm lib p1 k (fst (y i)) (tr i) (fst (y (Datatypes.S i)))).
  { intros i. destruct (ST i) as [S1 PL]. exact (proj1 (wstep_kind _ _ _ _ S1 PL (IA i))). }
  set (k := fun i => proj1_sig (ClassicalEpsilon.constructive_indefinite_description _ (KE i))).
  assert (K: forall i, kind_ok (lb i) (k i) /\ kplus base designs tick2 ans2 asm lib p1 (k i) (fst (y i)) (tr i) (fst (y (Datatypes.S i))))
    by (intros i; exact (proj2_sig (ClassicalEpsilon.constructive_indefinite_description _ (KE i)))).
  apply (kinds_endless base designs tick2 ans2 asm lib p1 (fun i => fst (y i)) tr k).
  - intros i. destruct (classic (exists n, forall j, (n <= j)%nat -> k j <> Waits)) as [X|N]; [right; exact X | left].
    assert (NW: forall n, exists j u, (n <= j)%nat /\ lb j = Busy u).
    { intros n. apply NNPP. intros X. apply N. exists n. intros j LE E. apply X. destruct (K j) as [KO _]. rewrite E in KO.
      destruct (lb j) as [|u|u] eqn:LB; cbn [kind_ok] in KO; [destruct KO; discriminate | discriminate | eauto]. }
    destruct (busy_forever designs lb) as (u & BF); [|exact NW|].
    { intros j u LB. destruct (ST j) as [S1 _]. rewrite LB in S1. inv S1. eauto. }
    destruct (F2 u i) as [(j & LE & LB)|(n & NB)].
    + exists j, O. split; [exact LE|]. destruct (K j) as [KO _]. rewrite LB in KO. exact KO.
    + destruct (BF n) as (j & LE & LB). destruct (NB j LE LB).
  - intros i o2. apply plus_star. exact (proj2 (K i) o2).
  - intros i. exists i. split; [lia | exact (proj2 (K i))].
Qed.

Theorem wait_forever (y: nat -> hstate) (tr: nat -> trace) (lb: nat -> label):
  (forall i, hstep base designs false tick2 ans2 asm lib p1 (lb i) (y i) (tr i) (y (Datatypes.S i)) /\ placed base (h_mem asm (y i)) (h_mem asm (y (Datatypes.S i)))) ->
  fair_run lb -> winv (y O) ->
  exists o b, state_behaves (P zeros) (fst (y O), o) b /\ is_run tr b.
Proof. intros ST [_ F2] I0. exact (wait_forever_busy y tr lb ST F2 I0). Qed.

(** *** It does not get stuck *)

(** A call to a unit that has not stopped is a read of its status, and the
    unit can have its cycle. *)
Lemma w_ticks s d k q u kd f:
  goes_on (s, (d, k)) -> INV ((s, (d, k)), zeros) -> Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u ->
  dunit_of designs u = Some (kd, f) -> ~ kready (k u) -> exists g', gtick_asm base designs tick2 se (d, k) q g'.
Proof.
  pose proof (Asm.semantics_determinate asm se) as D. intros GO I AT MM NU DU NR.
  destruct (GO zeros _ zeros (star_refl _ _ _)) as [(i & r & _ & FI) | (t & [[s2 g2] o2] & [ST PL])].
  { exfalso. destruct FI as [FI _]. exact (sd_final_noext D _ _ _ FI AT). }
  inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  2: { exfalso. destruct AT1 as (A1 & N1 & _). rewrite (sd_at_external_determ D _ _ _ AT A1) in MM. exact (N1 MM). }
  cbn in ST1. inv ST1; try (match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end);
    try (exfalso; eapply (sd_at_external_nostep D); eauto; fail);
    match goal with A: Smallstep.at_external _ _ ?q0 |- _ => assert (q0 = q) by (eapply (sd_at_external_determ D); eauto); subst q0 end.
  - eauto.
  - exfalso. destruct g2 as [d2 k2]. match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ =>
      destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ (proj2 I) A) as (u1 & i1 & kd1 & f1 & D1 & RDY & _ & CASE) end.
    assert (u1 = u) by (destruct CASE as [[A E] | [(v0 & z0 & A & _) | (ch0 & src0 & n0 & A & _)]]; eapply names_same; eauto; eapply (access_arg p1); eauto).
    subst u1. exact (NR RDY).
Qed.

Theorem wprogress s: goes_on (fst s) -> winv s ->
  (exists i, Closed.final_state hardware s i) \/ cpu_goes_on base designs false tick2 ans2 asm lib p1 s.
Proof.
  pose proof (Asm.semantics_determinate asm se) as DA. intros GO [I PR]. destruct s as [[s [d k]] p]. cbn [fst snd] in *.
  destruct (GO zeros _ zeros (star_refl _ _ _)) as [(i & r & FI & F) | (t & [[s2 g2] o2] & [ST PL])].
  { left. exists i, (fst r). split; [exact FI | exact (proj1 F)]. }
  right. inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  - cbn in ST1. inv ST1.
    + exists Cpu, t, (s2, (d, k), p). split; [discriminate|]. split; [apply h_prog; assumption | exact PL].
    + match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => rename T into TK end.
      destruct (gtick_unit _ _ _ _ TK) as (u & i & kd & f & b & sg & xt & AO & AC & _ & D & _ & EK & _).
      (* the unit is not ready: BUSY *)
      match goal with N: ~ kready (k u) |- _ => rename N into NR0 | _ => idtac end.
      destruct (gtick_unit _ _ _ _ TK) as (u' & i' & kd' & f' & b' & sg' & xt' & _ & AC' & IX' & D' & NR' & _ & _).
      destruct (GO (fun _ => 1%nat) _ _ (star_refl _ _ _)) as [(i3 & r3 & _ & F3) | (t1 & [[s3 g3] o3] & [ST2 PL2])].
      { exfalso. destruct F3 as [F3 _]. exact (sd_final_noext DA _ _ _ F3 ltac:(eassumption)). }
      inversion ST2 as [x1 y1 z1 ST3 | x1 q2 y1 r1 z1 AT2 EN2 AF2]; subst.
      2: { exfalso. destruct AT2 as (A2 & N2 & _). match goal with A: Smallstep.at_external _ _ ?q0, T: gtick_asm _ _ _ _ _ ?q0 _ |- _ => pose proof (sd_at_external_determ DA _ _ _ A A2) as EQ end.
           apply N2. rewrite <- EQ. inv AC'. eapply mmio_asm_read; eauto. }
      cbn in ST3. inv ST3; try discriminate; try (exfalso; eapply (sd_at_external_nostep DA); eauto; fail);
        match goal with A1: Smallstep.at_external _ _ ?q0, A2: Smallstep.at_external _ _ ?q1 |- _ => tryif constr_eq q0 q1 then fail else (assert (q0 = q1) by (eapply (sd_at_external_determ DA); eauto); subst q0) end.
      * match goal with X: gbusy_asm _ _ _ _ _ |- _ => inv X end. unfold cview in *.
        match goal with X: kbusy _ _ _ _ _ |- _ => inv_args X end.
        match goal with D0: dunit_of _ ?v = Some (?kd0, ?f0), SI: Int.unsigned ?i0 = _, E: Vint ?v :: Vint ?i0 :: nil = asm_args _ _ _ |- _ =>
          destruct (read_ok designs BOK p k v kd0 f0 i0 0 (fun _ _ _ => 0) PR D0) as (_ & _ & BU); specialize (BU ltac:(assumption) SI);
          eexists (Busy v), E0, (s3, (d, k), _); (split; [discriminate|]); (split; [|exact PL2]);
          eapply h_busy with (i := i0); [eassumption | reflexivity | eapply (access_read p1 MK_i64); [eassumption | assumption | symmetry; exact E]
             | exact SI | eassumption | assumption | exact D0 | exact BU | assumption] end.
      * exfalso. match goal with T: gans_asm _ _ _ _ _ _ _ ?g4 |- _ => destruct g4 as [d4 k4];
          destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ (proj2 I) T) as (u2 & i2 & kd2 & f2 & D2 & RDY & _ & CASE) end.
        assert (u2 = u') by (destruct CASE as [[A E] | [(v0 & z0 & A & _) | (ch0 & src0 & n0 & A & _)]]; eapply names_same; eapply (access_arg p1); eauto).
        subst u2. exact (NR' RDY).
    + match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end.
    + destruct g2 as [d2 k2]. match goal with A: gans_asm _ _ _ _ _ _ _ _ |- _ => rename A into GA end.
      destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ (proj2 I) GA) as (u & i & kd & f & D0 & RDY & ON & CASE).
      pose proof (eq_holds designs _ _ k _ _ _ PR D0 eq_refl) as HO.
      destruct CASE as [[A E] | [(v & z & A & EN & E & SM) | (ch & src & n & A & IX & PO & E)]].
      * eexists Cpu, E0, (s2, (d2, k2), _). split; [discriminate|]. split; [|exact PL].
        eapply h_read with (z := 0) (xt := fun _ _ _ => 0); eauto using catch_nil.
        intros bits G. exact (proj1 (proj2 (read_ok designs BOK p k u kd f i 0 (fun _ _ _ => 0) PR D0)) ON RDY bits G).
      * eexists Cpu, E0, (s2, (d2, k2), _). split; [discriminate|]. split; [|exact PL].
        eapply h_write with (z := z) (w := 0) (xt := fun _ _ _ => 0); eauto using catch_nil; unfold ix; lia.
      * eexists Cpu, E0, (s2, (d2, k2), _). split; [discriminate|]. split; [|exact PL].
        eapply h_store with (w1 := 0) (w2 := 0) (xt1 := fun _ _ _ => 0) (xt2 := fun _ _ _ => 0); eauto using catch_nil; unfold ix; lia.
  - destruct AT1 as (A1 & N1 & Q1). destruct AF as (B1 & B2 & B3). destruct q1 as [q gq], r as [r gr].
    inversion EN as [q0 g0 t0 r0 E1]; subst. cbn [fst snd] in *.
    exists Cpu, t, (s2, (d, k), p). split; [discriminate|]. split; [eapply h_lib; eauto | exact PL].
Qed.

Theorem wclocked s: goes_on (fst s) -> winv s -> clocked base designs false tick2 ans2 asm lib p1 s.
Proof.
  intros GO [I PR] q u i kd f e e' r z xt AT AO AC IX D PU PO NR XR. destruct s as [[s [d k]] p]. cbn [fst snd] in *.
  assert (KU: k u = existT _ kd e).
  { symmetry. refine (holds_eq designs NREP p k (fun _ => existT _ kd e) u kd f PR D _). exists kd, e, e'. auto. }
  destruct (w_ticks s d k q u kd f GO I AT) as (g' & TK).
  - inv AC. eapply mmio_asm_read; eauto.
  - exact (access_arg p1 _ _ _ _ AC).
  - exact D.
  - rewrite KU. exact NR.
  - (* the same cycle, with these answers *)
    destruct (gtick_unit _ _ _ _ TK) as (u1 & i1 & kd1 & f1 & b1 & sg1 & xt1 & _ & AC1 & IX1 & D1 & NR1 & _ & _).
    pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC1) (access_arg p1 _ _ _ _ AC)). subst u1.
    assert (T2: gtick_asm base designs tick2 se (d, k) q (fst g', kupd k u (ncycu xt (k u)))).
    { inv TK. cbn [fst snd] in *. econstructor; [eassumption | assumption | | eassumption]. unfold cview in *.
      match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv_args X end.
      match goal with A: _ :: _ = asm_args (mmio_read_sig ?kk) ?rs ?m |- _ =>
        assert (UU: u0 = u) by (apply (names_same (rs, m)); [exact (access_arg p1 _ _ _ _ (access_read p1 kk _ _ _ _ _ ltac:(eassumption) ltac:(eassumption) (eq_sym A))) | exact (access_arg p1 _ _ _ _ AC)]) end.
      subst u0. match goal with A: _ :: _ = asm_args _ _ _ |- _ => rewrite <- A end. econstructor; eauto. }
    eexists. split; [|apply (placed_refl base)].
    eexists; eapply h_clock_wait; eauto; [exact (access_arg p1 _ _ _ _ AC)|]. cbn [snd]. eapply eq_holds; eauto.
Qed.

End WAIT.

(** ** The theorem *)

(** The units of default programs run all the time, and those of
    [-fhw-fast] while the CPU waits. *)
Definition runs_free (fast: setting) : bool := match fast with None => true | Some _ => false end.

(** What one can say of a program next to its hardware [HW], after a run
    from [s0] to [s] with events [t], if the source program [src] does not
    go wrong. *)
Record faithful (src HW: Closed.semantics) (moves fair full: Closed.state HW -> Prop) (t: trace) (s: Closed.state HW) : Prop := {
  (** the events so far are the source's *)
  fa_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  fa_end: forall r, Closed.final_state HW s r -> program_behaves src (Terminates t r);
  (** if not, the CPU can go on, and a unit that the CPU waits for can have its
      clock cycle; or it comes, without another event, to where the program
      needs a block and there is no room for it *)
  fa_goes_on: (((exists r, Closed.final_state HW s r) \/ moves s) /\ fair s) \/ full s
}.

Theorem ursa_hardware fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  (* ursa-hwgen checks this, and refuses the program otherwise *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let H := units_of designs in
      let tick := spec_tick fast H in let answer := spec_answer fast H in
      let HW := hardware base designs (runs_free fast) tick answer asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall s0 t s, Closed.initial_state HW s0 -> star (Closed.step HW) (Closed.globalenv HW) s0 t s ->
        faithful src HW (cpu_goes_on base designs (runs_free fast) tick answer asm lib p1) (clocked base designs (runs_free fast) tick answer asm lib p1)
                 (fun s => out_of_room base designs tick answer asm lib p1 (fst s)) t s /\
        (* the blocks in use have addresses of their own *)
        realizes base (h_mem asm s).
Proof.
  intros PV T BOK. destruct fast as [opts|]; unfold compile in T; unfold proved in PV.
  - (* -fhw-fast *)
    destruct PV as [NOMEM NOFPU].
    destruct (ursa_timing (Some opts) p asm designs (conj NOMEM NOFPU) T) as (p1 & P1 & X).
    exists p1. split; [exact P1|]. intros base lib src H tick answer HW SAFE s0 t s I ST.
    destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
    assert (NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd)).
    { intros kd f IN. destruct (OKF _ _ IN) as (KD & _). rewrite KD. cbn [kd_regs HWFast.transl_function].
      unfold fast_part. rewrite NOMEM, NOFPU. cbn. rewrite !app_nil_r. unfold used_regs. apply PTree.elements_keys_norepet. }
    assert (PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat).
    { intros kd f IN. destruct (OKF _ _ IN) as (KD & _). rewrite KD.
      change (1 <= fast_pcw opts f)%nat. unfold fast_pcw, memo2. pose proof (pc_width_pos f). lia. }
    assert (ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
      answer (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
      vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31)).
    { intros d u i b sg l m r d' kd f D AN. pose proof (dunit_of_in _ _ _ _ D) as IN.
      pose proof (fast_on opts designs false kd f i u b sg l m r d d' _ NOMEM NOFPU OKF IN D AN) as ON.
      subst answer H. cbn [spec_answer] in AN.
      inv AN; (split; [assumption|]); (split; [exact ON|]); intros NN; try congruence.
      match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as -> end.
      eapply vwrite_small; [exact (proj1 (proj2 (OKF _ _ IN))) | eassumption]. }
    assert (SHR: forall se d q r d', answer se d q r d' -> shrinks (cq_mem q) (cr_mem r))
      by (intros; eapply vanswer_f_shrinks; eauto).
    assert (TOK: forall d q d' k, tick (Genv.symboltbl (erased p1)) d q d' -> kdev_rel base designs d k -> realizes base (cq_mem q) ->
                 (exists k', ktick_x base designs (Genv.symboltbl (erased p1)) k q k') /\
                 (forall k', ktick_x base designs (Genv.symboltbl (erased p1)) k q k' -> kdev_rel base designs d' k'))
      by (intros; eapply tick_ok_f; eauto).
    assert (AKE: forall d q r d' k k', answer (Genv.symboltbl (erased p1)) d q r d' -> kanswer base designs (Genv.symboltbl (erased p1)) k q r k' ->
                 kdev_rel base designs d k -> kdev_rel base designs d' k') by (intros; eapply ans_keeps_f; eauto).
    assert (INI: forall k, UrsaLayer3.kinit designs k -> kdev_rel base designs (fun _ => vreset) k) by (intros; eapply init_ok_f; eauto).
    assert (RUNS: forall d d' k b sg u i m kd f e xt, adapter_ok base m xt ->
      tick (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' -> kdev_rel base designs d k -> realizes base m ->
      dunit_of designs u = Some (kd, f) -> k u = existT _ kd e ->
      exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None)
      by (intros; eapply fast_tick_runs; eauto).
    assert (AOK2: forall d q r d' k, answer (Genv.symboltbl (erased p1)) d q r d' -> kdev_rel base designs d k ->
                 exists k', kanswer base designs (Genv.symboltbl (erased p1)) k q r k' /\ kdev_rel base designs d' k') by (intros; eapply answer_sim_f; eauto).
    pose proof (winit base designs tick answer asm lib p1 PCW INI s0 I) as W0.
    destruct (wrun base designs tick answer asm lib p1 BOK NREP ANSW SHR TOK AKE RUNS s0 t s ST W0) as [PR W].
    destruct (safe_run base designs tick answer asm lib p1 src (proj1 (proj2 (X lib))) SAFE
                (w_inv_star base designs tick answer asm lib p1 SHR TOK AKE) (w_follows base designs tick answer asm lib p1 TOK AOK2)
                (fst s0) t (fst s) (proj1 I) PR (proj1 W)) as (A & B & C).
    split; [|exact (layout_realizes base _ (proj1 (proj1 W)))].
    split; [exact A | |].
    + intros r (rr & FI & F). apply B. exists (rr, snd (fst s)). split; [exact FI | split; [exact F | reflexivity]].
    + destruct C as [GO | NR]; [left | right; exact NR]. split.
      * first [exact (wprogress base designs tick answer asm lib p1 BOK ANSW s GO W) | eapply wprogress; eauto].
      * first [exact (wclocked base designs tick answer asm lib p1 NREP ANSW s GO W) | eapply wclocked; eauto].
  - (* the default *)
    destruct (ursa_free_clock p asm designs T) as (p1 & P1 & X).
    exists p1. split; [exact P1|]. intros base lib src H tick answer HW SAFE s0 t s I ST.
    destruct (transf_c_program_hw_inv _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
    destruct (hinit base designs OKD asm lib p1 s0 I) as (b0 & I0 & HI0).
    destruct (hrun base designs OKD WF BOK asm lib p1 _ _ _ ST _ HI0) as (b & ST2 & HI).
    destruct (X base lib SAFE _ _ _ I0 ST2) as (A & B & C).
    split; [|exact (layout_realizes base _ (proj1 (proj1 HI)))].
    split; [exact A | exact B |].
    destruct C as [F | [(l & t' & s' & NCL & N & PLN) | NR]]; [left | left | right; exact NR].
    + split; [left; exact F | apply free_clocked].
    + split; [right; exact (hstep_progress base designs OKD WF BOK asm lib p1 _ _ _ _ _ HI NCL N PLN) | apply free_clocked].
Qed.

(** The theorem below, with a weaker premise for -fhw-fast: nothing is said
    of a CPU that is stopped for ever. *)
Theorem ursa_hardware_endless_busy fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let H := units_of designs in
      let tick := spec_tick fast H in let answer := spec_answer fast H in
      let HW := hardware base designs (runs_free fast) tick answer asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall (y: nat -> Closed.state HW) (tr: nat -> trace) (lb: nat -> label),
        Closed.initial_state HW (y O) ->
        (forall i, hstep base designs (runs_free fast) tick answer asm lib p1 (lb i) (y i) (tr i) (y (Datatypes.S i)) /\
                   placed base (h_mem asm (y i)) (h_mem asm (y (Datatypes.S i)))) ->
        (runs_free fast = true -> fair_run lb) -> fair_busy lb ->
        exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros PV T BOK. destruct (ursa_timing fast p asm designs PV T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib src H tick answer HW SAFE y tr lb I ST FAIR FB.
  assert (RUNS0: forall i, star (Closed.step HW) (Closed.globalenv HW) (y O) (seg tr O i) (y i)).
  { intros i. refine (run_seg HW y tr _ i O). intros n. apply star_one. destruct (ST n) as [A B]. split; [eexists; exact A | exact B]. }
  destruct (X lib) as (DET & SRC & EVERY).
  pose proof (compiled_whole_determinate lib p1 _ (DET zeros)) as DETV.
  assert (EV: forall o beh, program_behaves (compiled_whole lib p1 (nbproduct_asm H tick answer (Asm.semantics asm) o)) beh ->
              program_behaves (compiled_whole lib p1 (nbproduct_asm H tick answer (Asm.semantics asm) zeros)) beh) by (intros o beh; exact (EVERY SAFE o zeros beh)).
  destruct fast as [opts|]; unfold compile in T; unfold proved in PV; cbn [runs_free] in ST.
  - destruct PV as [NOMEM NOFPU].
    destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
    assert (NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd)).
    { intros kd f IN. destruct (OKF _ _ IN) as (KD & _). rewrite KD. cbn [kd_regs HWFast.transl_function].
      unfold fast_part. rewrite NOMEM, NOFPU. cbn. rewrite !app_nil_r. unfold used_regs. apply PTree.elements_keys_norepet. }
    assert (PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat).
    { intros kd f IN. destruct (OKF _ _ IN) as (KD & _). rewrite KD.
      change (1 <= fast_pcw opts f)%nat. unfold fast_pcw, memo2. pose proof (pc_width_pos f). lia. }
    assert (ANSW: forall d u i b sg l m r d' kd f, dunit_of designs u = Some (kd, f) ->
      answer (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' ->
      vready (d u) /\ idx_on kd (Int.unsigned i) /\ (l <> nil -> 0 <= Int.unsigned i < 2 ^ 31)).
    { intros d u i b sg l m r d' kd f D AN. pose proof (dunit_of_in _ _ _ _ D) as IN.
      pose proof (fast_on opts designs false kd f i u b sg l m r d d' _ NOMEM NOFPU OKF IN D AN) as ON.
      subst answer H. cbn [spec_answer] in AN.
      inv AN; (split; [assumption|]); (split; [exact ON|]); intros NN; try congruence.
      match goal with U: units_of _ _ = Some _ |- _ => rewrite (dunit_units _ _ _ _ D) in U; injection U as -> end.
      eapply vwrite_small; [exact (proj1 (proj2 (OKF _ _ IN))) | eassumption]. }
    assert (SHR: forall se d q r d', answer se d q r d' -> shrinks (cq_mem q) (cr_mem r))
      by (intros; eapply vanswer_f_shrinks; eauto).
    assert (TOK: forall d q d' k, tick (Genv.symboltbl (erased p1)) d q d' -> kdev_rel base designs d k -> realizes base (cq_mem q) ->
                 (exists k', ktick_x base designs (Genv.symboltbl (erased p1)) k q k') /\
                 (forall k', ktick_x base designs (Genv.symboltbl (erased p1)) k q k' -> kdev_rel base designs d' k'))
      by (intros; eapply tick_ok_f; eauto).
    assert (AKE: forall d q r d' k k', answer (Genv.symboltbl (erased p1)) d q r d' -> kanswer base designs (Genv.symboltbl (erased p1)) k q r k' ->
                 kdev_rel base designs d k -> kdev_rel base designs d' k') by (intros; eapply ans_keeps_f; eauto).
    assert (INI: forall k, UrsaLayer3.kinit designs k -> kdev_rel base designs (fun _ => vreset) k) by (intros; eapply init_ok_f; eauto).
    assert (RUNS: forall d d' k b sg u i m kd f e xt, adapter_ok base m xt ->
      tick (Genv.symboltbl (erased p1)) d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' -> kdev_rel base designs d k -> realizes base m ->
      dunit_of designs u = Some (kd, f) -> k u = existT _ kd e ->
      exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None)
      by (intros; eapply fast_tick_runs; eauto).
    assert (AOK2: forall d q r d' k, answer (Genv.symboltbl (erased p1)) d q r d' -> kdev_rel base designs d k ->
                 exists k', kanswer base designs (Genv.symboltbl (erased p1)) k q r k' /\ kdev_rel base designs d' k') by (intros; eapply answer_sim_f; eauto).
    pose proof (winit base designs tick answer asm lib p1 PCW INI (y O) I) as W0.
    apply (safe_endless base designs tick answer asm lib p1 src SRC SAFE DETV EV (fst (y O)) tr (proj1 I)). left.
    exact (wait_forever_busy base designs tick answer asm lib p1 BOK NREP ANSW SHR TOK AKE RUNS y tr lb ST FB W0).
  - destruct (transf_c_program_hw_inv _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
    destruct (hinit base designs OKD asm lib p1 (y O) I) as (b0 & I0 & HI0).
    apply (safe_endless base designs tick answer asm lib p1 src SRC SAFE DETV EV (fst (y O)) tr (proj1 I)).
    apply (free_forever base designs OKD WF BOK asm lib p1 y tr lb ST (FAIR eq_refl)); [|exists b0; exact HI0].
    intros j. destruct (hrun base designs OKD WF BOK asm lib p1 _ _ _ (RUNS0 j) _ HI0) as (b & ST2 & HI).
    destruct HI0 as (IV & LAG & _). destruct (fstar_match base designs OKD WF asm lib p1 _ _ _ ST2 IV LAG) as (PR & IJ & _).
    exact (safe_never_stuck base designs tick answer asm lib p1 src SRC SAFE (inv_star base designs OKD WF asm lib p1) (d_follows base designs OKD WF asm lib p1)
                _ _ _ (proj1 I) PR IJ).
Qed.

(** ** Runs without end

    If the clocks are fair ([UrsaRuns.fair_run]: the CPU is not stopped for
    ever, and a unit whose status the CPU reads for ever gets clock cycles
    for ever), then what an infinite run of the hardware does is a behavior
    of the source ([UrsaRuns.is_run]): if the hardware has events for ever,
    these are the ones of a source that has them for ever; if there is a
    last one, the source has the same events and then goes on without any,
    for ever.  So if the source always ends, the hardware ends too. *)
Theorem ursa_hardware_endless fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let H := units_of designs in
      let tick := spec_tick fast H in let answer := spec_answer fast H in
      let HW := hardware base designs (runs_free fast) tick answer asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall (y: nat -> Closed.state HW) (tr: nat -> trace) (lb: nat -> label),
        Closed.initial_state HW (y O) ->
        (forall i, hstep base designs (runs_free fast) tick answer asm lib p1 (lb i) (y i) (tr i) (y (Datatypes.S i)) /\
                   placed base (h_mem asm (y i)) (h_mem asm (y (Datatypes.S i)))) ->
        fair_run lb ->
        exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros PV T BOK. destruct (ursa_hardware_endless_busy fast p asm designs PV T BOK) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib src H tick answer HW SAFE y tr lb I ST FAIR. exact (X base lib SAFE y tr lb I ST (fun _ => FAIR) (proj2 FAIR)).
Qed.
