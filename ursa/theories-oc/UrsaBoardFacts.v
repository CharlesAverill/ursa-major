(** * Ursa Major: what the board's wrapper relies on

    Two things that [UrsaBoard] needs:
    - what the port latches for the CPU depends on the unit's registers and
      the index only ([port_same]);
    - what is true of the states of the program next to its circuits
      ([UrsaWords.words]), and of the clock cycles from there ([facts]):
      the CPU writes only to units that are ready, a unit that stops with
      status 0 is at a store, and so on. *)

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

Local Open Scope Z_scope.

(** ** The port *)

Section PORT.

Variable d: kdesign.
Hypothesis OK: bus_ok d = true.
Notation W := (kreg_width d).
Notation B := (bus_design d).

(** The tree of the read port gives the same for registers with the same
    values. *)
Lemma rtree_same st1 st2: UrsaBusPort.ridx st1 = UrsaBusPort.ridx st2 -> forall n k l, (n + k = 31)%nat ->
  (forall r, In r l -> rval st1 r = rval st2 r) ->
  snd (eval_kexpr W st1 (rtree n k l)) = snd (eval_kexpr W st2 (rtree n k l)).
Proof.
  intros RI. induction n as [|n IH]; intros k l NK SV.
  - destruct l as [|r l]; [reflexivity|]. cbn [rtree]. destruct l; rewrite !eval_rval; apply SV; left; auto.
  - destruct l as [|r l]; [reflexivity|]. destruct l as [|r' l]; [cbn [rtree]; rewrite !eval_rval; apply SV; left; auto|].
    set (l0 := r :: r' :: l) in *. cbn [rtree]. unfold l0 at 1 3. fold l0.
    assert (F: forall f, snd (eval_kexpr W st1 (rtree n (S k) (filter f l0))) = snd (eval_kexpr W st2 (rtree n (S k) (filter f l0)))).
    { intros f. apply IH; [lia|]. intros x IN. apply filter_In in IN. apply SV. tauto. }
    pose proof (F (idx_bit k)) as F1. pose proof (F (fun r => negb (idx_bit k r))) as F0.
    destruct (filter (idx_bit k) l0) as [|a la]; [exact F0|].
    destruct (filter (fun r => negb (idx_bit k r)) l0) as [|b lb]; [exact F1|].
    pose proof (eval_bit d st1 k ltac:(lia)) as E1. pose proof (eval_bit d st2 k ltac:(lia)) as E2.
    assert (M: forall st c x y, snd (eval_kexpr W st (KEmux c x y)) = if Z.eqb (snd (eval_kexpr W st c)) 0 then snd (eval_kexpr W st y) else snd (eval_kexpr W st x))
      by (intros st c x y; cbn [eval_kexpr]; case (Z.eqb (snd (eval_kexpr W st c)) 0); reflexivity).
    etransitivity; [exact (M st1 _ _ _)|]. etransitivity; [|symmetry; exact (M st2 _ _ _)].
    rewrite E1. rewrite E2. rewrite RI. case (Z.testbit (UrsaBusPort.ridx st2) (Z.of_nat k)); cbn [negb]; [exact F1 | exact F0].
Qed.

Lemma last_write (V: kreg -> nat) st a r e st': kcycle V (KAseq a (KAwrite r e)) st = Some st' -> st' r = mask (V r) (snd (eval_kexpr V st e)).
Proof.
  unfold kcycle. cbn [exec_kaction]. destruct (exec_kaction V st nil st a) as [[w s]|]; [|discriminate]. destruct (in_dec _ _ _); [discriminate|].
  intros E. injection E as <-. destruct (kreg_eq _ _); [reflexivity | congruence].
Qed.

Lemma bus_latch st st': kcycle W (kd_rule B) st = Some st' ->
  st' (KRpseudo (rdreg d)) = mask 64 (snd (eval_kexpr W st (rport (rregs d)))).
Proof. exact (last_write W st _ (KRpseudo (rdreg d)) (rport (rregs d)) st'). Qed.

(** A cycle in which the unit is neither clocked nor written latches a
    function of the unit's registers and the index. *)
Theorem port_same c1 z1 xt1 e1 c2 z2 xt2 e2 e:
  c_ce c1 = 0 -> c_we c1 = 0 -> c_ce c2 = 0 -> c_we c2 = 0 -> c_ridx c1 = c_ridx c2 ->
  port_rel d e1 e -> port_rel d e2 e ->
  latched d (ncyc B (UrsaBusNet.words c1 z1 xt1) e1) = latched d (ncyc B (UrsaBusNet.words c2 z2 xt2) e2).
Proof.
  intros C1 W1 C2 W2 RI (st1 & RD1 & RB1) (st2 & RD2 & RB2).
  assert (G: forall c z xt st e0, c_ce c = 0 -> c_we c = 0 -> krel B st e0 ->
            latched d (ncyc B (UrsaBusNet.words c z xt) e0) = Some (mask 64 (snd (eval_kexpr W (with_ext (UrsaBusNet.words c z xt) st) (rport (rregs d)))))).
  { intros c z xt st e0 C WE RB.
    destruct (bus_cycle d (with_ext (UrsaBusNet.words c z xt) st) (ok_wf d OK) (ok_small d OK)) as (st' & K & _).
    - change (UrsaBusPort.we (with_ext (UrsaBusNet.words c z xt) st)) with (c_we c). congruence.
    - change (UrsaBusPort.ce (with_ext (UrsaBusNet.words c z xt) st)) with (c_ce c). congruence.
    - rewrite <- kcyc_ncyc. rewrite (rd_get d st').
      + f_equal. exact (bus_latch _ _ K).
      + eapply krel_cycle; [apply (bus_design_wf d OK) | exact K | reflexivity |].
        intros r i M. rewrite (RB r i M). unfold with_ext. destruct r; auto. rewrite kmap_ext in M. discriminate. }
  rewrite (G _ _ _ _ _ C1 W1 RB1), (G _ _ _ _ _ C2 W2 RB2). do 2 f_equal. apply rtree_same; [exact RI | reflexivity |].
  assert (S: forall r, kd_mapped d r = true -> st1 r = st2 r).
  { intros r M. destruct (kmap d r) as [i|] eqn:K; [|destruct (kmap_mapped d r M K)]. rewrite <- (RD1 _ _ K), <- (RD2 _ _ K). reflexivity. }
  assert (X: forall w1 w2 r, kd_mapped d r = true -> rval (with_ext w1 st1) r = rval (with_ext w2 st2) r).
  { intros w1 w2 r M. unfold rval, with_ext. pose proof (S KRcmd eq_refl) as SC; pose proof (S _ M) as SR; destruct r; try discriminate; cbn; rewrite ?SC, ?SR; reflexivity. }
  intros r [<-|[<-|[<-|[<-|IN]]]]; apply X; try reflexivity. apply pregs_in in IN. destruct IN as (p & -> & IN & _).
  cbn. apply existsb_exists. exists p. split; [exact IN | apply Pos.eqb_refl].
Qed.

End PORT.

(** ** The states of [words] *)

Section FACTS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation nstate := (nstate asm).
Notation nstep := (nstep base designs false asm lib p1).
Notation access := (access p1).

(** What holds of a state [n] of a run, where a word that the CPU gets now
    has provenance [a]. *)
Record facts (a: prov) (n: nstate) : Prop := {
  fc_lay: layout base (n_mem asm n);
  fc_step: (exists i, nfinal asm p1 n i) \/ exists l t n', (forall u, l <> Clock u) /\ nstep a l n t n';
  (** the CPU uses registers that are on the port, and writes only to units
      that are ready *)
  fc_acc: forall q u j o kd f, Smallstep.at_external L (fst n) q -> access q u j o -> dunit_of designs u = Some (kd, f) ->
    idx_on kd (Int.unsigned j) /\ (o <> None -> kready (whole (snd n u)) /\ 0 <= Int.unsigned j < 2 ^ 31);
  (** and before that it only reads the status *)
  fc_wait: forall q u j o kd f, Smallstep.at_external L (fst n) q -> access q u j o -> dunit_of designs u = Some (kd, f) ->
    kready (whole (snd n u)) \/ (o = None /\ Int.unsigned j = kreg_index KRstatus);
  fc_tick: forall q u j kd f e' e xt, Smallstep.at_external L (fst n) q -> access q u j None -> dunit_of designs u = Some (kd, f) ->
    snd n u = existT _ kd e' -> port_rel kd e' e -> ~ kready (existT _ kd e) -> adapter_ok base (snd q) xt ->
    (exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext xt st) <> None) /\
    cycle_ok (existT _ kd e) (existT _ kd (ncyc kd xt e));
  (** the unit has the register that it wants to store *)
  fc_src: forall q u j kd f e' e ch src nx, Smallstep.at_external L (fst n) q -> access q u j None -> Int.unsigned j = kreg_index KRstatus ->
    dunit_of designs u = Some (kd, f) -> snd n u = existT _ kd e' -> port_rel kd e' e -> kready (existT _ kd e) ->
    kposted (existT _ kd e) = Some (ch, src, nx) -> exists z, kget kd e (kreg_index (KRpseudo src)) = Some z
}.

Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Notation hardware := (hardware base designs false tick2 ans2 asm lib p1).
Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis HO: hosted base designs false tick2 ans2 asm lib p1.

Lemma access_le q1 q2 u j o: ask_le q1 q2 -> access q1 u j o -> exists o', access q2 u j o' /\ (o' = None <-> o = None).
Proof.
  intros [RS ME] A. inv A; destruct q2 as [rs2 m2]; cbn [fst snd] in *.
  - exists None. split; [|tauto]. eapply access_read; [eassumption | exact (regs_le_ptr _ _ _ _ _ RS ltac:(eassumption)) | eapply args_ints2; eauto].
  - destruct (args_ints3 _ _ _ _ _ _ _ _ RS ME ltac:(eassumption)) as (v2 & E & _). exists (Some v2). split; [|split; discriminate].
    eapply access_write; [eassumption | exact (regs_le_ptr _ _ _ _ _ RS ltac:(eassumption)) | exact E].
Qed.

Lemma access_kind q u j u' j' o o': designs <> nil -> access q u j o -> access q u' j' o' -> (o = None <-> o' = None).
Proof.
  destruct HO as [_ _ _ RW _ _ _ _]. intros NE A B.
  assert (X: forall k1 k2 b, Genv.find_symbol se (mmio_read_ident k1) = Some b -> Genv.find_symbol se (mmio_write_ident k2) = Some b -> False)
    by (intros k1 k2 b; exact (read_not_write designs p1 RW k1 k2 b NE)).
  inv A; inv B; try tauto; try (split; intros; discriminate); exfalso;
    match goal with F1: Genv.find_symbol _ (mmio_read_ident ?k1) = Some ?b1, F2: Genv.find_symbol _ (mmio_write_ident ?k2) = Some ?b2 |- _ =>
      assert (E: b1 = b2) by congruence; rewrite E in F1; exact (X k1 k2 b2 F1 F2) end.
Qed.

Lemma read_same k1 k2 rs m: asm_args (mmio_read_sig k1) rs m = asm_args (mmio_read_sig k2) rs m.
Proof. unfold asm_args, Conventions1.loc_arguments. change Archi.ptr64 with true. cbv iota. destruct k1, k2, Archi.win64; reflexivity. Qed.

Lemma stand_facts HINV h k:
  (forall x, HINV x -> exists b, prel designs (snd x) b) ->
  (forall x, HINV x -> moves base designs false tick2 ans2 asm lib p1 (fst (fst x)) (snd (fst x)) (snd x)) ->
  (forall x, HINV x -> unit_runs base designs asm p1 x) ->
  stands base designs false tick2 ans2 asm lib p1 HINV h k ->
  facts (from_hardware base designs false tick2 ans2 asm lib p1 HINV h) (now asm h).
Proof.
  intros I3 I4 I5 ST. pose proof HO as [NREP RINJ WINJ RW ANSW READS STORES _].
  pose proof (stands_good base designs false tick2 ans2 asm lib p1 BOK NREP RINJ WINJ RW ANSW READS STORES HINV I3 I4 h k ST) as [_ GO].
  destruct ST as (_ & (LE & EP & LAY) & HI). pose proof (Asm.semantics_determinate asm se) as D.
  destruct (I3 _ HI) as (b0 & PR). pose proof (I4 _ HI) as MV. pose proof (I5 _ HI) as RU.
  destruct k as [[s1 g] p]. cbn [fst snd] in *. destruct (now asm h) as [s2 p'] eqn:NW. cbn [fst snd] in *. subst p'.
  (* a call of the CPU at [s2] is what [moves] says of [s1] *)
  assert (CASE: forall q2 u j o kd f, Smallstep.at_external L s2 q2 -> access q2 u j o -> dunit_of designs u = Some (kd, f) ->
    exists q1, Smallstep.at_external L s1 q1 /\ ask_le q1 q2 /\
     ((exists o1, access q1 u j o1 /\ (o1 = None <-> o = None) /\ idx_on kd (Int.unsigned j) /\ (o <> None -> kready (whole (p u)) /\ 0 <= Int.unsigned j < 2 ^ 31) /\ kready (whole (p u)) /\
        (forall kd0 e0 e' ch src nx, o = None -> Int.unsigned j = kreg_index KRstatus -> p u = existT _ kd0 e' -> port_rel kd0 e' e0 -> kd0 = kd ->
           kposted (existT _ kd0 e0) = Some (ch, src, nx) -> exists z, kget kd0 e0 (kreg_index (KRpseudo src)) = Some z)) \/
      (access q1 u j None /\ o = None /\ Int.unsigned j = kreg_index KRstatus /\ holds p (snd g) u /\ ~ kready (whole (p u))))).
  { intros q2 u j o kd f AT AC DU. assert (NE: designs <> nil) by (intros E; rewrite E in DU; discriminate DU).
    assert (MM: mmio_asm se q2) by (inv AC; [eapply mmio_asm_read | eapply mmio_asm_write]; eauto).
    destruct MV as [r x F _|t s' STP|q1 t r s' A1 N1 _ _|rs m s' u1 j1 b1 kd1 f1 A1 FS PC AR IX D1 NR1 AF TK|q1 r s' u1 kd1 f1 d1 k1 d' k' A1 CU REL NU1 D1 HOL RDY GA AF].
    - exfalso. destruct (cpu_final asm se _ _ _ F LE) as (r2 & F2 & _). exact (sd_final_noext D _ _ _ F2 AT).
    - exfalso. destruct (cpu_step asm se _ _ _ _ STP LE) as (s3 & STP2 & _). eapply (sd_at_external_nostep D); eauto.
    - exfalso. destruct (cpu_at asm se _ _ _ A1 LE) as (q3 & A3 & QL). rewrite (sd_at_external_determ D _ _ _ AT A3) in MM.
      apply N1. exact (proj2 (mmio_le asm p1 _ _ _ A1 QL) MM).
    - destruct (cpu_at asm se _ _ _ A1 LE) as (q3 & A3 & QL). pose proof (sd_at_external_determ D _ _ _ AT A3). subst q3.
      exists (rs, m). split; [exact A1|]. split; [exact QL|]. right.
      pose proof (access_read p1 MK_i64 _ _ _ _ _ FS PC AR) as AC1. destruct (access_le _ _ _ _ _ QL AC1) as (o' & AC2 & OO).
      assert (o' = None) by (apply OO; reflexivity). subst o'.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u1.
      pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst j1.
      split; [exact AC1|]. split; [apply (access_kind _ _ _ _ _ _ _ NE AC AC2); reflexivity|]. split; [exact IX|]. split; [exact (proj1 (TK eq_refl)) | exact NR1].
    - destruct (cpu_at asm se _ _ _ A1 LE) as (q3 & A3 & QL). pose proof (sd_at_external_determ D _ _ _ AT A3). subst q3.
      exists q1. split; [exact A1|]. split; [exact QL|]. left.
      destruct (gans_access base designs ans2 p1 ANSW _ _ _ _ _ _ REL GA) as (u2 & i2 & kd2 & f2 & D2 & _ & ON & C2).
      assert (X: exists o1, access q1 u2 i2 o1 /\ (o1 <> None -> 0 <= Int.unsigned i2 < 2 ^ 31)).
      { destruct C2 as [[A _]|[(v0 & z0 & A & _ & _ & SM)|(ch0 & s0 & n0 & A & _)]]; eexists; (split; [exact A|]); intros; first [exact SM | congruence]. }
      destruct X as (o1 & AC1 & SM). destruct (access_le _ _ _ _ _ QL AC1) as (o' & AC2 & OO).
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u2.
      pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i2. pose proof (names_same _ _ _ NU1 (access_arg p1 _ _ _ _ AC1)). subst u1.
      rewrite DU in D2. injection D2 as <- <-.
      assert (RW2: kready (whole (p u))).
      { destruct HOL as (kd3 & e3 & e3' & P3 & K3 & X3). rewrite P3. apply (whole_ready _ _ _ X3). rewrite K3 in RDY. exact RDY. }
      assert (OE: o1 = None <-> o = None) by (rewrite <- OO; exact (access_kind _ _ _ _ _ _ _ NE AC2 AC)).
      exists o1. split; [exact AC1|]. split; [exact OE|]. split; [exact ON|]. split; [|split; [exact RW2|]].
      { intros N. split; [exact RW2|]. apply SM. tauto. }
      intros kd0 e0 e' ch src nx ON2 IX P0 X0 -> PO.
      destruct HOL as (kd3 & e3 & e3' & P3 & K3 & X3). rewrite P0 in P3. pose proof (f_equal (@projT1 _ _) P3) as EK. cbn [projT1] in EK. subst kd3.
      apply Eqdep.EqdepTheory.inj_pair2 in P3. subst e3'. pose proof (port_rel_inj designs NREP _ _ _ _ _ _ DU X0 X3). subst e3.
      assert (o1 = None) by (apply OE; exact ON2). subst o1.
      inversion AC1 as [kk5 b5 rs5 m5 u5 i5 FS5 PC5 AR5 EQ1 EQ2 EQ3 EQ4|]. subst q1 u5 i5.
      inversion GA as [d5 k5 b6 rs6 m6 v6 m7 d6 k6 kk6 FS6 PC6 KA6 AN6|d5 k5 b6 rs6 m6 v6 m7 d6 k6 kk6 FS6 PC6 KA6 AN6]; subst.
      + unfold cview in AN6. rewrite (read_same kk6 kk5), AR5 in AN6.
        assert (PO2: kposted (k1 u) = Some (ch, src, nx)) by (rewrite K3; exact PO).
        destruct (STORES _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DU REL AN6 IX PO2) as (_ & _ & _ & Z). rewrite K3 in Z. exact Z.
      + exfalso. assert (EB: b5 = b6) by congruence. subst b6. exact (read_not_write designs p1 RW kk5 kk6 b5 NE FS5 FS6). }
  constructor; cbn [fst snd].
  - exact LAY.
  - exact GO.
  - intros q2 u j o kd f AT AC DU. destruct (CASE _ _ _ _ _ _ AT AC DU) as (q1 & _ & _ & [(o1 & _ & _ & ON & N & _)|(_ & -> & IX & _ & _)]); [auto|].
    split; [|congruence]. intros r M E. rewrite IX in E. destruct r as [| | | |q|]; try reflexivity. exfalso. unfold kreg_index in E. lia.
  - intros q2 u j o kd f AT AC DU. destruct (CASE _ _ _ _ _ _ AT AC DU) as (q1 & _ & _ & [(o1 & _ & _ & _ & _ & RW2 & _)|(_ & O & IX & _)]); auto.
  - intros q2 u j kd f e' e xt AT AC DU PU PR2 NR AO. destruct (CASE _ _ _ _ _ _ AT AC DU) as (q1 & A1 & QL & [(o1 & _ & _ & _ & _ & RW2 & _)|(AC1 & _ & _ & HOL & _)]).
    + exfalso. rewrite PU in RW2. apply NR. apply (whole_ready _ _ _ PR2). exact RW2.
    + destruct HOL as (kd3 & e3 & e3' & P3 & K3 & X3). rewrite PU in P3. pose proof (f_equal (@projT1 _ _) P3) as EK. cbn [projT1] in EK. subst kd3.
      apply Eqdep.EqdepTheory.inj_pair2 in P3. subst e3'. pose proof (port_rel_inj designs NREP _ _ _ _ _ _ DU PR2 X3). subst e3.
      refine (RU q1 u j kd f e xt A1 AC1 DU K3 NR _). destruct QL as [_ ME]. exact (adapter_ok_le base _ _ xt ME AO).
  - intros q2 u j kd f e' e ch src nx AT AC IX DU PU PR2 RDY PO. destruct (CASE _ _ _ _ _ _ AT AC DU) as (q1 & _ & _ & [(o1 & _ & _ & _ & _ & _ & SR)|(_ & _ & _ & _ & NRW)]).
    + exact (SR kd e e' ch src nx eq_refl IX PU PR2 eq_refl PO).
    + exfalso. apply NRW. rewrite PU. apply (whole_ready _ _ _ PR2). exact RDY.
Qed.

End FACTS.
