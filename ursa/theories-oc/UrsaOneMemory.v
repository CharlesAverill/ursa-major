(** * Ursa Major: the hardware with one flat memory

    In [UrsaMain.hardware] the units' loads get answers that are right about
    the CPU's memory, and a unit's store is a store of CompCert's.  Here is
    the system with an array of bytes [pm] in its state ([mstep]):
    - a unit's loads read [pm];
    - a unit's store writes the low bytes of the word in its register to
      [pm], at the address in its register;
    - after a step of the CPU, [pm] holds the CPU's memory.  This is the
      only thing assumed about the CPU and the memory system: what the CPU
      stores gets there, and it has no other copy.

    [mstep_coherent]: [pm] holds the CPU's memory at every step, also after
    the stores of the units, so what the CPU loads next is what the unit
    wrote.  [ursa_one_memory]: so it is for whole runs of the compiled
    program, and they are runs of [UrsaMain.hardware], so the theorems
    about that one apply. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Clight RTL Asm.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaCircuit UrsaLayer2 UrsaLayer3 UrsaKAsm.
Require Import UrsaAdapter UrsaFlat UrsaCoherence UrsaLayout UrsaClosed UrsaCircuitsWhole.
Require Import ClosedSmallstep ClosedBehaviors UrsaFromC UrsaBusPort UrsaBusNet UrsaRuns UrsaTheorem UrsaMain.

Local Open Scope Z_scope.

Section ONE.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable free: bool.
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Notation HW := (hardware base designs free tick2 ans2 asm lib p1).
Notation hstep := (hstep base designs free tick2 ans2 asm lib p1).
Notation hstate := (hstate asm).
Let se := Genv.symboltbl (erased p1).

(** A step in which the adapter stores for a unit: [ch], from the bits of
    the unit's registers, address [za] and data [zd]. *)
Inductive unit_stores : hstate -> hstate -> memory_chunk -> Z -> Z -> Prop :=
  | unit_stores_intro s rs m g p s' rs' m' v d k d' k' p' u i kk b ch src n za zd:
      Smallstep.at_external (Asm.semantics asm se) s (rs, m) ->
      asm_args (mmio_read_sig kk) rs m = Vint u :: Vint i :: nil ->
      catch_up base designs tick2 p1 (rs, m) g (d, k) -> holds p k u ->
      Int.unsigned i = kreg_index KRstatus -> kposted (k u) = Some (ch, src, n) ->
      kgetu (k u) (kreg_index KRret) = Some za -> kgetu (k u) (kreg_index (KRpseudo src)) = Some zd ->
      kanswer base designs se k (cview b (mmio_read_sig kk) rs m) (cr v m') k' ->
      Smallstep.after_external (Asm.semantics asm se) s (rs', m') s' ->
      unit_stores (s, g, p) (s', (d', k'), p') ch za zd.

Inductive mstep : hstate * (Z -> Z) -> trace -> hstate * (Z -> Z) -> Prop :=
  (* a clock cycle: the unit loads from [pm] *)
  | m_clock s g p g' p' u r z pm:
      hstep (Clock u) (s, g, p) E0 (s, g', p') -> placed base (h_mem asm (s, g, p)) (h_mem asm (s, g', p')) ->
      p' = pupd p u (pcyc (w_tick r) z (flat_adapter base pm) (p u)) ->
      mstep ((s, g, p), pm) E0 ((s, g', p'), pm)
  (* a store of a unit *)
  | m_store x t x' ch za zd pm:
      hstep Cpu x t x' -> placed base (h_mem asm x) (h_mem asm x') -> unit_stores x x' ch za zd ->
      mstep (x, pm) t (x', flat_write pm za (size_chunk ch) zd)
  (* a step of the CPU *)
  | m_cpu l x t x' pm pm':
      hstep l x t x' -> placed base (h_mem asm x) (h_mem asm x') -> (forall u, l <> Clock u) ->
      (forall ch za zd, ~ unit_stores x x' ch za zd) ->
      image base (h_mem asm x') pm' ->
      mstep (x, pm) t (x', pm').

Lemma stores_image x x' ch za zd pm: unit_stores x x' ch za zd ->
  realizes base (h_mem asm x) -> image base (h_mem asm x) pm ->
  image base (h_mem asm x') (flat_write pm za (size_chunk ch) zd).
Proof.
  intros U REAL IM. inv U.
  match goal with A: Smallstep.at_external _ _ _, F: Smallstep.after_external _ _ _ _ |- _ =>
    destruct (ext_mem asm p1 _ _ _ _ A F) as [M1 M2] end.
  unfold h_mem in *. cbn [fst] in *. rewrite M1 in REAL, IM. rewrite M2. clear M1 M2.
  cbn [snd] in *. unfold cview in *.
  match goal with K: kanswer _ _ _ _ _ _ _, E: asm_args _ _ _ = _ |- _ => rewrite E in K; inversion K; subst end.
  - exfalso. match goal with N: _ = _ -> kready _ /\ kposted _ = None |- _ => destruct (N ltac:(assumption)) as [_ NP] end. congruence.
  - match goal with P1: kposted _ = Some (ch, _, _), P2: kposted _ = Some (?c2, _, _) |- _ => rewrite P1 in P2; injection P2 as <- <- <- end.
    eapply unit_store; eauto.
Qed.

(** The flat memory always holds the CPU's. *)
Theorem mstep_coherent x pm t x' pm': mstep (x, pm) t (x', pm') ->
  realizes base (h_mem asm x) -> image base (h_mem asm x) pm -> image base (h_mem asm x') pm'.
Proof.
  intros M REAL IM. inv M; [exact IM | eapply stores_image; eauto | assumption].
Qed.

Theorem mstep_hardware x pm t x' pm': mstep (x, pm) t (x', pm') -> Closed.step HW tt x t x'.
Proof. intros M. inv M; (split; [eexists; eassumption | assumption]). Qed.

End ONE.

(** Runs of the compiled program. *)
Theorem ursa_one_memory fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let H := units_of designs in
      let tick := spec_tick fast H in let answer := spec_answer fast H in
      let HW := hardware base designs (runs_free fast) tick answer asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall x0 pm0 t x pm, Closed.initial_state HW x0 -> image base (h_mem asm x0) pm0 ->
        star (fun _: unit => mstep base designs (runs_free fast) tick answer asm lib p1) tt (x0, pm0) t (x, pm) ->
        (* it is a run of the hardware, so [ursa_hardware] is about it *)
        star (Closed.step HW) (Closed.globalenv HW) x0 t x /\
        (* and the flat memory holds the CPU's *)
        image base (h_mem asm x) pm.
Proof.
  intros PV T BOK. destruct (ursa_hardware fast p asm designs PV T BOK) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib src H tick answer HW SAFE x0 pm0 t x pm I IM R.
  assert (G: forall y0 t y, star (fun _: unit => mstep base designs (runs_free fast) tick answer asm lib p1) tt y0 t y ->
             forall t0, star (Closed.step HW) (Closed.globalenv HW) x0 t0 (fst y0) -> image base (h_mem asm (fst y0)) (snd y0) ->
             star (Closed.step HW) (Closed.globalenv HW) x0 (t0 ** t) (fst y) /\ image base (h_mem asm (fst y)) (snd y)).
  { induction 1 as [y|y1 t1 y2 t2 y3 t' M _ IH E]; intros t0 S0 I0; [rewrite E0_right; auto|].
    destruct y1 as [x1 q1], y2 as [x2 q2]. cbn [fst snd] in *.
    destruct (X base lib SAFE _ _ _ I S0) as [_ REAL].
    pose proof (mstep_coherent _ _ _ _ _ _ _ _ _ _ _ _ _ M REAL I0) as I2. pose proof (mstep_hardware _ _ _ _ _ _ _ _ _ _ _ _ _ M) as S1.
    subst t'. rewrite <- Eapp_assoc. apply IH; [|exact I2]. eapply star_trans; [exact S0 | apply star_one; exact S1 | reflexivity]. }
  exact (G _ _ _ R E0 (star_refl _ _ _) IM).
Qed.
