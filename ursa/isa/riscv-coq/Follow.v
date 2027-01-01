(** The machine goes along with a run of the main proof. *)
From Stdlib Require Import ZArith Lia Zmod Bits List Classical ClassicalEpsilon.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Events Asm.
From compcert.ursa Require UrsaTheorem.
From compcert.ursa Require Import KIR RTLtoKIRproof HWStub UrsaClosed UrsaCircuit UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaLayout UrsaWords UrsaDecode UrsaKAsm UrsaRuns UrsaBoard UrsaAdapterUnit UrsaWrapperNet UrsaWrapperWires UrsaBoardNet UrsaProcessor UrsaReturn UrsaCloseInit UrsaCloseCC UrsaBoardEndless UrsaBoardNetEndless UrsaReadStep UrsaAnyDeviceEndless UrsaKAsmProof.
Require Smallstep ClosedSmallstep Clight RTL.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Monads riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.Words64Naive.
Require riscv.Platform.Run riscv.Spec.Decode riscv.Spec.Machine riscv.Platform.Minimal riscv.Platform.RiscvMachine.
Require Import RVP.Words RVP.Real RVP.Mem RVP.Instr RVP.MemInstr RVP.Branch RVP.Step RVP.Call RVP.Frame RVP.Rest RVP.Equal RVP.Program RVP.View RVP.Board RVP.Stitch.
Import riscv.Platform.RiscvMachine riscv.Platform.Minimal.
Import ClosedSmallstep.
Require Import ClosedBehaviors.

Section FOLLOW.
Context {ORD: load_order} {FO: forms} {Mem: map.map word Byte.byte} {MemOk: map.ok Mem} {Regs: map.map D.Register word} {RegsOk: map.ok Regs}.
Notation mach := (@RiscvMachine.RiscvMachine 64 Regs Mem).
Hypothesis CALC: calc.
Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Hypothesis CK: checked designs hold single.
Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B := (board base designs asm lib p1 hold pi0).
Hypothesis FIN: forall h0 t h, Closed.initial_state B h0 -> Smallstep.star (Closed.step B) tt h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.
Notation se := (Genv.symboltbl (erased p1)).
Notation ge := (Genv.globalenv se asm).
Notation nnow := (nnow asm hold single).
Notation n_cpu := (n_cpu asm hold single).
Notation n_dev := (n_dev asm hold single).
Notation n_pm := (n_pm asm hold single).
Notation n_own := (n_own asm hold single).
Notation mkn := (mkn asm hold single).
Notation gets := (gets_to base designs asm lib p1 hold single pi0).
Notation nupd := (nupd hold single).

Variable is_code: Values.block -> bool.
Variable at_: Values.block -> ptrofs -> int64.
Hypothesis DATA: forall b o, is_code b = false -> at_ b o = Int64.repr (base b + Ptrofs.unsigned o).
Hypothesis CODE4: forall b o, is_code b = true -> Int64.unsigned (at_ b o) mod 4 = 0.
Variable ram: Z -> Prop.
Variable prog: word -> option Z.
Variable nb: sup.
Hypothesis LP: laid_program is_code at_ prog nb ge.
Hypothesis SHORT: forall fb f, Genv.find_funct_ptr ge fb = Some (Internal f) -> Z.of_nat (length (fn_code f)) < Ptrofs.modulus.
(** the functions for the accesses are none of the program's code *)
(** the functions for the accesses are apart from each other *)
Hypothesis INJ: forall k1 k2 b1 b2, (Genv.find_symbol se (mmio_read_ident k1) = Some b1 \/ Genv.find_symbol se (mmio_write_ident k1) = Some b1) ->
  (Genv.find_symbol se (mmio_read_ident k2) = Some b2 \/ Genv.find_symbol se (mmio_write_ident k2) = Some b2) -> at_ b1 Ptrofs.zero = at_ b2 Ptrofs.zero -> b1 = b2.
Hypothesis RINJ: forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2.
Hypothesis WINJ: forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2.
Hypothesis RW: forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Hypothesis AWAY: forall mc: mach, at_access p1 at_ mc -> prog (getPc mc) = None.
(** the C library *)
Variable libc: mach -> trace -> mach -> Prop.
Hypothesis LIBR: lib_right base lib p1 is_code at_ ram prog libc.
Hypothesis LAWAY: forall mc: mach, at_lib lib p1 at_ mc -> prog (getPc mc) = None.
(** address 0, where main returns to, is none of them, and no code *)
Hypothesis ZERO: forall mc: mach, L (getPc mc) = Int64.zero -> prog (getPc mc) = None /\ ~ at_access p1 at_ mc /\ ~ at_lib lib p1 at_ mc.
Notation match_states := (match_states base is_code at_ ram prog).
Notation cycles := (cycles prog).
Notation at_access := (at_access p1 at_).
Notation at_lib := (at_lib lib p1 at_).
Notation same_trace := (same_trace base se).
Notation synced := (synced p1 at_ ram).
Notation state rs m := (nb, Asm.State rs m true).
Notation sv := (View.sv base at_).

(** *** Which blocks there are *)
(** The machine is where a frame of size [sz] is made. *)
Definition frame_at (mc: mach) (sz: Z) : Prop := exists fb f o pos, Genv.find_funct_ptr ge fb = Some (Internal f) /\ find_instr (Ptrofs.unsigned o) (fn_code f) = Some (Pallocframe sz pos) /\ L (getPc mc) = at_ fb o.
(** No other instruction is there, and none has it as its second or third word. *)
Hypothesis FRAMES: forall fb f o i fb' f' o' sz pos (n k: nat), Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i -> quiet i = false ->
  Genv.find_funct_ptr ge fb' = Some (Internal f') -> find_instr (Ptrofs.unsigned o') (fn_code f') = Some (Pallocframe sz pos) ->
  (k = 0 \/ (0 < k < n) /\ (n <= 3))%nat -> (k <> 0%nat -> at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat n))) ->
  at_ fb' o' = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat k)) -> k = 0%nat /\ fb' = fb /\ o' = o.
Definition bump (mc: mach) (S: sup) : sup := if excluded_middle_informative (exists sz, frame_at mc sz) then Mem.sup_incr S else S.
Lemma bump_yes mc sz S : frame_at mc sz -> bump mc S = Mem.sup_incr S. Proof. intros H. unfold bump. destruct (excluded_middle_informative _) as [_|N]; [reflexivity | elim N; eauto]. Qed.
Lemma bump_no mc S : (forall sz, ~ frame_at mc sz) -> bump mc S = S. Proof. intros H. unfold bump. destruct (excluded_middle_informative _) as [(sz & F)|_]; [elim (H _ F) | reflexivity]. Qed.
Definition is_alloc (i: instruction) : bool := match i with Pallocframe _ _ => true | _ => false end.
(** The blocks when [k] cycles of the instruction are done: that of a new frame counts from the first one on. *)
Definition blocks_in (k: nat) (i: instruction) (m: mem) : sup := if is_alloc i && (0 <? k)%nat then Mem.sup_incr (Mem.support m) else Mem.support m.
Lemma exec_support f i rs m rs1 m1 l fb o : laid_instr is_code at_ prog nb ge f fb o i -> exec_instr nb ge f i rs m = Next' rs1 m1 l -> Mem.support m1 = if is_alloc i then Mem.sup_incr (Mem.support m) else Mem.support m.
Proof.
  intros LD X. destruct i; cbn [is_alloc]; cbn [exec_instr] in X; try discriminate X;
    try (cbn [laid_instr] in LD; destruct LD as (d9 & j9 & z9 & w9 & T9 & _); cbn in T9; discriminate T9);
    unfold exec_load, exec_store, eval_branch, goto_label in X;
    repeat match type of X with context [match Mem.alloc ?a ?b ?c with _ => _ end] => destruct (Mem.alloc a b c) as [m9 b9] eqn:AL9
      | context [match ?e with _ => _ end] => destruct e eqn:? end; try discriminate X; injection X; intros; subst; try reflexivity;
    repeat match goal with H: Mem.storev _ _ ?a _ = Some _ |- _ => unfold Mem.storev in H; destruct a; try discriminate H; try (destruct (zle _ _); [|discriminate H]) end;
    repeat match goal with H: Mem.store _ _ _ _ _ = Some _ |- _ => rewrite (Mem.support_store _ _ _ _ _ _ H); clear H end;
    repeat match goal with H: free' _ _ _ _ = Some _ |- _ => unfold free' in H; destruct (zlt _ _) in H || destruct (zle _ _) in H; try (injection H as <-; reflexivity) end;
    repeat match goal with H: Mem.free _ _ _ _ = Some _ |- _ => rewrite (Mem.support_free _ _ _ _ _ H); clear H end;
    try reflexivity; try (rewrite (Mem.support_alloc _ _ _ _ _ AL9); reflexivity).
Qed.

(** The word that the machine writes at an access of this kind *)
Definition wdata (kk: mmio_kind) (mc: mach) : Z := match kk with MK_i32 => Int.unsigned (lo (L (reg mc 12))) | _ => Int64.unsigned (L (reg mc 12)) end.

(** The state that the semantics is in is one that the machine follows: at an instruction, with what [Program.v] asks of it; or at an access with
    a whole number, and it returns to an instruction. *)
Definition at_call (rs: regset) (mc: mach) : Prop := exists id b n sg fb f o, Genv.find_symbol se id = Some b /\ lib id = Some (n, sg) /\ rs PC = Vptr b Ptrofs.zero /\ (exists xi xs, Genv.find_funct_ptr ge b = Some (External (EF_external xi xs))) /\
  ~ at_access mc /\ inner_sp nb (rs (IR X2)) = Some true /\ rs (IR X1) = Vptr fb o /\ L (reg mc 1) = at_ fb o /\ Genv.find_funct_ptr ge fb = Some (Internal f).
Definition supported (rs: regset) (m: mem) (mc: mach) : Prop :=
  (exists fb f o i, rs PC = Vptr fb o /\ Genv.find_funct_ptr ge fb = Some (Internal f) /\ find_instr (Ptrofs.unsigned o) (fn_code f) = Some i /\
     fair_state base is_code at_ ram prog i rs m mc /\ forall rs1 m1 l, exec_instr nb ge f i rs m = Next' rs1 m1 l -> l = true) \/
  (* the end of main: it returns to where it was started from *)
  (exists fb f o sg, rs PC = Vptr fb o /\ Genv.find_funct_ptr ge fb = Some (Internal f) /\ find_instr (Ptrofs.unsigned o) (fn_code f) = Some (Pj_r X1 sg) /\ rs (IR X1) = Vnullptr /\ inner_sp nb (rs (IR X2)) = Some false) \/
  (exists kk b fb f o, (kk = MK_i32 \/ kk = MK_i64) /\ (Genv.find_symbol se (mmio_read_ident kk) = Some b \/ Genv.find_symbol se (mmio_write_ident kk) = Some b) /\ rs PC = Vptr b Ptrofs.zero /\
     (exists id sg, Genv.find_funct_ptr ge b = Some (External (EF_external id sg))) /\ inner_sp nb (rs (IR X2)) = Some true /\
     (Genv.find_symbol se (mmio_write_ident kk) = Some b -> encodes (penc base) (rs (IR X12)) (wdata kk mc)) /\
     rs (IR X1) = Vptr fb o /\ L (reg mc 1) = at_ fb o /\ Genv.find_funct_ptr ge fb = Some (Internal f) /\ find_instr (Ptrofs.unsigned o) (fn_code f) <> None) \/
  (* a function of the C library *)
  at_call rs mc.

(** The abstract memory, for the machine's bytes [r] *)
Definition views (m: mem) (r npm: Z -> Z) : Prop := exists v, bytes v /\ npm = patch (sv m) v r.

(** Where the machine is: in the [k]th cycle of an instruction; or at an access; or before the last instruction.  And how many cycles there are to the next step of the run *)
Inductive phase (rs: regset) (m: mem) (mc0 mc: mach) (pm npm: Z -> Z) : nat -> sup -> Prop :=
  | ph_run fb f o i rs1 m1 n k mc1 : rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i ->
      exec_instr nb ge f i rs m = Next rs1 m1 -> placed base m m1 -> cycles n mc0 mc1 -> match_states rs1 m1 mc1 -> (k < n)%nat -> cycles k mc0 mc ->
      quiet i = false -> (forall k' sk, (0 < k' < n)%nat -> cycles k' mc0 sk -> inner at_ fb o n k' sk) -> phase rs m mc0 mc pm npm (n - k) (blocks_in k i m)
  | ph_last fb f o sg : mc = mc0 -> rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some (Pj_r X1 sg) -> rs (IR X1) = Vnullptr -> inner_sp nb (rs (IR X2)) = Some false -> prog (getPc mc) <> None -> phase rs m mc0 mc pm npm 1 (Mem.support m)
  | ph_acc r0 : mc = mc0 -> supported rs m mc0 -> at_access mc0 -> (exists b id sg, rs PC = Vptr b Ptrofs.zero /\ Genv.find_funct_ptr ge b = Some (External (EF_external id sg))) ->
      real_image base at_ m r0 -> sees ram (getMem mc0) r0 -> views m pm npm -> (forall a, sv m a = true -> pm a = r0 a) -> phase rs m mc0 mc pm npm 0 (Mem.support m)
  | ph_lib : mc = mc0 -> at_call rs mc0 -> phase rs m mc0 mc pm npm 0 (Mem.support m).

Record near (d: nat) (Bs: sup) (y: rv hold single) (t1: trace) (h: nhist asm hold single) : Prop := {
  ne_gets: gets t1 h; ne_dev: n_dev (nnow h) = rv_dev _ _ y; ne_bytes: bytes (rv_pm _ _ y);
  ne_cpu: exists rs m mc0, n_cpu (nnow h) = state rs m /\ match_states rs m mc0 /\ phase rs m mc0 (rv_cpu _ _ y) (rv_pm _ _ y) (n_pm (nnow h)) d Bs
}.

(** The program has ended. *)
Record over (y: rv hold single) (t1: trace) (h: nhist asm hold single) : Prop := {
  ov_gets: gets t1 h; ov_dev: n_dev (nnow h) = rv_dev _ _ y; ov_bytes: bytes (rv_pm _ _ y);
  ov_cpu: exists rs m, n_cpu (nnow h) = (nb, Asm.State rs m false) /\ rs PC = Vnullptr /\ L (getPc (rv_cpu _ _ y)) = Int64.zero /\ agree base at_ rs (rv_cpu _ _ y)
}.

(** Where nothing more is said: the program's run got to a state that the machine doesn't follow; or there is no room for a block; or a unit has an access to a saved register. *)
Definition touching (m: mem) (h: nhist asm hold single) : Prop :=
  (exists u kd w, is_unit designs u /\ n_dev (nnow h) u = existT _ kd w /\ ~ bus_clear (sv m) (snd w)) \/
  exists ch za zd, n_own (nnow h) = Some (ch, za, zd) /\ (ch = Mfloat32 \/ ch = Mfloat64 \/ exists i, 0 <= i < size_chunk ch /\ sv m ((za + i) mod M64) = true).
Definition nospace (h: nhist asm hold single) : Prop := exists a n, fst n = n_cpu (nnow h) /\ no_space base designs false asm lib p1 a n.
(** The machine and the units are where the run [h] is, and the run is at such a place. *)
Definition stop (y: rv hold single) (h: nhist asm hold single) : Prop := n_dev (nnow h) = rv_dev _ _ y /\
  ((exists rs m, n_cpu (nnow h) = state rs m /\ match_states rs m (rv_cpu _ _ y) /\ (~ supported rs m (rv_cpu _ _ y) \/ touching m h \/ nospace h)) \/ (exists t1, over y t1 h) /\ nospace h).

Definition blocks (h: nhist asm hold single) : sup := Mem.support (asm_mem (snd (n_cpu (nnow h)))).
(** The blocks after a step of the machine *)
Definition next_blocks (l: label) (y: rv hold single) (Bs: sup) : sup := match l with Clock _ => Bs | _ => bump (rv_cpu _ _ y) Bs end.

(** *** The abstract run catches up *)
Lemma mem_real m mm pm r : mem_ok base is_code at_ ram m mm pm -> sees ram mm r -> real_image base at_ m r.
Proof.
  intros MO SE. assert (SAME: forall b o, Mem.perm m b o Cur Readable -> r (base b + o) = pm (base b + o)).
  { intros b o P. assert (LV: live m b o) by (red; apply Mem.perm_cur_max; eapply Mem.perm_implies; [exact P | constructor]). pose proof (lay_range _ _ (mo_layout _ _ _ _ _ _ _ MO) _ _ LV) as G. pose proof (mo_ram _ _ _ _ _ _ _ MO _ _ LV) as RM.
    change UrsaCircuit.M64 with (2^64) in G. set (a := Zmod.of_Z (2^64) (base b + o)). assert (U: Zmod.unsigned a = base b + o) by (unfold a; rewrite Zmod.unsigned_of_Z; apply Z.mod_small; lia).
    destruct (SE a) as (x & G1 & E1); [rewrite U; exact RM|]. destruct (mo_sees _ _ _ _ _ _ _ MO a) as (x' & G2 & E2); [rewrite U; exact RM|]. rewrite U in E1, E2. congruence. }
  constructor.
  - intros b o x LB. rewrite SAME by (apply (Mem.loadbytes_range_perm _ _ _ _ _ LB); lia). exact (ri_byte _ _ _ _ (mo_image _ _ _ _ _ _ _ MO) _ _ _ LB).
  - intros b o q v LB. destruct (ri_saved _ _ _ _ (mo_image _ _ _ _ _ _ _ MO) _ _ _ _ LB) as (z & W & F). exists z. split; [exact W|]. rewrite <- F. apply flat_ext. intros i I.
    replace (base b + o + i) with (base b + (o + i)) by lia. apply SAME. apply (Mem.loadbytes_range_perm _ _ _ _ _ LB). lia.
Qed.

(** The memory behind the port, when the machine is at [mc] and the semantics has [m] *)
Definition meets (m: mem) (mc: mach) (pm npm: Z -> Z) : Prop := exists r0, real_image base at_ m r0 /\ sees ram (getMem mc) r0 /\ views m r0 npm /\ (at_access mc -> r0 = pm).
Lemma meets_exists rs m mc pm : match_states rs m mc -> synced mc pm -> exists npm, meets m mc pm npm /\ image base m npm /\ bytes npm.
Proof.
  intros MS [BP SY]. destruct (ms_mem _ _ _ _ _ _ _ _ MS) as (pr & MO). pose proof (layout_realizes _ _ (mo_layout _ _ _ _ _ _ _ MO)) as RL.
  assert (X: exists r0, bytes r0 /\ sees ram (getMem mc) r0 /\ (at_access mc -> r0 = pm)).
  { destruct (classic (at_access mc)) as [A|A]; [exists pm; auto|]. exists (fun a => pr a mod 256). split; [intros a; apply Z.mod_pos_bound; lia|]. split; [|contradiction].
    intros a HR. destruct (mo_sees _ _ _ _ _ _ _ MO a HR) as (b & G & E). exists b. split; [exact G|]. pose proof (coqutil.Byte.byte.unsigned_range b). rewrite <- E. symmetry. apply Z.mod_small. lia. }
  destruct X as (r0 & B0 & S0 & A0). pose proof (mem_real _ _ _ _ MO S0) as RI. destruct (view_exists base at_ m r0 B0 RL RI) as (v & BV & IM).
  exists (patch (sv m) v r0). split; [exists r0; split; [exact RI|]; split; [exact S0|]; split; [exists v; auto | exact A0]|]. split; [exact IM | apply patch_bytes; assumption].
Qed.

Lemma asm_steps s t s' : Smallstep.step (Smallstep.activate (Asm.semantics asm) se) (Smallstep.globalenv (Smallstep.activate (Asm.semantics asm) se)) s t s' -> Asm.step (fst s) ge (snd s) t (snd s') /\ fst s' = fst s.
Proof. destruct s as [n1 a1], s' as [n2 a2]. intros H. exact H. Qed.

(** Steps of the run, all of the CPU *)
Notation goes := (fun l h h' => net_run_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0) l h E0 h').
Notation goes' := (fun l t h h' => net_run_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0) l h t h').
Inductive cpus : nhist asm hold single -> nhist asm hold single -> Prop :=
  | cp_none h : cpus h h
  | cp_step l h h1 h2 : cpu_moves l -> goes l h h1 -> cpus h1 h2 -> cpus h h2.
Definition cpus1 h h' : Prop := exists l h1, cpu_moves l /\ goes l h h1 /\ cpus h1 h'.
Lemma cpu_label : cpu_moves Cpu. Proof. intros u E. discriminate E. Qed.

(** The step of the semantics that an instruction is *)
Lemma run_on t1 h rs m W npm o1 fb f o i rs1 m1 npm1 : gets t1 h -> nnow h = mkn (state rs m) W npm o1 -> rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i ->
  exec_instr nb ge f i rs m = Next rs1 m1 -> placed base m m1 -> image base m1 npm1 -> bytes npm1 -> exists h', (gets t1 h' /\ goes Cpu h h') /\ nnow h' = mkn (state rs1 m1) W npm1 o1.
Proof.
  intros G NH PCE FF FI X PL IM BY. eexists. split; [split|].
  - rewrite <- (E0_right t1). eapply (gets_next base designs asm lib p1 hold single pi0 _ _ Cpu E0 (mkn (state rs1 m1) W npm1 o1) G).
    + rewrite NH. apply n_prog; [|exact IM | exact BY]. split; [|reflexivity]. eapply exec_step_internal; eassumption.
    + unfold net_placed. rewrite NH. exact PL.
  - constructor; [rewrite NH; apply n_prog; [|exact IM | exact BY]; split; [|reflexivity]; eapply exec_step_internal; eassumption | unfold net_placed; rewrite NH; exact PL].
  - reflexivity.
Qed.

(** What the run can do at an instruction that is supported *)
Lemma run_can t1 h rs m W npm o1 fb f o i : gets t1 h -> nnow h = mkn (state rs m) W npm o1 -> rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i -> laid_instr is_code at_ prog nb ge f fb o i ->
  nospace h \/ exists rs1 m1 l, exec_instr nb ge f i rs m = Next' rs1 m1 l /\ placed base m m1.
Proof.
  intros G NH PCE FF FI LD. destruct (run_facts base designs asm lib p1 hold single CK src pi0 FIN _ _ G) as (FN & _).
  assert (NX: forall q, ~ Smallstep.at_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) q).
  { intros q AT. inversion AT as [rs0 m0 id sg FX]; subst. rewrite PCE in FX. cbn in FX. destruct (Ptrofs.eq_dec o Ptrofs.zero); [|discriminate FX]. change (Genv.find_funct_ptr ge fb = Some (External (EF_external id sg))) in FX. rewrite FF in FX. discriminate FX. }
  destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(j & r & _ & F)|[(t' & b' & S1 & PL)|[(rs2 & m2 & kk & bb & u & j & A & _)|[(q & u & j & v & kd & w & AT & _)|NS]]]].
  - intros q u j v AT. rewrite NH in AT. exfalso. exact (NX _ AT).
  - rewrite NH in F. cbn in F. inversion F.
  - rewrite NH in S1. unfold net_placed in PL. rewrite NH in PL. inversion S1; subst; try discriminate.
    + match goal with H: Smallstep.step _ _ _ _ _ |- _ => destruct (asm_steps _ _ _ H) as [ST FS] end. cbn [fst snd] in ST. cbn [UrsaBoardNet.n_cpu] in PL. inversion ST; subst.
      * assert (b = fb /\ ofs = o) as [-> ->] by (split; congruence). assert (f0 = f) as -> by congruence. assert (i0 = i) as -> by congruence. right. eexists _, _, _. split; [exact EXEC|].
        match goal with E: Asm.State ?r1 ?mm ?ll = snd s' |- _ => rewrite <- E in PL end. exact PL.
      * exfalso. assert (b = fb /\ ofs = o) as [-> ->] by (split; congruence). assert (f0 = f) as -> by congruence. rewrite INSTR in FI. injection FI as <-. cbn [laid_instr] in LD. destruct LD as (d & j0 & z & w0 & T & _). cbn in T. discriminate T.
      * exfalso. congruence.
    + exfalso. eapply NX; eassumption.
    + exfalso. match goal with A: asks _ _ _ _ _ _ _ _ _ |- _ => exact (NX _ (proj1 A)) end.
    + exfalso. eapply NX; eassumption.
  - exfalso. rewrite NH in A. exact (NX _ (proj1 A)).
  - exfalso. rewrite NH in AT. exact (NX _ AT).
  - left. exact NS.
Qed.

Lemma find_range : forall c k i, find_instr k c = Some i -> 0 <= k < Z.of_nat (length c).
Proof. induction c as [|i0 c IH]; intros k i F; cbn in F; [discriminate F|]. cbn [length]. rewrite Nat2Z.inj_succ. destruct (zeq k 0); [lia|]. pose proof (IH _ _ F). lia. Qed.

Lemma entry_pc rs m mc b : match_states rs m mc -> rs PC = Vptr b Ptrofs.zero -> L (getPc mc) = at_ b Ptrofs.zero.
Proof. intros MS E. destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (fb & o & E1 & P). rewrite E in E1. injection E1 as <- <-. exact P. Qed.

Lemma some_image rs m mc : match_states rs m mc -> exists p, bytes p /\ image base m p.
Proof.
  intros MS. destruct (ms_mem _ _ _ _ _ _ _ _ MS) as (pr & MO). destruct (UrsaTheorem.image_exists base m (layout_realizes _ _ (mo_layout _ _ _ _ _ _ _ MO))) as (p0 & I0). exists (fun a => p0 a mod 256). split; [intros a; apply Z.mod_pos_bound; lia|].
  intros b o mv LB. pose proof (I0 _ _ _ LB) as H. destruct mv as [|x|v q n]; cbn in H |- *; [exact I | rewrite H; apply Z.mod_small; apply Byte.unsigned_range | destruct H as [H|H]; [left; exact H | right; rewrite H, Z.mod_mod by lia; reflexivity]].
Qed.

(** The semantics is at an instruction; or the port's memory is what it has to be at an access. *)
Definition ready (rs: regset) (m: mem) (mc: mach) (pm npm: Z -> Z) : Prop := (exists fb o f, rs PC = Vptr fb o /\ Genv.find_funct_ptr ge fb = Some (Internal f)) \/ meets m mc pm npm.

Lemma last_word fb f o sg : Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some (Pj_r X1 sg) -> laid_word at_ prog fb o (D.IInstruction (D.Jalr 0 1 0)).
Proof. intros FF FI. destruct (LP _ _ _ _ FF FI) as (d & j & T & LW & _). cbn in T. injection T as <-. exact LW. Qed.
Lemma last_pc rs m mc fb f o sg : match_states rs m mc -> rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some (Pj_r X1 sg) -> prog (getPc mc) <> None.
Proof.
  intros MS PCE FF FI. destruct (last_word _ _ _ _ FF FI) as (w & z & LW & PZ & _). destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (b & o2 & E & P). rewrite PCE in E. injection E as <- <-.
  assert (w = getPc mc) by (apply L_inj; congruence). congruence.
Qed.

(** From a state of the run in which the machine is at the same place, to one from which the machine has a cycle to do, or that is an access *)
Lemma settle : forall n t1 h rs m W npm o1 mc pm, gets t1 h -> nnow h = mkn (state rs m) W npm o1 -> match_states rs m mc -> bytes pm -> ready rs m mc pm npm ->
  (forall fb f o, rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> (Z.to_nat (Z.of_nat (length (fn_code f)) - Ptrofs.unsigned o) <= n)%nat) ->
  exists h' d, gets t1 h' /\ cpus h h' /\ blocks h' = Mem.support m /\ (near d (Mem.support m) (mkrv hold single mc W pm) t1 h' \/ stop (mkrv hold single mc W pm) h').
Proof.
  induction n as [|n IH]; intros t1 h rs m W npm o1 mc pm G NH MS SY MT BD.
  all: destruct (classic (supported rs m mc)) as [SU|NS]; [|exists h, 0%nat; split; [exact G|]; split; [apply cp_none|]; split; [unfold blocks; rewrite NH; reflexivity | right; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | left; exact NS]]]].
  all: destruct SU as [(fb & f & o & i & PCE & FF & FI & FS & LIVE)|[(fb & f & o & sg & PCE & FF & FI & R1 & IS)|[(kk & b & fb & f & o & KK & AC & PCE & (xi & xs & EX) & IS & WD & R1 & A1 & FF & FI)|CL]]].
  (* the end *)
  2,6: exists h, 1%nat; split; [exact G|]; split; [apply cp_none|]; split; [unfold blocks; rewrite NH; reflexivity|]; left; constructor; [exact G | rewrite NH; reflexivity | exact SY |]; exists rs, m, mc; rewrite NH; split; [reflexivity|]; split; [exact MS|]; eapply ph_last; [reflexivity | exact PCE | exact FF | exact FI | exact R1 | exact IS | exact (last_pc _ _ _ _ _ _ _ MS PCE FF FI)].
  (* an access *)
  2,5: exists h, 0%nat; split; [exact G|]; split; [apply cp_none|]; split; [unfold blocks; rewrite NH; reflexivity|]; left; destruct MT as [(fbx & ox & fx & PX & FX)|(r0 & RI & S0 & VW & A0)]; [exfalso; rewrite PCE in PX; injection PX as <- <-; congruence|]; assert (AT: at_access mc) by (exists kk; pose proof (entry_pc _ _ _ _ MS PCE) as EP; destruct AC as [AC|AC]; [left | right]; exists b; auto);
    constructor; [exact G | rewrite NH; reflexivity | exact SY |]; exists rs, m, mc; rewrite NH; split; [reflexivity|]; split; [exact MS|]; cbn [rv_cpu rv_pm UrsaBoardNet.n_pm]; rewrite <- (A0 AT);
    apply ph_acc with (r0 := r0); [reflexivity | right; right; left; exists kk, b, fb, f, o; repeat (split; [eassumption || eauto|]); assumption | exact AT | eauto | exact RI | exact S0 | exact VW | reflexivity].
  (* a library function *)
  2,4: exists h, 0%nat; split; [exact G|]; split; [apply cp_none|]; split; [unfold blocks; rewrite NH; reflexivity|]; left; constructor; [exact G | rewrite NH; reflexivity | exact SY |]; exists rs, m, mc; rewrite NH; split; [reflexivity|]; split; [exact MS|]; (apply ph_lib; [reflexivity | exact CL]).
  (* an instruction *)
  all: pose proof (LP _ _ _ _ FF FI) as LD; destruct (run_can _ _ _ _ _ _ _ _ _ _ _ G NH PCE FF FI LD) as [ST|(rs1 & m1 & l & X & PL)]; [exists h, 0%nat; split; [exact G|]; split; [apply cp_none|]; split; [unfold blocks; rewrite NH; reflexivity|]; right; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]]|]; rewrite (LIVE _ _ _ X) in X;
    destruct (instr_count base is_code at_ DATA CODE4 ram prog nb ge f fb o i rs m rs1 m1 true mc MS PCE LD FS X) as (n1 & mc1 & C & MS1 & QT & QF & INN); destruct (quiet i) eqn:QI.
  2,4: exists h, (n1 - 0)%nat; split; [exact G|]; split; [apply cp_none|]; split; [unfold blocks; rewrite NH; reflexivity|]; left; constructor; [exact G | rewrite NH; reflexivity | exact SY |]; exists rs, m, mc; rewrite NH; split; [reflexivity|]; split; [exact MS|];
    replace (Mem.support m) with (blocks_in 0 i m) by (unfold blocks_in; destruct (is_alloc i); reflexivity); eapply ph_run with (k := 0%nat); try eassumption; [specialize (QF eq_refl); lia | reflexivity].
  (* that is none of the machine: the next one *)
  - exfalso. specialize (BD _ _ _ PCE FF). pose proof (find_range _ _ _ FI). lia.
  - rewrite (QT eq_refl) in C. cbn in C. subst mc1.
    assert (Q: m1 = m /\ rs1 PC = Vptr fb (Ptrofs.add o Ptrofs.one)).
    { destruct i; try discriminate QI; cbn [exec_instr] in X; injection X as <- <-; (split; [reflexivity|]); unfold nextinstr; rewrite Pregmap.gss; rewrite ?Pregmap.gso by discriminate; rewrite PCE; reflexivity. }
    destruct Q as [-> PC1]. destruct (some_image _ _ _ MS) as (npm1 & BY & IM). destruct (run_on _ _ _ _ _ _ _ _ _ _ _ _ _ npm1 G NH PCE FF FI X PL IM BY) as (h1 & (G1 & ST1) & NH1).
    destruct (IH t1 h1 rs1 m W npm1 o1 mc pm G1 NH1 MS1 SY ltac:(left; exists fb, (Ptrofs.add o Ptrofs.one), f; auto)) as (h2 & d & G2 & CP & SB & END); [|exists h2, d; split; [exact G2|]; split; [exact (cp_step _ _ _ _ cpu_label ST1 CP)|]; split; [exact SB | exact END]]. intros fb' f' o' E FF'. rewrite PC1 in E. injection E as <- <-. rewrite FF in FF'. injection FF' as <-. specialize (BD _ _ _ PCE FF). pose proof (find_range _ _ _ FI) as FR.
    unfold Ptrofs.add. change (Ptrofs.unsigned Ptrofs.one) with 1. destruct (zlt (Ptrofs.unsigned o + 1) Ptrofs.modulus); [rewrite Ptrofs.unsigned_repr_eq, Z.mod_small by (pose proof (Ptrofs.unsigned_range o); lia); lia|].
    pose proof (SHORT _ _ FF). lia.
Qed.

Lemma settled t1 h rs m W npm o1 mc pm : gets t1 h -> nnow h = mkn (state rs m) W npm o1 -> match_states rs m mc -> bytes pm -> ready rs m mc pm npm ->
  exists h' d, gets t1 h' /\ cpus h h' /\ blocks h' = Mem.support m /\ (near d (Mem.support m) (mkrv hold single mc W pm) t1 h' \/ stop (mkrv hold single mc W pm) h').
Proof.
  intros G NH MS SY MT. destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (fb & o & PCE & _).
  destruct (Genv.find_funct_ptr ge fb) as [[f|ef]|] eqn:FF.
  - apply (settle (Z.to_nat (Z.of_nat (length (fn_code f)) - Ptrofs.unsigned o)) t1 h rs m W npm o1 mc pm G NH MS SY MT). intros fb' f' o' E F'. rewrite PCE in E. injection E as <- <-. rewrite FF in F'. injection F' as <-. lia.
  - apply (settle 0 t1 h rs m W npm o1 mc pm G NH MS SY MT). intros fb' f' o' E F'. rewrite PCE in E. injection E as <- <-. congruence.
  - apply (settle 0 t1 h rs m W npm o1 mc pm G NH MS SY MT). intros fb' f' o' E F'. rewrite PCE in E. injection E as <- <-. congruence.
Qed.

(** *** A cycle of the machine *)
Lemma cycles_split k : forall n (a c mc: mach), (k < n)%nat -> cycles n a c -> cycles k a mc -> exists mc1, cyc prog mc mc1 /\ cycles (S k) a mc1 /\ cycles (n - S k) mc1 c.
Proof.
  induction k as [|k IH]; intros n a c mc LT C1 C2.
  - cbn in C2. subst mc. destruct n as [|n]; [lia|]. destruct C1 as (x & X & R). exists x. split; [exact X|]. split; [exists x; split; [exact X | reflexivity]|]. replace (S n - 1)%nat with n by lia. exact R.
  - destruct n as [|n]; [lia|]. destruct C1 as (x & X & R). destruct C2 as (y & Y & R2). assert (y = x) as -> by (destruct X as [X _], Y as [Y _]; congruence).
    destruct (IH n x c mc ltac:(lia) R R2) as (mc1 & Z1 & Z2 & Z3). exists mc1. split; [exact Z1|]. split; [exists x; split; [exact X | exact Z2] | exact Z3].
Qed.

(** The last instruction: the machine goes to address 0. *)
Lemma last_cycle rs m (mc: mach) fb o : match_states rs m mc -> rs PC = Vptr fb o -> laid_word at_ prog fb o (D.IInstruction (D.Jalr 0 1 0)) -> rs (IR X1) = Vnullptr ->
  exists mc', cyc prog mc mc' /\ L (getPc mc') = Int64.zero /\ agree base at_ rs mc'.
Proof.
  intros MS PCE (w & z & LW & PZ & ZB & DE & _) R1. destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (b & o2 & E & P). rewrite PCE in E. injection E as <- <-. assert (w = getPc mc) by (apply L_inj; congruence). subst w.
  destruct (one_cycle prog mc z _ (ms_code _ _ _ _ _ _ _ _ MS) PZ ZB DE) as (s2 & EQ & RUN).
  { intros q. eexists. unfold LeakageOfInstr.leakage_of_instr, LeakageOfInstr.instr_leakage, LeakageOfInstr.leakage_of_instr_I, Bind. cbn [OState_Monad]. change 1 with (code X1). rewrite ?get_reg. reflexivity. }
  pose proof (agree_eqv base at_ _ _ _ EQ (ms_regs _ _ _ _ _ _ _ _ MS)) as A2. pose proof (A2 X1) as H1. rewrite R1 in H1. cbn in H1.
  assert (AL: Zmod.unsigned (reg s2 (code X1)) mod 4 = 0) by (rewrite <- L_unsigned; change (code X1) with 1; rewrite H1; reflexivity).
  exists (ends (jump (reg s2 (code X1)) s2)). split.
  - apply RUN. cbn [Execute.execute ExecuteI.execute]. unfold Bind. cbn [OState_Monad]. change 1 with (code X1) at 1. rewrite get_reg. cbv beta iota.
    assert (GP: forall s0: mach, Machine.getPC (M := OState mach) s0 = (Some (getPc s0), s0)) by reflexivity. rewrite GP. cbv beta iota zeta. rewrite (even_target _ AL), (aligned _ AL). reflexivity.
  - split; [destruct s2; exact H1 | intros r; destruct s2; exact (A2 r)].
Qed.

(** The blocks after one more cycle of an instruction *)
Lemma bump_run rs m (mc0 mc mc1: mach) fb f o i rs1 m1 n k : match_states rs m mc0 -> rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> find_instr (Ptrofs.unsigned o) (fn_code f) = Some i -> quiet i = false ->
  (forall k' sk, (0 < k' < n)%nat -> cycles k' mc0 sk -> inner at_ fb o n k' sk) -> (k < n)%nat -> cycles k mc0 mc -> exec_instr nb ge f i rs m = Next rs1 m1 -> cycles n mc0 mc1 -> bump mc (blocks_in k i m) = blocks_in (S k) i m.
Proof.
  intros MS PCE FF FI QN INN LT C2 _ _.
  assert (P: L (getPc mc) = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat k)) /\ ((k = 0 \/ (0 < k < n) /\ (n <= 3))%nat) /\ (k <> 0%nat -> at_ fb (Ptrofs.add o Ptrofs.one) = Int64.add (at_ fb o) (Int64.repr (4 * Z.of_nat n)))).
  { destruct k as [|k].
    - cbn in C2. subst mc. destruct (ms_pc _ _ _ _ _ _ _ _ MS) as (fb' & o' & E & P). rewrite PCE in E. injection E as <- <-. split; [rewrite P; symmetry; apply Int64.add_zero|]. split; [auto | congruence].
    - destruct (INN (S k) mc ltac:(lia) C2) as (N1 & N2 & N3). split; [exact N2|]. split; [right; lia | intros _; exact N1]. }
  destruct P as (P & K & N).
  assert (W: forall sz, frame_at mc sz -> k = 0%nat /\ exists pos, i = Pallocframe sz pos).
  { intros sz (fb' & f' & o' & pos & FF' & FI' & P'). rewrite P in P'. destruct (FRAMES _ _ _ _ _ _ _ _ _ n k FF FI QN FF' FI' K N (eq_sym P')) as (K0 & -> & ->). split; [exact K0|]. rewrite FF in FF'. injection FF' as <-. rewrite FI in FI'. injection FI' as ->. eauto. }
  unfold blocks_in. destruct k as [|k].
  - destruct (is_alloc i) eqn:AI; cbn [andb Nat.ltb Nat.leb].
    + destruct i; try discriminate AI. apply bump_yes with (sz := sz). exists fb, f, o, pos. split; [exact FF|]. split; [exact FI|]. rewrite P. apply Int64.add_zero.
    + apply bump_no. intros sz F. destruct (W _ F) as (_ & pos & ->). discriminate AI.
  - change ((0 <? S k)%nat) with true. change ((0 <? S (S k))%nat) with true. apply bump_no. intros sz F. destruct (W _ F) as (K0 & _). discriminate K0.
Qed.
Lemma bump_access mc Bs : at_access mc -> bump mc Bs = Bs.
Proof.
  intros AT. apply bump_no. intros sz (fb & f & o & pos & FF & FI & P). pose proof (LP _ _ _ _ FF FI) as LD. cbn [laid_instr] in LD. destruct LD as (w & z1 & _ & _ & LW & PZ & _).
  assert (w = getPc mc) by (apply L_inj; congruence). subst w. rewrite (AWAY _ AT) in PZ. discriminate PZ.
Qed.
Lemma sees_support a o m m' : cpu_sees base a o m m' -> Mem.support m' = Mem.support m.
Proof. destruct o as [[[ch za] zd]|]; cbn [cpu_sees]; [|intros ->; reflexivity]. intros (bl & ofs & _ & _ & ST). exact (Mem.support_store _ _ _ _ _ _ ST). Qed.

(** At a library function *)
Lemma call_at rs m mc : match_states rs m mc -> at_call rs mc -> at_lib mc.
Proof. intros MS (id & b & n & sg & fb & f & o & FS & LI & PCE & _ & NA & _). split; [exists id, b, n, sg; split; [exact FS|]; split; [exact LI | exact (entry_pc _ _ _ _ MS PCE)] | exact NA]. Qed.
Lemma call_away rs mc : at_call rs mc -> ~ at_access mc.
Proof. intros (id & b & n & sg & fb & f & o & _ & _ & _ & _ & NA & _). exact NA. Qed.
(** and it is not at an access either *)
Lemma call_asks rs m mc : match_states rs m mc -> at_call rs mc -> ~ mmio_asm se (rs, m).
Proof.
  intros MS CL M. apply (call_away _ _ CL). inversion M as [k b r1 m1 FS P|k b r1 m1 FS P]; subst; exists k; [left | right]; exists b; (split; [exact FS | exact (entry_pc _ _ _ _ MS P)]).
Qed.
Lemma bump_lib mc Bs : at_lib mc -> bump mc Bs = Bs.
Proof.
  intros AT. apply bump_no. intros sz (fb & f & o & pos & FF & FI & P). pose proof (LP _ _ _ _ FF FI) as LD. cbn [laid_instr] in LD. destruct LD as (w & z1 & _ & _ & LW & PZ & _).
  assert (w = getPc mc) by (apply L_inj; congruence). subst w. rewrite (LAWAY _ AT) in PZ. discriminate PZ.
Qed.

Theorem follow_run d Bs y y' t1 h : near d Bs y t1 h -> rv_step designs lib p1 hold single at_ ram prog libc Cpu y E0 y' -> ~ at_access (rv_cpu _ _ y) -> ~ at_lib (rv_cpu _ _ y) ->
  exists h' d', gets t1 h' /\ ((h' = h /\ (0 < d' < d)%nat) \/ cpus1 h h') /\ (near d' (bump (rv_cpu _ _ y) Bs) y' t1 h' \/ over y' t1 h' \/ stop y' h' /\ blocks h' = bump (rv_cpu _ _ y) Bs).
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] ST NA NL. remember Cpu as l eqn:LL. destruct ST as [mc mc' W pm pm' _ _ _ RUN SY|mc mc' W pm pm' t AL _ _ _|mc W pm u kd w x w' pm' _ _ _ _ _ _ _|mc mc' W pm u kd w x w' pm' kk j AR _ _ _ _ _ _ _ _ _|mc mc' W pm u kd w x w' pm' kk j z AW _ _ _ _ _ _ _ _ _]; cbn [rv_cpu rv_dev rv_pm] in *;
    [| contradiction | discriminate LL | exfalso; apply NA; destruct AR as [AR _]; exists kk; left; exact AR | exfalso; apply NA; destruct AW as [AW _]; exists kk; right; exact AW].
  destruct PH as [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg -> PCE FF FI R1 IS _|r0 -> _ AT _ _| -> CL]; [| |contradiction | exfalso; apply NL; exact (call_at _ _ _ MS CL)].
  2: { (* the last one *)
    destruct (last_cycle _ _ _ _ _ MS PCE (last_word _ _ _ _ FF FI) R1) as (mc2 & [RUN2 _] & PZ & AG). rewrite RUN in RUN2. injection RUN2 as <-. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *. subst s1 W1.
    destruct (some_image _ _ _ MS) as (npm1 & BY & IM). exists (NThen asm hold single h Cpu E0 (mkn (nb, Asm.State (Pregmap.set PC (rs (IR X1)) rs) m false) W npm1 o1)), 0%nat.
    set (nx := mkn (nb, Asm.State (Pregmap.set PC (rs (IR X1)) rs) m false) W npm1 o1).
    assert (S0: net_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0 h) Cpu (nnow h) E0 nx).
    { rewrite NH. apply n_prog; [|exact IM | exact BY]. split; [|reflexivity]. eapply exec_step_internal; [exact PCE | exact FF | exact FI|]. cbn [exec_instr]. destruct (ireg_eq X1 X1) as [_|N]; [|congruence]. rewrite IS. reflexivity. }
    assert (P0: net_placed base asm hold single (nnow h) nx) by (unfold net_placed; rewrite NH; apply placed_refl).
    assert (G1: gets t1 (NThen asm hold single h Cpu E0 nx)) by (rewrite <- (E0_right t1); exact (gets_next base designs asm lib p1 hold single pi0 _ _ Cpu E0 _ G S0 P0)).
    assert (S1: goes Cpu h (NThen asm hold single h Cpu E0 nx)) by (constructor; assumption).
    split; [exact G1|]. split; [right; exists Cpu; eexists; split; [exact cpu_label|]; split; [exact S1 | apply cp_none]|]. right. left. constructor; [exact G1 | reflexivity | exact (proj1 SY)|]. eexists _, m. split; [reflexivity|]. split; [rewrite Pregmap.gss; exact R1|]. split; [exact PZ|]. apply agree_set; [exact AG | discriminate]. }
  destruct (cycles_split k n mc0 mc1 mc LT C1 C2) as (mc2 & [RUN2 _] & C3 & C4). rewrite RUN in RUN2. injection RUN2 as <-. rewrite (bump_run _ _ _ _ _ _ _ _ _ _ _ _ _ MS PCE FF FI QN INN LT C2 X C1).
  destruct (Nat.eq_dec (S k) n) as [E|NE].
  - (* the instruction is done *)
    replace (n - S k)%nat with 0%nat in C4 by lia. cbn in C4. subst mc1. destruct (meets_exists _ _ _ _ MS1 SY) as (npm & MT & IM & BY).
    destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *. subst s1 W1.
    destruct (run_on _ _ _ _ _ _ _ _ _ _ _ _ _ npm G NH PCE FF FI X PL IM BY) as (h1 & (G1 & ST1) & NH1). destruct (settled _ _ _ _ _ _ _ _ _ G1 NH1 MS1 (proj1 SY) (or_intror MT)) as (h2 & d2 & G2 & CP & SB & NT). assert (SB2: Mem.support m1 = blocks_in (S k) i m) by (rewrite (exec_support _ _ _ _ _ _ _ _ _ (LP _ _ _ _ FF FI) X); unfold blocks_in; change ((0 <? S k)%nat) with true; rewrite andb_true_r; reflexivity).
    rewrite SB2 in *. exists h2, d2. split; [exact G2|]. split; [right; exists Cpu, h1; split; [exact cpu_label | split; [exact ST1 | exact CP]]|]. destruct NT as [N|T]; auto.
  - exists h, (n - S k)%nat. split; [exact G|]. split; [left; split; [reflexivity | lia]|]. left. constructor; [exact G | exact DV | exact (proj1 SY) |]. exists rs, m, mc0. split; [exact NC|]. split; [exact MS|]. eapply ph_run with (k := S k); [exact PCE | exact FF | exact FI | exact X | exact PL | exact C1 | exact MS1 | lia | exact C3 | exact QN | exact INN].
Qed.

(** *** At an access *)
Lemma access_phase rs m mc0 mc pm npm d Bs : phase rs m mc0 mc pm npm d Bs -> at_access mc -> exists r0, mc = mc0 /\ supported rs m mc0 /\ (exists b id sg, rs PC = Vptr b Ptrofs.zero /\ Genv.find_funct_ptr ge b = Some (External (EF_external id sg))) /\
  real_image base at_ m r0 /\ sees ram (getMem mc0) r0 /\ views m pm npm /\ (forall a, sv m a = true -> pm a = r0 a).
Proof.
  intros [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg _ _ _ _ _ _ PR|r0 E SU _ EX RI S0 VW SM| -> CL] AT; [| exfalso; apply PR; exact (AWAY _ AT) | exists r0; auto 10 | exfalso; destruct CL as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & NA & _); exact (NA AT)].
  exfalso. destruct (cycles_split k n mc0 mc1 mc LT C1 C2) as (mc2 & [_ PR] & _). apply PR. exact (AWAY _ AT).
Qed.

Lemma access_none rs m mc0 mc pm npm d Bs : phase rs m mc0 mc pm npm d Bs -> at_access mc -> d = 0%nat /\ Bs = Mem.support m.
Proof.
  intros [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg _ _ _ _ _ _ PR|r0 E SU _ EX RI S0 VW SM| -> CL] AT; [| exfalso; apply PR; exact (AWAY _ AT) | auto | auto].
  exfalso. destruct (cycles_split k n mc0 mc1 mc LT C1 C2) as (mc2 & [_ PR] & _). apply PR. exact (AWAY _ AT).
Qed.

(** What the port's memory has at a saved register stays, if the bus has no access to it. *)
Lemma kept kd x w q r a : bus_clear q (snd w) -> q a = true -> snd (net_cycle hold kd (single kd) x w r) a = r a.
Proof.
  intros [_ C] QA. destruct w as [[u e] b]. unfold net_cycle. cbn [snd] in *. unfold bus_mem. destruct (_ && _); [|reflexivity]. destruct (sl_aw b) as [ad|]; [|reflexivity]. destruct (sl_w b) as [[d st]|]; [|reflexivity].
  unfold wr_word. destruct (zle ad a && zlt a (ad + 8) && Z.testbit st (a - ad)) eqn:E; [|reflexivity]. rewrite !andb_true_iff in E. destruct E as [[E1 E2] _]. destruct (zle ad a); [|discriminate]. destruct (zlt a (ad + 8)); [|discriminate].
  specialize (C ad eq_refl (a - ad) ltac:(lia)). replace (ad + (a - ad)) with a in C by lia. congruence.
Qed.

Lemma args_regs (w: bool) kk rs m : let sg := if w then mmio_write_sig kk else mmio_read_sig kk in kk = MK_i32 \/ kk = MK_i64 ->
  asm_args sg rs m = if w then rs (IR X10) :: rs (IR X11) :: rs (IR X12) :: nil else rs (IR X10) :: rs (IR X11) :: nil.
Proof. intros sg K. destruct w, K as [->| ->]; reflexivity. Qed.
Lemma holds_int rs mc r n : Instr.agree base at_ rs mc -> rs (IR r) = Vint n -> lo (L (reg mc (code r))) = n.
Proof. intros A E. pose proof (A r) as H. rewrite E in H. cbn [holds] in H. rewrite H. apply lo_sx. Qed.
Lemma at_only rs m q : Smallstep.at_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) q -> q = (rs, m).
Proof. intros AT. inversion AT; reflexivity. Qed.

(** The machine is at a read or a write as the semantics is. *)
Lemma is_asking t1 h rs m W npm o1 mc kk u j : gets t1 h -> nnow h = mkn (state rs m) W npm o1 -> match_states rs m mc -> supported rs m mc ->
  (exists b id sg, rs PC = Vptr b Ptrofs.zero /\ Genv.find_funct_ptr ge b = Some (External (EF_external id sg))) -> at_rd p1 at_ mc kk u j ->
  nospace h \/ exists b, asks asm p1 (state rs m) rs m kk b u j /\ is_unit designs u.
Proof.
  intros G NH MS SU (b & xi & xs & PCE & EX) ((b' & FS & EP) & U & J).
  destruct SU as [(fb & f & o & i & PCE2 & FF & _)|[(fb & f & o & i & PCE2 & FF & _)|[(k0 & b0 & fb & f & o & KK & AC & PCE2 & _)|CL]]]; [rewrite PCE in PCE2; injection PCE2 as <- <-; congruence | rewrite PCE in PCE2; injection PCE2 as <- <-; congruence| |exfalso; apply (call_away _ _ CL); exists kk; left; exists b'; auto].
  rewrite PCE in PCE2. injection PCE2 as <-. assert (b' = b) as -> by (apply (INJ kk k0); [left; exact FS | exact AC | rewrite <- EP; exact (entry_pc _ _ _ _ MS PCE)]).
  destruct (run_facts base designs asm lib p1 hold single CK src pi0 FIN _ _ G) as (FN & _).
  assert (AT: Smallstep.at_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) (rs, m)) by (apply (Asm.at_external_intro ge rs m xi xs); rewrite PCE; cbn; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact EX | congruence]).
  assert (KI: forall k2 r2 m2 bb u2 j2, asks asm p1 (state rs m) r2 m2 k2 bb u2 j2 -> k2 = kk /\ r2 = rs /\ m2 = m /\ bb = b /\ u2 = u /\ j2 = j).
  { intros k2 r2 m2 bb u2 j2 (AT2 & FS2 & PC2 & AR). pose proof (at_only _ _ _ AT2) as E. injection E as -> ->. rewrite PCE in PC2. injection PC2 as <-.
    assert (k2 = kk) as -> by (apply RINJ; exact (Genv.find_symbol_injective _ _ _ FS2 FS)). assert (KI: kk = MK_i32 \/ kk = MK_i64).
    { destruct AC as [AC|AC]; [|exfalso; exact (RW _ _ (Genv.find_symbol_injective _ _ _ FS AC))]. rewrite (RINJ _ _ (Genv.find_symbol_injective _ _ _ FS AC)). exact KK. }
    pose proof (args_regs false kk rs m KI) as AG. cbv zeta iota in AG. rewrite AG in AR. injection AR as A10 A11. pose proof (ms_regs _ _ _ _ _ _ _ _ MS) as AA.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. rewrite <- U, <- J. split; symmetry; [exact (holds_int _ _ X10 _ AA A10) | exact (holds_int _ _ X11 _ AA A11)]. }
  destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(i0 & r & _ & F)|[(t' & b1 & S1 & PL)|[(rs2 & m2 & k2 & bb & u2 & j2 & A & IU)|[(q & u2 & j2 & v & kd & w & AT2 & ACC & _)|NS]]]].
  - intros q u0 j0 v AT2 ACC. exfalso. rewrite NH in AT2. rewrite (at_only _ _ _ AT2) in ACC. inversion ACC as [|k2 bb r2 m2 u2 i2 v2 FS2 PC2 AR2]; subst. rewrite PCE in PC2. injection PC2 as <-. exact (RW _ _ (Genv.find_symbol_injective _ _ _ FS FS2)).
  - rewrite NH in F. inversion F.
  - pose proof (Asm.semantics_determinate asm se) as DT. rewrite NH in S1. inversion S1; subst.
    + exfalso. eapply (Smallstep.sd_at_external_nostep DT); [exact AT | eassumption].
    + exfalso. match goal with A2: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (at_only _ _ _ A2) in N; apply N; eapply mmio_asm_read; [exact FS | exact PCE] end.
    + right. match goal with A2: asks _ _ _ _ _ _ _ _ _, U2: is_unit _ _ |- _ => destruct (KI _ _ _ _ _ _ A2) as (-> & -> & -> & -> & -> & ->); exists b; split; [exact A2 | exact U2] end.
    + exfalso. match goal with A2: Smallstep.at_external _ _ ?q, F2: Genv.find_symbol _ (mmio_write_ident _) = Some ?bb, P2: _ PC = Vptr ?bb _ |- _ => pose proof (at_only _ _ _ A2) as E; injection E as -> ->; rewrite PCE in P2; injection P2 as <-; exact (RW _ _ (Genv.find_symbol_injective _ _ _ FS F2)) end.
  - right. rewrite NH in A. destruct (KI _ _ _ _ _ _ A) as (-> & -> & -> & -> & -> & ->). exists b. split; [exact A | exact IU].
  - exfalso. rewrite NH in AT2. rewrite (at_only _ _ _ AT2) in ACC. inversion ACC as [|k2 bb r2 m2 u3 i2 v2 FS2 PC2 AR2]; subst. rewrite PCE in PC2. injection PC2 as <-. exact (RW _ _ (Genv.find_symbol_injective _ _ _ FS FS2)).
  - left. exact NS.
Qed.

Lemma pm_bytes kd x w r : bytes r -> bytes (snd (net_cycle hold kd (single kd) x w r)).
Proof.
  intros BY. destruct w as [[u e] b]. unfold net_cycle. cbn [snd]. unfold bus_mem. destruct (_ && _); [|exact BY]. destruct (sl_aw b) as [a|]; [|exact BY]. destruct (sl_w b) as [[d st]|]; [|exact BY].
  intros z. unfold wr_word. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply BY].
Qed.

(** *** A cycle of a unit and its wrapper *)
Theorem follow_clock d Bs t1 h mc W pm u kd w x w' pm' : near d Bs (mkrv hold single mc W pm) t1 h ->
  is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle hold kd (single kd) x w pm = (w', pm') -> rv_wires p1 at_ mc u x -> s_awready hold kd (single kd) x w pm = false ->
  (s_rvalid hold kd (single kd) w' = true -> s_rvalid hold kd (single kd) w = true) ->
  exists h', gets t1 h' /\ (goes (Clock u) h h' /\ near d Bs (mkrv hold single mc (nupd W u (existT _ kd w')) pm') t1 h' \/ h' = h /\ at_access mc /\ stop (mkrv hold single mc W pm) h').
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] IU WU FB NCY WI AW RV. cbn [rv_cpu rv_dev rv_pm] in *. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm] in *. subst s1 W1.
  assert (BP': bytes pm') by (pose proof (pm_bytes kd x w pm BP) as X; rewrite NCY in X; exact X).
  (* it is enough to have the same cycle with the abstract memory *)
  assert (GO: forall pn1, net_cycle hold kd (single kd) x w pn0 = (w', pn1) -> s_awready hold kd (single kd) x w pn0 = false -> reads_if_asked asm p1 (state rs m) u x -> phase rs m mc0 mc pm' pn1 d Bs ->
    exists h', gets t1 h' /\ (goes (Clock u) h h' /\ near d Bs (mkrv hold single mc (nupd W u (existT _ kd w')) pm') t1 h' \/ h' = h /\ at_access mc /\ stop (mkrv hold single mc W pm) h')).
  { intros pn1 NC1 AW1 RIA PH1. eexists. split; [rewrite <- (E0_right t1); eapply (gets_next base designs asm lib p1 hold single pi0 _ _ (Clock u) E0 _ G)|].
    - rewrite NH. eapply n_cycle; [exact IU | exact WU | exact FB | exact NC1 | exact RIA | exact AW1 | exact RV].
    - unfold net_placed. rewrite NH. apply placed_refl.
    - left. split; [constructor; [rewrite NH; eapply n_cycle; [exact IU | exact WU | exact FB | exact NC1 | exact RIA | exact AW1 | exact RV] | unfold net_placed; rewrite NH; apply placed_refl]|]. constructor; [| reflexivity | exact BP' |].
      + rewrite <- (E0_right t1). eapply (gets_next base designs asm lib p1 hold single pi0 _ _ (Clock u) E0 _ G); [rewrite NH; eapply n_cycle; [exact IU | exact WU | exact FB | exact NC1 | exact RIA | exact AW1 | exact RV] | unfold net_placed; rewrite NH; apply placed_refl].
      + exists rs, m, mc0. split; [reflexivity|]. split; [exact MS | exact PH1]. }
  destruct (classic (at_access mc)) as [AT|NA].
  - destruct (access_none _ _ _ _ _ _ _ _ PH AT) as [-> ->]. destruct (access_phase _ _ _ _ _ _ _ _ PH AT) as (r0 & -> & SU & EX & RI & S0 & (v & BV & E) & SM).
    destruct (classic (touching m h)) as [TO|NT]; [exists h; split; [exact G | right; split; [reflexivity|]; split; [exact AT|]; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]]]|].
    assert (CL: bus_clear (sv m) (snd w)) by (apply NNPP; intros N; apply NT; left; exists u, kd, w; rewrite NH; auto).
    destruct (cycle_patch hold kd (single kd) x w (sv m) v pm CL) as [CP AP]. rewrite NCY in CP. cbn [fst snd] in CP. rewrite E in *. rewrite AW in AP.
    assert (Q: reads_if_asked asm p1 (state rs m) u x \/ nospace h).
    { destruct (x_arvalid x) eqn:AV; [|left; intros X; congruence]. destruct (WI AV) as (kk & j & AR & WJ & XJ). destruct (is_asking _ _ _ _ _ _ _ _ _ _ _ G NH MS SU EX AR) as [ST|(b & A & _)]; [right; exact ST|].
      left. intros _. exists rs, m, kk, b, j. auto. }
    destruct Q as [RIA|ST]; [|exists h; split; [exact G | right; split; [reflexivity|]; split; [exact AT|]; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]]]]. apply (GO _ CP AP RIA). apply ph_acc with (r0 := r0); [reflexivity | exact SU | exact AT | exact EX | exact RI | exact S0 | exists v; auto |].
    intros a SA. rewrite <- (SM a SA). pose proof (kept kd x w (sv m) pm a CL SA) as KP. rewrite NCY in KP. exact KP.
  - (* the machine runs: no unit has anything to do *)
    assert (NAR: x_arvalid x = false) by (destruct (x_arvalid x) eqn:AV; [exfalso; apply NA; destruct (WI AV) as (kk & j & [AR _] & _); exists kk; left; exact AR | reflexivity]).
    assert (PHQ: (exists fb f o, rs PC = Vptr fb o /\ Genv.find_funct_ptr ge fb = Some (Internal f)) \/ at_call rs mc0) by (destruct PH as [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg _ PCE FF _ _ _ _|r0 -> _ AT _ _| -> CL]; [left; eauto | left; eauto | contradiction | right; exact CL]).
    assert (IDLE: snd w = mkslave None None None).
    { destruct (at_rest base designs asm lib p1 hold single CK src pi0 FIN _ _ u kd w G IU ltac:(rewrite NH; exact WU)) as [(r2 & m2 & kk & bb & j & A)|E]; [|exact E].
      exfalso. rewrite NH in A. destruct PHQ as [(fb & f & o & PCE & FF)|CL]; [|destruct A as (A1 & A2 & A3 & _); pose proof (at_only _ _ _ A1) as E; injection E as -> ->; apply (call_asks _ _ _ MS CL); eapply mmio_asm_read; eassumption].
      destruct A as (A1 & _). inversion A1 as [r3 m3 id sg FX]; subst. rewrite PCE in FX. cbn in FX. destruct (Ptrofs.eq_dec o Ptrofs.zero); [|discriminate FX].
      change (Genv.find_funct_ptr ge fb = Some (External (EF_external id sg))) in FX. rewrite FF in FX. discriminate FX. }
    destruct (cycle_apart hold single kd x w pn0 pm IDLE) as [C3 C4]. rewrite NCY in C3. cbn [fst] in C3. rewrite AW in C4. apply (GO _ C3 C4); [intros X2; congruence|].
    destruct PH as [fb1 f1 o3 i rs1 m1 n k mc1 PCE1 FF1 FI X PL C1 MS1 LT C2 QN INN|fb1 f1 o3 sg E1 PCE1 FF1 FI R1 IS PR|r0 -> _ AT _ _| E1 CL]; [| | contradiction | apply ph_lib; [exact E1 | exact CL]].
    + eapply ph_run with (k := k); [exact PCE1 | exact FF1 | exact FI | exact X | exact PL | exact C1 | exact MS1 | exact LT | exact C2 | exact QN | exact INN].
    + eapply ph_last; [exact E1 | exact PCE1 | exact FF1 | exact FI | exact R1 | exact IS | exact PR].
Qed.

(** *** An answer *)
Lemma after_state rs m r m' s' : Smallstep.after_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) (r, m') s' -> exists l, s' = (nb, Asm.State r m' l) /\ inner_sp nb (r (IR X2)) = Some l.
Proof. destruct s' as [n2 a2]. intros [A E]. subst n2. inversion A; subst. eauto. Qed.

Lemma shape_mem m m' (mm: mach) r : mem_ok base is_code at_ ram m (getMem mm) r -> UrsaReadings.shaped m m' -> layout base m' -> forall (mm': mach) r', sees ram (getMem mm') r' -> real_image base at_ m' r' -> mem_ok base is_code at_ ram m' (getMem mm') r'.
Proof.
  intros MO SH LA mm' r' SE RI. destruct SH as [_ PM]. constructor; [exact SE | exact RI | exact LA | |].
  - intros b o LV. apply (mo_ram _ _ _ _ _ _ _ MO). unfold live in *. apply PM. exact LV.
  - intros b o C P. apply (mo_code _ _ _ _ _ _ _ MO b o C). apply PM. exact P.
Qed.

Lemma asks_one rs m r1 m1 k1 b1 u1 j1 r2 m2 k2 b2 u2 j2 : k1 = MK_i32 \/ k1 = MK_i64 -> asks asm p1 (state rs m) r1 m1 k1 b1 u1 j1 -> asks asm p1 (state rs m) r2 m2 k2 b2 u2 j2 -> r1 = rs /\ m1 = m /\ r2 = rs /\ m2 = m /\ k2 = k1 /\ b2 = b1 /\ u2 = u1 /\ j2 = j1.
Proof.
  intros KI (A1 & F1 & P1 & R1) (A2 & F2 & P2 & R2). pose proof (at_only _ _ _ A1) as E1. pose proof (at_only _ _ _ A2) as E2. injection E1 as -> ->. injection E2 as -> ->. rewrite P1 in P2. injection P2 as <-.
  assert (k2 = k1) as -> by (apply RINJ; exact (Genv.find_symbol_injective _ _ _ F2 F1)). rewrite R1 in R2. injection R2 as <- <-. auto 10.
Qed.

(** The step of the run in which an answer comes: what the CPU sees of the memory is what the unit's last store did *)
Lemma answer_step a0 rs m W pn o1 u j z s' W' pn' b kk : asks asm p1 (state rs m) rs m kk b u j ->
  net_step base designs asm lib p1 hold single a0 (read_label u j z) (mkn (state rs m) W pn o1) E0 (mkn s' W' pn' None) -> exists m' r l, cpu_sees base a0 o1 m m' /\ s' = (nb, Asm.State r m' l).
Proof.
  intros A S1. pose proof (Asm.semantics_determinate asm se) as DT. pose proof (proj1 A) as AT. inversion S1; subst.
  - exfalso. eapply (Smallstep.sd_at_external_nostep DT); [exact AT | eassumption].
  - exfalso. match goal with A2: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (at_only _ _ _ A2) in N; apply N; eapply mmio_asm_read; [exact (proj1 (proj2 A)) | exact (proj1 (proj2 (proj2 A)))] end.
  - exfalso. match goal with H: Clock _ = read_label _ _ _ |- _ => unfold read_label in H; destruct (_ && _); discriminate H end.
  - match goal with A2: asks _ _ _ ?r ?mm _ _ _ _, C: cpu_sees _ _ _ ?mm ?m', AF: Smallstep.after_external _ _ _ _ |- _ => pose proof (at_only _ _ _ (proj1 A2)) as E; injection E as -> ->; destruct (after_state _ _ _ _ _ AF) as (l & -> & _); eexists _, _, _; split; [exact C | reflexivity] end.
  - exfalso. match goal with A2: Smallstep.at_external _ _ ?q, F2: Genv.find_symbol _ (mmio_write_ident _) = Some ?bb, P2: _ PC = Vptr ?bb _ |- _ => pose proof (at_only _ _ _ A2) as E; injection E as -> ->; destruct A as (_ & FS & PC2 & _); rewrite PC2 in P2; injection P2 as <-; exact (RW _ _ (Genv.find_symbol_injective _ _ _ FS F2)) end.
Qed.

Theorem follow_answer d Bs t1 h mc W pm u kd w x w' pm' kk j mc' : near d Bs (mkrv hold single mc W pm) t1 h ->
  at_rd p1 at_ mc kk u j -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle hold kd (single kd) x w pm = (w', pm') -> s_awready hold kd (single kd) x w pm = false ->
  s_rvalid hold kd (single kd) w = false -> s_rvalid hold kd (single kd) w' = true -> back_read ram prog mc kk (s_rdata hold kd (single kd) w') pm' mc' ->
  exists h' d', gets t1 h' /\ (cpus1 h h' /\ near d' Bs (mkrv hold single mc' (nupd W u (existT _ kd w')) pm') t1 h' \/ h' = h /\ stop (mkrv hold single mc W pm) h' \/ stop (mkrv hold single mc' (nupd W u (existT _ kd w')) pm') h' /\ blocks h' = Bs).
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] AR IU WU FB NCY AW R0 R1 (BK & SE' & RES & REST). cbn [rv_cpu rv_dev rv_pm] in *. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm] in *. subst s1 W1.
  assert (BP': bytes pm') by (pose proof (pm_bytes kd x w pm BP) as X; rewrite NCY in X; exact X).
  assert (AT: at_access mc) by (exists kk; left; exact (proj1 AR)).
  destruct (access_none _ _ _ _ _ _ _ _ PH AT) as [-> ->]. destruct (access_phase _ _ _ _ _ _ _ _ PH AT) as (r0 & -> & SU & EX & RI & S0 & (v & BV & E) & SM).
  destruct (classic (touching m h)) as [TO|NT]; [exists h, 0%nat; split; [exact G | right; left; split; [reflexivity|]; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]]]|].
  assert (CL: bus_clear (sv m) (snd w)) by (apply NNPP; intros N; apply NT; left; exists u, kd, w; rewrite NH; auto).
  destruct (cycle_patch hold kd (single kd) x w (sv m) v pm CL) as [CP AP]. rewrite NCY in CP. cbn [fst snd] in CP. rewrite AW in AP. rewrite <- E in CP, AP.
  destruct (is_asking _ _ _ _ _ _ _ _ _ _ _ G NH MS SU EX AR) as [ST|(b & A & _)]; [exists h, 0%nat; split; [exact G | right; left; split; [reflexivity|]; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]]]|].
  destruct (answer_good base designs asm lib p1 hold single CK src pi0 FIN _ _ u kd x w w' _ G IU ltac:(rewrite NH; exact WU) FB ltac:(rewrite NH; exact CP) ltac:(rewrite NH; exact AP) R0 R1) as (rs2 & m2 & k2 & b2 & j2 & a & m' & s' & A2 & S1 & PL & BU & LA & IM & BY' & RZ & AF).
  cbv zeta in S1, PL. rewrite NH in A2, S1, PL, AF. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *.
  assert (KI: kk = MK_i32 \/ kk = MK_i64) by (destruct kk; cbn in RES; auto; contradiction).
  destruct (asks_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ KI A A2) as (_ & _ & -> & -> & -> & -> & _ & ->).
  destruct (answer_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ A S1) as (m3 & r3 & l3 & CS & ES). destruct (after_state _ _ _ _ _ AF) as (l & ES2 & IS2). rewrite ES in ES2. injection ES2 as -> -> ->.
  pose proof (ms_mem _ _ _ _ _ _ _ _ MS) as (pr & MO). pose proof (layout_realizes _ _ (mo_layout _ _ _ _ _ _ _ MO)) as RL.
  assert (RI': real_image base at_ m' pm').
  { apply (unit_store CALC base at_ m m' _ o1 r0 pm' v RL (layout_realizes _ _ LA) RI CS IM).
    - intros x0 SX. rewrite <- (SM x0 SX). pose proof (kept kd x w (sv m) pm x0 CL SX) as KP. rewrite NCY in KP. exact KP.
    - intros ch za zd O. assert (NO: ~ (ch = Mfloat32 \/ ch = Mfloat64 \/ exists i, 0 <= i < size_chunk ch /\ sv m ((za + i) mod M64) = true)) by (intros X; apply NT; right; exists ch, za, zd; rewrite NH; auto).
      split; [tauto|]. split; [tauto|]. intros i I. destruct (sv m ((za + i) mod M64)) eqn:SX; [exfalso; apply NO; right; right; exists i; auto | reflexivity]. }
  destruct SU as [(fb & f & o & i & PCE2 & FF & _)|[(fb & f & o & i & PCE2 & FF & _)|[(k0 & b0 & fb & f & o & KK & AC & PCE2 & EXX & IS & WD & RR & A1 & FF & FI)|CAL]]].
  4: destruct (call_away _ _ CAL AT).
  1-2: exfalso; destruct EX as (bx & xi & xs & PCX & EX); rewrite PCX in PCE2; injection PCE2 as <- <-; congruence.
  set (z := s_rdata hold kd (single kd) w') in *. set (val := decode base kk a z) in *.
  assert (RET: forall q, asm_ret (mmio_read_sig kk) val rs q = Pregmap.set PC (rs (IR X1)) (Pregmap.set (IR X10) val (undef_caller_save_regs rs)) q) by (destruct KI as [->| ->]; reflexivity).
  assert (L1: l = true) by (rewrite RET in IS2; rewrite !Pregmap.gso in IS2 by discriminate; rewrite undef_ireg in IS2; cbn [keeps] in IS2; congruence). subst l.
  assert (HV: Instr.holds base at_ val (reg mc' 10)).
  { unfold val. destruct KI as [->| ->]; cbn [decode result] in *; [exact RES|]. destruct a as [ba|]; cbn [UrsaDecode.word holds]; [right; split; [exact CALC|] | exact RES].
    rewrite RES. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with Int64.modulus. apply Int64.eqm_samerepr. apply Int64.eqm_trans with (base ba + (z - base ba)); [replace (base ba + (z - base ba)) with z by lia; apply Int64.eqm_refl|].
    apply Int64.eqm_add; [apply Int64.eqm_refl | apply Zbits.eqmod_mod; reflexivity]. }
  destruct (by_unit_shaped base _ _ BU) as [SP1 SP2].
  assert (MS': match_states (asm_ret (mmio_read_sig kk) val rs) m' mc').
  { constructor.
    - intros r. rewrite RET. rewrite Pregmap.gso by discriminate. destruct (ireg_eq r X10) as [->|N]; [rewrite Pregmap.gss; exact HV|]. rewrite Pregmap.gso by congruence. rewrite undef_ireg. destruct (keeps r) eqn:KE; [|exact I]. rewrite (REST r KE). exact (ms_regs _ _ _ _ _ _ _ _ MS r).
    - exists pm'. exact (shape_mem _ _ _ _ MO (conj SP1 SP2) LA _ _ SE' RI').
    - exact (bk_code _ _ _ BK (ms_code _ _ _ _ _ _ _ _ MS)).
    - intros ad zz P. destruct (ms_apart _ _ _ _ _ _ _ _ MS ad zz P) as [BB NU]. split; [exact BB|]. intros i I (b1 & o2 & LV & C & E1). apply (NU i I). exists b1, o2. split; [apply SP2; exact LV | auto].
    - exists fb, o. split; [rewrite RET; rewrite Pregmap.gss; exact RR | rewrite (bk_pc _ _ _ BK); exact A1].
    - exact (bk_next _ _ _ BK). }
  pose proof (gets_next base designs asm lib p1 hold single pi0 _ _ _ _ _ G ltac:(rewrite NH; exact S1) ltac:(rewrite NH; exact PL)) as G1. rewrite E0_right in G1. rewrite ES in G1.
  destruct (settled _ _ _ _ _ _ _ _ _ G1 eq_refl MS' BP' ltac:(left; exists fb, o, f; split; [rewrite RET; rewrite Pregmap.gss; exact RR | exact FF])) as (h2 & d2 & G2 & CPS & SB & NTT). rewrite (sees_support _ _ _ _ CS) in *. exists h2, d2. split; [exact G2|]. destruct NTT as [N|T]; [|auto]. left. split; [|exact N]. exists (read_label u j (s_rdata hold kd (single kd) w')); eexists; split; [unfold read_label; destruct (_ && _); intros v9 E9; discriminate E9|]. split; [|exact CPS]. rewrite <- ES. constructor; [rewrite NH; exact S1 | rewrite NH; exact PL].
Qed.

(** *** A write *)
Theorem follow_write d Bs t1 h mc W pm u kd w x w' pm' kk j z mc' : near d Bs (mkrv hold single mc W pm) t1 h ->
  at_wr p1 at_ mc kk u j z -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle hold kd (single kd) x w pm = (w', pm') -> x_awidx x = Int.unsigned j -> x_wdata x = z -> x_arvalid x = false -> s_awready hold kd (single kd) x w pm = true ->
  back_write prog mc mc' -> exists h' d', gets t1 h' /\ (cpus1 h h' /\ near d' Bs (mkrv hold single mc' (nupd W u (existT _ kd w')) pm') t1 h' \/ h' = h /\ stop (mkrv hold single mc W pm) h' \/ stop (mkrv hold single mc' (nupd W u (existT _ kd w')) pm') h' /\ blocks h' = Bs).
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] ((b' & FS & EP) & U & J & ZE) IU WU FB NCY XI XD XA AW (BK & ME & REST). cbn [rv_cpu rv_dev rv_pm] in *. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm] in *. subst s1 W1.
  assert (BP': bytes pm') by (pose proof (pm_bytes kd x w pm BP) as X; rewrite NCY in X; exact X).
  assert (AT: at_access mc) by (exists kk; right; exists b'; auto).
  destruct (access_none _ _ _ _ _ _ _ _ PH AT) as [-> ->]. destruct (access_phase _ _ _ _ _ _ _ _ PH AT) as (r0 & -> & SU & (bx & xi & xs & PCE & EX) & RI & S0 & (v & BV & E) & SM). rename mc0 into mc.
  destruct (classic (touching m h)) as [TO|NT]; [exists h, 0%nat; split; [exact G | right; left; split; [reflexivity|]; split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]]]|].
  assert (CL: bus_clear (sv m) (snd w)) by (apply NNPP; intros N; apply NT; left; exists u, kd, w; rewrite NH; auto).
  destruct (cycle_patch hold kd (single kd) x w (sv m) v pm CL) as [CP AP]. rewrite NCY in CP. cbn [fst snd] in CP. rewrite AW in AP. rewrite <- E in CP, AP.
  destruct SU as [(fb & f & o & i & PCE2 & FF & _)|[(fb & f & o & i & PCE2 & FF & _)|[(k0 & b0 & fb & f & o & KK & AC & PCE2 & EXX & IS & WD & RR & A1 & FF & FI)|CAL]]]; [exfalso; rewrite PCE in PCE2; injection PCE2 as <- <-; congruence | exfalso; rewrite PCE in PCE2; injection PCE2 as <- <-; congruence| |destruct (call_away _ _ CAL AT)].
  rewrite PCE in PCE2. injection PCE2 as <-. assert (b' = bx) as -> by (apply (INJ kk k0); [right; exact FS | exact AC | rewrite <- EP; exact (entry_pc _ _ _ _ MS PCE)]).
  assert (k0 = kk) as ->. { destruct AC as [AC|AC]; [exfalso; exact (RW _ _ (Genv.find_symbol_injective _ _ _ AC FS)) | exact (WINJ _ _ (Genv.find_symbol_injective _ _ _ AC FS))]. }
  specialize (WD FS). assert (ZW: z = wdata kk mc) by (rewrite ZE; reflexivity). rewrite <- ZW in WD.
  assert (AT1: Smallstep.at_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) (rs, m)) by (apply (Asm.at_external_intro ge rs m xi xs); rewrite PCE; cbn; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact EX | congruence]).
  pose proof (args_regs true kk rs m KK) as AG. cbv zeta iota in AG. pose proof (ms_regs _ _ _ _ _ _ _ _ MS) as AA.
  assert (WIN: window (Int.unsigned j)) by (rewrite <- XI; exact (proj1 FB)).
  (* the arguments that a write of the semantics has *)
  assert (AS: forall u2 j2 v2, asm_args (mmio_write_sig kk) rs m = Vint u2 :: Vint j2 :: v2 :: nil -> u2 = u /\ j2 = j /\ v2 = rs (IR X12)).
  { intros u2 j2 v2 AR. rewrite AG in AR. injection AR as A10 A11 A12. split; [rewrite <- U; symmetry; exact (holds_int _ _ X10 _ AA A10)|]. split; [rewrite <- J; symmetry; exact (holds_int _ _ X11 _ AA A11) | congruence]. }
  assert (GO: forall v2 l, asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v2 :: nil -> v2 = rs (IR X12) -> Smallstep.after_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) (asm_ret (mmio_write_sig kk) Vundef rs, m) (nb, Asm.State (asm_ret (mmio_write_sig kk) Vundef rs) m l) ->
    exists h' d', gets t1 h' /\ (cpus1 h h' /\ near d' (Mem.support m) (mkrv hold single mc' (nupd W u (existT _ kd w')) pm') t1 h' \/ h' = h /\ stop (mkrv hold single mc W pm) h' \/ stop (mkrv hold single mc' (nupd W u (existT _ kd w')) pm') h' /\ blocks h' = Mem.support m)).
  { intros v2 l AR V2 AF. destruct (after_state _ _ _ _ _ AF) as (l' & ES & IS2). injection ES as <-.
    assert (RET: forall q, asm_ret (mmio_write_sig kk) Vundef rs q = Pregmap.set PC (rs (IR X1)) (Pregmap.set (IR X10) Vundef (undef_caller_save_regs rs)) q) by (destruct KK as [->| ->]; reflexivity).
    assert (L1: l = true) by (rewrite RET in IS2; rewrite !Pregmap.gso in IS2 by discriminate; rewrite undef_ireg in IS2; cbn [keeps] in IS2; congruence). subst l.
    assert (BYN: bytes (patch (sv m) v pm')) by (apply patch_bytes; assumption).
    pose proof (ms_mem _ _ _ _ _ _ _ _ MS) as (pr & MO). pose proof (layout_realizes _ _ (mo_layout _ _ _ _ _ _ _ MO)) as RL.
    set (nx := mkn (state (asm_ret (mmio_write_sig kk) Vundef rs) m) (nupd W u (existT _ kd w')) (patch (sv m) v pm') o1).
    assert (S1: net_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0 h) Cpu (mkn (state rs m) W pn0 o1) E0 nx).
    { eapply n_write; [exact AT1 | exact FS | exact PCE | exact AR | exact IU | exact WU | exact FB | exact CP | exact XI | rewrite XD, V2; exact WD | exact XA | exact AP | exact AF]. }
    pose proof (gets_next base designs asm lib p1 hold single pi0 _ _ _ _ nx G ltac:(rewrite NH; exact S1) ltac:(unfold net_placed; rewrite NH; apply placed_refl)) as G1. rewrite E0_right in G1.
    assert (MS': match_states (asm_ret (mmio_write_sig kk) Vundef rs) m mc').
    { constructor.
      - intros r. rewrite RET. rewrite Pregmap.gso by discriminate. destruct (ireg_eq r X10) as [->|N]; [rewrite Pregmap.gss; exact I|]. rewrite Pregmap.gso by congruence. rewrite undef_ireg. destruct (keeps r) eqn:KE; [|exact I]. rewrite (REST r KE). exact (AA r).
      - exists pr. rewrite ME. exact MO.
      - exact (bk_code _ _ _ BK (ms_code _ _ _ _ _ _ _ _ MS)).
      - exact (ms_apart _ _ _ _ _ _ _ _ MS).
      - exists fb, o. split; [rewrite RET; rewrite Pregmap.gss; exact RR | rewrite (bk_pc _ _ _ BK); exact A1].
      - exact (bk_next _ _ _ BK). }
    destruct (settled _ _ _ _ _ _ _ _ _ G1 eq_refl MS' BP' ltac:(left; exists fb, o, f; split; [rewrite RET; rewrite Pregmap.gss; exact RR | exact FF])) as (h2 & d2 & G2 & CPS & SB & NTT). exists h2, d2. split; [exact G2|]. destruct NTT as [N|T]; [|auto]. left. split; [|exact N]. exists Cpu; eexists; split; [exact cpu_label|]. split; [|exact CPS]. constructor; [rewrite NH; exact S1 | unfold net_placed; rewrite NH; apply placed_refl]. }
  destruct (run_facts base designs asm lib p1 hold single CK src pi0 FIN _ _ G) as (FN & _ & wh & n & NR & _). pose proof (Asm.semantics_determinate asm se) as DT.
  destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(i0 & r & _ & F)|[(t' & b1 & S1 & PL)|[(rs2 & m2 & k2 & bb & u2 & j2 & A & IU2)|[(q & u2 & j2 & v2 & kd2 & w2 & AT2 & ACC & _ & WU2 & BV2)|NS]]]].
  - intros q u0 j0 v0 AT2 ACC. rewrite NH in AT2. rewrite (at_only _ _ _ AT2) in ACC. inversion ACC as [|k2 bb r2 m2 u2 i2 v2 FS2 PC2 AR2]; subst. rewrite PCE in PC2. injection PC2 as <-.
    assert (k2 = kk) as -> by (exact (WINJ _ _ (Genv.find_symbol_injective _ _ _ FS2 FS))). destruct (AS _ _ _ AR2) as (_ & -> & _). exact WIN.
  - rewrite NH in F. inversion F.
  - rewrite NH in S1. inversion S1; subst.
    + exfalso. eapply (Smallstep.sd_at_external_nostep DT); [exact AT1 | eassumption].
    + exfalso. match goal with A2: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (at_only _ _ _ A2) in N; apply N; eapply mmio_asm_write; [exact FS | exact PCE] end.
    + exfalso. match goal with A2: asks _ _ _ _ _ _ _ _ _ |- _ => destruct A2 as (AX & FX & PX & _); pose proof (at_only _ _ _ AX) as E2; injection E2 as -> ->; rewrite PCE in PX; injection PX as <-; exact (RW _ _ (Genv.find_symbol_injective _ _ _ FX FS)) end.
    + match goal with A2: Smallstep.at_external _ _ (?r2, ?mm2), F2: Genv.find_symbol _ (mmio_write_ident ?k2) = Some ?bb, P2: ?r2 PC = Vptr ?bb _, A3: asm_args _ ?r2 ?mm2 = _, AF: Smallstep.after_external _ _ _ _ |- _ =>
        pose proof (at_only _ _ _ A2) as E2; injection E2 as -> ->; rewrite PCE in P2; injection P2 as <-; assert (k2 = kk) as -> by (exact (WINJ _ _ (Genv.find_symbol_injective _ _ _ F2 FS))); destruct (after_state _ _ _ _ _ AF) as (l & -> & _); destruct (AS _ _ _ A3) as (-> & -> & V3); exact (GO _ _ A3 V3 AF) end.
  - exfalso. rewrite NH in A. destruct A as (AX & FX & PX & _). pose proof (at_only _ _ _ AX) as E2. injection E2 as -> ->. rewrite PCE in PX. injection PX as <-. exact (RW _ _ (Genv.find_symbol_injective _ _ _ FX FS)).
  - (* the wrapper has not got its last response taken: it takes no write *)
    exfalso. rewrite NH in AT2. rewrite (at_only _ _ _ AT2) in ACC. inversion ACC as [|k2 bb r2 m2 u3 i2 v3 FS2 PC2 AR2]; subst. rewrite PCE in PC2. injection PC2 as <-.
    assert (k2 = kk) as -> by (exact (WINJ _ _ (Genv.find_symbol_injective _ _ _ FS2 FS))). destruct (AS _ _ _ AR2) as (-> & _ & _).
    rewrite NH in WU2, NR. cbn [UrsaBoardNet.n_dev] in WU2. rewrite WU in WU2. pose proof (f_equal (@projT1 _ _) WU2) as K. cbn [projT1] in K. subst kd2. apply Eqdep.EqdepTheory.inj_pair2 in WU2. subst w2.
    destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WU FB CP) as (wb & fr & _ & _ & _ & _ & _ & W0 & _ & V0 & _). cbv zeta in W0. cbn [UrsaBoardNet.n_pm] in W0.
    rewrite AP in W0. unfold wr, in_of in W0. cbn [i_wr] in W0. rewrite <- V0, BV2 in W0. rewrite andb_false_r in W0. discriminate W0.
  - exists h, 0%nat. split; [exact G|]. right. left. split; [reflexivity|]. split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]].
Qed.

(** *** A library function *)
Lemma lib_sp sg v rs : asm_lib_ret sg v rs (IR X2) = rs (IR X2).
Proof. destruct (loc_result_one sg) as (r0 & E & _). unfold asm_lib_ret, asm_ret. rewrite E. cbn. unfold Asm.Pregmap.set. destruct r0; reflexivity. Qed.
Theorem follow_lib d Bs t1 h mc W pm t mc' pm' : near d Bs (mkrv hold single mc W pm) t1 h -> at_lib mc -> libc mc t mc' -> back prog mc mc' -> synced mc' pm' ->
  (gets t1 h /\ stop (mkrv hold single mc W pm) h /\ blocks h = Bs) \/
  exists h' d' t' h1, gets (t1 ** t') h' /\ same_trace t' t /\ goes' Cpu t' h h1 /\ cpus h1 h' /\ (near d' Bs (mkrv hold single mc' W pm') (t1 ** t') h' \/ stop (mkrv hold single mc' W pm') h' /\ blocks h' = Bs).
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] AL LC BK [BP' SY]. cbn [rv_cpu rv_dev rv_pm] in *. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev UrsaBoardNet.n_pm] in *. subst s1 W1.
  destruct PH as [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg _ _ _ _ _ _ PR|r0 -> _ AT _ _ _ _ _|<- CL].
  { exfalso. destruct (cycles_split k n mc0 mc1 mc LT C1 C2) as (mc2 & [_ PR] & _). apply PR. exact (LAWAY _ AL). }
  { exfalso. apply PR. exact (LAWAY _ AL). }
  { destruct (proj2 AL AT). }
  pose proof (call_asks _ _ _ MS CL) as NM. destruct CL as (id & b & n & sg & fb & f & o & FS & LI & PCE & (xi & xs & EX) & _ & IS & R1 & A1 & FF).
  assert (AT1: Smallstep.at_external (Smallstep.activate (Asm.semantics asm) se) (state rs m) (rs, m)) by (apply (Asm.at_external_intro ge rs m xi xs); rewrite PCE; cbn; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact EX | congruence]).
  destruct (run_facts base designs asm lib p1 hold single CK src pi0 FIN _ _ G) as (FN & _). pose proof (Asm.semantics_determinate asm se) as DT.
  assert (Q: (exists t0 r0, env_asm lib se (rs, m) t0 r0) \/ nospace h).
  { destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(i0 & r & _ & F)|[(t2 & b1 & S1 & PL)|[(rs2 & m2 & k2 & bb & u2 & j2 & A & _)|[(q & u2 & j2 & v & kd & w & AT2 & ACC & _)|NS]]]].
    - intros q u0 j0 v AT2 ACC. exfalso. rewrite NH in AT2. rewrite (at_only _ _ _ AT2) in ACC. apply NM. inversion ACC; subst. eapply mmio_asm_write; eassumption.
    - exfalso. rewrite NH in F. inversion F.
    - rewrite NH in S1. inversion S1; subst.
      + exfalso. eapply (Smallstep.sd_at_external_nostep DT); [exact AT1 | eassumption].
      + left. match goal with A2: Smallstep.at_external _ _ ?q, E: env_asm _ _ ?q _ _ |- _ => rewrite (at_only _ _ _ A2) in E; eauto end.
      + exfalso. match goal with A2: asks _ _ _ _ _ _ _ _ _ |- _ => destruct A2 as (AX & FX & PX & _); pose proof (at_only _ _ _ AX) as E2; injection E2 as -> ->; apply NM; eapply mmio_asm_read; eassumption end.
      + exfalso. match goal with A2: Smallstep.at_external _ _ ?q |- _ => pose proof (at_only _ _ _ A2) as E2; injection E2 as -> ->; apply NM; eapply mmio_asm_write; eassumption end.
    - exfalso. rewrite NH in A. destruct A as (AX & FX & PX & _). pose proof (at_only _ _ _ AX) as E2. injection E2 as -> ->. apply NM. eapply mmio_asm_read; eassumption.
    - exfalso. rewrite NH in AT2. rewrite (at_only _ _ _ AT2) in ACC. apply NM. inversion ACC; subst. eapply mmio_asm_write; eassumption.
    - right. exact NS. }
  destruct Q as [CAN|ST]; [|left; split; [exact G|]; split; [split; [rewrite NH; reflexivity | left; exists rs, m; rewrite NH; split; [reflexivity|]; split; [exact MS | auto]] | unfold blocks; rewrite NH; reflexivity]].
  right. destruct (LIBR rs m mc t mc' MS AL CAN LC) as (t' & rs' & m' & EV & TT & SUP & AG & MC & p & SE & RI).
  assert (RR: rs' PC = rs (IR X1) /\ rs' (IR X2) = rs (IR X2)) by (inversion EV; subst; split; [apply asm_lib_ret_pc | apply lib_sp]). destruct RR as [RPC RSP].
  assert (EC: exists n1 sg1 args res, external_call (EF_runtime n1 sg1) se args m t' res m') by (inversion EV; subst; eauto 6). destruct EC as (n1 & sg1 & args & res & EC).
  assert (LV: forall b1 o2, live m' b1 o2 -> live m b1 o2).
  { intros b1 o2 L1. unfold live in *. eapply external_call_max_perm; [exact EC | | exact L1]. apply Mem.perm_valid_block in L1. unfold Mem.valid_block in *. rewrite <- SUP. exact L1. }
  pose proof (ms_mem _ _ _ _ _ _ _ _ MS) as (pr & MO). pose proof (same_support_placed base m m' SUP) as PL.
  assert (LA: layout base m') by (eapply layout_step; [exact (mo_layout _ _ _ _ _ _ _ MO) | eapply shrinks_external; eauto | exact PL]).
  assert (MS': match_states rs' m' mc').
  { constructor.
    - exact AG.
    - exists p. constructor; [exact SE | exact RI | exact LA | intros b1 o2 L1; exact (mo_ram _ _ _ _ _ _ _ MO _ _ (LV _ _ L1)) | exact MC].
    - exact (bk_code _ _ _ BK (ms_code _ _ _ _ _ _ _ _ MS)).
    - intros ad zz P. destruct (ms_apart _ _ _ _ _ _ _ _ MS ad zz P) as [BB NU]. split; [exact BB|]. intros i I (b1 & o2 & L1 & C & E1). apply (NU i I). exists b1, o2. split; [exact (LV _ _ L1) | auto].
    - exists fb, o. split; [rewrite RPC; exact R1 | rewrite (bk_pc _ _ _ BK); exact A1].
    - exact (bk_next _ _ _ BK). }
  destruct (some_image _ _ _ MS') as (npm1 & BY & IM). set (nx := mkn (state rs' m') W npm1 o1).
  assert (S1: net_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0 h) Cpu (mkn (state rs m) W pn0 o1) t' nx).
  { eapply n_lib; [exact AT1 | exact NM | exact EV | | exact IM | exact BY]. split; [|reflexivity]. econstructor; [rewrite SUP; auto | rewrite RSP; exact IS]. }
  pose proof (gets_next base designs asm lib p1 hold single pi0 _ _ _ _ nx G ltac:(rewrite NH; exact S1) ltac:(unfold net_placed; rewrite NH; exact PL)) as G1.
  destruct (settled _ _ _ _ _ _ _ _ _ G1 eq_refl MS' BP' ltac:(left; exists fb, o, f; split; [rewrite RPC; exact R1 | exact FF])) as (h2 & d2 & G2 & CPS & SB & NTT). rewrite SUP in *.
  exists h2, d2, t'. eexists. split; [exact G2|]. split; [exact TT|]. split; [|split; [exact CPS | destruct NTT; auto]]. constructor; [rewrite NH; exact S1 | unfold net_placed; rewrite NH; exact PL].
Qed.

(** *** After the end *)
Lemma ended_state rs m : forall q, ~ Smallstep.at_external (Smallstep.activate (Asm.semantics asm) se) (nb, Asm.State rs m false) q.
Proof. intros q AT. inversion AT. Qed.

Theorem over_clock t1 h mc W pm u kd w x w' pm' : over (mkrv hold single mc W pm) t1 h ->
  is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle hold kd (single kd) x w pm = (w', pm') -> rv_wires p1 at_ mc u x -> s_awready hold kd (single kd) x w pm = false ->
  (s_rvalid hold kd (single kd) w' = true -> s_rvalid hold kd (single kd) w = true) -> exists h', gets t1 h' /\ over (mkrv hold single mc (nupd W u (existT _ kd w')) pm') t1 h'.
Proof.
  intros [G DV BP (rs & m & NC & PC0 & PZ & AG)] IU WU FB NCY WI AW RV. cbn [rv_cpu rv_dev rv_pm] in *. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *. subst s1 W1.
  assert (BP': bytes pm') by (pose proof (pm_bytes kd x w pm BP) as X; rewrite NCY in X; exact X). destruct (ZERO _ PZ) as (_ & NA & NL).
  assert (NAR: x_arvalid x = false) by (destruct (x_arvalid x) eqn:AV; [exfalso; apply NA; destruct (WI AV) as (kk & j & [AR _] & _); exists kk; left; exact AR | reflexivity]).
  assert (IDLE: snd w = mkslave None None None).
  { destruct (at_rest base designs asm lib p1 hold single CK src pi0 FIN _ _ u kd w G IU ltac:(rewrite NH; exact WU)) as [(r2 & m2 & kk & bb & j & A)|E]; [|exact E]. exfalso. rewrite NH in A. exact (ended_state _ _ _ (proj1 A)). }
  destruct (cycle_apart hold single kd x w pn0 pm IDLE) as [C3 C4]. rewrite NCY in C3. cbn [fst] in C3. rewrite AW in C4.
  set (nx := mkn (nb, Asm.State rs m false) (nupd W u (existT _ kd w')) pn0 (match net_posting hold kd (single kd) w with Some p => Some p | None => o1 end)).
  assert (S1: net_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0 h) (Clock u) (mkn (nb, Asm.State rs m false) W pn0 o1) E0 nx)
    by (eapply n_cycle; [exact IU | exact WU | exact FB | exact C3 | intros X2; congruence | exact C4 | exact RV]).
  pose proof (gets_next base designs asm lib p1 hold single pi0 _ _ _ _ nx G ltac:(rewrite NH; exact S1) ltac:(unfold net_placed; rewrite NH; apply placed_refl)) as G1. rewrite E0_right in G1.
  eexists. split; [exact G1|]. constructor; [exact G1 | reflexivity | exact BP' | exists rs, m; auto].
Qed.

(** What the end is: the source ends with the number that the machine has in a0. *)
Theorem over_result y t1 h : over y t1 h -> nospace h \/ program_behaves src (Terminates t1 (lo (L (reg (rv_cpu _ _ y) 10)))).
Proof.
  intros [G DV BP (rs & m & NC & PC0 & PZ & AG)]. destruct (run_facts base designs asm lib p1 hold single CK src pi0 FIN _ _ G) as (FN & _).
  destruct (fn_cpu _ _ _ _ _ _ _ _ _ _ _ FN) as [(i0 & NF)|[(t' & b1 & S1 & PL)|[(rs2 & m2 & k2 & bb & u2 & j2 & A & _)|[(q & u2 & j2 & v2 & kd2 & w2 & AT2 & _)|NS]]]].
  - intros q u j v AT. exfalso. rewrite NC in AT. exact (ended_state _ _ _ AT).
  - right. pose proof (fn_end _ _ _ _ _ _ _ _ _ _ _ FN _ NF) as PB. destruct NF as (r & [_ FR] & FS). rewrite NC in FS. inversion FS; subst. change (rs (IR X10) = Vint i0) in FR.
    pose proof (holds_int rs _ X10 i0 AG FR) as HI. change (code X10) with 10 in HI. rewrite HI. exact PB.
  - exfalso. destruct (nnow h) as [s1 W1 pn0 o1]. cbn [UrsaBoardNet.n_cpu] in NC. subst s1. inversion S1; subst;
      try (eapply ended_state; eassumption);
      try (match goal with A: asks _ _ _ _ _ _ _ _ _ |- _ => exact (ended_state _ _ _ (proj1 A)) end).
    match goal with H: Smallstep.step _ _ _ _ _ |- _ => destruct (asm_steps _ _ _ H) as [ST _] end. cbn [snd] in ST. inversion ST.
  - exfalso. rewrite NC in A. exact (ended_state _ _ _ (proj1 A)).
  - exfalso. rewrite NC in AT2. exact (ended_state _ _ _ AT2).
  - left. exact NS.
Qed.

Lemma over_has_room y t1 h : over y t1 h -> ~ nospace h.
Proof.
  intros [G DV BP (rs & m & NC & _)] (a & n & E & (l & t & n' & M & ST) & _). rewrite NC in E. destruct n as [sn pn]. cbn [fst] in E. subst sn. inversion ST; subst;
    try (match goal with H: Smallstep.step _ _ _ _ _ |- _ => destruct (asm_steps _ _ _ H) as [S9 _]; cbn [snd] in S9; inversion S9 end);
    try (match goal with A: Smallstep.at_external _ _ _ |- _ => exact (ended_state _ _ _ A) end);
    try (match goal with A: asks _ _ _ _ _ _ _ _ _ |- _ => exact (ended_state _ _ _ (proj1 A)) end);
    try (match goal with u: int |- _ => exact (M u eq_refl) end).
Qed.

(** *** Runs *)
Definition along (t: trace) (y: rv hold single) (h: nhist asm hold single) : Prop := (exists d Bs, near d Bs y t h) \/ over y t h.
(** *** Runs that do not end *)
Notation bv kd w := (s_bvalid hold kd (single kd) w).
Definition reads_ (y: rv hold single) (u: int) : Prop := is_unit designs u /\ exists kk j, at_rd p1 at_ (rv_cpu _ _ y) kk u j.
Definition writes_ (y: rv hold single) (u: int) : Prop := is_unit designs u /\ exists kk j z, at_wr p1 at_ (rv_cpu _ _ y) kk u j z.
(** As [fair_pr] (UrsaProcessor.v), for this machine.  Again and again: the CPU has a cycle, if it is not at a read; no write waits for the response to the last one;
    a read is accepted; a wrapper that has accepted one has a clock cycle; and the memory's bus has done what a wrapper wants. *)
Record rv_fair (y: nat -> rv hold single) (lb: nat -> label) : Prop := {
  rf_cpu: often (fun i => cpu_moves (lb i) \/ exists u, reads_ (y i) u);
  rf_response: forall u, often (fun i => writes_ (y i) u -> s_bvalid _ _ _ (projT2 (rv_dev _ _ (y i) u)) = false);
  rf_ask: forall u, often (fun i => reads_ (y i) u -> net_pending _ _ _ (projT2 (rv_dev _ _ (y i) u)));
  rf_clock: forall u, is_unit designs u -> often (fun i => net_pending _ _ _ (projT2 (rv_dev _ _ (y i) u)) -> lb i = Clock u \/ cpu_moves (lb i));
  rf_bus: forall u c, is_unit designs u -> often (fun i => net_wants _ _ _ (projT2 (rv_dev _ _ (y i) u)) <> Some c)
}.

Lemma cpus_path h h' : cpus h h' -> exists n (f: nat -> nhist asm hold single) (l: nat -> label), f 0%nat = h /\ f n = h' /\ forall k, (k < n)%nat -> goes (l k) (f k) (f (S k)) /\ cpu_moves (l k).
Proof.
  induction 1 as [h|l0 h h1 h2 ML G C (n & f & l & F0 & FN & ST)]; [exists 0%nat, (fun _ => h), (fun _ => Cpu); repeat split; intros; lia|].
  exists (S n), (fun k => match k with O => h | S k => f k end), (fun k => match k with O => l0 | S k => l k end). split; [reflexivity|]. split; [exact FN|].
  intros [|k] K; [rewrite F0; auto | apply ST; lia].
Qed.

(** What a step of the machine is in the run *)
Definition piece (l: label) (t: trace) h h' : Prop := exists l1 h1, (l1 = l \/ cpu_moves l /\ cpu_moves l1) /\ goes' l1 t h h1 /\ cpus h1 h'.
Lemma read_moves u j z : cpu_moves (read_label u j z). Proof. unfold read_label. destruct (_ && _); intros v9 E9; discriminate E9. Qed.
Lemma near_blocks d Bs y t1 h : near d Bs y t1 h -> at_access (rv_cpu _ _ y) -> blocks h = Bs.
Proof. intros [G DV BP (rs & m & mc0 & NC & MS & PH)] AT. destruct (access_none _ _ _ _ _ _ _ _ PH AT) as [_ ->]. unfold blocks. rewrite NC. reflexivity. Qed.
Lemma one_follows l y t y1 d Bs t1 h : near d Bs y t1 h -> rv_step designs lib p1 hold single at_ ram prog libc l y t y1 ->
  (forall h', gets t1 h' -> blocks h' = Bs -> ~ stop y h') -> (forall t' h', same_trace t' t -> gets (t1 ** t') h' -> blocks h' = next_blocks l y Bs -> ~ stop y1 h') ->
  exists h' d' t', same_trace t' t /\ (over y1 (t1 ** t') h' \/ near d' (next_blocks l y Bs) y1 (t1 ** t') h' /\ (h' = h /\ (0 < d' < d)%nat /\ cpu_moves l /\ t' = E0 \/ piece l t' h h' /\ (cpu_moves l \/ d' = d))).
Proof.
  intros NE ST NS1 NS2. assert (NS2': t = E0 -> forall h', gets t1 h' -> blocks h' = next_blocks l y Bs -> ~ stop y1 h') by (intros -> h' G; apply (NS2 E0); [apply same_trace_refl | rewrite E0_right; exact G]).
  destruct (classic (at_access (rv_cpu _ _ y))) as [AT|NA].
  - assert (NXR: forall l0, cpu_moves l0 -> next_blocks l0 y Bs = Bs) by (intros l0 M0; unfold next_blocks; destruct l0; [exact (bump_access _ _ AT) | reflexivity | exact (bump_access _ _ AT)]).
    destruct ST as [mc mc' W pm pm' NAC _ _ RUN SY|mc mc' W pm pm' t AL _ _ _|mc W pm u kd w x w' pm' IU WU FB NCY WI AW RV|mc mc' W pm u kd w x w' pm' kk j AR IU WU FB NCY WI AW R0 R1 BK|mc mc' W pm u kd w x w' pm' kk j z AR IU WU FB NCY XI XD XA AW BK]; [contradiction | destruct (proj2 AL AT) | | |]; specialize (NS2' eq_refl).
    + destruct (follow_clock _ _ _ _ _ _ _ _ _ _ _ _ _ NE IU WU FB NCY WI AW RV) as (h' & G & [[GO N]|(-> & _ & T)]); [|destruct (NS1 _ G (near_blocks _ _ _ _ _ NE AT) T)]. exists h', d, E0. rewrite E0_right. split; [apply same_trace_refl|]. right. split; [exact N|]. right. split; [|auto]. exists (Clock u), h'. split; [auto|]. split; [exact GO | apply cp_none].
    + destruct (follow_answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NE AR IU WU FB NCY AW R0 R1 BK) as (h' & d' & G & [[(l1 & h1 & M1 & GO & CPS) N]|[[-> T]|[T TB]]]); [|destruct (NS1 _ G (near_blocks _ _ _ _ _ NE AT) T) | destruct (NS2' _ G (eq_trans TB (eq_sym (NXR _ (read_moves _ _ _)))) T)].
      exists h', d', E0. rewrite E0_right. split; [apply same_trace_refl|]. right. rewrite (NXR _ (read_moves _ _ _)). split; [exact N|]. right. split; [|left; apply read_moves]. exists l1, h1. split; [right; split; [apply read_moves | exact M1] | auto].
    + destruct (follow_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NE AR IU WU FB NCY XI XD XA AW BK) as (h' & d' & G & [[(l1 & h1 & M1 & GO & CPS) N]|[[-> T]|[T TB]]]); [|destruct (NS1 _ G (near_blocks _ _ _ _ _ NE AT) T) | destruct (NS2' _ G (eq_trans TB (eq_sym (NXR _ cpu_label))) T)].
      exists h', d', E0. rewrite E0_right. split; [apply same_trace_refl|]. right. rewrite (NXR _ cpu_label). split; [exact N|]. right. split; [|left; exact cpu_label]. exists l1, h1. split; [right; split; [exact cpu_label | exact M1] | auto].
  - destruct l as [|u|u].
    + destruct (classic (at_lib (rv_cpu _ _ y))) as [AL|NL].
      * inversion ST; subst; [contradiction | | exfalso; match goal with E: read_label _ _ _ = _ |- _ => idtac | E: _ = read_label _ _ _ |- _ => idtac end; apply NA; match goal with A: at_rd _ _ _ ?kk _ _ |- _ => exists kk; left; exact (proj1 A) end | exfalso; apply NA; match goal with A: at_wr _ _ _ ?kk _ _ _ |- _ => exists kk; right; exact (proj1 A) end].
        destruct (follow_lib _ _ _ _ _ _ _ _ _ _ NE AL ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as [(G & T & B)|(h' & d' & t' & h1 & G & TT & GO & CPS & [N|[T TB]])]; [destruct (NS1 _ G B T) | | destruct (NS2 _ _ TT G ltac:(rewrite TB; symmetry; exact (bump_lib _ _ AL)) T)].
        exists h', d', t'. split; [exact TT|]. right. replace (next_blocks Cpu _ Bs) with Bs by (symmetry; exact (bump_lib _ _ AL)). split; [exact N|]. right. split; [|left; exact cpu_label]. exists Cpu, h1. auto.
      * assert (T0: t = E0) by (inversion ST; subst; try reflexivity; contradiction). subst t. specialize (NS2' eq_refl).
        destruct (follow_run _ _ _ _ _ _ NE ST NA NL) as (h' & d' & G & P & [N|[N|[T TB]]]); [|exists h', d', E0; rewrite E0_right; split; [apply same_trace_refl | left; exact N] | destruct (NS2' _ G TB T)]. exists h', d', E0. rewrite E0_right. split; [apply same_trace_refl|]. right. split; [exact N|].
        destruct P as [[E D]|(l1 & h1 & M1 & GO & CPS)]; [left; split; [exact E|]; split; [exact D | split; [exact cpu_label | reflexivity]] | right; split; [|left; exact cpu_label]; exists l1, h1; split; [right; split; [exact cpu_label | exact M1] | auto]].
    + inversion ST; subst; [|exfalso; apply NA; match goal with A: at_rd _ _ _ ?kk _ _ |- _ => exists kk; left; exact (proj1 A) end]. specialize (NS2' eq_refl).
      destruct (follow_clock _ _ _ _ _ _ _ _ _ _ _ _ _ NE ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as (h' & G & [[GO N]|(_ & AT9 & _)]); [|destruct (NA AT9)].
      exists h', d, E0. rewrite E0_right. split; [apply same_trace_refl|]. right. split; [exact N|]. right. split; [|auto]. exists (Clock u), h'. split; [auto|]. split; [exact GO | apply cp_none].
    + inversion ST; subst. exfalso; apply NA; match goal with A: at_rd _ _ _ ?kk _ _ |- _ => exists kk; left; exact (proj1 A) end.
Qed.

(** The run is at an access where the machine is. *)
Lemma asks_at d Bs y t1 h u : near d Bs y t1 h -> net_asks designs asm p1 hold single (nnow h) u -> reads_ y u.
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] (IU & r2 & m2 & kk & b & j & (AT & FS & PC2 & AR)). split; [exact IU|]. rewrite NC in AT. pose proof (at_only _ _ _ AT) as E. injection E as -> ->.
  assert (EXT: forall fb f o, rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> False).
  { intros fb f o PCE FF. inversion AT as [r3 m3 id sg FX]; subst. rewrite PCE in FX. cbn in FX. destruct (Ptrofs.eq_dec o Ptrofs.zero); [|discriminate FX]. change (Genv.find_funct_ptr ge fb = Some (External (EF_external id sg))) in FX. congruence. }
  destruct PH as [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg _ PCE FF _ _ _ _|r0 E SU ATM EX RI S0 VW SM|_ CAL]; [destruct (EXT _ _ _ PCE FF) | destruct (EXT _ _ _ PCE FF)| |exfalso; apply (call_asks _ _ _ MS CAL); eapply mmio_asm_read; eassumption]. rewrite E.
  destruct SU as [(fb & f & o & i & PCE2 & FF & _)|[(fb & f & o & i & PCE2 & FF & _)|[(k0 & b0 & fb & f & o & KK & AC & PCE2 & _)|CAL]]]; [destruct (EXT _ _ _ PCE2 FF) | destruct (EXT _ _ _ PCE2 FF)| |destruct (call_away _ _ CAL ATM)].
  rewrite PC2 in PCE2. injection PCE2 as <-. assert (kk = k0) as -> by (destruct AC as [AC|AC]; [apply RINJ; exact (Genv.find_symbol_injective _ _ _ FS AC) | destruct (RW _ _ (Genv.find_symbol_injective _ _ _ FS AC))]).
  pose proof (args_regs false k0 rs m KK) as AG. cbv zeta iota in AG. rewrite AG in AR. injection AR as A10 A11. pose proof (ms_regs _ _ _ _ _ _ _ _ MS) as AA.
  exists k0, j. split; [exists b; split; [exact FS | exact (entry_pc _ _ _ _ MS PC2)]|]. split; [exact (holds_int _ _ X10 _ AA A10) | exact (holds_int _ _ X11 _ AA A11)].
Qed.
Lemma writes_at_ d Bs y t1 h u : near d Bs y t1 h -> net_writes designs asm p1 hold single (nnow h) u -> writes_ y u.
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] (IU & q & j & v & AT & AC). split; [exact IU|]. rewrite NC in AT. pose proof (at_only _ _ _ AT) as E. subst q. inversion AC as [|kk b r2 m2 u2 i2 v2 FS PC2 AR]; subst.
  assert (EXT: forall fb f o, rs PC = Vptr fb o -> Genv.find_funct_ptr ge fb = Some (Internal f) -> False).
  { intros fb f o PCE FF. inversion AT as [r3 m3 id sg FX]; subst. rewrite PCE in FX. cbn in FX. destruct (Ptrofs.eq_dec o Ptrofs.zero); [|discriminate FX]. change (Genv.find_funct_ptr ge fb = Some (External (EF_external id sg))) in FX. congruence. }
  destruct PH as [fb f o i rs1 m1 n k mc1 PCE FF FI X PL C1 MS1 LT C2 QN INN|fb f o sg _ PCE FF _ _ _ _|r0 E SU ATM EX RI S0 VW SM|_ CAL]; [destruct (EXT _ _ _ PCE FF) | destruct (EXT _ _ _ PCE FF)| |exfalso; apply (call_asks _ _ _ MS CAL); eapply mmio_asm_write; eassumption]. rewrite E.
  destruct SU as [(fb & f & o & i & PCE2 & FF & _)|[(fb & f & o & i & PCE2 & FF & _)|[(k0 & b0 & fb & f & o & KK & AC2 & PCE2 & _)|CAL]]]; [destruct (EXT _ _ _ PCE2 FF) | destruct (EXT _ _ _ PCE2 FF)| |destruct (call_away _ _ CAL ATM)].
  rewrite PC2 in PCE2. injection PCE2 as <-. assert (kk = k0) as -> by (destruct AC2 as [A|A]; [destruct (RW _ _ (Genv.find_symbol_injective _ _ _ A FS)) | apply WINJ; exact (Genv.find_symbol_injective _ _ _ FS A)]).
  pose proof (args_regs true k0 rs m KK) as AG. cbv zeta iota in AG. rewrite AG in AR. injection AR as A10 A11 _. pose proof (ms_regs _ _ _ _ _ _ _ _ MS) as AA.
  exists k0, j. eexists. split; [exists b; split; [exact FS | exact (entry_pc _ _ _ _ MS PC2)]|]. split; [exact (holds_int _ _ X10 _ AA A10)|]. split; [exact (holds_int _ _ X11 _ AA A11) | reflexivity].
Qed.
Lemma at_asks d Bs y t1 h u : near d Bs y t1 h -> ~ stop y h -> reads_ y u -> net_asks designs asm p1 hold single (nnow h) u.
Proof.
  intros [G DV BP (rs & m & mc0 & NC & MS & PH)] NS (IU & kk & j & AR). split; [exact IU|]. assert (AT: at_access (rv_cpu _ _ y)) by (exists kk; left; exact (proj1 AR)).
  destruct (access_phase _ _ _ _ _ _ _ _ PH AT) as (r0 & E & SU & EX & _). subst mc0. destruct (nnow h) as [s1 W1 pn0 o1] eqn:NH. cbn [UrsaBoardNet.n_cpu UrsaBoardNet.n_dev] in *. subst s1.
  destruct (is_asking _ _ _ _ _ _ _ _ _ _ _ G NH MS SU EX AR) as [ST|(b & A & _)]; [|exists rs, m, kk, b, j; exact A].
  exfalso. apply NS. split; [rewrite NH; exact DV|]. left. exists rs, m. rewrite NH. split; [reflexivity|]. split; [exact MS | auto].
Qed.

(** When main has returned the machine has no more cycles. *)
Lemma zero_stays l y t y1 : rv_step designs lib p1 hold single at_ ram prog libc l y t y1 -> L (getPc (rv_cpu _ _ y)) = Int64.zero -> ~ cpu_moves l /\ rv_cpu _ _ y1 = rv_cpu _ _ y /\ t = E0.
Proof.
  intros ST Z0. destruct (ZERO _ Z0) as (_ & NA & NL). destruct ST as [mc mc' W pm pm' _ _ NZ RUN SY|mc mc' W pm pm' t AL _ _ _|mc W pm u kd w x w' pm' IU WU FB NCY WI AW RV|mc mc' W pm u kd w x w' pm' kk j AR IU WU FB NCY WI AW R0 R1 BK|mc mc' W pm u kd w x w' pm' kk j z AR IU WU FB NCY XI XD XA AW BK]; cbn [rv_cpu] in *.
  - contradiction.
  - contradiction.
  - split; [intros M; exact (M u eq_refl) | auto].
  - exfalso. apply NA. exists kk. left. exact (proj1 AR).
  - exfalso. apply NA. exists kk. right. exact (proj1 AR).
Qed.

Hypothesis NINF: forall (h: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state (net_board base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0)) (h O) ->
  (forall i, net_run_step base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0) (lb i) (h i) (tr i) (h (Datatypes.S i))) -> fair_net designs asm p1 hold single h lb -> exists beh, program_behaves src beh /\ is_run tr beh.

(** The blocks along a run of the machine *)
Fixpoint blocks_at (y: nat -> rv hold single) (lb: nat -> label) (B0: sup) (i: nat) : sup := match i with O => B0 | S i => next_blocks (lb i) (y i) (blocks_at y lb B0 i) end.

(** A finite run: it is along one of the program, or came to a state that is not followed, with these blocks; and the events until then are the same. *)
Lemma seg_next (tr: nat -> trace) n : seg tr 0 (S n) = seg tr 0 n ** tr n.
Proof. replace (S n) with (n + 1)%nat by lia. rewrite seg_app. cbn [seg Nat.add]. rewrite E0_right. reflexivity. Qed.
Theorem rv_goes (y: nat -> rv hold single) (tr: nat -> trace) lb B0 d1 h1 : near d1 B0 (y O) E0 h1 -> forall n, (forall i, (i < n)%nat -> rv_step designs lib p1 hold single at_ ram prog libc (lb i) (y i) (tr i) (y (S i))) ->
  (exists t h, same_trace t (seg tr 0 n) /\ along t (y n) h) \/ exists i t h, (i <= n)%nat /\ same_trace t (seg tr 0 i) /\ gets t h /\ stop (y i) h /\ blocks h = blocks_at y lb B0 i.
Proof.
  intros N0 n ST. assert (X: (exists d t h, same_trace t (seg tr 0 n) /\ near d (blocks_at y lb B0 n) (y n) t h) \/ (exists t h, same_trace t (seg tr 0 n) /\ over (y n) t h) \/ exists i t h, (i <= n)%nat /\ same_trace t (seg tr 0 i) /\ gets t h /\ stop (y i) h /\ blocks h = blocks_at y lb B0 i).
  { induction n as [|n IH]; [left; exists d1, E0, h1; split; [apply same_trace_refl | exact N0]|]. destruct IH as [(d & t & h & TT & N)|[(t & h & TT & O)|(i & t & h & LE & X)]]; [intros i I; apply ST; lia | | | right; right; exists i, t, h; split; [lia | exact X]].
    - destruct (classic (exists i t h, (i <= S n)%nat /\ same_trace t (seg tr 0 i) /\ gets t h /\ stop (y i) h /\ blocks h = blocks_at y lb B0 i)) as [Y|NY]; [auto|].
      destruct (one_follows _ _ _ _ _ _ _ _ N (ST n ltac:(lia))) as (h' & d' & t' & T' & [O|[N' _]]).
      + intros h' G E T. apply NY. exists n, t, h'. split; [lia | auto].
      + intros t' h' T' G E T. apply NY. exists (S n), (t ** t'), h'. split; [lia|]. split; [rewrite seg_next; apply same_trace_app; assumption | auto].
      + right; left. exists (t ** t'), h'. split; [rewrite seg_next; apply same_trace_app; assumption | exact O].
      + left. exists d', (t ** t'), h'. split; [rewrite seg_next; apply same_trace_app; assumption | exact N'].
    - right. left. pose proof (ST n ltac:(lia)) as SN. pose proof (ov_cpu _ _ _ O) as (rs & m & _ & _ & PZ & _). destruct (zero_stays _ _ _ _ SN PZ) as (_ & _ & T0). destruct (ZERO _ PZ) as (_ & NA & NL). rewrite seg_next, T0, E0_right. remember (y n) as yn. remember (y (S n)) as ys. remember (tr n) as tn.
      destruct SN as [mc mc' W pm pm' NAC _ NZ RUN SY|mc mc' W pm pm' t2 AL _ _ _|mc W pm u kd w x w' pm' IU WU FB NCY WI AW RV|mc mc' W pm u kd w x w' pm' kk j AR IU WU FB NCY WI AW R0 R1 BK|mc mc' W pm u kd w x w' pm' kk j z AR IU WU FB NCY XI XD XA AW BK]; cbn [rv_cpu] in *.
      + contradiction.
      + contradiction.
      + destruct (over_clock _ _ _ _ _ _ _ _ _ _ _ O IU WU FB NCY WI AW RV) as (h' & _ & O'). eauto.
      + exfalso. apply NA. exists kk. left. exact (proj1 AR).
      + exfalso. apply NA. exists kk. right. exact (proj1 AR). }
  destruct X as [(d & t & h & TT & N)|[(t & h & TT & O)|X]]; [left; exists t, h; split; [exact TT | left; eauto] | left; exists t, h; split; [exact TT | right; exact O] | right; exact X].
Qed.

(** The events of two runs, of which one goes in larger steps *)
Lemma seg_mono (tr: nat -> trace) m n : (m <= n)%nat -> (length (seg tr 0 m) <= length (seg tr 0 n))%nat.
Proof. intros LE. replace n with (m + (n - m))%nat by lia. rewrite seg_app. unfold Eapp. rewrite length_app. lia. Qed.
Lemma seg_end (tr: nat -> trace) i n : (forall j, (i <= j)%nat -> tr j = E0) -> (i <= n)%nat -> seg tr 0 n = seg tr 0 i.
Proof. intros Z LE. replace n with (i + (n - i))%nat by lia. rewrite seg_app, (seg_silent tr (n - i) (0 + i)%nat); [apply E0_right|]. intros j J. apply Z. lia. Qed.
Lemma same_length t1 t2 : same_trace t1 t2 -> length t1 = length t2.
Proof. induction 1; cbn; congruence. Qed.
Lemma in_steps (s tr: nat -> trace) (g: nat -> nat) b1 b2 : (forall i, same_trace (seg s 0 (g i)) (seg tr 0 i)) -> (forall i j, (i <= j)%nat -> (g i <= g j)%nat) -> (forall N, exists i, (N <= g i)%nat) ->
  is_run s b1 -> is_run tr b2 -> same_behavior base se b1 b2.
Proof.
  intros SA MO FAR R1 R2. destruct b1 as [| t1|T1|], b2 as [|t2|T2|]; try contradiction; cbn [is_run same_behavior] in *.
  - destruct R1 as (i1 & -> & Z1), R2 as (i2 & -> & Z2). destruct (FAR i1) as (i & LE). pose proof (MO i (Nat.max i i2) ltac:(lia)). rewrite <- (seg_end s i1 (g (Nat.max i i2)) Z1), <- (seg_end tr i2 (Nat.max i i2) Z2) by lia. apply SA.
  - exfalso. destruct R1 as (i1 & -> & Z1), R2 as (M & _). destruct (seg_long tr M (S (length (seg s 0 i1)))) as (n & LE). rewrite <- (same_length _ _ (SA n)) in LE.
    pose proof (seg_mono s (g n) (Nat.max (g n) i1) ltac:(lia)) as X. rewrite (seg_end s i1 (Nat.max (g n) i1) Z1) in X by lia. lia.
  - exfalso. destruct R1 as (M & _), R2 as (i2 & -> & Z2). destruct (seg_long s M (S (length (seg tr 0 i2)))) as (n & LE). destruct (FAR n) as (i & LG). pose proof (seg_mono s n (g i) LG) as X. rewrite (same_length _ _ (SA i)) in X.
    pose proof (seg_mono tr i (Nat.max i i2) ltac:(lia)) as X2. rewrite (seg_end tr i2 (Nat.max i i2) Z2) in X2 by lia. lia.
  - destruct R1 as (M & P1), R2 as (_ & P2). intros t T1' E. destruct (seg_long s M (length t)) as (n & LE). destruct (FAR n) as (i & LG). pose proof (seg_mono s n (g i) LG) as X. destruct (P1 (g i)) as (R1 & E1). destruct (P2 i) as (R2 & E2).
    rewrite E in E1. destruct (prefix_split t _ _ _ E1 ltac:(lia)) as (t' & Q). pose proof (SA i) as SI. rewrite Q in SI. destruct (same_split base se _ _ _ SI) as (t2 & t3 & Q2 & S2). exists t2, (t3 *** R2). split; [|exact S2]. rewrite E2, Q2, Eappinf_assoc. reflexivity.
Qed.

(** One that does not end: its events are those of a behavior of the source. *)
Theorem rv_forever (y: nat -> rv hold single) (tr: nat -> trace) lb B0 h0 h1 d1 : Closed.initial_state (net_board base designs asm lib p1 hold single (on_nets base designs asm lib p1 hold single pi0)) h0 -> cpus h0 h1 -> near d1 B0 (y O) E0 h1 ->
  (forall i, rv_step designs lib p1 hold single at_ ram prog libc (lb i) (y i) (tr i) (y (S i))) -> (forall i t h, same_trace t (seg tr 0 i) -> gets t h -> blocks h = blocks_at y lb B0 i -> ~ stop (y i) h) -> rv_fair y lb ->
  exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh'.
Proof.
  intros I0 C0 N0 ST NS [F1 F2 F3 F4 F5].
  assert (NZ: forall i, L (getPc (rv_cpu _ _ (y i))) <> Int64.zero).
  { intros i Z0. assert (ALL: forall k, L (getPc (rv_cpu _ _ (y (i + k)%nat))) = Int64.zero).
    { induction k as [|k IH]; [rewrite Nat.add_0_r; exact Z0|]. rewrite Nat.add_succ_r. rewrite (proj1 (proj2 (zero_stays _ _ _ _ (ST _) IH))). exact IH. }
    destruct (F1 i) as (j & LE & X). specialize (ALL (j - i)%nat). replace (i + (j - i))%nat with j in ALL by lia. destruct X as [M|(u & _ & kk & r & A)]; [exact (proj1 (zero_stays _ _ _ _ (ST _) ALL) M)|].
    destruct (ZERO _ ALL) as (_ & NA & _). apply NA. exists kk. left. exact (proj1 A). }
  set (good := fun i (s: nhist asm hold single * nat * trace) => near (snd (fst s)) (blocks_at y lb B0 i) (y i) (snd s) (fst (fst s)) /\ same_trace (snd s) (seg tr 0 i)).
  assert (NEXT: forall i s, good i s -> exists s', good (S i) s' /\
    (fst (fst s') = fst (fst s) /\ (0 < snd (fst s') < snd (fst s))%nat /\ cpu_moves (lb i) /\ tr i = E0 \/ (exists t', same_trace t' (tr i) /\ piece (lb i) t' (fst (fst s)) (fst (fst s'))) /\ (cpu_moves (lb i) \/ snd (fst s') = snd (fst s)))).
  { intros i [[h d] t] [N TT]. cbn [fst snd] in *. destruct (one_follows _ _ _ _ _ _ _ _ N (ST i)) as (h' & d' & t' & T' & [[_ _ _ (rs & m & _ & _ & PZ & _)]|[N' P]]).
    - intros h' G. exact (NS i t h' TT G).
    - intros t' h' T' G. apply (NS (S i) (t ** t') h'); [rewrite seg_next; apply same_trace_app; assumption | exact G].
    - destruct (NZ _ PZ).
    - exists (h', d', t ** t'). split; [split; [exact N' | cbn [snd]; rewrite seg_next; apply same_trace_app; assumption]|]. cbn [fst snd]. destruct P as [(E & D & M & ->)|[P Q]]; [left | right; eauto]. split; [exact E|]. split; [exact D|]. split; [exact M|]. inversion T'. reflexivity. }
  set (nx := fun i (s: {s | good i s}) => constructive_indefinite_description _ (NEXT i (proj1_sig s) (proj2_sig s))).
  assert (G0: good 0%nat (h1, d1, E0)) by (split; [exact N0 | apply same_trace_refl]).
  set (hs := fix f i : {s | good i s} := match i with O => exist _ (h1, d1, E0) G0 | S i => exist _ (proj1_sig (nx i (f i))) (proj1 (proj2_sig (nx i (f i)))) end).
  set (H := fun i => fst (fst (proj1_sig (hs i)))). set (D := fun i => snd (fst (proj1_sig (hs i)))). set (Tr := fun i => snd (proj1_sig (hs i))).
  assert (NR: forall i, near (D i) (blocks_at y lb B0 i) (y i) (Tr i) (H i)) by (intros i; exact (proj1 (proj2_sig (hs i)))).
  assert (NT: forall i, same_trace (Tr i) (seg tr 0 i)) by (intros i; exact (proj2 (proj2_sig (hs i)))).
  set (did := fun i => exists t', same_trace t' (tr i) /\ piece (lb i) t' (H i) (H (S i))).
  assert (PC: forall i, H (S i) = H i /\ (0 < D (S i) < D i)%nat /\ cpu_moves (lb i) /\ tr i = E0 \/ did i /\ (cpu_moves (lb i) \/ D (S i) = D i)) by (intros i; exact (proj2 (proj2_sig (nx i (hs i))))).
  assert (NSH: forall i, at_access (rv_cpu _ _ (y i)) -> ~ stop (y i) (H i)) by (intros i AT; apply (NS i (Tr i)); [exact (NT i) | exact (ne_gets _ _ _ _ _ (NR i)) | exact (near_blocks _ _ _ _ _ (NR i) AT)]).
  (* no instruction goes on for ever *)
  assert (DONE: forall N i, (0 < D i <= N)%nat -> exists j, (i <= j)%nat /\ did j /\ cpu_moves (lb j)).
  { intros N i BD. apply NNPP. intros NO.
    assert (LESS: forall k, (0 < D (i + k)%nat <= D i)%nat).
    { induction k as [|k IH]; [rewrite Nat.add_0_r; lia|]. rewrite Nat.add_succ_r. destruct (PC (i + k)%nat) as [(_ & B1 & _)|(P & [M|E])]; [lia | | rewrite E; exact IH]. exfalso. apply NO. exists (i + k)%nat. split; [lia | auto]. }
    revert i BD NO LESS. induction N as [|N IH]; intros i BD NO LESS; [lia|]. destruct (F1 i) as (j & LE & X). pose proof (LESS (j - i)%nat) as LJ. replace (i + (j - i))%nat with j in LJ by lia.
    assert (M: cpu_moves (lb j)).
    { destruct X as [M|(u & _ & kk & r & A)]; [exact M|]. exfalso. destruct (NR j) as [_ _ _ (rs & m & mc0 & _ & _ & PH)]. rewrite (proj1 (access_none _ _ _ _ _ _ _ _ PH ltac:(exists kk; left; exact (proj1 A)))) in LJ. lia. }
    destruct (PC j) as [(_ & B1 & _)|(P & _)]; [|apply NO; exists j; auto].
    assert (NO2: ~ exists j0, (S j <= j0)%nat /\ did j0 /\ cpu_moves (lb j0)) by (intros (j0 & L0 & Q); apply NO; exists j0; split; [lia | exact Q]).
    apply (IH (S j)); [lia | exact NO2|]. induction k as [|k IHk]; [rewrite Nat.add_0_r; lia|]. rewrite Nat.add_succ_r. destruct (PC (S j + k)%nat) as [(_ & B2 & _)|(P & [M2|E])]; [lia | | rewrite E; exact IHk]. exfalso. apply NO2. exists (S j + k)%nat. split; [lia | auto]. }
  assert (GOON: forall i, exists j, (i <= j)%nat /\ did j /\ (cpu_moves (lb j) \/ exists u, reads_ (y j) u)).
  { intros i. destruct (F1 i) as (j & LE & X). destruct (PC j) as [(_ & B1 & M)|(P & _)]; [|exists j; auto]. destruct (DONE (D j) j ltac:(lia)) as (j2 & L2 & P & M2). exists j2. split; [lia | auto]. }
  (* the pieces, after that of the start *)
  destruct (cpus_path _ _ C0) as (n0 & f0 & l0 & FA & FB & FC).
  set (pathy := fun i (x: nat * (nat -> nhist asm hold single) * (nat -> label * trace)) => let '(n, f, l) := x in f 0%nat = H i /\ f n = H (S i) /\ (forall k, (k < n)%nat -> goes' (fst (l k)) (snd (l k)) (f k) (f (S k))) /\
    (did i -> (0 < n)%nat /\ (fst (l 0%nat) = lb i \/ cpu_moves (lb i) /\ cpu_moves (fst (l 0%nat)))) /\ (n = 0%nat /\ tr i = E0 \/ (0 < n)%nat /\ same_trace (snd (l 0%nat)) (tr i) /\ forall k, (0 < k)%nat -> snd (l k) = E0)).
  assert (PATH: forall i, exists x, pathy i x).
  { intros i. destruct (classic (did i)) as [P|NP].
    - pose proof P as (t' & T' & l1 & h2 & LL & GO & CPS). destruct (cpus_path _ _ CPS) as (n & f & l & A0 & AN & AS).
      exists (S n, fun k => match k with O => H i | S k => f k end, fun k => match k with O => (l1, t') | S k => (l k, E0) end). split; [reflexivity|]. split; [exact AN|]. split; [intros [|k] K; [cbn [fst snd]; rewrite A0; exact GO | cbn [fst snd]; apply AS; lia]|]. split; [intros _; split; [lia | exact LL]|].
      right. split; [lia|]. split; [exact T'|]. intros [|k] K; [lia | reflexivity].
    - destruct (PC i) as [(E & _ & _ & T0)|(P & _)]; [|contradiction]. exists (0%nat, fun _ => H i, fun _ => (Cpu, E0)). split; [reflexivity|]. split; [symmetry; exact E|]. split; [intros k K; lia|]. split; [contradiction | auto]. }
  set (pt := fun i => proj1_sig (constructive_indefinite_description _ (PATH i))).
  assert (PT: forall i, pathy i (pt i)) by (intros i; exact (proj2_sig (constructive_indefinite_description _ (PATH i)))).
  set (HH := fun i => match i with O => h0 | S i => H i end). set (n := fun i => match i with O => n0 | S i => fst (fst (pt i)) end).
  set (f := fun i => match i with O => f0 | S i => snd (fst (pt i)) end). set (l := fun i => match i with O => (fun k => (l0 k, E0)) | S i => snd (pt i) end).
  destruct (stitched _ _ (fun (a: label * trace) b c => goes' (fst a) (snd a) b c) HH n f l) as (b & a & BS & BH & BL & FAR).
  { intros [|i]; [exact FA|]. pose proof (PT i) as Q. unfold pathy in Q. cbn. destruct (pt i) as [[? ?] ?]. apply Q. }
  { intros [|i]; [exact FB|]. pose proof (PT i) as Q. unfold pathy in Q. cbn. destruct (pt i) as [[? ?] ?]. apply Q. }
  { intros [|i] k K; [apply FC; exact K|]. pose proof (PT i) as Q. unfold pathy in Q. cbn in *. destruct (pt i) as [[? ?] ?]. apply Q. exact K. }
  { intros i. destruct (GOON i) as (j & LE & P & _). exists (S j). split; [lia|]. pose proof (PT j) as Q. unfold pathy in Q. cbn. destruct (pt j) as [[? ?] ?]. apply Q. exact P. }
  assert (LAB: forall i, did i -> fst (a (start n (S i))) = lb i \/ cpu_moves (lb i) /\ cpu_moves (fst (a (start n (S i))))).
  { intros i P. pose proof (PT i) as Q. unfold pathy in Q. pose proof (BL (S i) 0%nat) as X. rewrite Nat.add_0_r in X. unfold n at 1, l in X. destruct (pt i) as [[n1 f1] l1]. cbn [fst snd] in X. destruct Q as (_ & _ & _ & Q & _). destruct (Q P) as [Q1 Q2]. rewrite (X Q1). exact Q2. }
  assert (AT: forall i, b (start n (S i)) = H i) by (intros i; exact (BH (S i))).
  assert (LATE: forall N, exists i, forall j, (i <= j)%nat -> (N <= start n (S j))%nat).
  { intros N. destruct (FAR N) as (i & LE). exists i. intros j LJ. pose proof (start_mono n i (S j) ltac:(lia)). lia. }
  assert (DEV: forall i u, n_dev (nnow (H i)) u = rv_dev _ _ (y i) u) by (intros i u; rewrite (ne_dev _ _ _ _ _ (NR i)); reflexivity).
  (* the events of the pieces *)
  assert (SEG: forall (s: nat -> trace) i0 k0, (forall k, (k < k0)%nat -> s (i0 + k)%nat = E0) -> seg s i0 k0 = E0).
  { intros s i0 k0. revert i0. induction k0 as [|k0 IH]; intros i0 Z; [reflexivity|]. cbn [seg]. pose proof (Z 0%nat ltac:(lia)) as Z1. rewrite Nat.add_0_r in Z1. rewrite Z1. apply IH. intros k K. replace (S i0 + k)%nat with (i0 + S k)%nat by lia. apply Z. lia. }
  assert (EV: forall i, same_trace (seg (fun x => snd (a x)) 0 (start n (S i))) (seg tr 0 i)).
  { induction i as [|i IH].
    - cbn [start]. rewrite (SEG _ 0%nat (0 + n 0%nat)%nat); [apply same_trace_refl|]. intros k K. pose proof (BL 0%nat k K) as X. cbn [start] in X. cbv beta. rewrite X. reflexivity.
    - change (start n (S (S i))) with (start n (S i) + n (S i))%nat. rewrite seg_app, seg_next. apply same_trace_app; [exact IH|]. cbn [Nat.add]. pose proof (PT i) as Q. unfold pathy in Q. pose proof (BL (S i)) as X. unfold n at 1 in X. unfold l in X. unfold n at 2. set (p := start n (S i)) in *. destruct (pt i) as [[n1 f1] l1]. cbn [fst snd] in *.
      destruct Q as (_ & _ & _ & _ & [[-> T0]|(NN & T1 & T2)]); [rewrite T0; apply same_trace_refl|]. destruct n1 as [|n1]; [lia|]. cbn [seg]. rewrite <- (E0_right (tr i)). apply same_trace_app.
      + pose proof (X 0%nat ltac:(lia)) as X0. rewrite Nat.add_0_r in X0. rewrite X0. exact T1.
      + rewrite SEG; [apply same_trace_refl|]. intros k K. replace (S p + k)%nat with (p + S k)%nat by lia. rewrite (X (S k)) by lia. apply T2. lia. }
  destruct (NINF b (fun x => snd (a x)) (fun x => fst (a x))) as (beh & PB & RU).
  { specialize (BH 0%nat). cbn in BH. rewrite BH. exact I0. }
  { exact BS. }
  { constructor.
    - intros N. destruct (LATE N) as (i0 & LT). destruct (GOON i0) as (i & LE & P & X). exists (start n (S i)). split; [apply LT; exact LE|]. cbv zeta. rewrite AT. destruct X as [M|(u & R)].
      + left. destruct (LAB i P) as [E|[_ M2]]; [rewrite E; exact M | exact M2].
      + right. left. exists u. exact (at_asks _ _ _ _ _ _ (NR i) (NSH i ltac:(destruct R as (_ & kk & r & A); exists kk; left; exact (proj1 A))) R).
    - intros u N. destruct (LATE N) as (i0 & LT). destruct (F2 u i0) as (i & LE & X). exists (start n (S i)). split; [apply LT; exact LE|]. cbv zeta. rewrite AT. intros W. unfold dev_bvalid. rewrite DEV. exact (X (writes_at_ _ _ _ _ _ _ (NR i) W)).
    - intros u N. destruct (LATE N) as (i0 & LT). destruct (F3 u i0) as (i & LE & X). exists (start n (S i)). split; [apply LT; exact LE|]. cbv zeta. rewrite AT. intros W. unfold dev_pending. rewrite DEV. exact (X (asks_at _ _ _ _ _ _ (NR i) W)).
    - intros u IU N. destruct (LATE N) as (i0 & LT). destruct (F4 u IU i0) as (i & LE & X). destruct (PC i) as [(_ & B1 & _)|(P & _)].
      + destruct (DONE (D i) i ltac:(lia)) as (i2 & L2 & P & M2). exists (start n (S i2)). split; [apply LT; lia|]. intros _. right. destruct (LAB i2 P) as [E|[_ M3]]; [rewrite E; exact M2 | exact M3].
      + exists (start n (S i)). split; [apply LT; exact LE|]. rewrite AT. unfold dev_pending. rewrite DEV. intros W. destruct (LAB i P) as [E|[_ M3]]; [rewrite E; exact (X W) | auto].
    - intros u c IU N. destruct (LATE N) as (i0 & LT). destruct (F5 u c IU i0) as (i & LE & X). exists (start n (S i)). split; [apply LT; exact LE|]. rewrite AT. unfold dev_wants. rewrite DEV. exact X. }
  destruct (is_run_exists se tr) as (beh' & RU'). exists beh, beh'. split; [exact PB|]. split; [exact RU'|].
  apply (in_steps (fun x => snd (a x)) tr (fun i => start n (S i))); [exact EV | intros i j LE; apply start_mono; lia | intros N; destruct (LATE N) as (i & LT); exists i; apply LT; lia | exact RU | exact RU'].
Qed.
End FOLLOW.
