(** * The value-level units with memory-resident register files

    The register files of the hardware units are stored in a global
    block [D] (the symbol [ursa_dev_ident]), one area per unit, one
    8-byte cell per register ([Many64], which stores every value
    exactly):

      cell 0: status    cell 1: cmd    cell 2: pc    cell 3: ret
      cell 3+r: pseudo-register r  (1 <= r <= max_reg f)

    A unit's clock cycle and bus accesses are those of [UrsaDevice]
    ([vtick], [vread], [vwrite]) on the unit decoded from [D]; the new
    unit is stored back.  At each incoming call the units must be idle
    ([dev_ready]).

    Two instances of [UrsaMProduct.mdevice]: at the C interface
    ([mdev_c]) and at the Asm interface ([mdev_asm]), where the
    arguments and results of an MMIO call are found by the calling
    convention. *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Events.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import Locations.
Require Import Conventions.
Require Import LanguageInterface.
Require Import Smallstep.
Require Import KIR.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaMProduct.
Require Asm Mach CallConv.

Local Open Scope Z_scope.

(** The device block. *)
Parameter ursa_dev_ident : ident.

(** ** Storage of a unit *)

Definition cell (o k: Z) : Z := o + 8 * k.
Definition reg_cell (o: Z) (r: reg) : Z := cell o (3 + Zpos r).

Fixpoint regs_upto_nat (n: nat) : list reg :=
  match n with
  | O => nil
  | Datatypes.S n' => regs_upto_nat n' ++ Pos.of_nat (Datatypes.S n') :: nil
  end.

Definition regs_upto (mr: positive) : list reg := regs_upto_nat (Pos.to_nat mr).

Lemma regs_upto_nat_spec n r: In r (regs_upto_nat n) <-> (Pos.to_nat r <= n)%nat.
Proof.
  induction n as [|n IH].
  - cbn. split; [tauto|]. pose proof (Pos2Nat.is_pos r). lia.
  - change (regs_upto_nat (Datatypes.S n)) with (regs_upto_nat n ++ Pos.of_nat (Datatypes.S n) :: nil).
    rewrite in_app_iff, IH.
    assert (E: Pos.to_nat (Pos.of_nat (Datatypes.S n)) = Datatypes.S n) by (apply Nat2Pos.id; lia).
    split.
    + intros [A | [A | []]]; [lia|]. subst r. lia.
    + intros A. destruct (Nat.eq_dec (Pos.to_nat r) (Datatypes.S n)) as [F|N]; [|left; lia].
      right; left. apply Pos2Nat.inj. congruence.
Qed.

Lemma regs_upto_spec mr r: In r (regs_upto mr) <-> Ple r mr.
Proof. unfold regs_upto. rewrite regs_upto_nat_spec. unfold Ple. lia. Qed.

Definition unit_cells (o: Z) (f: function) (x: vunit) : list (Z * val) :=
  (cell o 0, Vlong (Int64.repr x.(vu_status))) ::
  (cell o 1, Vlong (Int64.repr x.(vu_cmd))) ::
  (cell o 2, Vlong (Int64.repr (Zpos x.(vu_pc)))) ::
  (cell o 3, x.(vu_ret)) ::
  List.map (fun r => (reg_cell o r, x.(vu_regs) # r)) (regs_upto (max_reg_function f)).

Fixpoint store_cells (m: mem) (b: block) (l: list (Z * val)) : option mem :=
  match l with
  | nil => Some m
  | (ofs, v) :: l' =>
      match Mem.store Many64 m b ofs v with
      | Some m' => store_cells m' b l'
      | None => None
      end
  end.

(** [x] is the unit stored at [o] in block [b]. *)
Record unit_in (m: mem) (b: block) (o: Z) (f: function) (x: vunit) : Prop := {
  ui_status: Mem.load Many64 m b (cell o 0) = Some (Vlong (Int64.repr x.(vu_status)));
  ui_status_rng: 0 <= x.(vu_status) < Int64.modulus;
  ui_cmd: Mem.load Many64 m b (cell o 1) = Some (Vlong (Int64.repr x.(vu_cmd)));
  ui_cmd_rng: 0 <= x.(vu_cmd) < Int64.modulus;
  ui_pc: Mem.load Many64 m b (cell o 2) = Some (Vlong (Int64.repr (Zpos x.(vu_pc))));
  ui_pc_rng: Zpos x.(vu_pc) < Int64.modulus;
  ui_ret: Mem.load Many64 m b (cell o 3) = Some x.(vu_ret);
  ui_regs: forall r, Ple r (max_reg_function f) ->
           Mem.load Many64 m b (reg_cell o r) = Some (x.(vu_regs) # r);
  ui_undef: forall r, Plt (max_reg_function f) r -> x.(vu_regs) # r = Vundef;
}.

(** ** The devices *)

Section DEV.

(** The units: unit number -> function, and the offset of each unit's
    area in [D]. *)
Variable H: int -> option function.
Variable lay: int -> Z.

(** The cells of a unit. *)
Definition unit_size (f: function) : Z := 8 * (4 + Zpos (max_reg_function f)).

(** At an incoming call every unit is in its reset control state (idle,
    no command, [pc] 1, as [vreset]); its return value and registers are
    arbitrary.  Its area in [D] is writable.  The caller guarantees this. *)
Definition dev_ready (se: Genv.symtbl) (m: mem) : Prop :=
  exists bd, Genv.find_symbol se ursa_dev_ident = Some bd /\
    forall u f, H u = Some f ->
      (exists x, unit_in m bd (lay u) f x /\
                 vu_status x = st_idle /\ vu_cmd x = cmd_none /\ vu_pc x = 1%positive) /\
      Mem.range_perm m bd (lay u) (lay u + unit_size f) Cur Writable.

(** *** Clock cycles and bus accesses, on a memory *)

Inductive dtick (se: Genv.symtbl) (u i: int) (m m': mem) : Prop :=
  | dtick_intro f bd x x':
      H u = Some f ->
      Int.unsigned i = kreg_index KRstatus ->
      Genv.find_symbol se ursa_dev_ident = Some bd ->
      unit_in m bd (lay u) f x ->
      ~ vready x ->
      vtick f m x x' ->
      store_cells m bd (unit_cells (lay u) f x') = Some m' ->
      dtick se u i m m'.

Inductive dread (se: Genv.symtbl) (u i: int) (m: mem) (v: val) : Prop :=
  | dread_intro f bd x:
      H u = Some f ->
      Genv.find_symbol se ursa_dev_ident = Some bd ->
      unit_in m bd (lay u) f x ->
      (Int.unsigned i = kreg_index KRstatus -> vready x) ->
      v = vread x (Int.unsigned i) ->
      dread se u i m v.

Inductive dwrite (se: Genv.symtbl) (u i: int) (v: val) (m m': mem) : Prop :=
  | dwrite_intro f bd x x':
      H u = Some f ->
      Genv.find_symbol se ursa_dev_ident = Some bd ->
      unit_in m bd (lay u) f x ->
      vwrite f x (Int.unsigned i) v = Some x' ->
      store_cells m bd (unit_cells (lay u) f x') = Some m' ->
      dwrite se u i v m m'.

(** *** At the C interface *)

Definition setmem_c (q: c_query) (m: mem) : c_query :=
  cq (cq_vf q) (cq_sg q) (cq_args q) m.

Inductive mtick_c (se: Genv.symtbl) : c_query -> mem -> Prop :=
  | mtick_c_intro k b u i m m':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      dtick se u i m m' ->
      mtick_c se (cq (Vptr b Ptrofs.zero) (mmio_read_sig k) (Vint u :: Vint i :: nil) m) m'.

(** A read returns a value of the read function's result type (the
    register's value if it has that type, [Vundef] otherwise). *)
Inductive manswer_c (se: Genv.symtbl) : c_query -> c_reply -> Prop :=
  | manswer_c_read k b u i m v:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      dread se u i m v ->
      manswer_c se (cq (Vptr b Ptrofs.zero) (mmio_read_sig k) (Vint u :: Vint i :: nil) m)
                   (cr (Val.ensure_type v (xtype_of_kind k)) m)
  | manswer_c_write k b u i v m m':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      dwrite se u i v m m' ->
      manswer_c se (cq (Vptr b Ptrofs.zero) (mmio_write_sig k) (Vint u :: Vint i :: v :: nil) m) (cr Vundef m').

Inductive mreset_c (se: Genv.symtbl) : c_query -> c_query -> Prop :=
  | mreset_c_intro q:
      dev_ready se (cq_mem q) ->
      mreset_c se q q.

Program Definition mdev_c : mdevice li_c li_c := {|
  md_mem := cq_mem;
  md_setmem := setmem_c;
  md_mmio := mmio_query;
  md_tick := mtick_c;
  md_answer := manswer_c;
  md_reset := mreset_c;
|}.
Next Obligation.
  destruct q; unfold setmem_c; cbn. split; intros M; inv M; solve [econstructor 1; eauto | econstructor 2; eauto].
Qed.

(** *** At the Asm interface *)

(** The arguments of a call with signature [sg], as the calling
    convention places them. *)
Definition asm_args (sg: signature) (rs: Asm.regset) (m: mem) : list val :=
  List.map (fun p => Locmap.getpair p (CallConv.make_locset (fun r => rs (Asm.preg_of r)) m (rs (Asm.IR Asm.RSP))))
           (loc_arguments sg).

(** The reply: the result in the result register, back to the return
    address. *)
Definition asm_ret (sg: signature) (v: val) (rs: Asm.regset) : Asm.regset :=
  Asm.Pregmap.set Asm.PC (rs Asm.RA) (Asm.set_pair (map_rpair Asm.preg_of (loc_result sg)) v rs).

Definition setmem_asm (q: query Asm.li_asm) (m: mem) : query Asm.li_asm := (fst q, m).

Inductive mmio_asm (se: Genv.symtbl) : query Asm.li_asm -> Prop :=
  | mmio_asm_read k b rs m:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      mmio_asm se (rs, m)
  | mmio_asm_write k b rs m:
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      mmio_asm se (rs, m).

Inductive mtick_asm (se: Genv.symtbl) : query Asm.li_asm -> mem -> Prop :=
  | mtick_asm_intro k b rs m u i m':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_read_sig k) rs m = Vint u :: Vint i :: nil ->
      dtick se u i m m' ->
      mtick_asm se (rs, m) m'.

Inductive manswer_asm (se: Genv.symtbl) : query Asm.li_asm -> reply Asm.li_asm -> Prop :=
  | manswer_asm_read k b rs m u i v:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_read_sig k) rs m = Vint u :: Vint i :: nil ->
      dread se u i m v ->
      manswer_asm se (rs, m) (asm_ret (mmio_read_sig k) (Val.ensure_type v (xtype_of_kind k)) rs, m)
  | manswer_asm_write k b rs m u i v m':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig k) rs m = Vint u :: Vint i :: v :: nil ->
      dwrite se u i v m m' ->
      manswer_asm se (rs, m) (asm_ret (mmio_write_sig k) Vundef rs, m').

Inductive mreset_asm (se: Genv.symtbl) : query Asm.li_asm -> query Asm.li_asm -> Prop :=
  | mreset_asm_intro rs m:
      dev_ready se m ->
      mreset_asm se (rs, m) (rs, m).

Program Definition mdev_asm : mdevice Asm.li_asm Asm.li_asm := {|
  md_mem := snd;
  md_setmem := setmem_asm;
  md_mmio := mmio_asm;
  md_tick := mtick_asm;
  md_answer := manswer_asm;
  md_reset := mreset_asm;
|}.
Next Obligation.
  unfold setmem_asm; cbn. split; intros M; inv M; solve [econstructor 1; eauto | econstructor 2; eauto].
Qed.

End DEV.
