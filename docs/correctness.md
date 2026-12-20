# Correctness of Ursa Major — proof plan and status

This document explains, plainly, *what* we want to prove, *how* the
semantics of CompCert and Kôika are joined, and *where* each piece of the
proof lives. Status markers: ✅ proved (Qed), 🟡 in progress, ⬜ not yet stated.
There are **no admitted lemmas** in `ursa/theories`.

## 1. The theorem we want

Let `p` be a C program in which some functions are marked
`__attribute((hardware))`. Ursa Major produces

* `asm` — the software: CompCert x86-64 assembly in which each hardware
  function `f` has been replaced by a **stub**;
* `D = [d_f ...]` — one **hardware unit** per hardware function (a KIR
  design, compiled by Kôika to circuits).

The *system* is the CPU running `asm` connected to the units by MMIO.
Informally:

> **Every observable behavior of the system is an observable behavior of
> the source program `p`.**

"Observable behavior" is CompCert's: `Terminates(t, r)`,
`Diverges(t)`, `Reacts(T)` (infinite trace), `Goes_wrong(t)`, where traces
are sequences of I/O events (external calls such as `printf`, volatile
accesses). MMIO traffic between the CPU and the units is *internal* to the
system and must be invisible.

As in CompCert, this is phrased as *behavior inclusion* (backward
simulation), with the usual allowance that a source program that goes
wrong may be refined by anything.

The proof of the hardware side is structured in **three layers**:

* **Layer 1: the split (proved, §2).** The split, from an RTL program to
  RTL stubs plus hardware units, is correct with respect to
  *value-level* units: abstract machines that run the native
  instructions of the original RTL function on a register file of
  CompCert values, one instruction per clock cycle. This is the central
  lemma. It is a CompCertO open simulation, with no admitted lemmas.
* **Layer 2: the circuits (proved, §2b).** The circuits that Ursa Major
  generates, as KIR rules run once per clock cycle with their MMIO
  register map, refine the value-level units cycle by cycle. This joins
  CompCert values to bit vectors (§4) and RTL steps to clock cycles (§5).
  Together with Layer 1: `UrsaLayer2.ursa_split_circuits_correct`, with no
  admitted lemmas.
* **Layer 3: Kôika (proved, §2c).** The KIR rules are converted, in
  Rocq, to Kôika's typed syntax, and one Kôika `interp_cycle` of the
  converted rule (Kôika's own semantics, on Kôika bit vectors) commits
  the state of one KIR cycle. The device product of Kôika units
  therefore simulates the source program:
  `UrsaLayer3.ursa_split_koika_correct`, with no admitted lemmas and no
  axioms beyond Layer 2's.

Everything is phrased in the open (CompCertO) form of §1b. The device
product turns any open-simulation-verified compiler for the CPU side into
an end-to-end result (§2.5).

## 1b. The open form: Ursa Major in CompCertO

Ursa Major builds on **CompCertO** (Koenig & Shao, PLDI 2021), the
maintained successor of Compositional CompCert (Stewart et al., POPL 2015).
In CompCertO a program component is an *open semantics*
`L : semantics liA liB`. It answers incoming queries of language
interface `liB` and may suspend on outgoing queries of interface `liA`.
For C-level components both are `li_c`: a query is (function pointer,
signature, arguments, memory), and a reply is (return value, memory).
Compiler correctness is a forward simulation `L1 ≤ L2` between such
components, parameterized by simulation conventions on both interfaces.
Simulations compose vertically (pass after pass) and horizontally
(component with component).

**Port.** The latest CompCertO (SJTU-PLV/CompCert, branch
`Direct-CompCertv3.13`) is based on CompCert 3.13 and Coq ≤ 8.16, while
Ursa Major uses CompCert master and Rocq 9.3. Its framework is therefore
ported into `ursa/theories`, without modifying CompCert's own files:

| file | from CompCertO | content |
|---|---|---|
| `LanguageInterface.v` | `common/LanguageInterface.v` | language interfaces (`li_c`, `li_null`, `li_wp`), calling conventions, `cc_id`, `cc_compose` |
| `OpenSmallstep.v` | `common/Smallstep.v` | open LTS and semantics, forward simulations with conventions, simulation diagrams, identity, vertical composition, receptiveness and determinacy |
| `OpenLinking.v` | `common/SmallstepLinking.v` | horizontal composition of open semantics |

CompCertO's symbol tables (`Genv.symtbl`, from its modified Globalenvs)
become CompCert master's `Senv.t`. A CompCertO-style global environment
is rebuilt from a symbol table and a program (`OpenGenv.v`). The
CKLR-indexed conventions (memory injections such as `injp`) are not ported
yet: they need CompCertO's `cklr/` library and the coqrel library (coqrel
itself builds on Rocq 9.3 unchanged).

The open components used by the central lemma:

1. `RTLo.semantics p : semantics li_c li_c` (`RTLopen.v`) is RTL as an
   open component. Calls to external functions become outgoing queries
   instead of being executed.
2. `product … L` (`UrsaDevice.v`) is the **device product**, a
   hardware-encapsulation operator. Outgoing MMIO calls of `L`
   (`__ursa_mmio_*`) never leave the product. While the device is not
   ready to answer, it takes internal steps (clock ticks); then it
   answers. Every other outgoing call (`printf`, library functions, other
   components) remains an outgoing call. The device state is private.
3. ✅ `product_fsim_cc`: the device product preserves open simulations
   for any conventions `ccA` (outgoing) and `ccB` (incoming), provided
   `ccA` is *MMIO-transparent*. That means it relates MMIO calls only to
   MMIO calls, and the device answers related MMIO calls with related
   replies. `cc_id` is MMIO-transparent (`cc_id_mmio_transparent`).

What this gives, academically: **hardware units are CompCertO components
with private state**, linked to the CPU-side program by an operator that
preserves open simulations. The split is verified once, at RTL, and
composes with a verified compiler for the CPU side, with separately
compiled C components (CompCertO horizontal composition) and, in
principle, with other languages that have CompCertO semantics.

## 2. The central lemma (proved, no admits)

### 2.1 Statement

`ursa/theories/UrsaSplitproof.v`:

```coq
Theorem ursa_split_correct p tp designs:
  ursa_split p = OK (tp, designs) ->
  forward_simulation cc_id cc_id
    (reserve_mmio (RTLo.semantics p))
    (vproduct (units_of designs) (RTLo.semantics tp)).
```

In words: if the split turns the RTL program `p` into the program `tp`,
in which each hardware function is replaced by its stub, and into the
hardware `designs`, then every behavior of `p` as an open component is a
behavior of `tp` running together with one value-level unit per hardware
function. All MMIO traffic is internal to the product and invisible.

`Print Assumptions ursa_split_correct` lists only CompCert's standard
axioms (functional extensionality, excluded middle, the external-function
and inline-assembly semantics, `Archi.win64`) and four *uninterpreted*
OCaml-side parameters. These are the choice of hardware functions
(`is_hardware_function`), unit numbering (`unit_id_of`) and the two MMIO
symbol names. The theorem holds for every choice of them. The checks that
make it hold, such as distinct unit numbers and declared MMIO functions,
are performed by `ursa_split` itself.

### 2.2 The device: value-level units

`UrsaDevice.v`. A unit (`vunit`) has a status (IDLE, BUSY, UPCALL, DONE),
a command register (START, RESUME), a program counter, a return value and
a register file `regset` of CompCert values. The device is `int -> vunit`
(unit number to unit), and each unit is bound to the RTL function it
implements (`units_of designs`). One clock cycle (`vtick`) is:

* START or RESUME: become BUSY (at the entry point for START, at `pc` for
  RESUME);
* a **native** instruction (`Inop`, `Iop` that `RTLtoKIR` translates,
  `Icond` and `Ijumptable` with translatable conditions): execute it, with
  CompCert's own `eval_operation`/`eval_condition`, and move to its
  successor;
* an **upcall** instruction (memory access, call, tail call, builtin,
  untranslatable operation): stop with status UPCALL at that `pc`;
* `Ireturn`: stop with status DONE and the return value in `ret`.

MMIO reads and writes (`vanswer`) access the status, `pc`, `ret` and
pseudo-register `r` at index `16 + r`, as in the generated hardware. A
write must fit its register: commands below 4 (two bits), and `pc` a node
of the function (`1..max_pc`, which fits the hardware `pc`). The device
refuses other writes (it gets stuck), so they are not behaviors of the
system. The stubs never make them: they write only START and RESUME, and
successor nodes, and `ursa_split` checks that successors and the entry
point are at most `max_pc`. At reset (`vinit`) every unit is idle, with
no command, `pc = 1` and undefined registers, which is the reset state
of the circuits.
The device ticks only while the CPU polls the status of a unit that is
not ready. That choice makes the product deterministic. Since a unit's
state is observable only through MMIO, it is no loss of generality.

### 2.3 The simulation invariant

Software functions run in lock step (same code in `p` and `tp`). A
source activation of a hardware function `f` at `pc` with registers `rs`
is matched by a target where:

* the stub of `f` is pending on a status read of its unit, in a frame
  with the same stack block and memory;
* the unit is at `pc`: either BUSY there, or not BUSY with RESUME at `pc`,
  or not BUSY with START, before the entry point;
* the unit's registers agree with `rs` on the registers **live at `pc`**
  (CompCert's strict liveness analysis), and dead registers may hold
  anything;
* every other unit is ready (idle, no command pending).

Suspended frames of `f`, which made a call through the stub, are matched
by stub frames whose pseudo-registers agree with the source on the
registers live after the call. The stub saves exactly these (via MMIO
reads) before the call and restores them after. This is how
**re-entrance** (recursion, callbacks into `f`) is handled with a single
unit per function: `match_stackframes` generalizes CompCert's.

### 2.4 Proof cases

* **native instruction**: the source takes one step. The target takes
  one tick of the unit plus the polling loop of the stub. Liveness gives
  the invariant at the successor.
* **upcall instruction**: the unit stops. The stub reads `pc` and, in its
  dispatch tree, the registers used by the instruction (MMIO reads return
  exactly `rs r` for live `r`). It executes *the same RTL instruction*,
  with the same register numbering, frame, addresses, callee and events.
  It writes the defined register back and RESUMEs the unit at the
  successor.
* **call made by `f`**: as an upcall, but the stub first saves the
  registers live after the call into its own frame (`msf_hw`). When the
  callee returns, it writes them back with the result and resumes.
* **tail call made by `f`**: the stub performs the tail call itself, after
  freeing the same frame.
* **call into `f`**: the stub allocates the same frame, writes the
  parameters and every register live at entry, then STARTs the unit.
* **return of `f`**: the unit goes DONE; the stub reads `ret`, frees the
  frame and returns.

The diagram is a plus-diagram (`fsim_order` empty): every source step is
matched by at least one target step, so no measure is needed.

### 2.5 Composition with a CPU-side compiler

```coq
Corollary ursa_split_compose_cc p tp designs Ltp ccA ccB:
  ursa_split p = OK (tp, designs) ->
  mmio_transparent (vtick_q (units_of designs)) (vanswer (units_of designs)) ccA ->
  forward_simulation ccA ccB (RTLo.semantics tp) Ltp ->
  forward_simulation (cc_id @ ccA) (cc_id @ ccB)
    (reserve_mmio (RTLo.semantics p)) (vproduct (units_of designs) Ltp).
```

Any verified back end for the stubs' program (for instance CompCertO's
RTL → Asm, once ported) yields the end-to-end result for the CPU side
(`ursa_split_compose` for `cc_id`), and the units stay as they are.

### 2.6 Modelling decisions and what they assume

* **MMIO functions are reserved.** `reserve_mmio` makes a source call to
  `__ursa_mmio_*` undefined behavior (the source gets stuck). The C front
  end declares these functions only for the stubs' benefit.
* **Compiler-side checks.** `transl_stub` refuses functions whose
  register or node numbers do not fit the MMIO index space (`stub_bounds_ok`),
  and builtins with split-long results (`BR_splitlong`), on which CompCert's
  liveness and RTL semantics disagree. Real programs never meet the
  first limit; x86-64 RTL never produces the second.
* **Pointers in units.** Value-level units compute on CompCert values,
  pointers included. The circuits compute on concrete addresses; Layer 2
  relates the two under the `realizes` assumption (§2b, §4).
* **Concurrency.** The unit runs only while the CPU polls. On real
  hardware it runs concurrently with the CPU, but the stub does nothing
  else while the unit is busy, so the observable behavior is the same.
  This is part of the Layer-2/bus specification (§6).

## 2b. Layer 2: the circuits refine the value-level units (proved, no admits)

### 2b.1 Statement

`ursa/theories/UrsaLayer2.v`:

```coq
Theorem circuit_fsim base designs L:
  designs_ok designs ->
  forward_simulation cc_id cc_id (vproduct (units_of designs) L) (cproduct base designs L).

Theorem ursa_split_circuits_correct base p tp designs:
  ursa_split p = OK (tp, designs) ->
  forward_simulation (cc_id @ cc_id) (cc_id @ cc_id)
    (reserve_mmio (RTLo.semantics p))
    (cproduct base designs (RTLo.semantics tp)).
```

`cproduct` is the device product (the same `product` construction as in
Layer 1) whose devices are the *generated circuits*:

* the state of a unit is a KIR register state (`kstate`: `cmd`,
  `status`, `pc`, `ret`, pseudo-registers as integers of their widths);
  at reset every unit is in `kinit` (`pc = 1`, everything else 0), and
  `hwgen` gives the Kôika registers these reset values;
* a clock cycle is one execution of the unit's rule,
  `kcycle (kreg_width kd) (kd_rule kd)`, where `kd` is the design the
  compiler emitted for that unit;
* a bus read of register index `idx` returns a value encoded by the
  register's 64 bits (`kread`), and a bus write stores the bits of the
  value written, masked to the register's width (`kwrite`).

`designs_ok` (each design is `transl_function id f` for a function that
passed `stub_bounds_ok`) holds for every output of `ursa_split`
(`ursa_split_designs_ok`). `Print Assumptions ursa_split_circuits_correct`
lists the same axioms and parameters as `ursa_split_correct` (§2.1),
plus the classical axioms on the reals that CompCert's floats use.

### 2b.2 Values and addresses

A unit register holds a value `v` when `encodes (penc base) v z` holds
(§4). Pointers are concrete addresses: `penc base b o z` says
`z = (base b + Ptrofs.unsigned o) mod 2^64`, for a placement `base` of
CompCert's memory blocks at addresses. Pointer arithmetic (`Olea`,
`Oleal`, `Oaddl` with a pointer, pointer difference within a block) needs
nothing more. Pointer *comparisons* do. CompCert defines them only for
valid pointers, and the circuit compares addresses. They agree when the
memory is **realized** by `base` (`UrsaCircuit.realizes`):

* every weakly valid pointer (valid, or one past the end) lies strictly
  between 0 and 2^64;
* valid pointers into different blocks have different addresses.

This is an assumption about the machine. The placement of blocks at
addresses that the real system uses (stack frames, globals, heap) must
realize every memory of the run. Accordingly, the circuit's cycle is
specified only when the memory of the polling query is realized by
`base`. Otherwise it is unconstrained (any next state), and no claim is
made about the hardware. The theorem holds for every `base`.

### 2b.3 Proof

* **Datapath** (`UrsaCircuit.v`): for every operation that `RTLtoKIR`
  translates, `tr_operation_correct` shows that if the argument registers
  encode `rs##args`, the generated expression evaluates to bits that
  encode `eval_operation op rs##args m` (in a realized memory, for the
  comparisons). `tr_condition_correct` shows the same for conditions,
  including unsigned 64-bit comparisons of pointers. These cover 32/64-bit
  integer arithmetic, logic, shifts and rotations, high multiplications,
  divisions by powers of two (`shrx`), extensions, address computations
  and comparisons. Floating-point negation and absolute value are upcalls,
  not native.
* **Dispatch** (`UrsaUnit.tr_code_correct`): the balanced tree of `pc`
  comparisons (and the linear chain at the leaves) selects exactly the
  instruction at `pc`, because node numbers are distinct and fit the
  `pc` register (`pc_width`).
* **One cycle** (`UrsaUnit.unit_tick`): each `vtick` of a value-level
  unit is matched by one `kcycle` of its circuit, preserving `unit_enc`.
  `unit_enc` means status, command and `pc` are equal, `ret` and every
  pseudo-register encode their values, and status, command and `pc` are
  in range. The cases are START, RESUME, upcall, `Inop`, native `Iop`,
  native `Icond`, `Ijumptable` (the mux chain over the table) and
  `Ireturn`.
* **Bus** (`UrsaUnit.kread_correct`, `kwrite_correct`): reads return
  bits that encode `vread`; writes that `vwrite` accepts preserve
  `unit_enc`.
* **Product** (`UrsaLayer2.circuit_fsim`): lock-step simulation of the
  two products. The CPU side is identical. Device ticks and bus answers
  are matched by the lemmas above, and in unrealized memories by the
  canonical encoding of the next value-level state.

## 2c. Layer 3: Kôika (proved, no admits)

### 2c.1 Statement

```coq
Theorem ursa_split_koika_correct base p tp designs:
  ursa_split p = OK (tp, designs) ->
  forward_simulation (cc_id @ cc_id) (cc_id @ cc_id)
    (reserve_mmio (RTLo.semantics p))
    (kproduct base designs (RTLo.semantics tp)).
```

`kproduct` (`UrsaLayer3.v`) is the device product whose units are Kôika
register files. A unit's state is a pair of its design and an
`env_t ContextEnv` over Kôika registers `index n`: `cmd`, `status`, `pc`,
`ret`, then one register per pseudo-register of the design (`kd_regs`),
of widths 2, 2, `pc_width`, 64, 64… A tick runs Kôika's `interp_cycle`
on the converted rule, under the scheduler `Try rule Done Done`, in a
realized memory (as in Layer 2). Bus reads and writes go to the
register the index names. A read of a register the unit lacks may return
anything, and a write to it is dropped.

### 2c.2 The conversion (`KIRtoKoika.v`)

`conv`/`conva` map KIR to Kôika's typed actions, constructor for
constructor: `KZExt` becomes a `Slice` (zero-extension or truncation);
`KSExt w'` a `Slice` of `SExt`; KIR's modular `KMul` the low `Slice` of
Kôika's full-width `Mul`; `KConcat` Kôika's `Concat` (width `w2 + w1`); a
mux condition `c` becomes `c != 0`; a write `Write P0` of a `Slice` to the
register's width. Operands whose widths Kôika requires to agree are cast
by a decidable width test; the conversion fails if a test fails or a
register is missing.

`KIRwf.kd_wf` is the same test, done statically on KIR, without Kôika.
`HWStub.transl_stub` runs it, so the compiler refuses a design that would
not convert. No test program triggers this. `conva_wf` proves that a
design passing it converts.

### 2c.3 Proof

* **Bits as integers** (`UrsaBits.v`): `bz` (unsigned) and `sv`
  (two's-complement) values of Kôika bit vectors, and the value of every
  primitive the conversion uses, in KIR's integer vocabulary.
* **Expressions** (`KIRtoKoika.conv_ok`): Kôika's `interp_action` of a
  converted expression returns the bits of KIR's `eval_kexpr` value,
  reading registers at port 0, so from the start-of-cycle state, as KIR
  does. It adds only port-0 reads to the log.
* **Actions** (`conva_ok`): invariant on the rule log. For each
  register, the log's writes are either none (KIR has not written it,
  and its value is unchanged) or exactly one port-0 write of KIR's new
  value. KIR's double write fails exactly when Kôika's `may_write`
  refuses.
* **Cycle** (`cycle_ok`): `commit_update` of the rule's log yields the
  state of `kcycle`, on every register the unit has. It is closed under
  the global context: no axioms.
* **Product** (`UrsaLayer3.koika_fsim`): lock-step simulation of the
  value-level product by the Kôika product. Layer 2's KIR states serve
  as witnesses: `unit_tick`, the bus lemmas, and the canonical encoding
  in unrealized memories.

## 3. The end-to-end theorem (proved, no admits)

All in `ursa/theories-o` (on CompCertO). `ursa/theories-o/UrsaEnd.v`:

```coq
Theorem ursa_correct p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1 tp,
    SimplExpr.transl_program p = OK p1 /\
    transf_rtl_backend tp = OK asm /\
    forward_simulation
      (cc_c_level @ wt_c @ cc_c injp @ cc_compcert_dom)
      (cc_c_level @ wt_c @ cc_dev (ursa_units designs) (ursa_layout designs)
         @ cc_compcert_cod)
      (reserve_mmio (Clight.semantics1 p1))
      (mproduct (mdev_asm (ursa_units designs) (ursa_layout designs)) (Asm.semantics asm)) /\
    (forall base,
      forward_simulation (cc_c_level @ wt_c) (cc_c_level @ wt_c)
        (reserve_mmio (Clight.semantics1 p1))
        (kproduct base designs (RTL.semantics tp))).
```

In words: the C program (after `SimplExpr`, with direct calls to the
MMIO functions reserved) is simulated by the compiled assembly program
running next to the memory-mapped hardware units, and those units are
implemented by the generated Kôika circuits.

`dune build` checks that `Print Assumptions ursa_correct` lists only the
axioms in `ursa/build/allowed-axioms.txt`. These are CompCert's and
CompCertO's parameters (implemented in OCaml), the classical axioms CompCert uses,
and Ursa Major's four uninterpreted parameters (§2.1). An admitted
lemma would show up as a new axiom and fail the build.

### 3.1 The chain

| stage | theorem | conventions (outgoing / incoming) |
|---|---|---|
| Clight → RTL `p13`, MMIO reserved | `UrsaFront.front_fsim`, `reserve_fsim` | `cc_c_level` / `cc_c_level` |
| `p13` → split `tp` ⊗ value-level units | `UrsaSplitproof.ursa_split_correct_typed` + `source_invariant_fsim` | `wt_c` / `wt_c` |
| value-level units → memory-resident units (RTL `tp`) | `UrsaBridge.bridge_fsim` | `cc_c injp` / `cc_dev` |
| RTL `tp` ⊗ device → Asm ⊗ device | `UrsaBack.backend_mfsim` | `cc_compcert_dom` / `cc_compcert_cod` |

`cc_c_level = ro @ wt_c @ injp`. `cc_dev` is `cc_c injp` with two
additions. Its incoming query also requires `dw_ready`: the device block
`ursa_dev_ident` holds every unit at `ursa_layout`, idle, writable and
out of reach of the source. Its reply relation protects the device area
(`injp_acc_mod`).

### 3.2 Why a memory-resident device

The device state persists between MMIO calls, and it can hold pointers:
registers of a hardware function hold addresses that the CPU later
dereferences in upcalls. The back-end conventions relate source and
target values through a memory injection, which belongs to the world of
each external call. CompCertO's simulation interface does not say that
the injection of one external call extends that of the previous one. So
a pointer written into a ghost unit at one MMIO call could not be related
at a later one. In CompCertO, state that persists across external calls
must live in memory, where the memory relation of each call carries it.

* `UrsaMProduct.v`: the generic memory-resident product `mproduct D L`,
  and `mproduct_fsim`, which lifts any simulation whose conventions are
  *transparent* for the device to the products.
* `UrsaMDev.v`: unit `u` occupies Many64 cells of `ursa_dev_ident` at
  offset `lay u` (status, command, pc, return value, pseudo-registers).
  A clock cycle or bus access decodes the unit, applies
  `vtick`/`vread`/`vwrite`, and stores it back. Instances `mdev_c` and
  `mdev_asm`. Reads return `Val.ensure_type v t`.
* `UrsaMDevRel.v`, `UrsaMTransp.v`, `UrsaMStruct.v`: the device is
  transparent for every CKLR, `ro`, `wt_c`, and
  `cc_c_locset @ cc_locset_mach @ cc_mach_asm`. On x86-64 the MMIO
  functions take their arguments in registers.
* `UrsaBack.v`: CompCertO's back end under `cc_compcert_dom`/`cod`, then
  `backend_mfsim`.
* `UrsaBridge.v`: the bridge. It is a custom RTL simulation under
  `injp`. Its invariant relates the ghost units to the memory cells
  (`devrel`), and `RTLrel.step_rel` handles internal steps.
* `UrsaEnd.v`: the layout `ursa_layout` (units one after another, so
  their areas are disjoint) and the bridge's hypotheses derived from
  `ursa_split`: bounds, and declared MMIO functions.

### 3.3 Typing

The memory device normalizes reads with `ensure_type`. So the ghost
device must return well-typed values: `vproduct_t` (in `UrsaDevice.v`)
answers a read only when `Val.has_type v t` holds. `vproduct_t_fsim`
shows that it refines the untyped `vproduct`. Layer 1 proves this for
RTL states satisfying the principal typing invariant `pt_state` of
`UrsaTyping.v`. Two compiler checks make the reads exact:
* `transl_stub` refuses hardware functions with an `Tany32`/`Tany64`
  register (`types_exact`);
* stubs no longer read back the result register of a call after an
  upcall.

`ursa_split_wt` derives `wt_program p13` from `wt_program tp`, which
holds because `tp` passes Allocation. Software functions are shared with
`tp`, and hardware functions pass `type_function` in `transl_stub`.

### 3.4 What the theorem assumes, and what is left

* **The device block.** `cc_dev`'s incoming precondition `dw_ready` is
  an obligation of the caller of the compiled code. It says the device
  block holds the units, idle, at `ursa_layout`. The running system
  realizes the device as the MMIO bus (§6), not as a C global, and the
  generated header does not declare `ursa_dev`.
* **Kôika at the Asm level: blocked by the framework.** The second
  conjunct relates the units to the Kôika circuits at the RTL level
  (`kproduct` with RTL `tp`). It cannot be moved below the back end in
  this version of CompCertO, for two reasons:
  1. *Concrete addresses.* A Kôika register holds bits. A pointer
     crosses the bus as `base b + ofs` (§2b.2). For a bit-level device
     to commute with a pass, the pass's memory injection `f` must agree
     with `base`: `base (f b) = base b - delta`. No CompCert CKLR
     carries this, so every back-end proof would have to be redone
     under a "concrete" injection.
  2. *No accessibility across external calls.* `fsim_match_external`
     gives each external call a fresh world, with no accessibility from
     the previous call's world (§3.2). So a device copy on the Asm side,
     ghost or a snapshot of the cells, cannot be related to its value at
     the previous MMIO call. For the same reason, the Asm program cannot
     be shown not to write the device block between MMIO calls. That
     fact is known only through the bridge's `injp` protection, and it
     does not survive composition.
  Closing this needs a CompCertO whose simulations track world
  accessibility across external calls, as in the later
  concurrent/direct-refinement CompCertO work, together with an
  injection that respects concrete addresses at the Asm level. The
  device specification used at the Asm level (`mdev_asm` applies
  `vtick`/`vread`/`vwrite`) is the one that Layers 2–3 prove the
  circuits implement, for every `base`.
* **Preconditions of the convention.** `cc_dev`'s `dw_ready` (the device
  block holds idle units) is a precondition on incoming calls, like
  `ro` and `wt_c` in CompCertO's own conventions. An open semantics has
  no initial memory to discharge it from.
* **Re-entrancy.** The environment must not touch the device area
  (`injp_acc_mod`). So a callback into the system that uses hardware
  while a unit is suspended in an outgoing call is not covered.
  Recursion inside the system is covered, because stubs save live
  registers.

## 3b. The closed (whole-program) form

An earlier draft phrased correctness as whole-program behavior inclusion,
erasing MMIO events from CompCert traces (Lightbulb-style; see
`Device.v`, which keeps the trace-level device LTS and erasure). The open
form above supersedes it: it is compositional and reuses CompCertO's
framework. The admitted statements of that draft (`HWStubproof.v`,
`UrsaCorrectness.v`, `UrsaOpen.v`) were removed when the central lemma
was proved.

## 4. Joining the *values*: CompCert `val` vs. hardware bits

CompCert values are abstract (`Vint`, `Vlong`, `Vfloat`, `Vsingle`,
`Vptr b ofs`, `Vundef`); hardware registers hold 64-bit vectors. The
relation `encodes v z` (`ursa/theories/RTLtoKIRproof.v`) is:

| CompCert value | hardware register (64 bits) |
|---|---|
| `Vint n`    | `Int.unsigned n` (zero-extended) |
| `Vlong n`   | `Int64.unsigned n` |
| `Vfloat f`  | `Int64.unsigned (Float.to_bits f)` |
| `Vsingle f` | `Int.unsigned (Float32.to_bits f)` |
| `Vundef`    | anything |
| `Vptr b o`  | `concrete b + Ptrofs.unsigned o` (see below) |

**Integers and floats** are straightforward: each datapath lemma says
"if the argument registers encode `v1, v2` then one KIR evaluation of the
generated expression encodes `eval_operation op [v1; v2]`". Proved for a
first batch of operations (`Omove`, `Ointconst`, `Olongconst`, `Osub`,
`Omul`, `Oand`, `Oor`, `Oxor`) and for every integer comparison and mask
test (`tr_condition_correct_int`) ✅. The remaining integer operations
follow the same pattern ⬜.

**Pointers are the hard part.** The hardware computes with concrete
addresses (it adds offsets to pointers, compares them, copies them).
CompCert's memory model has no concrete addresses. Options, in order of
preference:

1. *Keep pointers opaque in hardware.* A pointer value may only be
   **copied** by the hardware (`Omove`, passing to upcalls). All pointer
   *arithmetic* (`Oleal`/`Olea` on pointers, `Oaddlimm` on a pointer,
   pointer comparisons) becomes an upcall. Then `encodes (Vptr b o) z`
   can be *any* injective token and needs no concrete addresses at all:
   the CPU-side stub only ever gives the hardware values it got from the
   hardware, and the relation is a **bijection between tokens and
   pointer values** maintained as a ghost state. This requires a static
   *pointer analysis* in `RTLtoKIR` (RTL types do not distinguish `Tptr`
   from `Tlong` on x86-64; CompCert's `ValueAnalysis` provides `Ptr`
   abstract values that can serve). Cost: pointer-chasing loops do one
   upcall per address computation.
2. *Concrete addresses via a quasi-concrete memory model* (Kang, Hur,
   Mansky, Garbuzov, Zdancewic, Vafeiadis, PLDI'15) or CompCertS (Besson,
   Blazy, Wilke). The hardware may then do pointer arithmetic natively.
   Large proof effort (re-proving the back end against such a model), not
   planned.

**What the proof does.** Neither: the circuits compute on concrete
addresses, as implemented, and Layer 2 (§2b) assumes that the memories of
the run are *realized* by a placement `base` of blocks at addresses
(`UrsaCircuit.realizes`). Pointer arithmetic needs no assumption.
Pointer comparisons need valid pointers to be non-null and pairwise
distinct across blocks. This is weaker than a quasi-concrete memory
model: the CPU side keeps CompCert's abstract memory. The assumption is
stated about the machine, and option 1 remains a way to remove it, at the
cost of upcalls for pointer comparisons.

**Integers and floats.** The datapath lemmas now cover every operation
and condition that `RTLtoKIR` translates (`UrsaCircuit.v`). To keep the
proof within CompCert's existing lemmas, two translations were changed:
signed division by a power of two (`shrx`) uses the sign-mask bias of
`Int.shrx_shr_2` / `Int64.shrx'_shr_2`, and floating-point negation and
absolute value became upcalls.

## 5. Joining the *time*: Kôika cycles vs. RTL steps

KIR (`ursa/theories/KIR.v`) is given a cycle semantics `kcycle rule st = Some st'`
mirroring Kôika's one-rule-at-a-time semantics for a design with **one
rule** and **only port-0 reads/writes**: reads see the beginning-of-cycle
state, writes are applied at the end of the cycle, a register is written at
most once (else the rule aborts). With a single rule, Kôika's ORAAT
semantics, its log-based semantics and the circuit semantics all
coincide (Kôika's own theorem, `Koika.CompilerCorrectness`).

Remaining obligations on this side:

* ✅ **KIR → Kôika** (`ursa/theories/KIRtoKoika.v`, §2c):
  `kcycle rule st = Some st'` implies that Kôika's `interp_cycle` of the
  converted rule maps the encoding of `st` to that of `st'`.
* ✅ **Write-once** (`RTLtoKIRproof.unit_rule_write_once`): the
  generated rule never writes a register twice on any path, so `kcycle`
  never fails.
* **Kôika circuits → Verilog:** Kôika's compiler to circuits is verified;
  its Verilog printer and the Cuttlesim C++ backend are *not* — they are
  in the trusted base, like CompCert's assembler and linker.

## 6. Trusted computing base

* CompCert's TCB (parser before C AST? no — CompCert's elaborator, the
  assembler, linker, the OCaml extraction).
* `C2C` recognizes the `hardware` attribute (unverified OCaml, trivial).
* The OCaml printer `ursa/hwgen` that emits the Kôika design. It mirrors
  `KIRtoKoika.conv` constructor for constructor (Kôika's own type checker
  re-checks its output), but it is not the extracted conversion. This includes the
  hardware register allocation (design.md §5b). Its proof obligation is
  the standard one: two pseudo-registers that share a physical register
  are never both live (strictly) at the same node, and every register the
  stub reads at an upcall is live there. This suits translation
  validation, as for CompCert's own register allocator (an unverified
  coloring with a verified checker).
* Kôika's Verilog/Cuttlesim backends; the MMIO bus (`ursa_sim.cpp`) in
  simulation, or the bus fabric on a real SoC.
* **Realized memories** (§2b.2): the addresses at which the system
  places stack frames, globals and heap blocks keep valid pointers
  non-null and distinct across blocks, in every memory of the run.
* The bus: a read returns the register's bits, which the CPU side
  interprets as the value they encode (for pointers, through the same
  placement); a write stores the bits of the value written.
* The MMIO external functions are assumed to behave as the device of
  §2.2 (this is the *specification* of the bus). The specification
  includes that the CPU observes a unit only through MMIO, so running
  the unit concurrently with the polling stub is equivalent to ticking
  it during the polls.
* Unit numbers (`HWStub.unit_id_of`, a hash) must be distinct on the
  hardware functions of a program. `ursa_split` checks this and refuses
  the program otherwise, so the central lemma assumes nothing about the
  hash.

## 7. Files

| file | content | status |
|---|---|---|
| `ursa/theories/LanguageInterface.v`, `OpenSmallstep.v`, `OpenLinking.v` | CompCertO framework, ported to CompCert master and Rocq 9.3 (§1b) | ✅ CompCertO's proofs carried over |
| `ursa/theories/OpenGenv.v` | CompCertO-style global environment from a symbol table | ✅ |
| `ursa/theories/RTLopen.v` | RTL as an open component | ✅ (definitions) |
| `ursa/theories/UrsaDevice.v` | device product, `product_fsim_cc`, value-level units | ✅ |
| `ursa/theories/KIR.v` | KIR syntax, cycle semantics `kcycle` | ✅ (definitions) |
| `ursa/theories/RTLtoKIR.v` | translation to KIR | ✅ (definitions) |
| `ursa/theories/HWStub.v` | stub generation | ✅ (definitions) |
| `ursa/theories/UrsaStubspec.v` | structural specification of the generated stubs, proved for `transl_stub` | ✅ |
| `ursa/theories/UrsaCompiler.v` | pipeline, `ursa_split` | ✅ (definitions) |
| `ursa/theories/UrsaSplitproof.v` | **the central lemma** `ursa_split_correct`, composition corollaries | ✅ no admits |
| `ursa/theories/RTLtoKIRproof.v` | value encoding; first datapath lemmas; write-once | ✅ |
| `ursa/theories/UrsaCircuit.v` | pointer encoding, `realizes`; `tr_condition_correct`, `tr_operation_correct` for every translated condition and operation | ✅ no admits |
| `ursa/theories/UrsaUnit.v` | dispatch tree; `unit_tick` (one `vtick` = one `kcycle`); bus register map (`kread`, `kwrite`), reset state | ✅ no admits |
| `ursa/theories/UrsaLayer2.v` | circuit device product `cproduct`; `circuit_fsim`; **`ursa_split_circuits_correct`** (Layers 1 + 2) | ✅ no admits |
| `ursa/theories/Device.v` | trace-level MMIO events, device LTS, erasure (closed form, §3b) | ✅ definitions, basic lemmas |
| `ursa/theories/KIRwf.v` | static width check `kd_wf`, run by the compiler | ✅ (definitions) |
| `ursa/theories/UrsaBits.v` | Kôika bit-vector primitives as integers | ✅ no admits |
| `ursa/theories/KIRtoKoika.v` | conversion to Kôika typed syntax; `conv_ok`, `conva_ok`, `cycle_ok` (against Kôika's `interp_cycle`), `conva_wf` | ✅ no admits, no axioms |
| `ursa/theories/KoikaUnit.v` | a design's Kôika register file, reset, bus, `krel` | ✅ no admits |
| `ursa/theories/UrsaLayer3.v` | Kôika device product `kproduct`; `koika_fsim`; **`ursa_split_koika_correct`** (Layers 1 + 2 + 3) | ✅ no admits |
| `ursa/theories-o/UrsaTyping.v` | principal RTL typing invariant `pt_state`, preserved by RTL and `reserve_mmio` | ✅ no admits |
| `ursa/theories-o/UrsaFront.v` | front end and RTL optimizations, `reserve_fsim`, `ursa_rtl_system_correct` | ✅ no admits |
| `ursa/theories-o/UrsaMProduct.v`, `UrsaMDev.v`, `UrsaMDevRel.v`, `UrsaMTransp.v`, `UrsaMStruct.v` | memory-resident device and its transparency for CompCertO's conventions | ✅ no admits |
| `ursa/theories-o/UrsaBack.v` | back end, `backend_mfsim` | ✅ no admits |
| `ursa/theories-o/UrsaBridge.v` | ghost device ⊑ memory-resident device, `bridge_fsim` | ✅ no admits |
| `ursa/theories-o/UrsaEnd.v` | layout, **`ursa_correct`** (end to end) | ✅ no admits, axioms checked by the build |
