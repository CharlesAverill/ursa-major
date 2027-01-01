# Correctness of Ursa Major — proof plan and status

This document explains, plainly, *what* we want to prove, *how* the
semantics of CompCert and Kôika are joined, and *where* each piece of the
proof lives. Status markers: ✅ proved (Qed), 🟡 in progress, ⬜ not yet stated.
There are **no admitted lemmas**. The end-to-end theorems are proved on
CompCertOC, and `dune build` checks their axioms.

## 0. The theorems

A setting of the compiler is `fast: option options`: `None` is the default,
`Some opts` is `-fhw-fast` with its options. `compile fast` is the compiler.
There is one theorem of each kind, for every setting that is `proved`: all
but `-fhw-memport` and its FPU ports, which are off unless asked for
(`UrsaTheorem.v`, `UrsaMain.v`).

**The theorem is `ursa_processor`** (`UrsaProcessor.v`, §6b): the compiled program on any processor that implements CompCert's
assembly, next to the netlists of its units and of their wrappers and the memory behind their port, for `-fhw-fast` without
floating point, for finite and infinite runs. Its statement is settled (2026-12-26). What it assumes of the CPU and the memory is
written in it, and what is left out is a list ([roadmap.md](roadmap.md), "Beyond the theorem").

The others in this table are of two kinds. Some are steps to it, each about a system closer to the board than the one before
(`ursa_hardware`, `ursa_board`, `ursa_board_endless`, `ursa_board_net_runs`). Some say something that it doesn't: every strategy
for CompCert's own CPU (`ursa_main`), any setting and floating point (`ursa_words`, `ursa_hardware`), open programs, a CPU that polls, or timing (`ursa_board_ct`).

| theorem | what it relates | about |
|---|---|---|
| `ursa_board_ct` | what `ursa_board` says, and two runs of the same system with different secrets: each call of an accepted unit looks the same on the bus ([constant-time.md](constant-time.md)) | whole programs, finite runs |
| `ursa_board_erase` | the same, and what is left in the unit after a call | whole programs, finite runs |
| **`ursa_words`** | CompCert C, and the assembly next to the printed netlists, without recorded values in the state: reads decode bits, and a strategy says which words are addresses | whole programs, finite runs, and infinite ones with fair clocks |
| **`ursa_hardware`** | CompCert C, and the assembly next to the netlists as they are printed, with their bus port and clock | whole programs, finite runs |
| **`ursa_hardware_endless`** | the same | whole programs, infinite runs with fair clocks |
| **`ursa_board`** | CompCert C, and the assembly next to the netlists in their wrappers, with the CPU's memory laid out flat behind a bus that takes any time (`-fhw-fast`, no floating point) | whole programs, finite runs |
| **`ursa_processor`** | CompCert C, and any processor that implements the assembly semantics (`implements`), with words in its registers and its own view of the memory, next to the netlists of the units and of their wrappers and the memory behind their port (§6b) | whole programs, finite runs, and infinite ones with fair clocks and buses |
| **`ursa_main`** | the same as `ursa_board_net_runs`, for every strategy, on the board with bits in the CPU's registers: `ursa_any_strategy` and `ursa_any_strategy_endless` for the netlists of the wrappers (§3b, §6a) | whole programs, finite runs, and infinite ones with fair clocks and buses |
| `ursa_board_net` | the same as `ursa_board`, with the netlists of the wrappers in place of their state machines (§6a) | whole programs, finite runs |
| `ursa_board_net_runs`, `ursa_board_net_ends` | the same as `ursa_board_runs` (without timing) and `ursa_board_ends`, on that board | whole programs, finite and infinite runs |
| `ursa_board_polling` | the same as `ursa_board`, on a board that answers each read of the status at once, where the units run between the reads ([polling.md](polling.md)) | whole programs, finite runs |
| `ursa_board_polling_net`, `ursa_polling_net_runs`, `ursa_polling_net_ends` | the same as `ursa_board_polling` and `ursa_polling_runs`, with the netlists of the wrappers and of the poller (§6a) | whole programs; infinite runs if the surroundings of the circuits are fair |
| `ursa_polling_endless`, `ursa_polling_runs`, `ursa_polling_ends`, `cpu_or_silent` | the same as `ursa_board_endless`, `ursa_board_runs` and `ursa_board_ends`, on that board; and the CPU gets its answers, or the source runs for ever without an event | whole programs, infinite runs with fair clocks and buses, and a CPU that reads the status again and again |
| `ursa_any_strategy` | the same as `ursa_board`, for every strategy, on the board with bits in the CPU's registers (§3b) | whole programs, finite runs |
| `ursa_any_strategy_endless`, `ursa_any_strategy_fair` | the same as `ursa_board_endless`, for every strategy; and which strategies have fair runs (§3b) | whole programs, infinite runs with fair clocks and buses |
| **`ursa_board_endless`** | the same as `ursa_board`: what a fair infinite run does is a behavior of the source | whole programs, infinite runs with fair clocks and buses |
| `ursa_board_one`, `ursa_board_one_endless` | `ursa_board_erase` and `ursa_board_endless`, with the wrapper that `ursa-hwgen` prints for a unit that makes at most one load in a cycle | whole programs, finite and infinite runs |
| `ursa_board_words` | `ursa_board_ct`, where the CPU has written the same words to the public registers | whole programs, finite runs |
| `ursa_board_runs` | `ursa_board_ct` and `ursa_board_endless`, with one strategy for both, and that there are fair runs | whole programs, finite and infinite runs |
| `ursa_one_memory` | the hardware, and the hardware with one flat array of bytes for the CPU and the units | whole programs, finite runs |
| `ursa_circuits` | CompCert C, and the assembly next to the circuits, clocked while the CPU waits | whole programs, all behaviors |
| `ursa_program` | the same, next to the units' specification | whole programs, all behaviors |
| `ursa_timing` | the assembly next to the units' specification, for any two delays of the hardware | whole programs, all behaviors |
| `ursa_open` | Clight, and the assembly next to the circuits | open programs, forward |
| `ursa_open_backward` | the assembly next to the circuits, and Clight | open programs, backward |
| `ursa_open_cpu`, `ursa_circuits_cpu` | the same, and whole programs, for any back end that fits `cpu` | any CPU |
| `ct_run`, `ct_calls` | two runs of one unit's netlist with different secrets ([constant-time.md](constant-time.md)) | timing |
| `ursa_linked` | the same, for two files that are linked | open programs, forward |
| `ursa_backward` | the assembly next to the units' specification, and Clight | open programs, backward |

Of the theorems for every setting, `ursa_words` is the strongest and
`ursa_hardware` the easier one to read; they
say the same, but for the values that the CPU reads (§3b, "Which value a read
returns"). If the source program does not go
wrong, then after any finite run of the hardware

- the events so far are the source's,
- if the program has ended, the source ends so,
- if not, the CPU can go on, if only by reading BUSY, and a unit that it
  waits for can have its clock cycle; or, without another event, it comes to where the program needs a
  memory block and there is no room for it.

`ursa_hardware_endless` is about the runs that don't end. If the CPU is not
stopped for ever, and a unit whose status the CPU reads for ever gets clock
cycles for ever, then what the hardware does is a behavior of the source
(`is_run`): the same events for ever, or the same last event and then none,
for ever. So a program that always ends in C does not hang in the hardware.

`ursa_board_endless` (`UrsaBoardEndless.v`) says this of the board. A run is
fair (`fair_board`) if nothing waits for ever for something else than a unit:

- the CPU has its next step, if it is not at a read of a unit;
- such a read is accepted by the wrapper;
- a wrapper that has accepted one gets its next clock cycle;
- the memory's bus accepts and answers each transfer.

It does not say how long these take, and it says nothing of the units: that a
unit whose source ends gives DONE, and the CPU gets it, is what is proved. The
last condition follows if the ready and valid signals of the bus come often
enough (`fair_signals`). `ursa_board_runs` says that such runs exist: from the
start there is a fair infinite run, or one that comes to the end of the program
or to a block without room. So if the source always ends, no fair run is
infinite, and some run comes to such a place (`ursa_board_ends`). Premises:
the wrapper lets a read of the status wait for at least one cycle (`hold`, 4096 in
`board.ml`), and, for the runs to exist, the registers that the program uses are in the
wrappers' 16-bit window.

**Addresses.** `base` says where each memory block is. CompCert has a new block
for each call and never uses one again, so `base` is a function of the block:
the linker's address of a global variable, and for a stack frame the stack
pointer after it was allocated. Only blocks that are in use have to be apart,
so two frames can have the same address one after the other, as on a real
stack. `room_in_use` (`UrsaRoom.v`): for a given run, finite or infinite,
there is a `base` with room for all its blocks if at any time at most `n` are in
use, of at most `K` bytes each, and `n * K + 1 < 2^64`; what the whole run allocates
does not matter. With it the circuits do the whole run
(`circuits_have_room_in_use`). `board_has_room` says that the board then never
stops for want of room; that it goes through the same memories for every `base`
is a premise there, not proved.

The system has two clocks, as the printed wrapper does. Default units run on their
own, at any moment. Those of `-fhw-fast` read memory in their cycles, and
have them only while the CPU waits for their status.

**Memory is assumed, inside the model.** What the units find in memory is part
of the hardware's steps, not a premise of the theorems: a run in which memory
answers wrongly is not a run of the model. Default units ask the CPU for
every access. A unit of `-fhw-fast` gets answers in its clock cycles, any that
are right about the CPU's memory at that moment (`adapter_ok`): the bytes that
the program stored, anything for undefined ones, and CompCert's
floating-point results.

`ursa_one_memory` (`UrsaOneMemory.v`) says what that takes: one flat array of
bytes. The units load from it, and their stores write the bits of their
registers to it. If the CPU's stores get there, and the CPU has no other copy,
then it holds the CPU's memory after every step, also after the units' stores.
That a board's memory system does this is trusted (§6).

[models.md](models.md) says what the hardware's model is, and how the other
systems of the proof relate to it. In whole programs, library functions don't
call back into the program (`qsort` with a hardware comparator); `ursa_open`
covers that.

**Callbacks.** `ursa_open_backward` (`UrsaOpen.v`) says that whatever the
assembly program and its circuits do, the source does, unless it goes wrong,
in an environment that can call back into the program at any depth and use the
units. It is about a module, not a whole program: in the whole-program
theorems a library function returns without calling back. The units are
clocked while the CPU waits, and their bus port is not in it. A clock cycle is
the netlist's if the memory's blocks have addresses that are apart
(`open_net`). They are, if the program is called and returned to in such
memories and allocates where there is room (`placed_run_net`). In another
memory a cycle is only known to do what the unit's specification says.

**The CPU.** `cpu` (`UrsaCpu.v`) lists what these two theorems need of a CPU:
a correct back end from RTL, an open and deterministic assembly semantics, and
how a call, its arguments and its return look there. x86-64, AArch64
and RV64 are instances (`ursa/arch/<cpu>/UrsaCpuName.v`, [arm.md](arm.md),
[riscv.md](riscv.md)). The other
theorems of this section, with the bus port, the wrappers and constant time,
are proved for all three too (`dune build` for x86-64, `dune build @aarch64-proof
@riscv64-proof`). All three compilers, the default one and those of
`dune build @aarch64 @riscv64`, are extracted from the proof.

The sections below are about how these are proved, for each of the two
compilers first (`ursa_correct`, `ursa_fast_correct`, and so on).

## 1. The theorem we want

Let `p` be a C program in which some functions are marked
`__attribute((hardware))`. Ursa Major produces

* `asm` — the software: CompCert assembly (x86-64 or AArch64) in which each hardware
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

The proof has three layers on the hardware side and one composition:

* **Layer 1: the split (proved, §2).** The split, from an RTL program to
  RTL stubs plus hardware units, is correct with respect to
  *value-level* units: abstract machines that run the native
  instructions of the original RTL function on a register file of
  CompCert values, one instruction per clock cycle. This is the central
  lemma.
* **Layer 2: the circuits (proved, §2b).** The circuits that Ursa Major
  generates, as KIR rules run once per clock cycle with their MMIO
  register map, refine the value-level units cycle by cycle. This joins
  CompCert values to bit vectors (§4) and RTL steps to clock cycles (§5).
* **Layer 3: Kôika (proved, §2c).** The KIR rules are converted, in
  Rocq, to Kôika's typed syntax. One Kôika `interp_cycle` of the
  converted rule (Kôika's own semantics, on Kôika bit vectors) commits
  the state of one KIR cycle.
* **End to end (proved, §3).** On CompCertOC: the front end, Layer 1, and
  the back end lifted to the assembly program next to the Kôika circuits
  compose into one open simulation from the Clight program to the
  system. The state of the circuits survives calls to the environment and
  re-entrant callbacks.

## 1b. The open form: Ursa Major in CompCertO(C)

Ursa Major builds on **CompCertO** (Koenig & Shao, PLDI 2021), the
maintained successor of Compositional CompCert (Stewart et al., POPL 2015).
In CompCertO a program component is an *open semantics*
`L : semantics liA liB`. It answers incoming queries of language
interface `liB` and may suspend on outgoing queries of interface `liA`.
For C-level components both are `li_c`: a query is (function pointer,
signature, arguments, memory), and a reply is (return value, memory).
Compiler correctness is a forward simulation `L1 ≤ L2` between such
components, parameterized by simulation conventions. Simulations compose
vertically (pass after pass) and horizontally (component with component).

The end-to-end proof uses **CompCertOC** (Zhang, Wang, Liang, Shao, PLDI
2025, `compcertoc/`). It extends CompCertO with *big-step* simulations,
`GS.forward_simulation`, whose worlds are accessible from one external
call to the next. Upstream, CompCertOC is based on CompCert 3.13 and Coq 8.x. It is
ported to CompCert 3.18 and Rocq 9.3 here (`compcertoc/URSA.md`), and its proof of
CompCert, `clight_semantic_preservation`, checks with standard axioms
only. Its accessible worlds are what let the hardware units, which hold
pointers, stay related across calls (§3.2).

The open components:

1. `RTL.semantics p : semantics li_c li_c` is RTL as an open component.
   Calls to external functions become outgoing queries.
2. `product … L` (`UrsaDevice.v`) is the **device product**, a
   hardware-encapsulation operator. Outgoing MMIO calls of `L`
   (`__ursa_mmio_*`) never leave the product. While the device is not
   ready to answer, it takes internal steps (clock ticks); then it
   answers. Every other outgoing call (`printf`, library functions, other
   components) remains an outgoing call. The device state is passed in
   queries and replies (`li_dev`), so it is shared with the environment
   and with re-entrant activations (§3.3).
3. `kproduct_asm … L` (`UrsaKAsm.v`) is the same operator at the assembly
   level, with the Kôika circuits as the device.

What this gives, academically: **hardware units are CompCertO components
with state shared through the interface**, linked to the CPU-side program
by an operator through which a verified compiler for the CPU side lifts
(`kasm_fsim`). The split is verified once, at RTL.

## 2. The central lemma (proved, no admits)

### 2.1 Statement

`ursa/theories-oc/UrsaSplitproof.v`:

```coq
Theorem ursa_split_correct p tp designs:
  ursa_split p = OK (tp, designs) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_t (units_of designs) (RTL.semantics tp)).
```

`cc_ready` passes queries and replies unchanged. On the target side it
attaches the state of the units, which must be ready at every call and
return across the interface (§3.3).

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

The back end composes below the device product through `kasm_fsim`
(§3.2). Any big-step simulation `cc_compcert` from a C-level component to
an assembly component lifts to the products, with the value-level units
on one side and the Kôika circuits on the other.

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
* **Shared units.** The units' state is part of each query and reply,
  so re-entrant callbacks and the environment see and may change it
  (§3.3). The program relies only on finding the units ready.
* **Concurrency.** The unit runs only while the CPU polls. On real
  hardware it runs concurrently with the CPU, but the stub does nothing
  else while the unit is busy, so the observable behavior is the same.
  This is part of the Layer-2/bus specification (§6).

## 2b. Layer 2: the circuits refine the value-level units (proved, no admits)

### 2b.1 Statement

Each clock cycle and each bus access of a value-level unit is matched by
the *generated circuit* (`unit_tick`, `kread_correct` and `kwrite_correct` in
`ursa/theories-oc/UrsaUnit.v`). In this layer:

* the state of a unit is a KIR register state (`kstate`: `cmd`,
  `status`, `pc`, `ret`, pseudo-registers as integers of their widths);
  at reset every unit is in `kinit` (`pc = 1`, everything else 0), and
  the Kôika package `hwgen` generates has these reset values
  (`KoikaUnit.kreset`, §2c.2);
* a clock cycle is one execution of the unit's rule,
  `kcycle (kreg_width kd) (kd_rule kd)`, where `kd` is the design the
  compiler emitted for that unit;
* a bus read of register index `idx` returns a value encoded by the
  register's 64 bits (`kread`), and a bus write stores the bits of the
  value written, masked to the register's width (`kwrite`).

`designs_ok` (each design is `transl_function id f` for a function that
passed `stub_bounds_ok`) holds for every output of `ursa_split`
(`UrsaLayer2.ursa_split_designs_ok`). Layer 3 lifts these lemmas to whole
programs.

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

This is about the machine: the placement of blocks at addresses that the
real system uses (stack frames, globals, heap) must realize every memory
of the run. `UrsaLayout.v` (on CompCertOC) reduces it to what allocators
do:

* `whole_run_realizes`: every memory of a run of the compiled whole
  program is realized, if the initial memory has its blocks apart
  (`layout`) and each new block is placed apart from the live ones
  (`placed`). Stores, frees, clock cycles, bus answers and library
  functions need nothing: they only shrink existing blocks.
* `placed_alloc`: a stack frame is well placed if its bytes, one past
  the end included, are above 0, below 2^64, and not those of a live
  block. Freed addresses can be used again.
* `enough_addresses`: a placement that realizes all the memories of a
  finite run exists if its blocks have fewer than 2^64 - 1 bytes in
  total. So the condition can be met, even without reusing an address.
* `room_in_use` (`UrsaRoom.v`): the same with a bound on what is in use at a
  time, for finite and infinite runs.

What stays assumed is that the linker, the stack and `malloc` never hand
out an address that is in use. Accordingly, the circuit's cycle is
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

## 2c. Layer 3: Kôika (proved, no admits)

### 2c.1 Statement

`ursa/theories-oc/UrsaSplitKoika.v`:

```coq
Theorem ursa_split_koika_correct base p tp designs:
  ursa_split p = OK (tp, designs) ->
  RTLtyping.wt_program p ->
  forward_simulation ((wt_c @ cc_ready) @ cc_circuits base designs) ((wt_c @ cc_ready) @ cc_circuits base designs)
    (reserve_mmio (RTL.semantics p))
    (kproduct base designs (RTL.semantics tp)).
```

This is about RTL on both sides, so it holds for every CPU, also for one
whose back end is not proved. `cc_circuits` leaves queries and replies
unchanged and says that the circuits' registers encode the units'. The
end-to-end theorem (§3) uses the lemmas below it, `tick_sim` and
`answer_sim` (`UrsaLayer3.v`: a value-level clock cycle or bus access is
matched by the Kôika circuit), next to the assembly program.

`kproduct` is the device product whose units are Kôika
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

The circuit is `KoikaUnit.krule`: `conva` of the design's rule after
`KIRopt.oact`, which rewrites every 64-bit `KMul` into three 32×32→64
products, `lo(a)lo(b) + ((lo(a)hi(b) + hi(a)lo(b)) mod 2^32) << 32`, so
that neither the hardware nor the simulator needs a 128-bit multiplier.
`KIRopt.oact_kcycle` proves the rewritten rule computes the same cycle
(`kcycle`) as the original, on every state, and that it is still
well-sized.

`KoikaPackage.kpackage` wraps `krule` as Kôika's package (registers
`index kn` with names `cmd`, `status`, `pc`, `ret`, `x<r>`, widths `krw`,
reset values `kreset`, scheduler `ksched`): what `ursa-hwgen` gives
Kôika's backends is the extraction of this definition (§6).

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
* **Multiplier** (`KIRopt.oact_kcycle`): the 64-bit product rewrite
  preserves `kcycle`; `KoikaUnit.krel_cycle` composes it with
  `cycle_ok`.
* **Product** (`UrsaSplitKoika.koika_fsim`): lock-step simulation of the
  value-level product by the Kôika product. Layer 2's KIR states serve
  as witnesses: `unit_tick`, the bus lemmas, and the canonical encoding
  in unrealized memories.

## 3. The end-to-end theorem (proved, no admits)

On CompCertOC (`compcertoc/`, §1b). `ursa/theories-oc/UrsaEnd.v`:

```coq
Theorem ursa_correct p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base,
    GS.forward_simulation
      (cc_front @ cc_unit_world (wt_c @ cc_ready) @ cc_compcert_k base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base designs (Asm.semantics asm)).
```

In words: the C program (after `SimplExpr`, with direct calls to the
MMIO functions reserved) is simulated by the compiled assembly program
running next to the generated **Kôika circuits**. An MMIO call of the
assembly program, a call to `__ursa_mmio_*` with its arguments where the
calling convention puts them, is answered by the circuits: one
Kôika `interp_cycle` per clock tick, and bus reads and writes of their
registers. Pointers cross the bus as concrete addresses `base b + ofs` of
the assembly program's memory. The theorem holds for every `base`.

`dune build` checks that `Print Assumptions ursa_correct` lists only the
axioms in `ursa/build/allowed-axioms.txt`: 40 names. (With the optimizations five oracles of theirs are added, and for the theorems that say that a behavior exists, a form of choice: 46 for `ursa_processor`.) These are CompCert's
parameters implemented in OCaml, the classical axioms CompCert uses
(functional extensionality, excluded middle, proof irrelevance, the
classical reals of Flocq), Ursa Major's four uninterpreted
parameters (§2.1), and the register coalescing oracle
`HWCoalesce.coalesce`, whose output is checked (§3.1). An admitted lemma would show up as a new axiom and
fail the build.

### 3.1 The chain

| stage | theorem | convention |
|---|---|---|
| Clight → RTL `p13` (front end, RTL optimizations), MMIO reserved | `UrsaFrontOC.front_gs`, `reserve_fsim` | `cc_front` |
| `p13` → `p14`: register coalescing of the hardware functions | `HWCoalesceproof.transf_program_correct_reserved` | `cc_id` |
| `p14` → split `tp` ⊗ value-level units | `UrsaSplitproof.ursa_split_correct` (Layer 1), composed with the row above and made big-step by CompCertOC's `NEWSIM` | `wt_c @ cc_ready` |
| `tp` ⊗ value-level units → `asm` ⊗ Kôika circuits | `UrsaKAsmProof.kasm_fsim` applied to `UrsaBackOC.backend_gs` | `cc_compcert_k` |

They compose by CompCertOC's vertical composition `st_fsim_vcomp`.

* `HWCoalesce` renames the pseudo-registers of each hardware function so
  that registers never live at the same time share a name: fewer
  registers in the generated unit. An OCaml oracle colors the
  interference graph; a Rocq checker accepts the renaming only if no two
  registers that share a name are both (strictly) live at a node, and if
  the renamed function type-checks, else the function is kept. The proof
  is a lock-step simulation in which source and renamed registers agree
  on the live registers.

* `cc_front` is the composition of the front-end passes' conventions, as
  in CompCertOC's own `clight_semantic_preservation`: `ro @ c_injp @
  c_injp @ (wt_c @ c_ext) @ c_ext @ c_injp @ c_ext @ c_injp @ (ro @
  c_injp)³`. These conventions reflect MMIO calls (`cc_front_mmio_reflect`),
  so `reserve_mmio` commutes with them.
* `cc_ready` passes queries and replies unchanged and attaches the state
  of the value-level units, requiring every unit to be ready (not busy,
  no command pending) when control crosses the interface (§3.3).
* `cc_compcert_k` is CompCertOC's `cc_compcert = ro @ wt_c @
  cc_c_asm_injp_new @ asm_ext` on the program part. On the device part it
  relates the value-level units to the circuits through the injection of
  the current world (`drel`: an injected copy of the units, encoded by the
  circuit registers as in Layers 2–3).
* `backend_gs` is CompCertOC's back end (Allocation to Asmgen) as one
  big-step simulation under `cc_compcert` (`cc_collapse_back` collapses
  the passes' conventions).

### 3.2 The circuits at the assembly level

The step from a verified CPU compiler to a verified compiler for a CPU
with a device is one theorem, `device_lift` (`UrsaDeviceLift.v`), and it
is not about Ursa Major's units:

* **Setting.** `L1` and `L2` are components (a program before and after
  the compiler), and each runs next to a device of its own. Some calls of
  the component are answered by its device, which also takes clock cycles
  while a call waits. The device's state is in every query and reply that
  crosses the component's interface. The language interfaces, the calling
  convention `cc`, the compiler and the devices are all variables.
* **Conclusion.** A big-step simulation `cc` from `L1` to `L2` lifts to
  one between the two systems.
* **What it asks of the devices**: a relation between their states,
  indexed by the convention's worlds, that is monotone along `*->`; that
  related devices can take related clock cycles; and that they give
  related answers, in a world that the caller accepts (`o->`).
* **What it asks of the convention**: a call that is the device's in the
  target is the device's in the source.
* **What it asks of `L1`**: a state that waits for a call does nothing
  else.

Monotonicity is the condition that matters. A device keeps pointers while
the program runs on, calls the environment and is called back, so what
relates its state before and after compilation has to survive all that. An
injection of memories does, since worlds only extend it. A relation that
mentions the contents of memory would not: that is why the clock cycles
and answers get the memory from the pending call. What is not covered is
a device that acts while no call waits for it: its cycles would have to
commute with the program's steps.

Ursa Major uses it twice, with value-level units before and Kôika
circuits after: `kasm_fsim` and `kasm_fsim_fast`. The rest of this section
is about them.

`kproduct_asm` (`UrsaKAsm.v`) puts the circuits next to the assembly
program. In `kasm_fsim` (`UrsaKAsmProof.v`), any big-step
simulation `cc_compcert` from a C-level `L1` to an assembly `L2` lifts to
one from `L1` next to the value-level units to `L2` next to the circuits,
provided `L1` makes MMIO calls with the MMIO signatures and does nothing
else while a call is pending. The four conditions are proved for RTL
(`rtl_ext_*`).

Two features of CompCertOC make the lifting possible. Neither is
available in Direct-CompCertO, which is why the previous version of this
proof stopped at a memory-resident device and kept Kôika at the RTL
level.
* **Worlds accessible across external calls.** A big-step simulation
  (`GS.forward_simulation`) gives each external call a world reachable
  from the current one (`*->`), and its reply a world reachable from that
  (`o->`). Both accessibilities extend the memory injection. The units
  hold pointers, so their relation to the circuits is stated under an
  injection (`drel j`), which is monotone (`drel_incr`) and survives every
  call to the environment.
* **The program's view of an MMIO call.** At an MMIO call the back end's
  convention exhibits the assembly query: registers and memory, the
  program counter at the MMIO function's symbol (`cc_compcert_call`,
  `cc_compcert_mmio_reflect`), and the arguments where the calling
  convention puts them, injected from the C arguments. The circuits
  answer in the result register and return to the return address. The
  reply satisfies `cc_compcert` with the world of the call, so the back
  end's simulation resumes.

A tick or a bus access of a unit then goes through two steps. First the
value-level unit steps on related values (`vtick_inject`, `vread_inject`,
`vwrite_inject` under the injection, composed with the `asm_ext`
extension into the assembly memory). Then the circuits step as that unit
does (`tick_sim`, `answer_sim` of Layer 3). The product's matching
relation has two modes. Usually the back end's states match, under a
world reachable from the current one. While an MMIO call is pending
across several clock ticks, it keeps the back end's continuation for that
call.

### 3.3 Re-entrancy: the device state at the interface

The hardware units are shared by every activation of the program. A
callback from the environment into the program, made while a unit is
suspended in an outgoing call, sees the units as the interrupted
activation left them. When it returns, the interrupted activation sees
them as the callback left them. The model therefore passes the state of
the units in queries and replies (`li_dev`, `UrsaDevice.v`), as CompCertO
passes memory. The environment, including re-entrant activations of the
program, receives the state at each outgoing call and returns a state of
its choice.

The conventions constrain that choice only as much as the program needs.
`cc_ready` requires the units to be ready at every call and return across
the interface. That is the program's guarantee on its own returns and
outgoing calls, and its assumption on what it receives. Layer 1 needs
nothing more. A stub that resumes a unit after an outgoing call first
restores the unit's live registers and `pc` (§2.3), so any ready state
left by the callee is fine. In `cc_compcert_k` the circuits' state is
related to the value-level state like any other value.

### 3.4 Typing

Layer 1 is stated for the typed-read device `vproduct_t` (§2.2), which
answers a read only with a value of the read's type. This holds for RTL
states that satisfy the principal typing invariant `pt_state` of
`UrsaTyping.v`, which `source_invariant_fsim` discharges for a
well-typed source (`wt_c` in the convention). Two compiler checks make
the reads exact:
* `transl_stub` refuses hardware functions with an `Tany32`/`Tany64`
  register (`types_exact`);
* stubs do not read back the result register of a call after an upcall.

`ursa_split_wt` derives `wt_program p13` from `wt_program tp`, which
holds because `tp` passes Allocation.

### 3.5 What the theorem assumes

* **Which `ccomp` the theorem is about.** `ursa_correct` is about
  `transf_c_program_hw` as defined on CompCertOC (on the CompCert 3.18
  base, for x86-64). `dune build` extracts a `ccomp` from exactly these definitions,
  with CompCertOC's driver and Ursa Major's OCaml glue
  (`ursa/build/build-ccomp-oc.sh`), into `_build/default/dist`: it is
  the default compiler. `dune test` runs the differential tests and the
  smoke fuzz with it. CompCertOC leaves out one pass of CompCert
  (`Unusedglob`, which removes unreferenced static globals).
* **Results of code from other compilers.** The calling conventions leave the
  upper bits of a register undefined that returns a `char`, a `short` or a
  `_Bool`. The theorems for open programs (`ursa_open`, `ursa_open_backward`,
  `ursa_linked`, `ursa_backward`) assume nothing about them. In C as in
  Clight, a call through the environment that is answered with any value `v`
  gives `foreign_result v t` (`Cop.v`): the low 8 or 16 bits of `v`, extended
  as the function's declared type `t` says. The compiled program extends the
  register after the call (`Cshmgen.make_funcall`, as in CompCert). For a
  `_Bool` it takes the low byte, as CompCert does, and trusts that it is 0
  or 1. CompCertO's C semantics took `v` as it is, so our compilers did not
  extend it until 2026-12-24, and could compute wrong values from it.
  The whole-program theorems (`ursa_program`, `ursa_circuits` and those built
  on them) do assume clean results: there a library function returns what
  CompCert's axioms about external functions allow, a value in the range of
  its type, and its register holds just that. For dirty registers, use the
  open theorems.
* **AArch64.** `dune build @aarch64` builds `dist-aarch64` in the same way,
  from CompCertOC configured for AArch64 ([arm.md](arm.md)).
  `dune build @test-aarch64` tests it under QEMU.
* **RISC-V.** `dune build @riscv64` builds `dist-riscv64` in the same way,
  from CompCertOC configured for RV64 ([riscv.md](riscv.md)).
  `dune build @test-riscv64` tests it under QEMU. Only 64 bits are
  supported: `Archi.ptr64` is `true`, not a parameter as in CompCert.
* **`realizes`** (§2b.2): a tick of a circuit is specified only in
  memories where `base` keeps valid pointers non-null and distinct. This
  holds in every run whose allocations are apart (`UrsaLayout.v`).
* **Preconditions of the conventions** are those of CompCertOC's
  `cc_compcert` (`ro`, `wt_c`) plus `cc_ready`. An open semantics has no
  initial memory or device state to discharge them from.
* The rest of the trusted base is listed in §6.

## 3b. The backward theorems (proved, no admits)

`ursa_correct` and `ursa_fast_correct` are forward simulations: the
system can do what the source does. `UrsaBackward.v` proves the converse,
which is what §1 asks for:

> `ursa_correct_backward`, `ursa_fast_correct_backward`: whatever the
> compiled assembly program does next to the units, the source program
> does, unless the source goes wrong (`GS.backward_simulation`).

As in CompCert, they follow from the forward simulation, a receptive
source and a deterministic target (`vproduct_asm_determinate`).

**The target here is the assembly program next to the *value-level*
units** (`UrsaValues.vproduct_asm`), not next to the circuits. In
`kproduct_asm`, a program that reads a circuit's register gets *any*
CompCert value that the bits encode (`Vundef` included). A forward
simulation may pick the value, but such a system is not deterministic.
The value-level units say which value it is. The theorems about whole
programs next to the circuits are below.

### Whole programs (proved, no admits)

The theorems above are about open components. `UrsaFromC.v` states them
for a whole program that runs from `main`:

> `ursa_correct_whole`, `ursa_fast_correct_whole`: every behavior
> (trace and exit code, divergence) of the compiled program next to its
> units is a behavior of the source program, or improves on one that
> goes wrong. If the source never goes wrong, the compiled program has
> only the source's behaviors.

This is the statement of CompCert's `transf_c_program_correct`, with its
source semantics, CompCert C (`Csem`). The open theorems start one pass
later, at the Clight program that `SimplExpr` makes: `UrsaFromC.v` adds
that pass for whole programs, as CompCert does (`strat_backward`,
`clight_forward`).

* **Library functions.** In CompCertO a call to `printf` leaves the
  component and records no event. `UrsaClose.closed` runs a component
  with an environment that performs these calls with CompCert's
  `external_functions_sem`, events included. The theorems hold for any
  choice `lib` of the library functions. The intended one is `lib_of p`,
  the functions that `p` declares and does not define. A source that
  calls anything else is stuck, so it goes wrong.
* **Closing.** `close_forward`: an open simulation closes if its
  convention lets the environment act (`ecompat`) and relates the first
  call and the exit code (`icompat`). Both compose, so they are proved
  for each part of the convention (`UrsaCloseCC.v`, `UrsaCloseInit.v`).
* **Start.** The source is a call to `main` in the initial memory. The
  assembly program has `PC` at `main`, a null return address and an empty
  stack block, and the units are at reset. The C startup code is not
  modeled, as in CompCert.
* **Exit codes.** The program ends when `main` returns to the null
  address, with the code in `RAX`.

CompCertOC's own `close/` states closed theorems but aborts the main
ones, so only its closed small-step library is used here
(`ClosedSmallstep.v`), with CompCert's `Behaviors.v` over it.

### Whole programs next to the circuits (proved, no admits)

`UrsaCircuitsWhole.v` has the same statement with the Kôika circuits in
the target:

> `ursa_circuits_whole`, `ursa_fast_circuits_whole`: every behavior of
> the compiled program next to its *circuits* is a behavior of the source
> program, or improves on one that goes wrong, or is a part of one that
> stops because there is no room for a new memory block.

* **The circuits are netlists of gates.** Kôika compiles a unit's rule to
  a netlist, and proves that compiler correct
  (`Koika.CompilerCorrectness`). `UrsaNetlist.v` composes that theorem
  with ours: a clock cycle is what the gates of the netlist compute from
  the registers (`kcyc_ncyc`), with any of Kôika's optimizers
  (`ncyc_any`).
* **They run unconditionally.** In a clock cycle a circuit's new state is
  the one that its gates compute (`ktick_x`). In `kproduct_asm` this holds
  if the memory is realized, and the state is arbitrary otherwise.
* **Addresses.** The circuits compute on addresses, so the blocks of a run
  have some (`base`). The initial blocks are apart, and a step that adds
  blocks puts them where no live block is (`circuits_placed`). The theorem
  holds for every `base`, so each run can have its own: where a stack
  frame goes may depend on the input. A run whose `base` has no room for a
  new block stops there (`no_room`), as a real one does when it is out of
  memory. A finite run whose blocks fit in 2^64 bytes has a `base` with
  room for all of it (`circuits_have_room`; with a bound on the memory in
  use at a time, `circuits_have_room_in_use`).
  For runs that stop, these theorems use that every program has a
  behavior, which CompCert proves with the axiom of choice
  (`constructive_indefinite_description`). So do the theorems built on
  them, and `ursa_timing`. The simulations and `ursa_program` don't need it.
* **For `-fhw-fast`, the memory and the FPU.** In a cycle the circuits get
  loads and floating-point results from an adapter: any answers that are right
  about the memory of that cycle (`adapter_ok`). There always are some
  (`UrsaAdapterRef.adapter_ref_ok`). Undefined bytes can be anything, and
  differ from one cycle to the next. What that takes of a real memory
  (`UrsaFlat.v`, `flat_memory_answers`):
  - the hardware reads a flat array of bytes, at the addresses it
    computes, and the bytes are those of the CPU's memory (`image`): the
    blocks at their addresses, integers and floats in little-endian
    order, and pointers as their addresses;
  - floating-point results are CompCert's, to the bit.

  A store of the CPU, which writes the bytes of its value, keeps the flat
  memory an image of the CPU's (`image_store`), as do allocation and
  release (`image_alloc`, `image_free`). So does a store of a unit, which
  writes the low bytes of the word in its register at the address in its
  register (`UrsaCoherence.unit_store`), so the CPU's later loads find it
  (`flat_load`). `UrsaOneMemory.v` puts this array into the hardware's state
  (`mstep`) and proves it for whole runs (`ursa_one_memory`). What is assumed
  there is that after a step of the CPU the array holds the CPU's memory.
* **Which value a read returns.** A circuit's register holds bits, and
  CompCert's assembly semantics works on values: the bits of a pointer
  are also those of an integer. `circuits_placed` and `hardware` record
  which value a register's bits stand for, and a read returns it. The record
  never affects the circuits (`gstep_circuits`), and the bits always encode
  it (`greach_rel`).

  `ursa_words` (`UrsaWords.v`) is about the system without that record: its
  state is the CPU and the netlists, and a read gives what a decoder makes of
  the latched bits (`UrsaDecode.decode`). For a 32-bit integer, a float, the
  status and `pc`, the bits and the type say it all. For a 64-bit word one
  thing is open: whether it is a number or an address, and of which block. A
  *strategy* says so, from what has happened so far in the run. The theorem:
  there is a strategy such that every run has the source's events, is not
  stuck but for lack of room, and ends, or runs for ever, only as the source
  does.

  A strategy can't change a bit (`same_bits`), so it can't make up for a
  wrong circuit. In a given memory an address in use belongs to one block
  (`points_unique`), and so does the address one past the end of a block
  (`ends_unique`). Real hardware does not ask: it copies the bits. The
  question comes from the assembly semantics. What stays trusted is that the
  CPU does what that semantics defines, as for CompCert itself.
* **Every strategy.** "There is a strategy" sounds as if an oracle did a part
  of the work. `ursa_any_strategy` (`UrsaAnyStrategy.v`) is for every one:
  a run has the source's events for as long as it goes, and if it ends, so
  does the source. A wrong strategy can only make the assembly semantics
  stuck. A processor isn't: what we assume of it is in §6b (`implements`).

  It is not true of `board` as `UrsaBoard.v` states it. If a strategy calls a
  number an address, then a product of that number is undefined and the
  program goes on. It can write it to a unit, and the rule for a write allows
  any word on the bus for an undefined value (`lost_write`); the same goes for
  the bytes of an undefined value in memory. So the theorem is about the board
  with *bits* in the CPU's registers (`UrsaBitsBoard.xstep`): a unit gets the
  word of the register, and a step of the CPU leaves the bits that the
  assembly semantics gives for any reading of the bits before it, as integers
  or as pointers, for which it is defined. This rules out no step of `board`
  under any strategy, only wrong bits for what is undefined (`as_steps`).

  The core is that two readings of the same bits make the same step
  (`move_same`; `exec_same` for one instruction, on each CPU). It is assumed
  that
  - no two instructions or functions have the same address, and none has
    address 0 (`code_apart`). CompCert gives the code of a function one byte,
    so `layout` does not say it;
  - library functions, inline assembly and volatile accesses go by the bits of
    their arguments (`respects`). It is proved for the other built-in
    functions (`defined_respects`: `memcpy`, `malloc`, `free`, annotations and
    those that CompCert computes).

  The proof is not about our units. `any_strategy` (`UrsaAnyDevice.v`) is for
  any device on bits: a state, and steps on it and the bytes of the memory.
  If one strategy is good, every strategy does only what the source does. The
  units with their wrappers are an instance (`units`, `units_good`), and
  `ursa_any_strategy` follows. [devices.md](devices.md) says what it asks of
  a device. The second instance is a DMA engine with a driver in assembly
  (`dma_any_strategy`, x86-64).

  Events are compared up to `same_trace`: the address of a global can appear
  as that global or as a number. For events without globals this is equality
  (`same_trace_eq`).

  *Infinite runs* (`ursa_any_strategy_endless`, `UrsaAnyStrategyEndless.v`).
  With every strategy, what a fair infinite run does is a behavior of the
  source, up to `same_trace` for each finite part. Fair is what it is in
  `ursa_board_endless`. The run of the good strategy next to the given one
  has the same wrappers, bits and labels, so one is fair if the other is.
  If the assembly semantics is stuck, the wrappers can go on for ever
  without the CPU. Such a run is not fair: in a fair run the CPU makes steps for
  ever, which the theorem says too. `ursa_any_strategy_fair`: with every
  strategy there is a fair infinite run, or a run to where the CPU can't go
  on.

  Not covered: that a strategy is not stuck, which only the one of
  `ursa_board` is known to be, and what an infinite run does after that.
* **The bus does not wait.** Everywhere above, a read of a unit's status
  is answered when the unit is ready. Here it is answered at once, with
  BUSY while the unit runs, and the stub's loop reads again. A sequence
  of numbers (`timing`) says how many reads get BUSY before each clock
  cycle, and the theorems hold for every sequence. How it is proved:
  - `UrsaPoll.v`: the split's simulation also says that the program waits
    for a unit only in the polling loop of a stub
    (`ursa_split_correct_polling`);
  - `UrsaBus.v`: such a program simulates the source on this bus too
    (`nb_fsim`). A turn of the loop changes only registers that the
    pending read overwrites;
  - `UrsaBusAsm.v`: the back end carries that to assembly
    (`nbasm_fsim`), and the system is deterministic for each timing;
  - `UrsaBusWhole.v`: whole programs next to the value-level units
    (`ursa_bus_whole`, `ursa_fast_bus_whole`).

* **Units on their own clock.** In the systems above a unit's clock ticks
  while a read of its status waits. In `circuits_free` (`UrsaClock.v`) any
  running unit can have a clock cycle at any moment: between two
  instructions of the CPU, during a call to a library function, or never.
  A read of its status gets what the unit is at that moment.
  `ursa_free_clock`, for the default compiler: if the source never goes
  wrong, then in any finite run of this system, with any interleaving,
  - the events so far are those of a behavior of the source;
  - if the program has ended, the source ends so, with this exit code;
  - otherwise the run can go on, or there is no room for a new block.

  Two facts make it work. A default unit's cycle does not depend on
  memory (`UrsaNoExt.ncyc_noext`), so it commutes with the CPU's steps.
  And the CPU does nothing with a running unit but read its status: the
  value-level device refuses any other access (`vanswer`, and `vanswer_f`
  for `-fhw-fast`), so that the stubs never make one is part of the
  split's proof. Then the cycles can
  be put off until the CPU sees that the unit is ready (`fstep_match`),
  and the CPU always gets there (`fstep_progress`).

  What it leaves out: infinite runs are covered only through their finite
  parts, so nothing is said about a unit whose clock stops for good (see
  `ursa_hardware_endless` below).
  `-fhw-fast` units read memory in their cycles, so they don't run on their
  own clock, here or on the board. And the CPU still only polls: the
  compiler makes no code that uses the time.
* **The bus port is hardware too.** In the system above the CPU acts on
  the circuits' register files (`kget`, `kput`), and a circuit's clock
  ticks when the system says so. The unit that `ursa-hwgen` prints has
  ports for that, and a clock enable, and they are part of the Kôika
  design (`UrsaBusPort.bus_design`): two words from outside, in each
  cycle, say what to do. `UrsaBusNet.v`: a cycle of that design's netlist
  is a clock cycle of the unit (`port_tick`), a write of the CPU
  (`port_write`) or nothing (`port_idle`), and in each case latches the
  register that the CPU wants to read, with BUSY for the status until the
  unit is ready. `UrsaPorts.v`: in every state that a run of the theorem's
  system goes through, the registers of each circuit are those that this
  netlist has after some sequence of such cycles (`ursa_ports`,
  `ursa_fast_ports`), and what it latches is what the system answers
  (`ports_read`, `ports_read_busy`). A design must pass a check
  (`bus_ok`: the registers' indices fit the bus words), which
  `ursa-hwgen` runs. What gives the netlist these words is not proved
  (§6).

  With `-fhw-fast` the port has only the registers that the stub uses
  (`stub_regs`, `kd_port`). The unit's specification refuses the others
  (`bus_idx` in `vanswer_f`), so the simulation proves that the stub makes
  no such access. Default units have all their registers on it.
* **All of it in one system.** `ursa_hardware` (`UrsaMain.v`), for every
  setting. Its system (`hardware`) has the CPU and the units as they are
  printed: netlists with their bus port. The CPU reaches a unit only by
  putting words on its port for a cycle, and reads what the port has
  latched. The source is CompCert C.
  - *Default units* can have a clock cycle at any moment, working or not.
    The proof goes through `ursa_free_clock`.
  - *`-fhw-fast` units* can have one while the CPU waits for their status,
    and the adapter answers from the CPU's memory. When a unit has stopped
    at a store, the adapter stores, and resumes the unit with two writes on
    the port. Each step of this system is one of `circuits_placed`, for some
    timing (`wstep_sim`).

  In a run that has not ended, the CPU can go on (`cpu_goes_on`): a clock
  cycle of some unit is not enough. But it could go on reading BUSY for
  ever. So the theorem also says that the clock of a unit that the CPU waits
  for is never held up by the model (`clocked`).

  *Infinite runs* (`ursa_hardware_endless`). A run of the hardware is one of
  the waiting system for some timing, and a timing says how many reads get
  BUSY before each clock cycle. With fair clocks these numbers are finite,
  so an infinite run has a timing (`UrsaRuns.timing_exists`), and the
  waiting system runs for ever. There is one more case for default units:
  the CPU polls a unit for ever that never stops. Then the waiting system
  has clock cycles for ever (`UrsaClock.never_ready`), from later and later
  moments of the run. That the hardware has no more events then follows from
  determinism: a program does the same for every timing (`ursa_timing`), and
  for one timing it can't both go silent for ever and have another event
  (`UrsaRuns.two_silent`).

  Three things to know about it. A read or a write is a cycle in which the
  unit itself does not run; the wrapper can latch a read while the unit
  runs, which is here a read and then a clock cycle. A read gives the CPU
  the value that the register stands for, and the latched bits encode it:
  which value that is comes from the record here, and from a decoder in
  `ursa_words`. And
  how the CPU's bus transactions become words on the port is trusted (§6).

So what stays informal is the assembly side: that a CPU, whose registers
hold bits, behaves as CompCert's assembly semantics, whose registers hold
values. That is the same as for CompCert itself, but it matters more
here, because pointers cross to hardware that computes on addresses.
Removing it needs an assembly semantics on flat memory.

## 3c. The optimizations (opt-in): status and plan

Each optimization is a ccomp flag. The default compiler is the one
`ursa_correct` covers.

| optimization | flag | gain (performance.md) | proof |
|---|---|---|---|
| address hoisting, frame and globals | (default) | fewer upcalls | **proved** (`HWAddrproof`, `mem = false`) |
| address hoisting, loads and stores | `-fhw-fast` (ports) | needed by the ports | **proved** (`HWAddrproof`, `mem = true`) |
| inlining callees into hardware functions | `-fhw-inline` | neutral; 25× on tiny-aes with `-fhw-inline-loops` | **proved** (`HWInlineproof`, in `ursa_fast_correct`) |
| chaining (several RTL steps per cycle) | `-fhw-fast` | cycles 2–6× | **proved end to end** (`UrsaFastEnd.ursa_fast_correct`; without `-fhw-memport`) |
| scheduling | `-fhw-sched` | sha256 853 → 363 cycles (with ports) | **proved** (validated: `HWRenameproof`, `HWSchedproof`, in `ursa_fast_correct`) |
| loop unrolling | `-fhw-unroll` | matrix1 2112 → 1202 cycles (with ports) | **proved** (validated: `HWUnrollproof`, in `ursa_fast_correct`) |
| 32-bit registers | `-fhw-narrow` | area | **proved** (`HWNarrowproof`, in `ursa_fast_correct`) |
| simplified expressions in a cycle | `-fhw-simp` | SHA-3 48 → 25 cycles per hash (with the next) | **proved** (`KIRsimp`, `HWFastproof.ssubst_eval`, in `ursa_fast_correct`) |
| a cycle ends at a loop's header | `-fhw-cut-loops` | about half the LUTs on PolyBench, up to 38% more cycles | **proved**: where a cycle ends is an oracle (`HWFast.cut`), and any answer is correct |
| names of registers by lifetime | `-fhw-bind` | SHA-3 −9% LUTs, ML-KEM −9% | **proved** (validated: `HWCoalesceproof` checks any names) |
| if-conversion | `-fhw-branches=N` | 5–10% | as chaining (same proof) |
| loads, stores and floating point in the unit | `-fhw-fast` | sha256 6611 → 724 cycles and 474 → 0 upcalls, matrix1 17352 → 2002 | **proved** (`UrsaAdapter`, `UrsaXtick`, `UrsaKAsmStore`, in `ursa_fast_correct`) |
| memory and FPU ports (loads in flight across cycles, on-chip memories) | `-fhw-memport` | sha256 724 → 363 | not proved |

**The proved configuration.** `HWFast` has since gained load and store
ports, wait states, FPU ports, narrowing and frame partitioning. The
proofs are stated about a reference model, `HWFast0`: `chain0`,
`block0` and `states0`, the translation without any of those features.
`HWFast0proof` shows that `HWFast`'s translation coincides with
`HWFast0` when `o_memport = false`, `o_fports = 0` and
`o_narrow = false` (then nothing is ever in flight and no wait state is
made): `chain_eq`, `block_eq`, `states_eq`, `fast_states_eq`, and
`fast_pcw_eq` (the `pc` width is then `pc_width`). `fast_check`
validates the closure of the state set over nodes and wait states
alike. The circuit-level theorems below take these three hypotheses; `HWNarrowproof` then removes the last one.

**Status of `-fhw-fast` without memory ports** (`o_memport = false`).
Proved end to end: **`UrsaFastEnd.ursa_fast_correct`** (step 5
below), from the split (step 3) and the chain from the split's
value-level product to the circuits.

* *Circuit level* (`ursa/theories-oc/HWFastproof.v`). `subst_eval`:
  evaluating a substituted expression is evaluating the original in the
  state with the pending writes made (every pending value is a 64-bit
  zero-extension, `HWFast.w64`). `exec_flush`: flushing writes each
  pending register once, then runs the tail. `dispatch_correct` and
  `dispatch_miss`: the dispatch tree selects the state of `pc`, or does
  nothing when `pc` is not a head. `ckind` is the control of
  `HWFast.chain` at the value level (stop before the node, end with its
  step, or go on at a new position). `chain_kind`: one RTL step of the
  value-level unit (`UrsaDevice.vtick`) inside a cycle either ends the
  cycle's action with a state encoding the result, or leaves the cycle's
  action equal to the rest of the chain from the new node, whose pending
  writes, applied to the state at the start of the cycle, encode the
  new unit (`pinv`).
  - **The fast value-level unit** `vfast`: a clock cycle of a busy unit
    at a head runs the whole chain of its block (`vchain`), through
    `vtick` steps, all in the memory of the cycle; a busy unit whose
    `pc` is not a head does nothing; START and RESUME are `vtick`'s.
    `vfast_det` (deterministic), `vprefix` (prefixes of chains, for the
    split).
  - `vfast_cycle` / `fast_design_vfast`: the circuit of the emitted
    design (`HWFast.transl_function`) refines `vfast` **cycle for
    cycle**: if `st` encodes `x` (`UrsaUnit.unit_enc`), the memory is
    realized and `vfast m x x'`, then `kcycle st = Some st'` and `st'`
    encodes `x'`.
  - The lagging form is proved too: `fast_cycle` / `fast_design_cycle`
    relate one `vtick` step to zero, one or two cycles (`fmatch`, with
    the chain's fuel as measure), and `fast_run` / `fast_design_run`
    iterate it over the steps between two interactions with the CPU.
    They are not used by the end-to-end proof, see below.
* *Device level* (`ursa/theories-oc/UrsaFastLift.v`). The device of
  fast value-level units `vproduct_f` (ticks are `vfast`, bus accesses
  are those of `vanswer_t`). `tick_sim_f` / `answer_sim_f`: the Kôika
  circuits of the fast designs simulate it, as in Layer 3.
  **`kasm_fsim_fast`**: a `cc_compcert` simulation of the back end lifts
  to `vproduct_f opts (units_of designs) L1` ⊑
  `kproduct_asm base designs L2`, with the same convention
  `cc_compcert_k` as `ursa_correct`. `ursa_split_fast_designs`: the
  designs of `ursa_split_fast` pass the checks this needs.

Two changes to `HWFast.v`, neither
changing what a stub observes: a return also writes `pc` (the node of
the return, as the one-step unit has it), and the compiler validates
the state set (`fast_check`, in `UrsaCompiler.split_def_fast`): the
entry and the resumption points are heads, every exit of a block is a
head, heads fit `pc`. The worklist of `states` is bounded by fuel; the
check makes the proof independent of that bound, and never fails.

**Why the device takes whole blocks, not the lag.** One cycle of the
circuit covers several `vtick`s. If those `vtick`s happened at
different ticks of the product, each in its own memory, then the
cycle's result would be right only if *all* those memories were
realized, while `ktick` constrains a cycle only by the memory of its own
tick: the lagging relation does not lift. In `vproduct_f` all the steps
of a cycle see one memory, and the lag moves into the split, where it is
harmless: while the unit runs, the CPU only polls, so the memory does
not change.

* *Split* (`ursa/theories-oc/UrsaSplitFastproof.v`, step 3, proved,
  no admits). **`ursa_split_fast_correct`**: for `ursa_split_fast opts p
  = OK (tp, designs)` and a well-typed `p`,

  ```
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_f opts (units_of designs) (RTL.semantics tp))
  ```

  under the three hypotheses of the proved configuration; its axioms are
  those of `ursa_split_correct`. It is the analogue of `UrsaSplitproof`
  for `transl_stub_pro`, and copies its stub-execution lemmas (they are
  stated for the product of one-step units). `UrsaStubspecPro.v`
  describes the generated stubs (`stub_shape_pro`,
  `transl_stub_pro_shape`). The new parts:
  - *The unit lags.* `ms_hw` holds the unit at the head `h` of a block
    (busy there, or told to start or resume there, `unit_atf`), the
    source at node `pc` of `h`'s chain, and a ghost `vprefix` in the
    current memory from the unit at `h` (`xhead`) to a unit at `pc`
    that agrees with the source on the registers live at `pc`. The
    simulation index is the remaining chain fuel.
  - `hw_block`: a source step that continues the chain (`ckind` is
    `KNext`) is matched by no target step, with a smaller index
    (`vprefix_snoc`). A source step that ends the chain (`KEnd`) is
    matched by the polling loop and the cycle of the block
    (`exec_cycle`: one `vfast` tick, after the START or RESUME tick if
    any, `vprefix_chain`). The unit then stops at a head (an exit of
    the block: `exit_head`, from `vprefix_exits` and `fast_check`), or
    for an upcall, which the stub serves as before and then resumes at
    the instruction's successor (a head: `resume_head`), or at the
    return. Native source steps keep the memory, so the prefix stays a
    run of the unit in the memory of the cycle.
  - `hw_step`: when the chain stops before `pc` (`KStop`, out of
    budget), the unit first runs the block up to `pc`, which is then a
    head, and a fresh chain never stops before its first step
    (`ckind_fresh`).
  - *The prologue.* The stub runs the prologue's `Oleal` instructions in
    lock step with the source (`ms_pro`, `pro_step`; `prologue_spec`),
    then sends the parameters, the registers live at entry and the
    prologue's registers, which cover the registers live after the
    prologue (`live_pro`), and starts the unit at `fast_entry`
    (`send_start`).

  The proof showed that `-fhw-fast`'s stubs did not save the
  prologue's global-address registers around a call. That relied on
  nothing but re-entrant activations of the same stub writing the
  unit's registers during the call, which the interface convention does
  not guarantee: the environment may hand back any ready device state.
  `stub_code_pro` now restores every register live across a call.

  It does not read them all back first. The stub keeps its own copy of
  any register that only the CPU defines (`stub_keep`: no instruction of
  the unit defines it), since it starts with the function's registers
  and executes every instruction that defines one. The relation `ms_hw`
  says that these copies equal the source's registers (`native_keep`:
  the unit's instructions do not change them). This removes up to a
  quarter of the MMIO reads (md5) at the same cycle count, for any
  choice of registers to keep.

* *End to end* (`ursa/theories-oc/UrsaFastEnd.v`, step 5, proved, no
  admits). **`ursa_fast_correct`** is `ursa_correct`'s statement for
  `transf_c_program_hw_fast opts`, with the same simulation convention:

  ```
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1, SimplExpr.transl_program p = OK p1 /\ forall base,
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base designs (Asm.semantics asm))
  ```

  It has two hypotheses: `o_memport` is `false` and `o_fports` is `0`,
  which hold for `-fhw-fast` unless `-fhw-memport` (or an option that
  implies it) is given. The
  pipeline is `ursa_correct`'s, with these passes in addition:
  - the hardware inlining pass when `-fhw-inline` is given (`o_hwinline`,
    see below);
  - loop unrolling (`HWUnroll`, which changes nothing without
    `-fhw-unroll`);
  - renaming and scheduling (`HWRename`, `HWSched`, which change nothing
    without `-fhw-sched`), after `HWAddr`;
  - the front end and the RTL optimizations;
  - `HWAddr` with `mem = false`, then `HWCoalesce`;
  - `ursa_split_fast` in place of `ursa_split`;
  - the back end.

  The proof is `ursa_correct`'s, with two substitutions:
  - `ursa_split_fast_correct` in place of `ursa_split_correct`;
  - `kasm_fsim_fast` in place of `kasm_fsim`. Its side conditions come
    from `ursa_split_fast_designs` and `ursa_split_fast_mmio`.

  *Hardware inlining* (`HWInline`, `HWInlineproof`). The pass inlines
  the callees that the hardware inlining analysis chooses (an OCaml
  oracle, `hw_inline_set`) into hardware functions only, with CompCert's
  inliner. It builds the function environment in Rocq, as
  `Inlining.funenv_program` does, so the environment is compatible with
  the program (`hw_funenv_compat`) whatever the oracle answers. The
  other functions go through the inliner with the empty environment.

  `HWInlineproof` is CompCertOC's inlining proof (`InliningproofC`)
  with `funenv_program cunit` replaced by any compatible environment,
  one per function. Its convention is `c_injp`, the convention of the
  RTL self-simulation that CompCertOC's front end places after RTLgen,
  and the pass takes that place (`front_gs_hw`).

  `dune build` checks the axioms of both theorems. Those of
  `ursa_fast_correct` are `ursa_correct`'s plus five oracle parameters:
  `HWInline.hw_inline_set`, `HWUnroll.unroll`, `HWRename.rename`,
  `HWSched.schedule` and `HWFast.cut` (where a cycle ends; asked with or
  without `-fhw-cut-loops`, and then it says nowhere). Any answer of theirs is
  sound: they are functions about which nothing is assumed.

  *Narrowing* (`HWNarrowproof`). The registers of a 32-bit type are
  written masked to 32 bits. The masked circuit is related to the
  unmasked one (`arel`: the same actions, except that the writes to
  narrow registers are masked; `exec_arel`), and `HWFastproof` is about
  the latter. Masking keeps the encoding of a value of a 32-bit type. A
  narrow register holds a value of another type only if the CPU wrote
  it there, so the value-level unit forgets such values at the end of a
  busy cycle (`vnorm`: they become `Vundef`, which any bits encode).
  The split shows that this changes no live register, because the
  source program is well typed (`nregs_agree`).

  *Unrolling* (`HWKnown`, `HWUnrollCert`, `HWUnroll`,
  `HWUnrollproof`). The oracle (`Ursunroll.ml`) returns a certificate:
  for each node of the unrolled function, the node of the original one
  that it copies, its successors, and the integer constants known before
  it. The unrolled code is built in Rocq from the original instructions.
  A loop test becomes a jump only if the known constants decide it
  (`HWKnown.decide`). The check is local: every edge leads to a copy of
  the original successor, which claims only constants that hold there.
  The proof is a lock-step simulation with identical registers and
  memory, so the pass needs no new convention. If the check fails, the
  function is left alone.

  *Scheduling*. The oracle (`Urssched.ml`) gives two certificates.
  - Renaming (`HWRename`, `HWRenameproof`): for each node, the names of
    the registers there and the new name of the register it defines. The
    check uses `HWCoalesce`'s liveness; the proof is `HWCoalesceproof`'s,
    with a renaming that depends on the node.
  - Reordering (`HWSchedCheck`, `HWSched`): a division of the code into
    straight-line runs, and for each run the dead stores to remove, the
    new order, and facts about the registers that hold addresses (the
    block, and maybe the offset). An instruction moves past those it is
    independent of (`indep`). Two accesses are independent when they are
    to different globals, or at separate offsets of the same address.

  Within a run everything is an equality of registers and memories
  (`HWSchedproof1`): independent instructions swap (`swap`), and a dead
  store disappears (`dead_ok`). This rests on two equalities of CompCert
  memories, `store_comm` and `store_over` (`HWMemComm`). The target waits
  at the head of a run while the source executes it, then executes the
  scheduled run (`HWSchedproof`).

  The validator cannot separate the stack frame from globals or from
  incoming pointers, which CompCert's value analysis could (the scheduler
  used it before it was verified). This costs cycles on some kernels
  (sha256 325 → 363, aes 106 → 146) and nothing, or less than nothing, on
  others (md5 122 → 117). That the frame is a fresh block needs an
  invariant on the validity of the globals' blocks in incoming memories.

  *Loads and floating point* (`o_ext`, on by default). A load or a
  floating-point operation of the unit is a request to an *adapter*
  (the memory and a floating-point unit), answered within the clock
  cycle that makes it. In hardware the unit's clock stops until the
  answers are there. A stopped clock changes no state, so the model has
  neither latency nor wait states.
  - A request is an expression, `KIR.KEext f e1 e2`. The answers are
    part of the state that expressions read (`KRext f a b`), so the
    evaluation functions and the proofs about them keep their types. It
    converts to a Kôika external function call (`KIRtoKoika.ext_ok`).
  - The adapter can give any answers that are right about the memory of the
    cycle (`UrsaAdapter.adapter_ok`):
    a load answers bytes that encode the value CompCert loads, a
    floating-point request the result of CompCert's operation. This
    treats the memory as `realizes` treats the pointer encoding, so no
    address is ever decoded back to a pointer.
  - `UrsaXtick.xtick` is the unit's step with these instructions
    (`tr_opx_correct`, `tr_loadx_correct`). The chaining, narrowing,
    device and split proofs are the same proofs over `xtick`. All the
    steps of a block see the memory of one cycle, as before.
  - `HWAddr` with `mem = true` puts the base addresses in registers.

  *Stores.* At a store the unit stops with status 0 and the address in
  `ret` (`HWFast.xstore`, `xtick_store`). The adapter knows the design's
  stores (`kd_stores`: the chunk, the register with the value, the next
  node). It performs the store and resumes the unit.
  - In the model this happens at the CPU's next read of the status
    register: the reply carries the memory after the store
    (`vanswer_f_store`, `kanswer_store`), the status reads 0, and the
    stub polls again. The CPU accesses no memory while it polls.
  - A reply with a changed memory must satisfy CompCertOC's convention.
    `UrsaKAsmStore.cc_compcert_store` proves it: a store at related
    addresses is a step of the world (`injp_acc_tl_storev`,
    `ext_acci_storev`, `ro_acc_store`). `kasm_fsim_fast` carries the new
    world along.
  - In the split, the store of the source is the store of the reply
    (`exec_store`), so both memories stay equal.
  - `kanswer_store` relates the address and the value to the bits in the
    registers (`penc`), as it does for every register that the CPU
    reads. So addresses are not decoded, and `base` need not be a layout.

  So everything that `-fhw-fast` does is proved, with any of:
  chaining (`-fhw-chain`), if-conversion (`-fhw-branches`), inlining
  (`-fhw-inline`, `-fhw-inline-loops`, `-fhw-inline-size`), unrolling
  (`-fhw-unroll`), scheduling (`-fhw-sched`), several loads per cycle
  (`-fhw-load-ports`) and narrowing (`-fhw-narrow`). `-fhw-memport`, and
  the options that imply it, are outside the theorem.

**Trusted for loads, stores and floating point.** The adapter: that it
answers as `adapter_ok` says, stops the unit's clock until it has, and
performs a posted store before it resumes the unit. There are two: the
simulator's (`ursa/hwgen/hwgen.ml`: `ext_*`, `service_store`) and the
board's, in Verilog (`UrsaWrapper.wrap`, `ursa/hwgen/board.ml`: `NAME_top`, with AXI4-Lite
ports for the CPU and the memory). The circuit gates its requests
(`KIRopt.gact`, proved: `orule_kcycle`): in the states that do not make a
load its address is 0, which the adapter reads as "no request".

**Remaining** (each stays opt-in, outside the proved configuration):

4. **The old ports** (`-fhw-memport`), an unverified alternative: several loads in flight across
   cycles, on-chip memories, partitioned frames. They overlap memory
   accesses, which a stopped clock cannot.
5. **Scheduling**: the frame is disjoint from globals and incoming
   pointers (see above), to recover the cycles that the verified
   disambiguation costs.

## 4. Joining the *values*: CompCert `val` vs. hardware bits

CompCert values are abstract (`Vint`, `Vlong`, `Vfloat`, `Vsingle`,
`Vptr b ofs`, `Vundef`); hardware registers hold 64-bit vectors. The
relation `encodes v z` (`ursa/theories-oc/RTLtoKIRproof.v`) is:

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
`Omul`, `Oand`, `Oor`, `Oxor`) in `RTLtoKIRproof.v`, and for every
operation and condition `RTLtoKIR` translates in `UrsaCircuit.v` ✅ (see
"Integers and floats" below).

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

KIR (`ursa/theories-oc/KIR.v`) is given a cycle semantics `kcycle rule st = Some st'`
mirroring Kôika's one-rule-at-a-time semantics for a design with **one
rule** and **only port-0 reads/writes**: reads see the beginning-of-cycle
state, writes are applied at the end of the cycle, a register is written at
most once (else the rule aborts). With a single rule, Kôika's ORAAT
semantics, its log-based semantics and the circuit semantics all
coincide (Kôika's own theorem, `Koika.CompilerCorrectness`).

Remaining obligations on this side:

* ✅ **KIR → Kôika** (`ursa/theories-oc/KIRtoKoika.v`, §2c):
  `kcycle rule st = Some st'` implies that Kôika's `interp_cycle` of the
  converted rule maps the encoding of `st` to that of `st'`.
* ✅ **Write-once** (`RTLtoKIRproof.unit_rule_write_once`): the
  generated rule never writes a register twice on any path, so `kcycle`
  never fails.
* **Kôika circuits → Verilog:** `ursa-hwgen` compiles the package with
  Kôika's extracted compiler to circuits (`Compiler.compile_scheduler`,
  verified by Kôika's `CompilerCorrectness`). The whole-program theorems
  are about this netlist (`UrsaNetlist.v`, §3b). Its Verilog printer and
  the Cuttlesim C++ backend are *not* verified: they are in the trusted
  base, like CompCert's assembler and linker.
  *This has mattered once* (2026-12-24). `-fhw-simp` turned `x * -1` into
  `(x << 64) - x`. In KIR and in Kôika a shift of a 64-bit value by 64 is 0
  (`UrsaBits.bz_lsl`), so the rewriting was correct, and proved, and the
  Verilog gives 0 too. But Cuttlesim prints `<<` on a `uint64_t`, where a shift
  by 64 is undefined in C++, and gives `x` on x86. So the *simulated* unit was
  wrong and no theorem was false: they are about the netlist, and say nothing
  about the C++. **A run in the simulator tests an unproved translation of the
  design**, not the proved circuit. `KIRsimp` no longer writes such shifts, and
  the vendored Cuttlesim (`cuttlesim.hpp`) is fixed. `ursa/tests/shifts.cpp`,
  in `dune test`, compares its shifts, sign extensions and signed comparisons
  with Kôika's semantics bit by bit. It found that arithmetic shifts were also wrong
  at widths other than 8, 16, 32 and 64 (our units have none), and
  signed comparisons above 64 bits. Its other operations are only tested through
  whole programs. The Verilog printer is a different one; it is
  tested by `tests/verilog.sh`, not proved.

## 5a. Linking

A program is compiled one file at a time, and several files can have
hardware functions. `ursa_correct_linked` and `ursa_fast_correct_linked`
(`UrsaLink.v`) are about two such files:

* Each file's theorem is open, and holds next to any set of units that
  includes its own (`ursa_correct_in`, `ursa_fast_correct_in`).
* If the two assembly programs link, the linked program, next to the
  units of both, simulates the two Clight modules side by side
  (CompCertO's horizontal composition, `HCompBig`). Functions of one file
  can call the other's, on the CPU or from a unit, and back.

The proof is CompCertO's composition and assembly linking, lifted through
the product with the circuits (`product_compose`, `product_id`).

The hypotheses:

* The unit numbers of the two files differ. A unit number is a hash of
  the file and function names; the generated program checks for equal
  numbers when it starts. In the theorem it is a function of the name
  alone, so two `static` hardware functions with the same name in
  different files are not covered.
* The linked program does not define the MMIO functions, which are the
  hardware's.
* A file without hardware does not mention them.

This is a forward simulation. The backward and whole-program theorems are
about programs that are compiled at once: one file, or several with `-fwhole-program` (§6).

## 5b. What the theorem does not say

* **Nothing about speed or usefulness.** A compiler whose units hand
  every instruction back to the CPU would satisfy the same theorem. That
  Ursa's units do not is a separate one (`UrsaNative.v`): a unit asks the
  CPU only for calls, builtins, the operations without a translation to
  hardware and, by default, loads and stores (`unit_upcall`,
  `fast_unit_upcall`), so a function without these runs in hardware
  completely (`unit_native`, `fast_unit_native`). With `-fhw-fast`,
  loads run in the unit, and the memory adapter does the stores. How
  fast it all is is measured (performance.md).
* **Nothing about useful overlap.** The units run while the CPU executes
  its polling loop, which the theorems cover (`ursa_free_clock`). Those of
  `-fhw-fast` run only while the CPU waits for a read, in the theorems and
  on the board. The compiler doesn't give the CPU anything else to do
  meanwhile.
* **The forward theorems alone** (`ursa_correct`, `ursa_fast_correct`)
  have a nondeterministic target: it can do what the source does. That
  it can do nothing else is what the backward and whole-program theorems
  say.

## 6. Trusted computing base

* `-fwhole-program`: the theorems about whole programs are about one program.
  For several C files, that program is what CompCert's own linker for
  source programs makes of them (`Ctypes.link_program`, extracted: the definition
  of linking in CompCert's theorem on separate compilation). It wants that names
  fit: no static name in two files, one name for a structure that
  several files define, the size of an array in each declaration. `Rename.files`
  (OCaml, about 150 lines) sees to that before, and is trusted as the
  elaborator is. If two files don't agree on a name, they are refused.
  `tests/run-whole.sh` tests it, and the 38 programs of the
  corpus that have several files link.
* CompCert's TCB (parser before C AST? no — CompCert's elaborator, the
  assembler, linker, the OCaml extraction).
* `C2C` recognizes the `hardware` attribute (unverified OCaml, trivial).
* The `.kir` interface between `ccomp` and `ursa-hwgen`. The conversion
  to Kôika that `ursa-hwgen` runs is the extraction of the proved
  `KoikaPackage.kpackage` (§2c.2). The text between them is **checked** in each
  compilation (2026-12-28): both programs read it with the same source file
  ([KirText.ml](../ursa/ocaml/KirText.ml)), and `ccomp` reads back what it wrote and stops if this is not
  the design that it has in memory: the rule, the registers, the width of `pc`, the entry,
  the stores, the upcalls and the port. So an error of the printer or of the reader gives no circuit. With eight
  seeded errors in the printer, like `ltu` for `lts` or swapped operands, it stops for all whose text differs. Before, `ursa-hwgen` only printed the
  rule back, and a printer that wrote `ltu` for a signed comparison would have passed. Left are OCaml's comparison, and that nobody changes the file in between.
* The extracted package records reach Kôika's backends through
  `Obj.magic`, as in Kôika's own interop: `KoikaPackage.v` copies Kôika's
  record definitions field for field, and both are extracted with
  Kôika's settings (except that `Z` keeps its Rocq definition, which
  the records do not contain).
* Register allocation is no longer trusted: it is the proved RTL pass
  `HWCoalesce` (§3.1); only its oracle is unverified, and its output is
  checked.
* Kôika's Verilog/Cuttlesim backends; the MMIO bus (`ursa_sim.cpp`) in
  simulation, or the board wrapper (`board.ml`) and the bus fabric on a
  real SoC. The circuit in the wrapper is the proved one, with its ports
  and clock enable (§3b). Next to it is a state machine for AXI4-Lite,
  a second circuit (§6a): it turns the CPU's transactions into the words of
  the port, holds the clock enable off while a request to the memory or
  the FPU is answered, and performs posted stores and then resumes the
  unit through the port. This is the protocol that the proofs assume.
  *Modelled and proved* for loads and stores: `UrsaAdapterFsm.v` is that
  state machine, next to a bus of 64-bit words that takes any number of
  cycles per transfer, and `ursa_board` (`UrsaBoard.v`) is the theorem
  about the whole: the compiled `-fhw-fast` program, the netlists in their
  wrappers, and one flat memory of bytes behind the wrappers. In every
  finite run the events are the source's, and each wrapper can always have
  its next clock cycle; for infinite runs see `ursa_board_endless`. Both are
  about the wrapper that `ursa-hwgen` prints for every `-fhw-fast` unit, also one
  without loads or stores (until 2026-12-24 such a unit ran all the time, which
  `board` does not have). It is the one which answers the CPU's read after each store of a
  unit. With `-no-reread` the unit goes on under the same read, which saves a
  read per store: for that, the theorems end at the single store
  (`unit_stores`). The wrapper's netlist is proved to be that machine,
  and `ursa_board_net` is the theorem with the netlist in its place (§6a). `board.ml` only connects the two circuits; §6a has the list
  of what is trusted there. It is also tested: `ursa/tests/board.sh` compares the registers
  and outputs in the Verilog with the machine of the proofs, computed by Rocq, in every
  clock cycle of a unit with loads and stores of all sizes. If no cycle of a
  unit makes two loads (mostly so with `-fhw-load-ports=1`), the wrapper keeps
  one answer instead of one per load of the program. This is proved too:
  `single_ok` (`UrsaOneReq.v`), which `ursa-hwgen` runs, accepts a design only
  if in every state at most one of its loads has an address (`single_sound`);
  then the wrapper with one answer (`UrsaOneAnswer.step1`) and the machine
  above are in the same state in every clock cycle (`one_same`), and what is
  proved of the board holds with it: `ursa_board_one` (correctness, timing,
  erasure), `ursa_board_one_endless` (infinite runs). `board.sh`
  compares the Verilog with `step1` too, in every clock cycle, and also the
  wrapper of a unit without loads and stores. Not in the
  model: floating point; errors from the memory (the unit stops for good,
  and the CPU's reads get SLVERR).
  *Tested*: `ursa/tests/verilog.sh` runs programs with the
  generated Verilog and the board wrapper in Verilator, and compares them
  with the software build. It found two errors that neither the proofs
  nor the C++ model could show: Kôika's printer let Verilog compute the
  operands of a widening product at the width of the result (a carry was
  kept), and our wrapper let the CPU read the status of the previous run
  before the unit had taken the new command.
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
  For the default units this equivalence is proved, for finite runs
  (`ursa_free_clock`, §3b). For `-fhw-fast`, the theorems have a bus on
  which a unit's clock ticks only while a read of its status is pending.
  The board wrapper does the same: it holds that read while the unit runs,
  up to 4096 cycles, and answers BUSY then (`board.ml`). So these units
  never read memory while the CPU executes instructions, and the
  theorems' bus is the one that is built. (It answers only when no load of
  the unit's cycle and no store is under way, so the 4096 can be exceeded by
  those.) After a store, the theorems give the CPU the status 0, and it
  reads again. The
  wrapper does that; with `-no-reread`, it lets the
  unit go on under the same read.
  What a CPU does with a read that takes this long (at 60 MHz, up to 70
  microseconds, in which it takes no interrupt) is for a board to show.
  `ursa-hwgen -poll` is the option without such reads: `ursa_board_polling`, with
  a loop in the MMIO function that is trusted ([polling.md](polling.md)).
* **One thread.** A unit is shared by all the calls of its function, and a
  call is a sequence of bus accesses. The theorems are about sequential
  programs, as CompCert's are: calls of a hardware function from two
  threads, or from a signal or interrupt handler that stops another such
  call, are not covered and would break the protocol. A lock around the
  calls is the programmer's job. Re-entrancy within a thread (a callback,
  recursion) is covered (§3.3).
* For `-fhw-fast`, the memory and the floating-point unit that answer the
  circuits. What the memory has to do is stated and is small (§3b,
  `UrsaOneMemory.v`): a unit's loads see the CPU's earlier stores, and the
  CPU's loads see the unit's, at the same
  addresses. That a board does it is trusted: caches and the ordering of
  memory accesses are not modeled. The barriers for ARM and RISC-V are checked
  against the CPUs' memory models, outside of the proof ([arm.md](arm.md), "Barriers"). Nor is the translation of the CPU's virtual
  addresses, which the unit gets, to the addresses of the memory's bus:
  a board under Linux needs an IOMMU with the process's page tables, or
  memory whose physical address the program knows. The floating-point
  unit does not exist as hardware yet (`ursa/board/ursa_fpu_sim.v` calls
  the simulating computer), and off-the-shelf operators differ from
  CompCert's x86 semantics on the payloads of NaNs.
* The extraction of `ccomp` to OCaml, and the unverified OCaml parts of
  the driver (as for CompCert). The theorem is about the
  compilers for x86-64, AArch64 and RV64 (§3.5).
* Unit numbers (`HWStub.unit_id_of`, a hash) must be distinct on the
  hardware functions of a program. `ursa_split` checks this and refuses
  the program otherwise, so the central lemma assumes nothing about the
  hash.

## 6a. The wrapper, as a design

The wrapper `NAME_top` was text that OCaml printed, a transcription of
`UrsaAdapterFsm.step`, and trusted. It is now a KIR design,
`UrsaWrapper.wrap`, and its Verilog comes from Kôika's verified compiler and
Kôika's printer, as the unit's does.

**Why not a language of our own?** The other candidate was a small language of
expressions, with next-state expressions for the registers and a printer. It
needs a second printer to trust, with a semantics of Verilog's widths, which is
where errors in printers were found before (§6). KIR has a semantics, a
proved conversion to Kôika, a proved way down to the netlist, and a printer
that is already trusted. The proof is the same for both: that the expressions
compute `step`.

**Inputs and outputs.** KIR has no ports. An input is the answer to a request
with a code of its own; an output is the operand of one. The unit's circuit
does the same with its bus and its loads. The answer to an output is
kept in a register that nobody reads, because a request that is not used would
be dropped. `board.ml` answers 0 there, and synthesis removes the register.

The package is `UrsaWrapperCircuit.wrapper_package`. It leaves out KIRopt, which
gates every request: that would put a multiplexer before each input, and the
time that `ursa-hwgen` takes grows with their number. Even so it needs 7 seconds
instead of half a second for a unit with 88 loads.

**The theorems** (`UrsaWrapperNet.v`; they use no axioms). `wrapper_step`: if the
netlist's registers hold a state of `step` (`holds`), and its inputs carry
what the unit shows, the CPU's signals and the answers of the modelled
memory bus (`wired`), then after a clock cycle they hold the next state, and
the outputs were the words of the unit's port, the answers to its loads, and
the signals to the two buses (`gave`, `out_wires`). `wrapper_run`: so it is in
every run from the reset. `wrapper_step1` and `wrapper_run1` say the same of
`step1`. Values have to fit their wires (`view_ok`, `inputs_ok`); the units of
the theorems do (`unit_view_ok`). Inputs as `wired` asks exist
(`wired_exists`). `ursa-hwgen` runs the check `wrap_ok` that the theorems need.

**The board with it.** These theorems have premises about what is on the wires.
`ursa_board_net` (`UrsaBoardNet.v`) has not. It is `ursa_board` on a system (`net_board`) whose state for a unit is
the registers of two netlists, the unit's and the wrapper's, and what the memory's bus has accepted. A clock cycle is
one of both netlists (`net_cycle`, `UrsaWrapperWires.v`): the wrapper's inputs are the unit's registers, the addresses
of its loads, the CPU's signals and the answers of the bus, and the unit's are the wrapper's outputs, as `top` in
`board.ml` connects them. What an output is, is read off the netlist too: what it asks with. Its premises are
those of `ursa_board`, and `wrap_ok`, and `single_ok` for a wrapper that keeps one answer. `ursa-hwgen` runs all of these. So it
covers `step1` as well. Its conclusion (`faithful_net`) is that of `ursa_board`, with these differences:

- the CPU gets the answer to a read from `s_rdata`, with the cycle that raises `s_rvalid`; it may take it later;
- a write is over when `s_awready` is on. If the CPU has not taken back the response to its last write (`s_bready`),
  its next one waits, and this is one more case of `fn_cpu`; `fn_response` says that the response goes when it is taken.

`net_follows`: each step of this board is one of `board`, with the same events. So nothing of `ursa_board` was proved again.
`net_starts`: it has the starts that `board` has, and with `fn_clock` and `fn_cpu` it has runs from there.

With `ursa-hwgen -poll`, `ursa_board_polling_net` (`UrsaBoardPollNet.v`) says this of `ursa_board_polling`, with a third
netlist, the poller's (`UrsaPoller.v`, `poller_ok`; [polling.md](polling.md)). It was 25 lines of Verilog in `board.ml`.

**The order of the loads.** The unit's circuit has its loads as ports, in the order in which Kôika's
printer comes to them. `gates` has them in the order of the design, and Kôika's compiler may merge two, or remove one. We counted
in 377 units from the tests: the text never has more loads than `gates`, and in 20 it has fewer. The order decides in which cycle a
load is made, so a proof that it doesn't matter cycle by cycle can't be had. Instead `ursa_board` and what it is made of
are now for every `load_order` (`UrsaAdapterUnit.v`): a list of loads for each design, each a load of `gates` and at most as often
as there, such that the netlist needs only their answers in a clock cycle of the unit. The order of `gates` is one (`gates_order`), and
is meant where a theorem has none. The alternative was to have the generator connect the loads in the order of `gates`: it
can't tell from the text which is which, and would have to make merged loads twice.

**What is proved, and what is not:**

| part of the wrapper | |
|---|---|
| loads, stores, the clock enable, the unit's port, the wait for the status, `-no-reread` | proved: `step`, `step1` |
| the slave side's `bvalid`, `rvalid`, `rdata`, `awready`, `arready` | proved to be `front_next` and `out_wires`; `step` leaves them out |
| the reset | proved (`wrapper_run` and `ursa_board_net` start there) as Kôika's reset state; that `RST_N` gives this state is the printer's |
| an error of the memory (SLVERR) | in the design, not in the theorems: `wired` has none. Without one, `fault` is proved to stay 0 |
| units that run all the time (default compiler, no loads or stores; `waits = false`) | in the design, not in the theorems |
| `slave_next`, `mem_next` in `step` | the model of the other side of the memory's bus. Not hardware of ours |
| floating point | another wrapper, printed as text (`boardfp.ml`), not proved |

**What is trusted here:**

- Kôika's Verilog printer, as for the units. It names an instance by its code and a
  counter without a separator, so that two instances can get one name; the
  wrapper's codes all have six digits for this reason. **It can be checked for each design**:
  `ursa-hwgen -designs` writes the rules that the theorems are about, and [check_verilog.py](../ursa/hwgen/check_verilog.py) makes a second circuit
  of each, one wire per operator as `KIR.eval_kexpr` has it, without Kôika. Yosys and ABC then prove, for all values of the registers and
  inputs, that the printed module has the same next registers, the same reset and the same outputs. An error gets past it if the script or yosys
  makes the same one. `netlist.sh` does it for the unit tests. In four settings of the compiler (2026-12-26, 300 s per question), 454 modules
  are the same, none was shown to differ, and 6 were not decided: these have large products, except `ursa_schedule`, which was too slow twice.
  [netlist_corpus.py](../ursa/tests/netlist_corpus.py) does it for the fuzzing corpus with every verified option (2026-12-28): of 2,676 modules, 2,670 are the same, none was shown to differ,
  and 6 were not decided: two functions of MPEG-2's motion estimation, a corner detector, two state machines of `statemate`, and base64's test. All 1,338 wrappers are the same.
  Those runs were before the error with constants of 64 bits was corrected (2027-01-01, [fuzzing.md](fuzzing.md)), and the error did not show in them: the one circuit in question, Monocypher's SHA-512, was "not decided". Two things follow. "Not decided" doesn't mean "probably right". And
  the script now also compares the two circuits in a simulation with random registers, which finds what a time limit hides: the old SHA-512 is different, and the corrected one is proved the same.
  With the corrected generator, 300 s and 4 GB for each tool, 2,667 of the corpus's 2,676 modules are the same, none was shown to differ, and 9 are not decided: six functions of MPEG-2, H.264 and a corner detector, Monocypher's `poly_blocks`, and both modules of base64's test. All 1,338 connections are right.
  Big units need two shortcuts. Which port has the address of which load, and which products have the same operands, is guessed by a simulation with random registers (iverilog), and only these are related.
  A wrong guess can't make a wrong circuit pass: a load without a port gets any answer, and a product without a partner any value. Of 113 edits of printed units, some with and some without the shortcuts, none was accepted that the exhaustive check refuses.
  The corpus's other 408 units use floating point, and were not checked. It covers the unit and the wrapper with `circuit`, `core` and `ported`, not
  floating point's wrapper. It rejects the output of the printer before its error with products was fixed. Large products can take
  too long: then it says so.
- That the wrapper keeps the rules of AXI4-Lite is **proved** (`ursa_axi`, [UrsaAxi.v](../ursa/theories-oc/UrsaAxi.v), 2026-12-27) for the netlists of every unit that passes
  ursa-hwgen's checks, in every cycle of every run from the reset: a request to the memory or an answer to the CPU stays, with what it carries, until it is taken; one transfer is open at a time;
  addresses are multiples of 8; the CPU gets one answer for each request, and none before it; nothing comes out of the reset. The signals of the CPU's side are free, and the memory's, but
  that it answers only what it has taken, with OKAY. `ursa_axi_valid`: no request to the memory depends on a READY of the same cycle. Not in it: the poller, floating point's wrapper, and a memory that reports an error.
  The same rules are checked on the printed Verilog ([axi.sh](../ursa/tests/axi.sh)), with memory errors: 113 of the 114 wrappers of the unit tests are proved by ABC for runs of any length, and one
  (`ursa_bytes`, with every option) was not decided in 15 minutes. So are 1,337 of the 1,338 designs of the corpus without floating point (2026-12-28); for base64's test, the largest, the
  tools failed. Wrappers with a seeded error in `wrE` fail within five cycles.
  That list is our reading of the standard. With `WB2AXIP` set, `axi.sh` puts the printed wrapper between the AXI4-Lite properties of [wb2axip](https://github.com/ZipCPU/wb2axip) in place of
  ours (`faxil_slave` towards the CPU, `faxil_master` towards memory; [axi_zipcpu.sv](../ursa/tests/axi_zipcpu.sv)), also for runs of any length. Ten wrappers with a seeded error are all refused, and loads and stores happen under the properties' assumptions.
  Of the corpus's 1,338 designs, 1,322 keep them (2026-12-29); 15 of the largest were not decided in 15 minutes, on base64's test the tool failed, and none breaks a rule.
- `board.ml`: `circuit` replaces the instances of `ext_N` by ports; `core` does so for
  the unit, `ported` for the wrapper and the poller; `top` has the header of the module and the lists of
  connections: which signal is on which code. They are meant to be `inputs_of`, `net_cycle`, `poll_pins` and `wrapper_gets`. An output's answer is 0.
  `check_verilog.py` checks `top` for each design (2026-12-28): that it has wires only, and that each input bit of the circuits and each pin comes from
  the source that these functions say, from its own list of them. All 1,338 designs of the corpus are right. Of 307 connections changed at random in three designs, one with
  the poller, it refuses 306, and the other one means the same wire. The list is written by hand after the Rocq functions, so the same misreading in both would get past it.
- That the loads of the unit's text (`q0`, `q1`..) are the list of a `load_order`: port `k` has the size and the address of the `k`-th load
  of the list, and the list is as said above. That the netlist needs no other answers (`enough`) is checked by `check_verilog.py` for each design that it decides: in its circuit from the rule, a load gets the answer of a port with the same size and
  address, and any answer if there is none, and the next states have to be equal all the same;
  that each port is a load of `gates` is the printer's and the compiler's doing. `ursa-hwgen` checks only the
  sizes: no size is there more often than in `gates`. `check_verilog.py` proves that each port has the address of a load of the rule.
- In the netlists' semantics, two loads of one cycle with the same size and address get the same answer. In the
  hardware each gets that of its own port. When the unit has its clock cycle both have been answered from the same memory, or have address 0 and get 0
  (`unit_tick`); in other cycles the unit does not use them.
- The model of the other side of the memory's bus (`bus_next`, `bus_mem`), and the rules for the CPU's side of the wires
  (`net_step`). They are the outside of the chip.

**Infinite runs** (`ursa_board_net_runs`, `UrsaBoardNetEndless.v`). An infinite run of this board is one of `board` with the same
labels (`behind_run`), and if it is fair (`fair_net`), so is that one (`fair_same`). `fair_net` is `fair_board` with the registers
of the wrapper's netlist in place of the state machine's, and one more condition: a write of the CPU does not wait for ever for
the response to the last one (`s_bvalid`), which the CPU's side of the bus has to take. `net_run_exists`: if the program doesn't end,
there are such runs. For this, `ursa_board_endless` and the theorems about timing were made to hold for every `load_order`.

**Every strategy** (`ursa_main`, `UrsaBoardNetAny.v`). `net_xstep` is a step of this board with bits in the CPU's registers, as `xstep`
is one of `board`, and each is one of those (`net_xfollows`). A strategy here can look at the netlists' registers, and one for `board`
can't, so one strategy here is not one there. But it is for a single run: two states of a run have histories of different length, so
there is a strategy for `board` that says the same in this run (`behind_finite`, `behind_endless`). `ursa_any_strategy`
and `ursa_any_strategy_endless` are for every strategy, so for that one. `ursa_main` says it of every strategy, and that there is one with which
the CPU doesn't get stuck. That there are fair runs is proved for that one, not for every one, as `ursa_any_strategy_fair` does for `board`.

**Not carried over** to the netlists: constant time and erasure. These are
about `step`, `step1` and the poller of `UrsaBoardPoll.v`.

## 6b. Any processor

In the theorems up to here the CPU is CompCert's assembly semantics. Its state has values, a strategy says which of the units'
words are addresses, and the units' memory is the image of the CPU's after each of its steps, by a rule of the system. What this says of
a real CPU was said in prose. `ursa_processor` (`UrsaProcessor.v`) says it in Rocq.

**A processor** (`processor`) is a type of states and six things: the bytes that its loads would get (`p_view`), the
access to a unit that it is at, if any (`p_bus`: which register, and the word that it writes), whether the program has ended, its steps, and what happens when a read
gets a word and when a write is done. Nothing else is known of it. There is no CompCert value in it.

**It implements the assembly semantics** (`implements P R`), if for `R p s`, "the state `p` can be read as the state `s`":

- its view is the image of the memory of `s`;
- if `s` has a step and there is room for what that allocates, `P` has one, and after each one that it has, it can be read as a state after a step of `s`, with the
  same events;
- if `s` is at an access to a unit, `P` is at the same one, and writes a word that stands for the value;
- when it has read the word `z` and its view is `pm`, it can be read as each state that the semantics has after the read, whatever `z` is taken for: a number, or
  any address that has these bits.

`P` can have many readings at once. Where the semantics has no step it can do anything. This is close to the assumption that CompCert's users make about their CPU, but for
the last point, and for return addresses in the first (see below). `exec_same` (§3b) is why that one is fair: two readings of the same bits never ask for different results.
`bits_cpu_implements`: there is such a processor, built from `bits_after`, so the assumption is not empty. It
needs `code_apart` and `respects`, as `ursa_main` does; `ursa_processor` itself has neither. `bits_cpu_holds`: it can start.

**The memory** behind the units' port (`pr_pm`) is another array of bytes at the same addresses. The rules of `pr_step`:

- When the CPU is at a register of a unit, the two are the same (`synced`). At other times
  the port's memory can hold anything: stores that are still in a buffer or a cache.
- When the CPU has read a register, its view is the port's memory (`pr_answer`).
- The units load from and store to the port's memory only.

`URSA_BEFORE_COMMAND`, `URSA_BEFORE_READ` and `URSA_AFTER_STATUS` ([ursa_barriers.h](../ursa/board/ursa_barriers.h)) are for the
first two, with a port that is coherent and takes the CPU's addresses. That they do it is not proved: there is no model of a cache or of a
CPU's order of accesses here. [arm.md](arm.md) says what is tested.

**What it says** (`pr_faithful`), after each finite run: the events are the source's; if the program has ended, the source ends so;
if not, the CPU has a step, or is at a read or write; each unit can always have its next clock cycle; a write is
taken once the response to the last one is. Or there was no room for a block somewhere on the way, and it says this up to there.
An infinite run that is fair (`fair_pr`), and in which there is always room, has the events of a behavior of the source.

**The proof.** Each step is one of the board of netlists under the strategy of `ursa_board_net_runs`
(`pr_follows`). When the CPU is not at a read, no unit is at work and the memory's bus is empty (`at_rest`), so a clock cycle doesn't depend on
the port's memory (`cycle_apart`). When it is, the two memories are the same. The strategy is in the proof only.

**Return addresses.** (Found on 2026-12-29, by running CompCert's assembly semantics next to RISC-V's official simulator: [isa-check.md](isa-check.md).) The first point of `implements` asks for more than a real CPU can give.
A return address is a pointer into a function whose offset counts instructions, and compiled code saves it on the stack. Its image is the function's address plus that
number, and a real CPU has the address of a byte there. This is so on all three CPUs. So no real CPU meets `implements` with `p_view` as its real memory, once a function has saved a return address. Before this was found, this page said that `implements` is what
CompCert's users assume. It was not.

On RISC-V there is a second such place: a saved register with a negative number of 32 bits has its sign in the upper half, and the image has zeros there.

**What the fourth point asks for.** (Changed on 2026-12-30.) After a read, the processor has to be where the semantics is, whatever the word is read as. The memory can be read in several ways, too. Until then the point was about every memory with the same bytes.
No RISC-V processor is like that. A slot of the stack could be read as a saved register with the number -1 of 32 bits, while its bytes have zeros in the upper half. The semantics then loads -1, and the machine loads 4294967295, which is not negative.
Units don't make such a memory. While the CPU waits for an answer, the memory changes by one store of a unit at most, and a store writes no saved register. The point now asks for these memories only (`by_unit`). This makes the theorems stronger,
since they are about more processors. No proof had to change but for the place where a unit's answer comes.

**States that a processor doesn't support.** (2026-12-30.) The definition is about all states of the assembly semantics that a processor's state can be, also those that no compiled program gets to, like one that jumps to the middle of a function whose address
was calculated. A real processor does something else there, since the semantics counts instructions and the processor bytes. So `implements` has a parameter `fine`, which says in which states of the two something is asked of the processor. The theorems hold up to
the first state that is not `fine`, as they do up to the first one without room (`stops`). With `fun _ _ => True` they say what they said before.

**What an access does to the registers.** The third and fourth points treat an access as one step. In the board's software it is a call of a small C function (`ursa_mmio.c`). After it, the semantics (`asm_ret`) has the result, the pc at the return address, the stack pointer and
the registers that a C function keeps for its caller, and nothing of the others. So a processor may have anything in these. Until 2026-12-31 the definition said that the others are as before, which the real function doesn't do: compiled for RISC-V by gcc, it changes a3, a4, a5 and ra.
That was the fourth thing that the definition asked and a real machine doesn't do.

**`ursa_processor_real`** (`UrsaReturn.v`) repairs it. A processor has a real memory next to its view (`real_memory`), and they may differ in a set of bytes that the processor names: those of saved return addresses, and on RISC-V those above saved 32-bit numbers. The units
work on the real one. The conclusions of `ursa_processor` hold up to the first state in which a unit has an access to such a byte open (`touches`). For an infinite run it has to be assumed that there is none. No program
that means something in C has a reason to do this, but that it can't happen is not proved. It is tested: none of 2.7 billion accesses of circuits does it ([isa-check.md](isa-check.md)). `ursa_processor` is not changed: each run of the new system is a run of the old one, with the return addresses written as CompCert has them.

**With `ursa-hwgen -ahead`.** The wrapper makes the loads of a clock cycle one after another. With this option a third circuit
([UrsaAhead.v](../ursa/theories-oc/UrsaAhead.v)) sits between it and the memory's bus. It knows all loads of the cycle, since none of them can depend on another
(`reqs_ok`). It asks for them in the wrapper's order while the memory still works on the first, and gives the wrapper one answer at a time. The wrapper is not
changed; for it this is a memory's bus like any other, and the theorems are for every bus. So the proof is a refinement:

- `ahead_step`: what holds between the two in every cycle. The words that the memory has taken for later, and those still to be asked for, are
  those that the wrapper is still to ask for.
- `ahead_net_ok`: the netlist of the circuit is that machine, for any number of loads that `ahead_ok` accepts.
- `ahead_cycle_ok`: a clock cycle of the three netlists is a cycle of the unit and the wrapper alone, with some other bus.
- **`ursa_processor_ahead`** (`UrsaAheadBoard.v`): the conclusions of `ursa_processor` hold for the board on which any of the units have the circuit. For an infinite run the memory has to
  take each word that is asked for at some time, and the clock must not stop while the wrapper waits.

The memory's bus of this theorem takes any number of reads and answers them in the order in which it took them, as AXI4-Lite asks. A read gets what the memory holds when
it is answered. No store is under way then, since a unit stores only when its loads are done. It is not for `-poll`, and units that make one load at a time do not get the circuit. `ursa_processor_ahead` has `implements` as it is, without the repair of `ursa_processor_real`; the two are not joined yet. The printed Verilog of the unit tests with
it is compared with these designs by `check_verilog.py`, and `axi.sh` checks the rules of AXI4-Lite on it (`URSA_AHEAD=1`): 46 wrappers keep them for runs of any length, 11 are not decided in 10 minutes, 2 have floating point.

**What it doesn't say.** It has no fair-run existence theorem of its own (`net_run_exists` is for the assembly semantics). It
is about the wrapper that holds the CPU's read. With the poller the units run while the CPU computes, and the rule for the memory would
have to be another one. Interrupts, a second core and self-modifying code are outside, as they are in CompCert.

## 7. Files

In `ursa/theories-oc/`, checked by `dune build`:

| file | content | status |
|---|---|---|
| `compcertoc/` | CompCertOC, ported to CompCert 3.18 and Rocq 9.3 (`compcertoc/URSA.md`) | ✅ CompCertOC's proofs, standard axioms |
| `UrsaDevice.v` | device product with the device state in queries and replies (`li_dev`), value-level units | ✅ |
| `KIR.v`, `KIRwf.v` | KIR syntax, cycle semantics `kcycle`; the static width check `kd_wf`, run by the compiler | ✅ (definitions) |
| `RTLtoKIR.v`, `RTLtoKIRproof.v` | translation to KIR; value encoding, first datapath lemmas, write-once | ✅ no admits |
| `HWStub.v`, `UrsaStubspec.v` | stub generation; structural specification of the stubs, proved for `transl_stub` | ✅ no admits |
| `UrsaCompiler.v` | pipeline, `ursa_split` | ✅ (definitions) |
| `UrsaCircuit.v` | pointer encoding, `realizes`; `tr_condition_correct`, `tr_operation_correct` for every translated condition and operation | ✅ no admits |
| `UrsaUnit.v` | dispatch tree; `unit_tick` (one `vtick` = one `kcycle`); bus register map (`kread`, `kwrite`), reset state | ✅ no admits |
| `UrsaBits.v` | Kôika bit-vector primitives as integers | ✅ no admits |
| `KIRtoKoika.v` | conversion to Kôika typed syntax; `conv_ok`, `conva_ok`, `cycle_ok` (against Kôika's `interp_cycle`), `conva_wf` | ✅ no admits, no axioms |
| `KIRopt.v` | 64-bit products from 32-bit multipliers; `oact_kcycle` | ✅ no admits |
| `KoikaUnit.v` | a design's Kôika register file, reset, bus, `krel` | ✅ no admits |
| `UrsaTyping.v` | principal RTL typing invariant `pt_state`, preserved by RTL and `reserve_mmio` | ✅ no admits |
| `UrsaSplitproof.v` | Layer 1 under `cc_ready` | ✅ no admits |
| `UrsaLayer2.v`, `UrsaLayer3.v` | Layers 2–3 at the unit level (`tick_sim`, `answer_sim`) | ✅ no admits |
| `UrsaSplitKoika.v` | the split on RTL down to Kôika, for every CPU: `koika_fsim`, **`ursa_split_koika_correct`** (Layers 1 + 2 + 3) | ✅ no admits, axioms checked by the build |
| `UrsaVRel.v` | value-level units under memory injections (`vtick_inject`, `vread_inject`, `vwrite_inject`) | ✅ no admits |
| `UrsaFrontOC.v` | front end as a big-step simulation (`front_gs`), MMIO reflection, `reserve_fsim` | ✅ no admits |
| `UrsaBackOC.v` | back end under `cc_compcert` (`backend_gs`) | ✅ no admits |
| `UrsaKAsm.v` | the assembly program next to the Kôika circuits, `kproduct_asm` | ✅ (definitions) |
| `UrsaKAsmProof.v` | `kasm_fsim` (lifting through the back end), `cc_compcert_k`, the RTL side conditions | ✅ no admits |
| `HWCoalesce.v`, `HWCoalesceproof.v` | validated register coalescing; `transf_program_correct` | ✅ no admits |
| `KoikaPackage.v` | the Kôika package of a unit, extracted for `ursa-hwgen` (`ursa/hwgen/pkg`) | ✅ (definitions) |
| `UrsaEnd.v` | **`ursa_correct`** (end to end) | ✅ no admits, axioms checked by the build |
| `KIRsimp.v` | expressions composed with simplification, and their depth (`-fhw-simp`) | ✅ no admits |
| `HWFast0.v`, `HWFast0proof.v` | the reference model of `-fhw-fast` without ports, FPU or narrowing; `HWFast` coincides with it there | ✅ no admits |
| `HWFastproof.v` | fast units at the circuit level (`vfast_cycle`, `fast_design_vfast`) | ✅ no admits |
| `HWKnown.v`, `HWUnrollCert.v`, `HWUnroll.v`, `HWUnrollproof.v` | loop unrolling, validated from a certificate | ✅ no admits |
| `HWRename.v`, `HWRenameproof.v` | node-by-node register renaming, validated | ✅ no admits |
| `HWSchedCheck.v`, `HWSched.v`, `HWMemComm.v`, `HWSchedproof1.v`, `HWSchedproof.v` | scheduling and dead-store removal, validated from a certificate | ✅ no admits |
| `UrsaValues.v`, `UrsaValuesDev.v`, `UrsaBackward.v` | the assembly program next to the value-level units: determinism, and the backward theorems | ✅ no admits |
| `ClosedSmallstep.v`, `ClosedBehaviors.v`, `UrsaClose.v`, `UrsaCloseCC.v`, `UrsaCloseInit.v`, `UrsaClosed.v`, `UrsaFromC.v` | whole programs: **`ursa_correct_whole`**, **`ursa_fast_correct_whole`** | ✅ no admits, axioms checked by the build |
| `UrsaPoll.v`, `UrsaBus.v`, `UrsaBusAsm.v`, `UrsaBusWhole.v` | a bus that answers BUSY instead of waiting: **`ursa_bus_whole`**, **`ursa_fast_bus_whole`** | ✅ no admits, axioms checked by the build |
| `UrsaCircuitsWhole.v` | whole programs next to the circuits: **`ursa_circuits_whole`**, **`ursa_fast_circuits_whole`**, `circuits_have_room` | ✅ no admits, axioms checked by the build |
| `UrsaNetlist.v` | a clock cycle is what the gates of Kôika's netlist compute: `kcyc_ncyc`, `ncyc_any` | ✅ no admits |
| `UrsaAdapterData.v`, `UrsaAdapterFsm.v`, `UrsaAdapterUnit.v` | the wrapper's state machine that loads and stores for a unit over a bus of words: `unit_loads`, `unit_stores` | ✅ no admits, axioms checked by the build |
| `UrsaCoherence.v` | a unit's store writes its registers' bits, and the flat memory still holds the CPU's: `unit_store`, `flat_load` | ✅ no admits |
| `UrsaFlat.v` | the hardware's memory as a flat array of bytes: `flat_adapter_ok`, `image_store` | ✅ no admits |
| `UrsaTheorem.v` | one theorem of each kind for every setting: **`ursa_open`**, `ursa_linked`, `ursa_backward`, `ursa_program`, **`ursa_circuits`**; `flat_memory_answers` | ✅ no admits, axioms checked by the build |
| `UrsaReqs.v`, `UrsaBoardFacts.v`, `UrsaBoard.v` | the CPU next to the wrappers around the netlists, and one flat memory: **`ursa_board`** | ✅ no admits, axioms checked by the build |
| `UrsaBoardPoll.v`, `UrsaBoardPollEndless.v`, `UrsaPollNet.v` | units that run between the CPU's reads of the status: **`ursa_board_polling`**, **`ursa_polling_endless`**, `polling_step` | ✅ no admits, axioms checked by the build |
| `UrsaDecode.v`, `UrsaWords.v` | the CPU and the netlists, without recorded values: **`ursa_words`** | ✅ no admits, axioms checked by the build |
| `UrsaOpen.v` | open programs next to the circuits, every behavior: **`ursa_open_backward`** | ✅ no admits, axioms checked by the build |
| `UrsaCpuFront.v`, `UrsaCpu.v`, `UrsaCpuWhole.v` | what the proof needs of a CPU; x86-64 and AArch64 are instances (`UrsaCpuName.v`): **`ursa_open_cpu`**, **`ursa_circuits_cpu`** | ✅ no admits, axioms checked by the build |
| `UrsaCT.v`, `UrsaCTNet.v`, `UrsaCTPort.v`, `UrsaCTStart.v` | timing that does not depend on secrets: **`ct_run`**, **`ct_calls`**, `ct_wrapper`, `ct_start` | ✅ no admits, axioms checked by the build |
| `UrsaBoardCT.v` | correctness and constant time of the same system: **`ursa_board_ct`**, `ursa_boards_ct` | ✅ no admits, axioms checked by the build |
| `UrsaOneReq.v`, `UrsaOneAnswer.v`, `UrsaBoardOne.v`, `UrsaBoardOneEndless.v` | the wrapper that keeps one answer: `single_sound`, `one_same`, **`ursa_board_one`**, `ursa_board_one_endless` | ✅ no admits, axioms checked by the build |
| `UrsaWrapper.v`, `UrsaWrapperCircuit.v`, `UrsaWrapperProof.v`, `UrsaWrapperNet.v` | the wrapper as a design, extracted for `ursa-hwgen`, and its netlist: **`wrapper_run`**, `wrapper_run1` (§6a) | ✅ no admits, no axioms, checked by the build |
| `UrsaWrapperWires.v`, `UrsaBoardNet.v` | the netlists of a unit and its wrapper, connected, and the board with them: `net_cycle_ok`, **`ursa_board_net`** (§6a) | ✅ no admits, axioms checked by the build |
| `UrsaBoardNetEndless.v`, `UrsaBoardNetAny.v` | infinite runs of that board, and every strategy: **`ursa_board_net_runs`**, **`ursa_main`** (§6a) | ✅ no admits, axioms checked by the build |
| `UrsaProcessor.v` | any processor that implements the assembly semantics, with a memory of its own: **`ursa_processor`**, `bits_cpu_implements` (§6b) | ✅ no admits, axioms checked by the build |
| `UrsaReturn.v` | a processor whose real memory has return addresses of its own: **`ursa_processor_real`** (§6b) | ✅ no admits, axioms checked by the build |
| `UrsaAhead.v`, `UrsaAheadFsm.v`, `UrsaAheadNet.v`, `UrsaAheadWires.v`, `UrsaAheadBoard.v` | the circuit of `-ahead`, extracted for `ursa-hwgen`, and the board with it: `ahead_net_ok`, `ahead_cycle_ok`, **`ursa_processor_ahead`** (§6b) | ✅ no admits, axioms checked by the build |
| `UrsaPoller.v`, `UrsaBoardPollNet.v`, `UrsaBoardPollNetEndless.v` | the poller as a design, extracted for `ursa-hwgen`, and the board with three netlists per unit, for finite and infinite runs: `poller_ok`, **`ursa_board_polling_net`**, **`ursa_polling_net_runs`** (§6a) | ✅ no admits, axioms checked by the build |
| `UrsaReadings.v`, `UrsaReadInstr.v` (for each CPU), `UrsaReadStep.v`, `UrsaReadCpu.v`, `UrsaAnyDevice.v`, `UrsaBitsBoard.v`, `UrsaAnyStrategy.v` | two readings of the same bits, and every strategy: `exec_same`, `step_same`, `move_same`, `bits_after`, `any_strategy` for any device on bits, `ursa_any_strategy` for the units. `UrsaAnyDeviceEndless.v`, `UrsaAnyStrategyEndless.v`: infinite runs, `any_strategy_endless`, `ursa_any_strategy_endless`, `ursa_any_strategy_fair`. `UrsaDma.v`, `UrsaDmaCopy.v` and `UrsaDmaDriver.v` (`ursa/arch/x86`): a DMA engine and its driver, `dma_any_strategy`; `UrsaDmaExample.v`: one program that meets its hypotheses | ✅ no admits, axioms checked by the build |
| `UrsaPublic.v`, `UrsaStubArgs.v`, `UrsaBoardArgs.v` | the public registers, from the arguments of a call: `public_same`, `split_stubs`, `ursa_board_words` | ✅ no admits, axioms checked by the build |
| `UrsaAdapterLive.v`, `UrsaBoardEndless.v` | infinite runs of the board, with fair clocks and buses: **`ursa_board_endless`**, `ursa_board_runs`, `ursa_board_ends`, `fair_signals` | ✅ no admits, axioms checked by the build |
| `UrsaRoom.v` | addresses for the blocks of a run, with a bound on what is in use at a time: `room_in_use`, `circuits_have_room_in_use`, `board_has_room` | ✅ no admits, axioms checked by the build |
| `UrsaErase.v`, `UrsaBoardErase.v` | what a call leaves in the unit's registers: **`ursa_board_erase`** | ✅ no admits, axioms checked by the build |
| `UrsaOneMemory.v` | the hardware with one flat memory for the CPU and the units: **`ursa_one_memory`** | ✅ no admits, axioms checked by the build |
| `UrsaRuns.v`, `UrsaMain.v` | the netlists with their ports and clock, next to the CPU: **`ursa_hardware`** (every setting, finite runs), **`ursa_hardware_endless`** (infinite runs, fair clocks) | ✅ no admits, axioms checked by the build |
| `UrsaNoExt.v`, `UrsaClock.v` | units that run on their own clock while the CPU executes: **`ursa_free_clock`** (default compiler, finite runs) | ✅ no admits, axioms checked by the build |
| `UrsaDeviceLift.v` | lifting any simulation to programs next to devices: **`device_lift`**; `kasm_fsim` and `kasm_fsim_fast` are instances | ✅ no admits |
| `UrsaBusPort.v`, `UrsaBusNet.v`, `UrsaPorts.v` | the bus port as part of the design, and its netlist: `port_tick`, `port_write`, **`ursa_ports`**, **`ursa_fast_ports`** | ✅ no admits |
| `UrsaUnits.v`, `UrsaLink.v` | separately compiled modules with hardware: `ursa_correct_linked`, `ursa_fast_correct_linked` | ✅ no admits |
| `UrsaNative.v` | what a unit asks the CPU for: `unit_upcall`, `fast_unit_upcall` | ✅ no admits |
| `UrsaAdapterRef.v` | an adapter that satisfies `adapter_ok`: `adapter_ref_ok` | ✅ no admits |
| `UrsaLayout.v` | the memories of a run are realized: `whole_run_realizes`, `enough_addresses` | ✅ no admits, axioms checked by the build |
| `UrsaAdapter.v`, `UrsaXtick.v`, `UrsaKAsmStore.v` | the adapter; the unit's step with loads, stores and floating point; replies with a changed memory | ✅ no admits |
| `HWNarrowproof.v` | narrowing: the masked circuit against the unmasked one, `vfast_n` | ✅ no admits |
| `UrsaFastLift.v` | fast units at the device level, `kasm_fsim_fast` | ✅ no admits |
| `UrsaStubspecPro.v` | structural specification of the prologue stubs (`transl_stub_pro_shape`) | ✅ no admits |
| `UrsaSplitFastproof.v` | the split with fast units, **`ursa_split_fast_correct`** | ✅ no admits |
| `HWInline.v`, `HWInlineproof.v` | hardware inlining; CompCertOC's inlining proof for any compatible environment | ✅ no admits |
| `UrsaFastEnd.v` | **`ursa_fast_correct`** (`-fhw-fast`, end to end) | ✅ no admits, axioms checked by the build |

**OCaml** (unverified, outside the theorem): `ursa/ocaml/Ursacoalesce.ml`
(the coalescing oracle, checked), `ursa/ocaml/PrintKIR.ml` (the `.kir`
printer) and `ursa/ocaml/KirText.ml` (the `.kir` reader; `ccomp` checks both on each design), `ursa/hwgen/hwgen.ml` (the MMIO bus of the simulation).
