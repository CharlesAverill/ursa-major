# Ursa Major — design

Ursa Major is a fork of CompCert that lets you mark C functions as
*hardware*:

```c
__attribute__((hardware))
uint32_t is_even_and_print_hello(uint32_t x) {
    printf("Hello, %d!\n", x);
    return x % 2 == 0;
}
```

`ccomp` then produces, from one C file:

1. **Software:** the usual CompCert-compiled program, but with each
   hardware function's body replaced by a **driver stub** that talks to the
   hardware unit over MMIO;
2. **Hardware:** one **Kôika** design per hardware function (compiled by
   Kôika's verified compiler to circuits/Verilog, and to a cycle-accurate
   C++ model by Cuttlesim);
3. **Simulation glue:** a C++ MMIO "bus" so that the software and the
   Cuttlesim models run together as a single native process.

The observable behavior (CompCert event trace: `printf`s, volatile
accesses, …) of the HW/SW program is that of the original C program. This is
proved for x86-64 and AArch64 ([correctness.md](correctness.md)). [models.md](models.md)
says what "the HW/SW program" is in the theorem.

## 1. Pipeline

```
           C source with __attribute__((hardware))
                         │  CompCert front end (unchanged)
                         ▼
                  Csyntax → Clight → Csharpminor → Cminor → CminorSel → RTL
                                                                      │ (unchanged RTL optimizations:
                                                                      │  tailcall, inlining, constprop,
                                                                      │  CSE, deadcode …)
                                                                      │ HWCoalesce: validated register
                                                                      │ coalescing of hardware functions
                         ┌────────────────────────────────────────────┤
                         │ hardware functions                         │ software functions
                         ▼                                            ▼
        RTLtoKIR (ursa/theories-oc/RTLtoKIR.v):           HWStub (ursa/theories-oc/HWStub.v):
        RTL CFG → FSMD expressed as one Kôika rule        hardware fn body := MMIO driver loop
        + an *upcall table*                              (calls Ursa runtime; services upcalls)
                         │  .kir file                                 │
              ursa-hwgen: KIR → Kôika typed rule                      │ rest of CompCert back end
              (extracted, proved: KoikaPackage.v)                     ▼
                         │                                       x86-64 assembly
              Kôika: verified compile to circuits
                         │
          ┌──────────────┴──────────────┐
          ▼                             ▼
   Verilog (Kôika backend)      Cuttlesim C++ model + Ursa MMIO bus shim
```

* The split happens at **RTL**, exactly where Vericert (CompCert-based
  verified HLS) splits. RTL is a CFG of three-address instructions over
  unbounded pseudo-registers, ideal for an FSM-with-datapath.
* `KIR` is a tiny first-order IR (registers, bit-vector expressions,
  writes, `if`, sequencing) that is **a syntactic subset of Kôika's untyped
  `uaction`**, defined inside the CompCert tree so it can be extracted
  together with CompCert. The conversion KIR → Kôika's typed syntax
  (`ursa/theories-oc/KIRtoKoika.v`, after `KIRopt.v` builds 64-bit
  products from 32-bit multipliers) is proved, and `ursa-hwgen` runs its
  extraction (`KoikaPackage.v`, extracted into `ursa/hwgen/pkg`): it
  reads the `.kir` file that `ccomp` writes, checks that the design
  prints back to the same text, and hands the package to Kôika's
  backends.

## 2. Hardware architecture (one unit per hardware function)

The Kôika design for `f` (`ursa/theories-oc/RTLtoKIR.v`) has these registers.
The *index* is the register's MMIO address within the unit's window
(`kreg_index`); the unit number is the identifier of `f`.

| register | index | width | written by | meaning |
|----------|-------|-------|-----------|---------|
| `cmd`    | 0     | 2     | CPU       | `1` START, `2` RESUME; the hardware clears it |
| `status` | 1     | 2     | HW        | `0` IDLE, `1` BUSY, `2` UPCALL (waiting for the CPU), `3` DONE |
| `pc`     | 2     | ⌊log₂ max node⌋+1 | HW (+CPU on resume) | current RTL node (FSM state); `1` at reset |
| `ret`    | 3     | 64    | HW        | return value |
| `r<n>`   | 16+n  | 64    | HW (+CPU) | RTL pseudo-register `n` (only those used by `f`) |

32-bit values are held zero-extended in the 64-bit registers; floats as
their IEEE bits; pointers as addresses. All registers reset to 0, except
`pc`, which resets to 1. A single Kôika rule runs every cycle:

```
if status == BUSY then
    <dispatch on pc>: <hardware for RTL instruction pc>   (one instruction per cycle)
else if cmd == START  then pc := entry; status := BUSY; cmd := 0
else if cmd == RESUME then status := BUSY; cmd := 0
```

The dispatch is a balanced decision tree, a binary search on `pc` value
ranges (`tr_range`). Its depth, and the mux depth of the circuit, is
logarithmic in the number of RTL nodes.

Hardware for an RTL instruction (Vericert-style):

* `Iop` with a hardware datapath (`tr_operation`: integer/long
  arithmetic and logic, shifts, multiplication, signed division by a
  power of two in the form of `Int.shrx_shr_2`, comparisons, `Osel`,
  float constants, addressing modes that do not involve symbols or the
  stack): write `r<dst>`, `pc := succ`. Each is proved correct against
  `eval_operation` (`UrsaCircuit.tr_operation_correct`).
* `Icond` (integer/long conditions), `Ijumptable`, `Inop`: next-state logic.
* `Ireturn r`: `ret := r`, `status := DONE`.
* **Everything else is an *upcall*:** `status := UPCALL`, `pc` unchanged.
  This covers loads and stores (CPU memory is not visible to the
  device), calls and tail calls (to software, external functions such as
  `printf`, function pointers), builtins, and — for now — operations with
  no datapath (division, floating-point arithmetic including negation
  and absolute value, `Oaddrsymbol`, `Oaddrstack`, float conditions).

The generated rule writes each register at most once per cycle on every
path, so a cycle never aborts (proved: `transl_function_never_aborts` in
`ursa/theories-oc/RTLtoKIRproof.v`).

## 3. Software stub (driver)

The body of `f` in the software program is replaced by an RTL stub
(`ursa/theories-oc/HWStub.v`) with the same signature, parameters, stack frame
size and register numbering. In pseudo-C:

```c
T f(T1 a1, ..., Tn an) {               // same RTL params as f; same frame (sp)
    MMIO_W(F, r_param1, a1); ...       // write parameters and every other
                                       // register live at entry
    MMIO_W(F, cmd, START);
    for (;;) {
        switch (MMIO_R(F, status)) {
        case DONE:   return (T) MMIO_R(F, ret);
        case UPCALL:
            switch (MMIO_R(F, pc)) {   // generated: one case per upcall node n
            case n:                    // e.g. n: r5 = call printf(r3, r4) -> m
                r3 = MMIO_R(F, r3); r4 = MMIO_R(F, r4);   // registers used by n
                <instruction n itself, verbatim, on the CPU>
                MMIO_W(F, r5, r5);                        // registers defined by n
                MMIO_W(F, pc, m);                         // successor
                MMIO_W(F, cmd, RESUME);
                break;
            ...
            }
        default: ;                     // BUSY: keep polling
        }
    }
}
```

**Re-entrancy.** A call upcall may re-enter the unit: by recursion,
through other functions, or through callbacks (`qsort` calling a
hardware comparator from inside a hardware function). The unit has one
register file. So around a call, the stub reads the unit's registers
that are live after the call into its own pseudo-registers, which have
the same numbers. That context lives on the CPU stack. After the call
returns, the stub writes it back. Liveness is CompCert's `Liveness`
analysis, made *strict* (dead operations still read their arguments,
because the hardware executes them). The fuzzer found this bug on
CompCert's own `fib.c`.

Re-executing the *same RTL instruction* on the CPU (with the stub's own
`sp`, so `Oaddrstack`/stack loads and stores address the real frame) is
what makes the split easy to prove: the source and target perform the
same step on the same values (`docs/correctness.md` §2). An `Itailcall`
upcall is a real tail call from the stub, after it frees the frame.

**Registers live at entry.** Besides the parameters, the stub sends every
register that is (strictly) live at the entry point. Such registers are
read before they are written on some path, and CompCert's semantics gives
them `Vundef`. Sending them keeps the unit's register file equal to the
source's on every live register, which the proof needs.

**Compile-time checks.** `transl_stub` reports a compile error for a
function whose liveness analysis fails, whose register or node numbers do
not fit the MMIO index space, whose successor nodes or entry point exceed
its largest node (`max_pc`, so that every `pc` the stub writes fits the
hardware `pc` register), or that contains a builtin with a split-long
result. On that last construct CompCert's liveness and RTL semantics
disagree; x86-64 RTL does not produce it. `ursa_split` also checks that
the C front end declared the MMIO functions (it declares them whenever a
hardware function exists, so the symbols are the same before and after
the split) and that unit numbers are distinct.

`MMIO_R`/`MMIO_W` are, on real hardware, `volatile` loads/stores to the
unit's MMIO window (CompCert turns these into `Event_vload`/`Event_vstore`
trace events), and in simulation calls into the Cuttlesim bus shim
(`__ursa_mmio_read_<k>`/`__ursa_mmio_write_<k>(unit, index, ...)`, `k` ∈ i32/i64/f32/f64, which are CompCert external
calls). In the theorems they are external calls that the units answer, inside
the system, so they are not events of its trace (models.md).

## 4. Events: greedy upcalls vs. buffered events

**Decision: greedy (streaming) upcalls.** Each event-producing action of the
hardware function is serviced by the CPU *at the moment the hardware reaches
it*, and the hardware waits for the CPU's acknowledgement (and result).
Reasons:

1. **Divergence and reactive behaviors.** CompCert's observable behaviors
   include `Diverges(t)` and `Reacts(T)` (infinite traces). A hardware
   function that loops forever printing must print forever. A
   buffer-until-return design would turn `Reacts(T)` into `Diverges(ε)` —
   not a refinement. Greedy upcalls keep it: `ursa_hardware_endless` proves
   that an infinite run of the hardware is one behavior of the source.
2. **Inputs / results.** CompCert events carry *results* (an external
   call's return value, a volatile load's value). `printf` returns an int;
   `getchar`, `read`, volatile device reads feed back into the computation.
   These need a round trip; a write-only event queue cannot express them.
3. **Bounded hardware.** A buffered design needs an unbounded event buffer
   to be correct; greedy upcalls need one slot.
4. **Memory consistency for free.** Since loads/stores to CPU memory are
   also upcalls serviced in program order, an event such as
   `printf("%s", buf)` sees exactly the memory the source program would.
5. **Precedent.** BORPH's *hardware system calls* (So & Brodersen) and
   CompComp's *interaction semantics* (Stewart et al.): the module
   *suspends at external calls* and the environment resumes it — our
   protocol is that semantics implemented in hardware.

**Optimization we intend to add later (keeps the theorem):** *posted*
upcalls. If the upcall's result is dead (e.g. `printf`'s return value is
unused) and it does not read memory that the hardware writes later
without an intervening upcall, the hardware may enqueue it in a FIFO and
continue; the CPU drains the FIFO in order. Order of events is still the
program order because all side effects are serialized through the same
FIFO. This gives the "don't wait" behavior without losing the properties
above (the FIFO is bounded; when it is full the hardware stalls).

## 5. Simulation and separate compilation

For a C file `x.c` with hardware functions, `ccomp` writes `x.kir`
(KIR, as S-expressions) and runs `ursa-hwgen`, which writes `x.ursa/`:

* `ursa_<f>_<unit>.hpp`: the Cuttlesim model of `f` (Kôika `cpp` backend);
* `ursa_<f>_<unit>.v`: Verilog (Kôika's verified RTL backend; skipped with
  `-fno-hardware-verilog`);
* `ursa_sim.cpp`: the bus. It maps (unit, register index) to a
  Cuttlesim register. A read of `status` while the unit is BUSY advances
  the model's clock until the status changes (the CPU would spin; the
  simulator skips the spinning).

The bus is compiled with `g++` and merged into `x.o` (`ld -r`), so
separately compiled objects link normally; libstdc++ is linked as needed.

**Unit numbers** are a hash of the source file name and the function
name (`HWStub.unit_id_of`), so units from different files do not
collide. The buses of all files register their units in one registry
(an `inline` C++ function: one instance per program). The
`__ursa_mmio_*` entry points are weak, identical definitions. A
collision is detected at start-up. Kôika module names include the unit
number, so `static` functions with the same name in two files coexist.

## 5b. Hardware register allocation

CompCert's RTL uses a fresh pseudo-register for every temporary, so a
unit with one 64-bit Kôika register per pseudo-register is large and slow
to generate. Before the split, `ccomp` coalesces the registers of each
hardware function (`HWCoalesce.v`), by translation validation:

* an OCaml oracle (`ursa/ocaml/Ursacoalesce.ml`) colors the interference
  graph, per register type: a definition interferes with every register
  live after it, and the parameters with each other and with everything
  live at the entry;
* liveness is *strict*: every instruction reads its arguments, even when
  its result is dead, because the unit executes all of them;
* a checker in Rocq accepts the renaming only if no two registers that
  share a name are both live at any node, and if the renamed function
  type-checks; otherwise the function is left unchanged.

`HWCoalesceproof.v` proves the pass correct (an RTL forward simulation,
composed into `ursa_correct`). The stubs and the MMIO interface are
generated after the pass, from the renamed function, so nothing else
changes. `URSA_HWGEN_STATS=1` prints each unit's register count.

## 5c. Address hoisting and fast units (`-fhw-fast`)

**Address hoisting** (`HWAddr.v`, proved in `HWAddrproof.v` and composed
into `ursa_correct`). A unit cannot compute the address of its stack
frame or of a global, and CompCert recomputes these inside loops, so each
was an upcall per iteration. The pass computes each base address once,
in a prologue at the function's entry, into a fresh register, and
rewrites the uses into additions the unit performs. For sha256 this
removes 45% of the upcalls.

**Fast units** (`ccomp -fhw-fast`, `HWFast.v`; off by default).
`ursa_correct` covers the default translation, and `ursa_fast_correct`
everything that `-fhw-fast` does, with any of `-fhw-inline`,
`-fhw-unroll`, `-fhw-sched`, `-fhw-load-ports` and `-fhw-narrow`. The
unit loads from memory and computes in floating point itself, within the
cycle, and an adapter performs its stores. `-fhw-memport` (memory and FPU ports, on-chip
memories), described below, is not proved (correctness.md §3c). Three departures from
one-instruction-per-cycle:

* *Chaining.* The unit's state is the head of a block. A cycle executes
  the whole block: register reads are replaced by the expressions that
  computed them, so each register written is one combinational circuit
  over the registers at the start of the cycle. A block goes on through
  merge points, whose logic is duplicated into the predecessors. It ends
  at a load, an upcall, a jump table, or when the depth budget
  (`-fhw-chain=N`, default 8; a multiplier counts 4) or the expression
  size limit is reached. The pc register only ever holds block heads.
* *If-conversion.* At a branch, the block continues on both sides inside
  an `if` (`-fhw-branches=N` nested branches per cycle, default 2). The
  condition's depth counts against the budget of what follows.
* *Memory ports* (`-fhw-memport`). Request registers,
  pseudo-registers above the function's own, so KIR and its proved
  translation to Kôika are unchanged:
  `lreq laddr lsize rdata resp` for loads and `sreq saddr sdata ssize`
  for stores. A memory adapter services them between cycles: the
  simulator's bus does here, an AXI master would on a board. A store is
  posted. `HWAddr` with `mem = true` also
  rewrites loads and stores addressed through the stack or a global onto
  the hoisted base registers, so every access can use the ports.

A return also writes `pc` (the return's node, as in the one-step
unit). The compiler checks that the state set is closed
(`HWFast.fast_check`: the entry, the resumption points after upcalls and
every exit of a block are heads).

The stub (`HWStub.transl_stub_pro`) computes the prologue's base
addresses itself, before START, and sends them with the registers live
at entry. The unit starts after the prologue, so a call costs no upcall
for them. The stub does not save a global base register around calls
if nothing else writes it, since its value is then the same in every
activation. The coalescing oracle gives each base register a number of
its own, so that this is the case.

**Inlining callees** (`-fhw-inline`, off by default, in both compilers:
`backend/Inliningaux.ml`). The functions that hardware functions call
are inlined into them, if they are not hardware functions themselves,
not recursive, at most 400 RTL instructions (`-fhw-inline-size`), free of loops
(`-fhw-inline-loops` lifts that), and the unit can execute all their
instructions (loads and stores only with `-fhw-fast`'s ports). A call
then no longer costs an upcall. Hardware functions are never inlined
into their callers, or their unit would never be called. This is CompCert's
inlining heuristic (`Inlining.should_inline`, a parameter of the proof),
so the compiler stays verified.

**Several loads in flight** (`-fhw-load-ports=N`, default 2; port 0 is
the load half above, ports 1.. are five more registers each,
`HWFast.lport_of`). A load is issued on a free port and the block goes
on. The block stops at the first instruction that reads or writes a
register whose value is in flight, at a store (the adapter performs a
cycle's store before its loads, so a store cannot follow a load that
is in flight), or when the ports run out. It then goes to a *wait
state*, which waits until every response is there, takes the values,
and chains on. Wait states are numbered above the RTL nodes, and one is
shared by every path that reaches the same node with the same loads in
flight, so loops do not unroll. A load issued in cycle t has its data in
cycle t + `URSA_MEM_LATENCY`.

**Erasing** (`-fhw-erase`, on with `-fhw-constant-time`, else off; `HWFast.last_env`). The cycle in
which a call returns writes 0 to every register of the function, instead of
what it has computed for them. The cost is small: for
`cswap.c`, `select.c` and the SHA-3 chain 5% more, 16% fewer and 1% fewer
LUTs (yosys for ECP5, not placed), and the same registers and cycles. The proof allows it for every unit: what the registers hold after
a return is not specified (`UrsaXtick.xtick_return`), since the stub sends
all registers that are live at the entry before each START, and writes back
those that it kept around a call before RESUME. What it is for:
[threat-model.md](threat-model.md).

**List scheduling** (`-fhw-sched`; `HWSched.v` is an untrusted OCaml
oracle, `ursa/ocaml/Urssched.ml`). The code CompCert produces
alternates loads and their uses, so the block above would stop at the
first use. Before register coalescing, which would add false
dependences, each straight-line run is reordered, as Bambu's and
LegUp's schedulers do. A run is made of operations, loads and stores,
each node with a single predecessor. Within a run:
- *Memory disambiguation*: register dependences are kept, and a store
  stays in order with every load and store whose address may overlap
  its own. CompCert's value analysis decides this, as its CSE does
  (`ValueDomain.pdisjoint` on the abstract addresses): accesses to two
  different globals, or to two disjoint parts of one, may swap. Loads
  always may.
- *Dead-store elimination*: a store that a later store of the same
  chunk to the same address (same addressing, same registers, not
  redefined in between) overwrites, with no load in between that may
  read it, becomes a nop.
- *Register renaming*: every definition of a register that the run
  defines again later gets a fresh register, up to its last
  definition, which keeps the original one. This removes the
  write-after-read and write-after-write dependences between the copies
  of an unrolled loop or of inlined code, which reuse registers.
- *Scheduling*: the run is emitted the way HWFast cuts it into states.
  A state chains instructions until one touches the result of a load
  in flight, issues up to `-fhw-load-ports` loads, and stores (up to
  `-fhw-store-ports`) only while no load is in flight. So each segment
  first takes every ready instruction other than a load (HWAddr's base
  addresses first, the stores within the port budget), then the ready
  loads, the most critical first (by the number of loads on their
  longest dependence path), up to the port count; the next segment
  starts when they have answered. (An earlier version put the loads
  and their address computations first; on AES with inlining, where
  every value feeds a later S-box lookup, that kept the source order:
  541 cycles per call, 263 now.)

**On-chip memories** (`-fhw-local-mem`; `PrintKIR.regions`, served by
the adapter). Accesses whose address falls in one of these regions go
to a memory of the unit (one cycle, two accesses per memory per cycle,
dual-port BRAM) instead of external memory:
- the frame, if no value derived from its address reaches the CPU
  (stored, passed to a call or a builtin, returned, or used by an
  upcall);
- read-only globals, as ROMs;
- with `-fhw-local-globals`, in units without upcalls, also writable
  globals. These are copied in at START and written back at the end if
  the unit stored into them; both copies are charged one 8-byte word
  per cycle.

Region bounds are latched at START from the hoisted base registers.
None of this changes what the program computes; the simulator's
memory stays the real one.

**Floating-point unit** (`-fhw-fpu[=N]`, `HWFast.fpu_op`). Float
operations go to N ports of an FPU outside the circuit. A port is a
request (operation code, two operands) and a response, used like a
load port. The simulator computes the operation with the host's IEEE
arithmetic (SSE, bit-exact with the CPU's code), after the latencies
of pipelined FloPoCo or HardFloat operators: 3 cycles for add, sub and
mul; 10 or 20 for div; 2 for conversions; 1 for the rest. On a board,
the ports would drive such a core.

**Several stores per cycle** (`-fhw-store-ports=N`, default 1),
performed by the adapter in port order, which is program order.

**Frame partitioning** (`-fhw-partition=N`; Vitis' complete array
partitioning, LLVM's SROA). A frame of at most N equal slots becomes
one register per slot, or at most N/4 slots if some index is a
variable, since a variable index costs a mux tree. Conditions:
- the frame's base address is used only through copies defined once;
- the base and its copies are used only as the base of load and store
  addresses;
- every frame access has the same size.

The checks are in `HWFast.partition_of`. The coalescing oracle gives
the frame's copies registers of their own, so that it can follow
them. Within the symbolic chain the
slots are ordinary registers:
- a constant index reads or writes its slot;
- a variable index reads through a balanced mux tree and writes every
  slot through a comparison.

Partitioned loads and stores use no memory port and do not end the
block. md5's rounds then chain without waiting for `m[k]`. aes, with
its callees inlined, goes from 489 to 355 cycles per call.

**Small data in the unit** (`-fhw-frame-regs=N`, `-fhw-tables=N`; not proved,
off by default). The same idea as `-fhw-partition`, but as passes on RTL, and with
`-fhw-fast` alone: arrays of the frame become registers, loads from const globals become
logic. With one of the two flags the driver runs a pipeline of its own
(`HWLocal.v`, `ursa/arch/x86/Ursalocal.ml`), which no theorem is about. x86-64
only. They exist to measure whether a proof would pay: [local-memory.md](local-memory.md).

**Narrow registers** (`-fhw-narrow`). Registers that RTL typing gives
a 32-bit type are written masked to 32 bits, so synthesis drops their
upper halves (md5's unit: −11% LUTs, −19% flip-flops).

**Smaller and faster cycles** (`-fhw-simp`, `-fhw-cut-loops`, `-fhw-bind`; all
off by default; performance.md, "Taking the circuits apart").
- `-fhw-simp` composes a cycle's operations with constructors that simplify
  (`KIRsimp`): constants are computed, `x + 0` goes, a product by a constant becomes shifts
  and at most two sums. The depth budget then counts what costs time: a rotation is
  wires (x86's `lea` made it a multiplication), a carry chain counts 2, a
  product 8. So use `-fhw-chain=12` with it, instead of 7 or 8.
- `-fhw-cut-loops` ends a cycle before a loop's header. Chaining went on
  through it, so the last cycle of an iteration had a part of the next one, the
  one after that started elsewhere, and the unit got a state, with its own copy of the
  loop, for each place where an iteration could start. The oracle
  is `ursa/ocaml/Urscut.ml`.
- `-fhw-bind` keeps values that only live within a cycle out of the registers
  that others use, and gives copies one name. It asks HWFast where the
  states are.

`-fhw-inline-size=N` raises the inlining limit (400 by default). A
callee is inlined only if its size, with its own callees inlined (each
call site counting), is at most 8·N. A hardware function's own call sites
share a budget of 8·N: they are taken smallest first, and the rest stay
calls. Before the budget, monocypher's `crypto_eddsa_check_equation`
inlined to about 44,000 instructions and took 12 minutes to compile.

Under `-fhw-fast`, the chosen callees are inlined into the hardware
functions only, by `HWInline` (CompCert's inliner, run right after
RTLgen with Inliningaux's decision set to the hardware set). The
verified pipeline inlines them in every caller, because its decision
depends on the callee alone; that grew the CPU code too (monocypher:
register allocation took 23 s instead of 0.8 s). It is proved
(`HWInlineproof.v`), as Inlining is, for any function environment that is
compatible with the program.

**Loop unrolling** (`-fhw-unroll[=N]`, `HWUnroll`, an OCaml oracle in
`ursa/ocaml/Ursunroll.ml`). This pass fully unrolls loops whose trip
count is a compile-time constant, as LegUp, Vivado and Bambu can do
under a pragma or a size threshold. It runs on the RTL that RTLgen
produced, before CompCert's optimizations, which then fold each copy's
induction variable, so array indices and addresses become constants.

A loop is unrolled when:
- it is innermost (the pass repeats, so outer loops follow);
- it has one back edge and a single exit, a conditional branch that
  dominates the latch;
- simulating the iteration's dominator chain with CompCert's abstract
  evaluator (`ValueAOp`), from the constants just before the loop,
  decides that branch exactly and leaves within 256 iterations;
- the unrolled code is at most N instructions (1000 by default).

Results: tiny-aes, 2075 → 1444 cycles per call (Bambu's default: 1650);
adpcm-enc 257 → 245; iir 208 → 193. matrix1 gets about 4% slower
(2112 → 2202): its unrolled inner loop is a read-modify-write of `*p_c`.

`URSA_PROFILE=1` records the busy cycles per state (RTL node) in the
`URSA_STATS` file (`pc_cycles`), which is how the hot blocks were found.

## 6. Limitations (current)

* `ursa-hwgen` time grows quickly with the number of registers (Kôika's
  extracted typechecker and Cuttlesim analyses look up registers in
  association lists). **Hardware register allocation** (§5b) keeps this
  small: OpenSSL's unrolled `sha256_block_data_order` (1539 RTL nodes,
  1166 pseudo-registers) needs a few dozen registers, and `ursa-hwgen`
  takes seconds instead of more than 10 minutes.
* No verified unit has memory on the chip. By default all memory accesses
  are upcalls; with `-fhw-fast` they go to the CPU's memory through an
  adapter. (Vericert keeps the stack frame in a RAM of the circuit.)
* Integer division is an upcall (except by a constant power of two), and by default so is floating point.
* The CPU only polls while a unit runs. Default units run on their own clock,
  and those of `-fhw-fast` only while the CPU waits for their status: under one long read, or with
  `ursa-hwgen -poll` between short ones ([polling.md](polling.md)).
* What the theorems leave to trust is in correctness.md §6.

## 6b. CPUs

The split and the stubs are RTL, but RTL's operations and addressing
modes belong to the CPU: x86 has `lea`, AArch64 has shifted and extended
operands, bit-field extracts and multiply-add, and RISC-V has neither.
What the passes need to
know of them is in one directory per CPU, `ursa/arch/<cpu>`:

* `HWArch.v`: each operation, condition and addressing mode as a hardware
  expression (`tr_operation`, `tr_condition`, `tr_addressing64`), on
  constants (`cop`, `ccond`), and as an address (`op_addr`, `resolve`,
  `aoffset`, `frame_index`). An operation that is left out is an upcall,
  so a missing case costs time, not correctness.
* `Ursaarch.ml`: which operations are addresses, for the OCaml heuristics.

`HWBase.v` has the helpers they share. `HWArchproof.v` proves
`HWArch.v` against CompCert's semantics, from the lemmas in
`HWDatapath.v`. Everything else is common.
The build scripts (`ursa/build`) pick the CPU; `theories-oc` keeps its own copy of
the x86 `HWArch.v`.

## 7. Working on the repository

* `dune build` installs the verified compiler (CompCertOC, CompCert 3.18
  base) in `_build/default/dist`; `dune build @aarch64` and
  `dune build @riscv64` make `dist-aarch64` and `dist-riscv64` from the same
  sources. CompCertOC's own Makefiles do the CompCert
  parts, in incremental work trees (`_build/ursa-compcertoc`, with a suffix
  for the other CPUs) that `ursa/build/` keeps in sync with the
  sources, deletions included.
* `-fhardware-functions=f,g` (or `=*`) moves functions to hardware without
  editing the source, `-fno-hardware` ignores the attribute, and
  `-fno-hardware-verilog` generates only the simulation model. Separate
  compilation (`ccomp -c`) works: each object carries its units' models.
* `dune build @perf` (or `ursa/perf/perf.py`) runs the performance suite
  (performance.md).
* A new version of CompCert is merged into `compcertoc/` with a three-way
  merge, and repairs to CompCertOC's proofs (`compcertoc/URSA.md`).
