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
accesses, …) of the HW/SW program must equal that of the original C program.
That is the correctness theorem we are working towards (`docs/correctness.md`).

## 1. Pipeline

```
           C source with __attribute__((hardware))
                         │  CompCert front end (unchanged)
                         ▼
                  Csyntax → Clight → Csharpminor → Cminor → CminorSel → RTL
                                                                      │ (unchanged RTL optimizations:
                                                                      │  tailcall, inlining, constprop,
                                                                      │  CSE, deadcode …)
                         ┌────────────────────────────────────────────┤
                         │ hardware functions                         │ software functions
                         ▼                                            ▼
        RTLtoKIR (Coq, ursa/theories/RTLtoKIR.v):                 HWStub (ursa/theories/HWStub.v):
        RTL CFG → FSMD expressed as one Kôika rule        hardware fn body := MMIO driver loop
        + an *upcall table*                              (calls Ursa runtime; services upcalls)
                         │                                            │
              KIR → Kôika uaction (OCaml, trivial)                    │ rest of CompCert back end
                         │                                            ▼
              Kôika: typecheck, verified compile to circuits      x86-64 assembly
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
  together with CompCert. The conversion KIR → Kôika is a one-to-one
  constructor mapping (done in OCaml for the binary; mirrored in Coq in
  `ursa/theories/KIRtoKoika.v` (planned) for the proofs, where both CompCert and Kôika are loaded).

## 2. Hardware architecture (one unit per hardware function)

The Kôika design for `f` (`ursa/theories/RTLtoKIR.v`) has these registers.
The *index* is the register's MMIO address within the unit's window
(`kreg_index`); the unit number is the identifier of `f`.

| register | index | width | written by | meaning |
|----------|-------|-------|-----------|---------|
| `cmd`    | 0     | 2     | CPU       | `1` START, `2` RESUME; the hardware clears it |
| `status` | 1     | 2     | HW        | `0` IDLE, `1` BUSY, `2` UPCALL (waiting for the CPU), `3` DONE |
| `pc`     | 2     | ⌈log₂ max node⌉ | HW (+CPU on resume) | current RTL node (FSM state) |
| `ret`    | 3     | 64    | HW        | return value |
| `r<n>`   | 16+n  | 64    | HW (+CPU) | RTL pseudo-register `n` (only those used by `f`) |

32-bit values are held zero-extended in the 64-bit registers; floats as
their IEEE bits. A single Kôika rule runs every cycle:

```
if status == BUSY then
    if pc == n1 then <hardware for RTL instruction n1>    (one instruction per cycle)
    else if pc == n2 then ...
else if cmd == START  then pc := entry; status := BUSY; cmd := 0
else if cmd == RESUME then status := BUSY; cmd := 0
```

Hardware for an RTL instruction (Vericert-style):

* `Iop` with a hardware datapath (`tr_operation`: integer/long
  arithmetic and logic, shifts, multiplication, comparisons, `Osel`,
  float constants and sign operations as bit manipulation, addressing
  modes that do not involve symbols or the stack): write `r<dst>`,
  `pc := succ`.
* `Icond` (integer/long conditions), `Ijumptable`, `Inop`: next-state logic.
* `Ireturn r`: `ret := r`, `status := DONE`.
* **Everything else is an *upcall*:** `status := UPCALL`, `pc` unchanged.
  This covers loads and stores (CPU memory is not visible to the
  device), calls and tail calls (to software, external functions such as
  `printf`, function pointers), builtins, and — for now — operations with
  no datapath (division, floating-point arithmetic, `Oaddrsymbol`,
  `Oaddrstack`, float conditions).

The generated rule writes each register at most once per cycle on every
path, so a cycle never aborts (proved: `transl_function_never_aborts` in
`ursa/theories/RTLtoKIRproof.v`).

## 3. Software stub (driver)

The body of `f` in the software program is replaced by an RTL stub
(`ursa/theories/HWStub.v`) with the same signature, parameters, stack frame
size and register numbering. In pseudo-C:

```c
T f(T1 a1, ..., Tn an) {               // same RTL params as f; same frame (sp)
    MMIO_W(F, r_param1, a1); ...       // write parameters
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

Re-executing the *same RTL instruction* on the CPU (with the stub's own
`sp`, so `Oaddrstack`/stack loads and stores address the real frame) is
what makes the split easy to prove: the source and target perform the
same step on the same values (`docs/correctness.md` §3). An `Itailcall`
upcall performs the call and returns its result directly from the stub.

`MMIO_R`/`MMIO_W` are, on real hardware, `volatile` loads/stores to the
unit's MMIO window (CompCert turns these into `Event_vload`/`Event_vstore`
trace events), and in simulation calls into the Cuttlesim bus shim
(`__ursa_mmio_read_<k>`/`__ursa_mmio_write_<k>(unit, index, ...)`, `k` ∈ i32/i64/f32/f64, which are CompCert external
calls). Either way, the MMIO traffic is visible in the CompCert trace of the
*compiled* program, which is what lets us state the theorem (correctness.md).

## 4. Events: greedy upcalls vs. buffered events

**Decision: greedy (streaming) upcalls.** Each event-producing action of the
hardware function is serviced by the CPU *at the moment the hardware reaches
it*, and the hardware waits for the CPU's acknowledgement (and result).
Reasons:

1. **Divergence and reactive behaviors.** CompCert's observable behaviors
   include `Diverges(t)` and `Reacts(T)` (infinite traces). A hardware
   function that loops forever printing must print forever. A
   buffer-until-return design would turn `Reacts(T)` into `Diverges(ε)` —
   not a refinement. Greedy upcalls preserve all four behavior kinds.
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

## 5. Simulation

`ccomp -fhardware-sim` (Ursa Major option) produces:

* `prog.s` / executable: the software, with `__ursa_mmio_read/write`
  external functions;
* `ursa_hw_<f>.hpp`: the Cuttlesim model of `f` (Kôika `cpp` backend);
* `ursa_bus.cpp`: the shim mapping (unit, register-offset) → Cuttlesim
  register; on reading `status` while BUSY it advances the model clock until
  the status changes (equivalently: the CPU spins; we skip the spinning).

Everything links into one native executable, whose stdout is compared with
the all-software CompCert build (`test/ursa/`).

## 6. Limitations (current)

* No recursion of a hardware function into itself (it would re-enter the
  same unit). Calls *from* hardware to other functions (software or
  hardware) are fine: they are upcalls.
* Values are 64-bit registers; all memory goes through upcalls (slow, but
  correct). Planned: keep non-escaping stack slots in on-chip registers
  (Vericert does this for the whole stack frame).
* Division/floating point are software-assisted.
