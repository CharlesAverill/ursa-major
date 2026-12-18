# Correctness of Ursa Major — proof plan and status

This document explains, plainly, *what* we want to prove, *how* the
semantics of CompCert and Kôika are joined, and *where* each piece of the
proof lives. Status markers: ✅ proved (Qed), 🟡 stated (Admitted, plan
written), ⬜ not yet stated.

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

## 2. How the semantics are joined: MMIO traces

The central design decision of the proof is to **join CompCert and Kôika at
the level of traces**, not by building one big operational semantics.

1. The stubs talk to the units only through calls to the external
   functions `__ursa_mmio_read_<k>(unit, index)` and
   `__ursa_mmio_write_<k>(unit, index, value)`. In CompCert's semantics,
   an external call *is an event*: the call appears in the trace together
   with its arguments and its result. So the trace of the compiled software
   contains the complete MMIO conversation, interleaved, in order, with the
   real I/O events.

2. **CompCert's back end is reused unchanged.** Its correctness theorem
   says the Asm program has exactly the traces of the RTL program it came
   from (for *any* results returned by external calls — CompCert
   semantics are receptive). We do not re-prove or modify anything below
   RTL.

3. A **device model** (`ursa/theories/Device.v`) is a labeled transition system
   whose labels are MMIO operations:
   * `write idx v`: the CPU stores `v` into register `idx` of the unit;
   * `read idx v`: the CPU loads register `idx` and obtains `v`;
   * silent clock ticks: one cycle of the unit's Kôika rule.

   A trace `t` of the software is **device-consistent** for `D` if the
   subsequence of its MMIO events is a trace of the device LTS (for some
   choice of when the clock ticks). `erase(t)` removes the MMIO events.

4. **System behaviors** are then defined *from* CompCert's Asm behaviors:

   ```
   sys_behaves(asm, D, beh) :=
     ∃ beh', program_behaves (Asm.semantics asm) beh'
           ∧ device_consistent D (trace_of beh')
           ∧ beh = erase_behavior beh'
   ```

   This is exactly the shape of the Lightbulb theorem (Erbsen et al.,
   PLDI'21), where the software and the processor agree on a trace of MMIO
   events, and of CompComp's interaction semantics (Stewart et al.,
   POPL'15) where a module suspends at external calls.

5. **The main theorem** (`ursa/theories/UrsaCorrectness.v`, 🟡):

   ```
   transf_c_program_hw p = OK (asm, D) →
   ∀ beh, sys_behaves asm D beh →
     ∃ beh0, program_behaves (Csem.semantics p) beh0 ∧ behavior_improves beh0 beh
   ```

## 3. Proof decomposition

```
 C (Csem)                         ── CompCert front/middle end ─────────▶ RTL p1
                                                                          │
   [new] split correctness: RTL p1  ⊒  (RTL p2 ⊗ D) / MMIO                │ ursa_split
                                                                          ▼
                                                                         RTL p2 (with stubs)
                                                                          │
                                  ── CompCert back end (unchanged) ─────▶ Asm asm
```

1. **Front/middle end (C → RTL `p1`).** These are exactly CompCert's
   passes up to `Deadcode`, each with its CompCert proof. ✅ (CompCert)
   *Engineering task:* expose the composed `match_prog` for this prefix;
   CompCert's `Compiler.v` composes the full chain, and the prefix is
   obtained the same way. 🟡 (`UrsaCorrectness.front_correct`)

2. **Back end (RTL `p2` → Asm).** CompCert's `transf_rtl_program`
   *without* the passes already applied: `Unusedglob` … `Asmgen`, each
   proved. Trace equality includes the MMIO events. ✅ (CompCert) +
   🟡 composition (`UrsaCorrectness.back_correct`).

3. **Split correctness** (the new part). For each hardware function `f`,
   one step of the source RTL inside `f` is simulated by the target
   (stub + device):

   * the **product semantics** `RTL p2 ⊗ D` runs the RTL program and, at
     every call to an MMIO function, performs the corresponding device
     operation *silently* (`ursa/theories/HWStubproof.v`: `pstep_mmio_*`);
   * the simulation relation `match_states` (`ursa/theories/HWStubproof.v`)
     relates a source `State s f sp pc rs m` inside a hardware function to
     a target where the stub is in its polling loop, its stack frame is
     `sp`, memory is `m`, and the device is `BUSY` at `pc` with register
     file `regs` such that `∀ r ∈ used_regs f, encodes (rs r) (regs r)`.

   Cases:
   * **native instruction** (`Iop` with a hardware datapath, `Icond`,
     `Ijumptable`, `Inop`): the source takes one step, the device takes
     one clock tick (`kcycle`), the stub takes zero steps. Needs the
     *datapath lemmas* (§4). 🟡/✅
   * **upcall instruction** (memory access, call, builtin, division,
     floating point): the source takes one step; the target device stops
     (`UPCALL`), the stub reads `pc` and the used registers (MMIO reads —
     by the matching invariant it obtains exactly `rs r` for each used
     `r`), executes *the same RTL instruction* in its own frame `sp`
     (so the same addresses, the same callee, the same events!), writes
     the defined registers and `pc` back, and resumes. This is the reason
     the stub is generated *in RTL* and with the *same register numbering*
     as `f`: the instruction executed by the CPU is syntactically the
     source instruction. 🟡
   * **re-entrant call upcall**: the callee may enter `f` again (recursion,
     callbacks), which reuses the unit and overwrites its registers.
     Before the call, the stub reads the registers live after the call
     into its own pseudo-registers. This is the same numbering, so the
     stub frame now holds `rs` restricted to those registers. After the
     call, the stub writes them back.

     Hence `match_states` must relate a *stack* of source frames inside
     `f` to stub frames. The innermost active frame matches the device as
     above. Every suspended frame's stub registers agree with its source
     frame `rs` on the registers live at its return point. Liveness
     (CompCert's `Liveness`, strict variant) makes the registers that are
     not saved irrelevant: they are dead, so overwriting them is
     unobservable. This is the standard "dead registers can hold
     garbage" argument of `Allocproof`. The invariant generalizes
     CompCert's `match_stackframes`. 🟡
   * **call into f** (`Callstate` for `f`): the stub allocates the same
     stack frame (`fn_stacksize` unchanged), writes the parameters,
     `START`s. 🟡
   * **return** (`Ireturn`): device becomes `DONE`; the stub reads `ret`
     and returns it. 🟡
   * **tail call** from `f`: the stub performs the call itself and returns
     its result. 🟡

   The simulation is a *forward* simulation with stuttering (the device
   cycles and stub polling are silent steps; a measure is needed for the
   polling loop: the number of cycles until the device leaves `BUSY` — at
   most 1 for upcall/return nodes, since every node takes one cycle). We
   turn it into a backward simulation using the determinism of
   `RTL p2 ⊗ D` (RTL is deterministic up to external-call results, and the
   product resolves MMIO results deterministically). 🟡

4. **Linking the trace-level product with CompCert's back end** (§2.4):
   because the back end preserves traces exactly, a behavior of `Asm asm`
   that is device-consistent has the same trace as some behavior of
   `RTL p2`, which is then a behavior of the product; erasing MMIO events
   gives a behavior of `RTL p1`. 🟡 (`UrsaCorrectness.lift_product`)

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
`Oand`, `Oor`, `Oxor`, `Oandimm`, …) ✅; the remaining integer
operations follow the same pattern 🟡.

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

The current implementation does pointer arithmetic natively (option 2
behavior) — it is *tested* to be correct on the concrete machine but the
proof will target option 1, with the pointer analysis making the
translation fall back to upcalls when a value may be a pointer. This is
the main known gap between the implementation and the proof.

## 5. Joining the *time*: Kôika cycles vs. RTL steps

KIR (`ursa/theories/KIR.v`) is given a cycle semantics `kcycle rule st = Some st'`
mirroring Kôika's one-rule-at-a-time semantics for a design with **one
rule** and **only port-0 reads/writes**: reads see the beginning-of-cycle
state, writes are applied at the end of the cycle, a register is written at
most once (else the rule aborts). With a single rule, Kôika's ORAAT
semantics, its log-based semantics and the circuit semantics all
coincide (Kôika's own theorem, `Koika.CompilerCorrectness`).

Remaining obligations on this side:

* **KIR → Kôika** (`ursa/theories/KIRtoKoika.v`, 🟡): define the
  conversion in Rocq (the OCaml converter in `ursa/hwgen` mirrors it) and
  prove `kcycle rule st = Some st'` ⇔ Kôika's `interp_cycle` of the
  converted rule maps `st` to `st'`. Needs: KIR's modular `KMul` = slice of
  Kôika's full `Mul`; `KZExt` = Kôika `ZExtL`; shifts by amounts wider
  than the operand.
* **Write-once** (`RTLtoKIRproof.unit_rule_write_once`, 🟡→✅ planned): the
  generated rule never writes a register twice on any path, so `kcycle`
  never fails.
* **Kôika circuits → Verilog:** Kôika's compiler to circuits is verified;
  its Verilog printer and the Cuttlesim C++ backend are *not* — they are
  in the trusted base, like CompCert's assembler and linker.

## 6. Trusted computing base

* CompCert's TCB (parser before C AST? no — CompCert's elaborator, the
  assembler, linker, the OCaml extraction).
* `C2C` recognizes the `hardware` attribute (unverified OCaml, trivial).
* KIR → Kôika conversion in OCaml (`ursa/hwgen`) — to be replaced by the
  extraction of `KIRtoKoika` (or validated against it). This includes the
  hardware register allocation (design.md §5b). Its proof obligation is
  the standard one: two pseudo-registers that share a physical register
  are never both live (strictly) at the same node, and every register the
  stub reads at an upcall is live there. This suits translation
  validation, as for CompCert's own register allocator (an unverified
  coloring with a verified checker).
* Kôika's Verilog/Cuttlesim backends; the MMIO bus (`ursa_sim.cpp`) in
  simulation, or the bus fabric on a real SoC.
* The MMIO external functions are assumed to behave as the device LTS of
  §2.3 (this is the *specification* of the bus).
* Unit numbers (`HWStub.unit_id_of`, a hash) are assumed injective on
  the hardware functions of the program. The bus checks this at start-up
  and aborts on a collision, so a collision is a refused program, never
  a wrong result.

## 7. Files

| file | content | status |
|---|---|---|
| `ursa/theories/KIR.v` | KIR syntax, cycle semantics `kcycle` | ✅ (definitions) |
| `ursa/theories/RTLtoKIR.v` | translation | ✅ (definitions) |
| `ursa/theories/HWStub.v` | stub generation | ✅ (definitions) |
| `ursa/theories/UrsaCompiler.v` | pipeline | ✅ (definitions) |
| `ursa/theories/Device.v` | MMIO events, device LTS, erasure, device-consistency, system behaviors | ✅ definitions, basic lemmas proved |
| `ursa/theories/RTLtoKIRproof.v` | value encoding; datapath lemmas; write-once | ✅ write-once (units never abort), int/long consts, Omove, Osub/Omul/Oand/Oor/Oxor, `tr_condition_correct_int` (all integer comparisons and mask tests); 🟡 general `tr_operation_correct`, pointer comparisons |
| `ursa/theories/HWStubproof.v` | product semantics RTL ⊗ devices (deterministic tick schedule); `ursa_split_correct` stated | ✅ semantics; 🟡 `match_states`, simulation |
| `ursa/theories/UrsaCorrectness.v` | end-to-end theorem `transf_c_program_hw_correct`, decomposition lemmas | 🟡 stated, proofs admitted |
| `ursa/theories/KIRtoKoika.v` | KIR ⇔ Kôika | ⬜ |
