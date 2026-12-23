# Related work

See also [heterogeneous-compilers.md](heterogeneous-compilers.md): other CPU + accelerator compilers (LegUp, C2H, SDSoC/Vitis, Bambu, Dynamatic, Calyx, Vericert), their strategies and published performance, compared with ours.

This is a working document: I add entries as I read papers. Each entry says
**what it is**, **what Ursa Major reuses from it**, and **how we differ**.
Entries marked *(unread, from abstract)* are papers I have only seen the
abstract/summary of; if you can send me the PDF, see `docs/papers-wanted.md`.

Ursa Major = CompCert fork that compiles functions marked
`__attribute__((hardware))` to Kôika rule-based hardware, replaces their
bodies in the software image with MMIO driver stubs, and (eventually) proves
that the composed CPU + accelerator system has the same observable behavior
(CompCert event traces) as the original C program.

---

## 1. Compositional / separate verified compilation (linking different compilations)

### Compositional CompCert — Stewart, Beringer, Cuellar, Appel (POPL 2015)
<https://www.cs.princeton.edu/~appel/papers/compcomp.pdf>,
and J. Gordon Stewart's dissertation *Verified Separate Compilation for C*
(Princeton TR-980-15, 2015).

* **What:** First verified *separate* compiler Clight → x86. Introduces
  **interaction semantics**: a module's semantics is a core-step relation that
  can *halt at an external call* (`at_external`), wait for the environment,
  and *resume* (`after_external`) with a return value and an updated memory.
  **Language-independent linking** composes modules written in *different*
  languages (each with its own interaction semantics) into one program
  semantics, and **structured simulations** (logical relations over memory
  injections with "leakage" / "reach-closure" conditions) let each module be
  compiled and verified independently.
* **Reuse in Ursa Major:** This is the conceptual backbone of our
  correctness story. A hardware function is a *module in another language*
  (Kôika). Its interaction with the C caller is exactly an interaction
  semantics: it is *called* with arguments, it *suspends at external calls*
  (e.g. `printf`, loads/stores to shared memory) which the software side
  services, and it *returns*. Our "upcall" protocol (see `docs/design.md`) is
  a hardware realization of `at_external`/`after_external`. The proof plan
  (`docs/correctness.md`) states the hardware-side obligation as a structured
  simulation between the RTL function's interaction semantics and the Kôika
  device's interaction semantics as observed through MMIO.
* **Difference:** CompComp links modules that all run on the *same* machine
  and share one memory; we link a CPU-side Asm module with a device whose
  "memory" is a set of Kôika registers and which reaches CPU memory only via
  the software stub. We also need a *time-level* bridge (cycles of a rule
  scheduler ↔ steps of a small-step semantics), which CompComp doesn't have.
* **What is reused, concretely.** The interaction-semantics *ideas*:
  the upcall protocol and the shape of the theorem. Compositional
  CompCert's Coq development is not reused: it targets CompCert 2.x and
  Coq 8.4 and is unmaintained. Instead, its maintained successor
  **CompCertO** (below) is ported and built upon.
* *Note:* the goal statement mentions Gordon Stewart's work on composing
  CompCert compilations — this is that line of work. If there is a more
  recent Stewart paper you had in mind (e.g. from Ohio University) please
  point me at it; I could not find one specifically about hardware.

### Beringer, Stewart, Dockins, Appel — Verified Compilation for Shared-Memory C (ESOP 2014)
<https://www.cs.princeton.edu/~appel/papers/shmemc.pdf>
* **What:** Predecessor of CompComp: CompCert correctness when the
  *environment* (not itself compiled) shares memory with the compiled
  program. **Reuse:** exactly our situation on the software side — the
  hardware unit is an uncompiled (from the CPU's point of view) environment
  that touches CPU memory only via well-defined external interactions.

### CertiKOS device drivers — Chen, Wu, Shao, Lockerman, Gu (PLDI 2016)

* Verifies interruptible kernels and device drivers. Devices are state
  machines next to the CPU, with their state in the abstract state that
  the layers thread through the code, and they act on their own.
* **Closest prior use of the same idea**: passing a device's state along
  with the program's. There it serves to verify handwritten drivers for
  given devices. Here the device is generated from the program by the
  compiler, calls back into it, and is related to a circuit; and the state
  is in CompCertO's queries and replies, so that a compiler's simulation
  lifts as it is. Their devices are more general in one way: they raise
  interrupts and act while the program does something else, which
  `device_lift` excludes.

### CakeML on Silver — Lööw, Kumar, Tan, Myreen, Norrish, Abrahamsson, Fox (PLDI 2019)

* A verified compiler on a verified processor, down to Verilog: one
  theorem from the source program to the hardware that runs it.
* The hardware is one fixed processor. Here it is generated per program,
  next to a processor that is not verified. Their machine code runs on a
  memory of bytes that the hardware has; ours stops at CompCert's assembly
  semantics, with blocks.

### CompCertX / Stack-Aware CompCert — Wang, Wilke, Shao (POPL 2019); CertiKOS
<https://flint.cs.yale.edu/shao/papers/sacc.pdf>
* Contextual compilation of *layers*; finite stack. Relevant for (future)
  bounding the stack the stub allocates for the hardware function.

### CompCertM — Song, Cho, Kim, Kim, Kang, Hur (POPL 2020)
<https://sf.snu.ac.kr/publications/compcertm.pdf>
* CompCert 3.5 extended for C/assembly linking with *open (mixed
  forward-backward) simulations* allowing any memory relation (identity,
  extension, injection, and a new "injection with module-local
  invariants"), a *repaired interaction semantics* (behaviors that break
  the calling convention are UB), and **RUSC** (Refinement Under
  Self-related Contexts): `p ≽_R q` iff for every context self-related by
  every relation in `R`, `C[p]` refines `C[q]`. RUSC is compositional
  horizontally and vertically while letting each pass or module pick its
  own simulation.
* Their case studies verify *handwritten assembly modules against
  specification modules* (`utod`, axiomatized in CompCert, is proved;
  mutual C/asm recursion with module-local state).
* For us: a hardware function's stub + device is a foreign module of
  exactly this kind. RUSC gives a more modular statement of split
  correctness than our earlier whole-program draft (now replaced by the open simulation of UrsaSplitproof.v): prove
  `stub_f ⊗ D_f ≽_R f` once per function, with a memory relation
  saying the unit's register file holds the function's frame, then
  compose with CompCert's passes. The UB discipline for illegal
  interference is also the right way to rule out software clobbering a
  unit's MMIO window. Reconsider the proof architecture after the first
  stub-simulation proofs; CompCertM tracks CompCert 3.5, so porting cost
  matters.

### CompCertO — Koenig & Shao (PLDI 2021)
<https://flint.cs.yale.edu/flint/publications/compcerto.pdf>
* **What:** CompCert with *open-module* semantics: each language has a
  **language interface** (questions/answers, e.g. `C` = function name + args
  + memory, `Asm` = register file + memory), and the correctness theorem is a
  **simulation convention** between source and target interfaces. Based on
  game semantics.
* **Reuse: Ursa Major builds on CompCertO.** Its framework (language
  interfaces, open semantics, forward simulations with conventions,
  vertical and horizontal composition) is ported from the maintained fork
  (SJTU-PLV/CompCert, branch `Direct-CompCertv3.13`, CompCert 3.13 / Coq
  ≤ 8.16) to CompCert master and Rocq 9.3, in `ursa/theories/
  {LanguageInterface,OpenSmallstep,OpenLinking}.v`.
  - The program with stubs, together with its hardware units, is an open
    component at the C interface `li_c`. Ursa Major adds a *device
    product* operator that encapsulates the units' private state and
    answers MMIO calls. It is proved to preserve open simulations, so the
    split, verified once at RTL, composes with any CompCertO-style
    verified back end.
  - The main simulation is stated (admitted, with a plan).
  - Details are in `docs/correctness.md` §1b.

### Fully Composable and Adequate Verified Compilation with Direct Refinements between Open Modules — Zhang, Wang, Wu, Koenig, Shao (POPL 2024)
<https://arxiv.org/pdf/2302.12990>
* Shows that CompCertO-style refinements can be made *direct* (C-level to
  Asm-level with one simple convention) and adequate. **Reuse:** argues
  that our end-to-end theorem can be stated with a single, simple
  convention at the HW/SW boundary rather than CompCertO's full stack.

### CompCertOC — Zhang, Wang, Liang, Shao (PLDI 2025): "Compositional Compiler Correctness for Concurrent Open Modules"
<https://flint.cs.yale.edu/flint/publications/compcertoc-tr.pdf> ·
artifact: SJTU-PLV/compcertoc-pldi25-artifact
* CompCertO extended with *big-step* simulations (`GS.forward_simulation`)
  whose worlds are accessible from one external call to the next. This
  is how thread-local state survives yields in their thread linking.
* **Reused directly.** It is vendored in `compcertoc/` (ported to Rocq
  9.3, multi-threaded linking left out) and is the framework of Ursa
  Major's end-to-end theorem. Accessible worlds let the hardware units,
  which hold pointers, stay related to the circuits across every external
  call. That is what makes it possible to put the Kôika circuits below
  the back end (`docs/correctness.md` §3.2). Its back end
  (`cc_compcert = ro @ wt_c @ cc_c_asm_injp_new @ asm_ext`) is used
  unchanged.
* Concurrency between the CPU and the units is still modelled
  sequentially: the CPU thread is blocked in the stub while a unit runs.

### Patterson & Ahmed — The Next 700 Compiler Correctness Theorems (ICFP 2019); Linking types (SNAPL 2017)
* Taxonomy of compositional compiler correctness theorems. Used to
  classify our theorem (it is a "separate compilation + multi-language
  linking" theorem in their terms). *(from memory; to cite properly)*

### DimSum — Sammler, Spies, Song, D'Osualdo, Krebbers, Garg, Dreyer (POPL 2023)
<https://plv.mpi-sws.org/dimsum/>
* Decentralized multi-language semantics: modules are labeled transition
  systems with *events at their boundaries*, combined by *wrappers* that
  translate between languages' events. **Reuse:** our "MMIO wrapper" that
  translates C call/return events into MMIO register writes/reads is
  precisely a DimSum-style wrapper; DimSum's design is the cleanest model
  for stating the HW/SW interop semantics. We may borrow its definitions
  (they are in Coq/Iris) for the formal "MMIO linking" operator.

### Wang, Cuellar, Chlipala — Compiler Verification Meets Cross-Language Linking via Data Abstraction (OOPSLA 2014)
<https://people.csail.mit.edu/wangpeng/bedrock-comp.pdf>
* Linking verified modules from different languages via ADT specs.

---

### Kang, Hur, Mansky, Garbuzov, Zdancewic, Vafeiadis — A Formal C Memory Model Supporting Integer-Pointer Casts (PLDI 2015)
* The *quasi-concrete* memory model: blocks are logical until their
  address is taken (cast to an integer), then they become concrete.
  This is the most promising answer to our pointer question
  (correctness.md §4): a hardware unit receives pointers as 64-bit
  integers, which in this model is a cast that *realizes* the block;
  the stub's upcall converts them back. Option 2 of correctness.md §4.

### CompCertS — Besson, Blazy, Wilke (ITP 2015, JAR 2019)
* CompCert with *symbolic values* and a memory model where pointer bits
  are well-defined (low-level pointer arithmetic, bit operations on
  pointers). An alternative to the quasi-concrete model for giving
  meaning to hardware datapaths that manipulate pointer bits (alignment
  masks, tagging).

## 2. Verified hardware compilation / HLS

### Vericert — Herklotz, Pollard, Ramanathan, Wickerson (OOPSLA 2021)
<https://www.cl.cam.ac.uk/~jpw48/papers/vericert_oopsla21.pdf>,
Herklotz' PhD thesis (Imperial 2024), code at <https://github.com/ymherklotz/vericert>.
* **What:** Verified C → Verilog HLS **built on CompCert**: CompCert front
  end down to RTL, then RTL → HTL (a finite-state-machine-with-datapath IR,
  one FSM state per RTL CFG node, a register per RTL pseudo-register, the
  stack frame as a RAM) → Verilog. Forward simulation proven in Coq.
  Follow-ups add scheduling (translation-validated) and resource sharing.
* **Reuse:** We take Vericert's **compilation scheme** almost verbatim:
  `RTL → FSMD`. Our IR "HTL-like" layer is expressed directly as a Kôika
  rule (one `state` register + one register per RTL pseudo-register, a
  single rule that does a `match state` and executes one RTL instruction per
  cycle). We also reuse Vericert's proof structure (match_states relating
  RTL `State`/`Callstate`/`Returnstate` with FSM state register + register
  file) for the RTL→Kôika simulation (`docs/correctness.md` §4).
* **Difference:** (1) Vericert compiles *whole programs* (main must be
  hardware; no calls to external functions, no printf). We compile
  *individual functions* and need the HW/SW boundary, MMIO and event
  forwarding. (2) We target Kôika rather than Verilog so that we can reuse
  Kôika's *verified* compiler from rules to circuits, and Kôika's
  cycle-accurate simulator (Cuttlesim). (3) Vericert's memory = on-chip
  RAM for the stack only; we additionally model *shared CPU memory*
  accessed by upcalls.
* License note: Vericert is GPL-3.0; Kôika is LGPL-2.1; CompCert is
  INRIA non-commercial, with some files also under LGPL-2.1. We reuse
  Vericert's *design* only, not its code.

### Kôika — Bourgeat, Pit-Claudel, Chlipala, Arvind (PLDI 2020)
"The Essence of Bluespec: A Core Language for Rule-Based Hardware Design".
<https://github.com/mit-plv/koika>
* **What:** Coq-embedded rule-based HDL with one-rule-at-a-time (ORAAT)
  semantics, a formal semantics in terms of *logs* of register reads/writes
  per cycle, and a **verified compiler to circuits** (then printed as
  Verilog).
* **Reuse:** The whole hardware back end. Ursa Major's RTL→Kôika pass
  produces Kôika `uaction`s (untyped syntax), which go through Kôika's
  type checker and verified circuit compiler. That last step (Kôika
  semantics ⇒ circuit semantics) is Kôika's own theorem, which we
  compose with ours (`UrsaNetlist.v`, correctness.md §3b).

### Cuttlesim — Pit-Claudel, Bourgeat, Lau, Arvind, Chlipala (ASPLOS 2021)
<https://adam.chlipala.net/papers/CuttlesimASPLOS21/>
* Cycle-accurate C++ models of Kôika designs. **Reuse:** our simulator.
  The generated model is linked with the compiled software and an MMIO bus
  shim, so a whole HW/SW program runs as a single native process
  (`docs/design.md` §5).

### Kami — Choi, Vijayaraghavan, Sherman, Chlipala, Arvind (ICFP 2017)
* Bluespec-like HDL in Coq with modular refinement proofs (labeled
  transition systems with method-call labels). Kami's *method-call
  labels as observable events* is the closest hardware-side analogue to
  CompCert's event traces and informs how we expose upcalls of the device
  as labels.

### Other HLS verification
* LegUp (Canis et al., FPGA 2011 / TECS 2013): *hybrid flow* — user picks C
  functions to accelerate, rest runs on a soft processor; accelerators and
  CPU share memory over a bus. **This is the unverified ancestor of exactly
  our user model** (function-granularity partitioning, attribute/config
  marking). Nymble (TU Darmstadt) does sub-function partitioning.
* Translation validation of HLS (e.g. Kundu, Lerner, Gupta 2008; Melchert
  et al. FMCAD 2025 for CGRA compilers). *(from abstracts)*
* 3LA / D2A (Huang et al., TODAES 2024): instruction-level abstractions
  (ILA) as a *formal SW/HW interface* for accelerators. Our MMIO protocol
  plays the role of their ILA; we could export an ILA-style spec of each
  generated accelerator.

---

## 3. End-to-end HW/SW verification and MMIO

### Lightbulb — Erbsen, Gruetter, Choi, Wood, Chlipala (PLDI 2021)
"Integration Verification across Software and Hardware for a Simple Embedded System".
<https://adam.chlipala.net/papers/LightbulbPLDI21/>
* **What:** Bedrock2 program + verified compiler + Kami RISC-V processor,
  one Coq theorem. **MMIO is modeled as a trace of I/O events** (load/store
  to device addresses with values) — the *interface* both the software
  proof and the hardware proof agree on.
* **Reuse:** The idea of making MMIO *trace events* the meeting point
  between the SW and HW proofs. In CompCert, `volatile` loads/stores to
  global symbols already produce `Event_vload`/`Event_vstore` trace events —
  so our stubs perform MMIO with volatile accesses, and the MMIO trace is
  part of the CompCert trace of the *compiled* program. The proof then
  shows the "MMIO-projection" of the trace is accepted by the device model
  and the remaining (I/O) events coincide with the source program's.

### Interaction Tree Semantics for RISC-V: Bridging Compiler and Hardware Verification — Kan & Ertel (arXiv 2605.04933, 2026)
<https://arxiv.org/abs/2605.04933>
* An ITree semantics of RV32/64I(+CSR) whose instructions emit register
  and memory *events* interpreted by handlers (virtual → physical memory
  in two steps), validated by executable tests, and related by `rutt`
  (heterogeneous up-to-tau bisimulation) to three neighbours: Vellvm
  (compiler IR, upward), microarchitectural reorderings (laterally), and
  a **Kôika ALU** (downward): `exec_RTYPE_execALU32_consistent` runs
  Kôika's `interp_action` on the ALU and shows it produces the bit
  representation of the value `v` the ISA model writes to `rd`; `v` is
  the "connecting witness".
* For us: (1) the Kôika refinement is exactly the shape of our KIR ⇔
  Kôika bridge (correctness.md §5): run Kôika's interpreter on the
  converted rule and relate it bitwise to `kcycle`; their per-operation
  lemmas mirror our `RTLtoKIRproof` datapath lemmas. (2) Their
  event-relation (`REv`/`RAns`) view is a candidate replacement for our
  trace-level device consistency if we move to an ITree presentation of
  the device (each MMIO op an event; the device a handler). (3) Their
  separation of "specifying effects" from "implementing them" matches our
  upcall design: a non-native instruction *is* an event the CPU handles.

### BORPH — So & Brodersen (Berkeley TR 2007, FPGA'06/TRETS'08)
* FPGA designs as *hardware processes* with a **hardware system call
  interface** (file I/O, stdout, "printf from gateware") serviced by the OS.
  **Reuse:** our "upcall" channel is a hardware system call interface, and
  BORPH is the main precedent for servicing I/O *while the hardware runs*
  rather than after it finishes (see `docs/design.md` §4).

### HW-CBMC (Kroening et al., Oxford)
* Bounded model checking of C + Verilog co-designs. Our fuzzing harness is
  the testing analogue: same program, all-software vs. HW/SW, compare traces.

---

## 4. CompCert itself

* Leroy, "Formal verification of a realistic compiler" (CACM 2009) and
  "A formally verified compiler back-end" (JAR 2009). Relevant facts used:
  - observable behaviors are `Terminates(trace, ret) | Diverges(trace) |
    Reacts(traceinf) | Goes_wrong(trace)`;
  - events are external calls (`Event_syscall`), volatile loads/stores,
    and annotations;
  - semantic preservation is a *backward simulation* obtained from forward
    simulation + determinism of the target.
* CompCert's RTL (CFG of 3-address instructions over unbounded pseudo-
  registers) is our hardware entry IR, as in Vericert.

---

## 5. Open questions to resolve by reading

1. Does CompCertO's `li_c` refinement *with outgoing calls* already give us
   the "suspend at external, resume" composition, so we can avoid porting
   CompComp's structured simulations? (Likely yes.)
2. How does the 2026 ITree-RISC-V paper connect Kôika's cycle semantics to a
   small-step event semantics? Their bridge may be directly reusable for our
   Kôika-side lemma (`docs/correctness.md` §5).
