# Related work

See also [heterogeneous-compilers.md](heterogeneous-compilers.md): other CPU + accelerator compilers (LegUp, C2H, SDSoC/Vitis, Bambu, Dynamatic, Calyx, Vericert), their strategies and published performance, compared with ours.

This is a working document: I add entries as I read papers. Each entry says
**what it is**, **what Ursa Major reuses from it**, and **how we differ**.
Entries marked *(unread, from abstract)* are papers I have only seen the
abstract/summary of; if you can send me the PDF, see `docs/papers-wanted.md`.

Ursa Major = CompCert fork that compiles functions marked
`__attribute__((hardware))` to Kôika circuits, replaces their bodies in the
software with MMIO driver stubs, and proves that the CPU next to the circuits
has the observable behavior (CompCert event traces) of the C program
([models.md](models.md), [correctness.md](correctness.md)).

---

## 0. The closest work, side by side

What each has that we don't is in the third column.

| work | what is proved | what it has that we don't | what we have that it doesn't |
|---|---|---|---|
| **Lightbulb** (PLDI 2021) | the I/O of a program on a processor meets a specification of the application | a verified processor, with a pipeline. One flat memory of bytes, code included. A proof that the program is right, not only its compilation. It ran on an FPGA | hardware made from the program. C with CompCert's semantics. A theorem about infinite runs: the Kami processor is not proved ever to execute an instruction, and the paper says so |
| **CakeML on Silver** (PLDI 2019) | a verified compiler's output, as bytes, on a verified processor, down to Verilog's semantics | a verified processor. Machine code on a memory of bytes. A target with a semantics of Verilog, where ours is Kôika's netlist and its printer is trusted. It ran on an FPGA | hardware made from the program. (Neither has a pipeline: Silver has none) |
| **Silver Oak** (PLARCH 2023, code) | a driver compiled by Bedrock2's compiler, on RISC-V's ISA next to a circuit, computes the right result | RISC-V machine code on bytes. A device whose clock is free, with any number of cycles in each CPU instruction. That the driver ends | the driver and circuit come from one C function. Events, infinite runs, calls from the circuit to the CPU |
| **CertiKOS drivers** (PLDI 2016) | an interruptible kernel and its handwritten drivers | interrupts. Devices that act on their own and talk to each other | circuits: their devices are models. A compiler that makes device and driver |
| **CompCertO, CompCertOC** (PLDI 2021, 2025) | a compiler of open C components | CompCertOC: several threads. We leave its thread linking out | devices, and hardware at the bottom |
| **Compositional CompCert** (POPL 2015) | a separate compiler from Clight to x86, for modules in different languages that share memory | modules that all take part in one memory, with any language that has interaction semantics | hardware, and the time of its clock |
| **Vericert** (OOPSLA 2021, PLDI 2024) | whole C programs to Verilog | memory on the chip, inside the theorem. Verilog's semantics as the target. Hyperblocks, checked with a verified SAT-based validator. Smaller circuits that all route | calls to software, I/O, globals, a CPU. Behavior beyond the final value |

So Lightbulb, Silver and Silver Oak give up generated hardware and get a
machine that is concrete to the bytes. We give up the concrete machine (the
CPU is CompCert's assembly semantics) and get hardware that the compiler
makes for each program. None of the works here has both.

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
  a hardware realization of `at_external`/`after_external`.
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

### Beringer, Stewart, Dockins, Appel — Verified Compilation for Shared-Memory C (ESOP 2014)
<https://www.cs.princeton.edu/~appel/papers/shmemc.pdf>
* **What:** Predecessor of CompComp: CompCert correctness when the
  *environment* (not itself compiled) shares memory with the compiled
  program. **Reuse:** exactly our situation on the software side — the
  hardware unit is an uncompiled (from the CPU's point of view) environment
  that touches CPU memory only via well-defined external interactions.

### CertiKOS device drivers — Chen, Wu, Shao, Lockerman, Gu (PLDI 2016; JAR 2018)
"Toward Compositional Verification of Interruptible OS Kernels and Device Drivers".
<https://www.cs.columbia.edu/~rgu/publications/pldi16-chen.pdf>

* **What:** an interruptible kernel with drivers for a serial port and the
  interrupt controllers, in Coq. Devices are state machines next to the CPU,
  and the drivers are handwritten and verified against abstract devices.
* **The same idea as ours about time:** a device runs concurrently, but its
  model makes one large step when the CPU reads or writes it, since the CPU
  can't see the states in between. The paper argues this when it sets up the
  model. We prove it, for default units: `ursa_free_clock` goes from a unit
  that has cycles at any moment to one that catches up when the CPU looks.
* **They have:** interrupts, devices that act while the program does
  something else, and devices that interact with each other. `device_lift`
  excludes a device that acts while no call waits for it.
* **We have:** a device that the compiler makes, down to its netlist, and
  that calls back into the program. Their hardware is assumed to be as its
  model.

### CakeML on Silver — Lööw, Kumar, Tan, Myreen, Norrish, Abrahamsson, Fox (PLDI 2019)
"Verified Compilation on a Verified Processor".
<https://trustworthy.systems/publications/full_text/Loow_KTMNAF_19.pdf>

* **What:** a verified compiler on a verified processor, down to Verilog, in
  HOL4: one theorem from the source program to the hardware that runs it.
  It ran on a PYNQ board.
* **They have:** machine code on a memory of bytes. Ours stops at CompCert's
  assembly semantics, with blocks. Running out of memory is an outcome in
  both theorems.
* **We have:** hardware generated per program, next to a processor that is
  not verified. Silver is one fixed processor. It has no pipeline.
* **Trusted there:** the memory module, the glue to the board's buses, and a
  script on the board's ARM core that does the I/O. Like our bus, the
  connection to the board is outside the theorem.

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
* **Reuse: Ursa Major builds on CompCertO**, through CompCertOC (below).
* **It already has the picture of a device as a component.** Its Example 1.1
  is a driver for a network card, and Example 3.10 composes the compiled
  driver with models of the I/O primitives and of the card,
  `Asm(p') ∘ σ_io' ∘ σ_NIC`. The authors add that it is unclear whether
  their model captures the complexity or the concurrency of hardware.
* **What `device_lift` adds:** the device's state is in the queries and
  replies (`li_dev`) instead of hidden in a component below. So a call that
  comes back into the program from outside finds the device as it was left.
  The relation of the two devices has to survive every call (`dr_acc`).
  This is CompCertO's treatment of memory, applied to a device; the proof is
  short.

### Fully Composable and Adequate Verified Compilation with Direct Refinements between Open Modules — Zhang, Wang, Wu, Koenig, Shao (POPL 2024)
<https://arxiv.org/pdf/2302.12990>
* Shows that CompCertO-style refinements can be made *direct* (C-level to
  Asm-level with one simple convention) and adequate. **Reuse:** argues
  that our end-to-end theorem can be stated with a single, simple
  convention at the HW/SW boundary rather than CompCertO's full stack.

### CompCertOC — Zhang, Wang, Liang, Shao (PLDI 2025)
"CompCertOC: Verified Compositional Compilation of Multi-threaded Programs with Shared Stacks",
doi:10.1145/3729276. Technical report: <https://flint.cs.yale.edu/flint/publications/compcertoc-tr.pdf> ·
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
  sequentially: there is one CPU thread, which only polls while a unit runs.
  The units' clock is free for default units (`ursa_free_clock`).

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
  close to a DimSum-style wrapper. Its definitions (in Coq/Iris) are not
  used: the operator here is CompCertO-style (`UrsaDevice.product`).

### Fully Composable and Adequate Verified Compilation with Direct Refinements between Open Modules — Zhang, Wang, Wu, Koenig, Shao (POPL 2024)
<https://doi.org/10.1145/3632914>, <https://arxiv.org/abs/2302.12990>
* The compiler theorem of CompCertO as one refinement between the native semantics of open modules. "Heterogeneous" here
  is C next to handwritten assembly that call each other, on one CPU. No device or hardware.
* Our split into software and units is the same kind of composition, with two differences: one side ends as a netlist with a clock, and
  the compiler makes both sides. *(Read: the abstract, and parts of an earlier version.)*

### Verified compilation to dataflow hardware (2026)
* **Let it Flow** — Lin, Cai, Surbatovich (PACMPL 10, 2026), <https://arxiv.org/abs/2608.05451>. A sequential language with
  permissions, to a dataflow calculus, in Lean, with translation validation for the front. For programs that end, the graph
  has the result of the program under every schedule. The last pass, to the operators of an architecture, is not verified.
* **Compositional Semantics and Verified Compilation for Finite-Buffer Dynamic Dataflow Hardware** — Huang et al. (arXiv, 2026-12-30),
  <https://arxiv.org/abs/2612.48525>. A C-like language with banks of memory, to processing elements with finite FIFOs, in Rocq.
  For runs that end, the hardware ends, too, without deadlocks or races.
* **What they have:** parallel hardware, which our units are not. **What we have:** a netlist, a bus, a driver and a CPU next to it, and
  runs that don't end. *(Both read in part. In what we read there is no netlist, bus or driver.)*

### KCert — a verified optimizing compiler for GPU kernels (2026)
<https://arxiv.org/abs/2612.18795>
* MLIR to MLIR for GPU kernels, in Rocq. The code that launches a kernel, the CUDA driver and the GPU are outside of the proof.
  That side is what our theorem is about. *(Read: the authors' blog post, not the paper.)*

### Wang, Cuellar, Chlipala — Compiler Verification Meets Cross-Language Linking via Data Abstraction (OOPSLA 2014)
<https://people.csail.mit.edu/wangpeng/bedrock-comp.pdf>
* Linking verified modules from different languages via ADT specs.

---

### Kang, Hur, Mansky, Garbuzov, Zdancewic, Vafeiadis — A Formal C Memory Model Supporting Integer-Pointer Casts (PLDI 2015)
* The *quasi-concrete* memory model: blocks are logical until their
  address is taken (cast to an integer), then they become concrete.
  A hardware unit receives pointers as 64-bit integers, which in this model
  is a cast that *realizes* the block; the stub's upcall converts them back.
  Not used: the theorems give every block an address (`base`) and keep
  CompCert's memory model (correctness.md §4).

### Provenance by angelic choice: PNVI-ae-udi, P2434, VIP
* When a program casts an integer to a pointer, which object does it point to?
  WG14's preferred model leaves some casts open until the use shows it
  ("user disambiguation"), and WG21's
  [P2434](https://open-std.org/JTC1/SC22/WG21/docs/papers/2024/p2434r1.html)
  picks, by angelic choice, an answer that makes the program defined, if there is one.
  [VIP](https://pub.ista.ac.at/~msammler/paper/vip.pdf) (POPL 2022) verifies C code with
  such casts, with proofs in Coq.
* Our strategy (`UrsaWords.v`, `UrsaBoard.v`) is the same kind of choice, at another place:
  not a cast in the source, but a word that the CPU gets from a circuit. We
  also prove that the choice does not matter for what a run does
  (`ursa_any_strategy`). *(P2434 and VIP: from the abstracts and search results,
  not read in full.)*

### Archmage and CompCertCast — Kim, Cho, Lee, Kim, Yoon, Song, Hur (POPL 2025)
<https://doi.org/10.1145/3704881> *(read: §1, §2, §3 in part, §4.1, §4.3, §4.4, §6)*
* **What:** CompCert 3.9 with a new memory model, in which an integer can stand for a pointer, down to
  assembly whose registers and memory hold only integers ("fully physical", §4.3). **The closest work to
  our strategies.**
* **The same idea in both:** if a word can be read in two ways, the readings can't lead to two different
  defined results. Their Theorem 3.1 says it of binary operators, and it is built into the semantics. Ours
  (`exec_same`, `move_same`) says it of each instruction of the unchanged semantics.
* **They have:** casts between integers and pointers in the source, optimizations of them, and a program logic.
  Behaviors are refined whole, infinite ones and running out of memory included.
* **We have:** devices. Their external calls follow CompCert's axioms, with some changed, and a call that inserts a
  pointer to no block is ignored (footnote 6). Nothing in the paper is about hardware that computes on the words.
  We also change none of CompCert's passes or proofs: a memory model that is replaced
  costs them 24% more code, and the physical assembly 3,000 lines more. Our theorem comes after the compiler, for
  2,500 lines, and works with the open simulations of CompCertOC.
* **What a reader can say:** in their assembly a word from a device needs no reading, as every word is an
  integer. That is right. With CompCertCast as the base, the strategies would not be needed. It is
  not a compiler for open components in the sense of CompCertO, and has a correctness theorem of another shape, so it
  would have been another project. Our claim is a way that leaves the compiler alone, and not the first way.

### A Two-Phase Infinite/Finite Low-Level Memory Model — Beck, Yoon, Chen, Zakowski, Zdancewic (TOPLAS 2024)
<https://arxiv.org/abs/2404.16143>
* LLVM IR with casts, in a memory without bounds and in a finite one, and a refinement between the
  two that covers running out of memory. In Coq. *(Read: the introduction and §2.)* No devices in what we read.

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
  stack frame as a RAM) → Verilog. Proved in Coq, with a semantics of
  Verilog ported from Lööw and Myreen's. Function calls are inlined;
  recursion, function pointers, globals, floats and 64-bit integers are not
  supported.
* **Follow-ups:** hyperblock scheduling (Herklotz & Wickerson, PLDI 2024,
  doi:10.1145/3656455), checked by a verified validator that uses a SAT
  solver: 2.1× faster circuits. Sharing of whole functions (Vericert-Fun:
  Pardalos, Herklotz & Wickerson, FCCM 2022,
  doi:10.1109/FCCM53951.2022.9786208), where the paper says that the
  extension of the proof is work in progress.
* **Reuse:** We take Vericert's **compilation scheme** almost verbatim for default units:
  `RTL → FSMD`. Our IR "HTL-like" layer is expressed directly as a Kôika
  rule (one `state` register + one register per RTL pseudo-register, a
  single rule that does a `match state` and executes one RTL instruction per
  cycle). The invariant is like Vericert's too: the FSM's state register is at
  the RTL node, and the registers agree (`docs/correctness.md` §2.3).
* **What it has that we don't:** the memory is on the chip and in the
  theorem; ours is assumed. The target is a semantics of Verilog. Its
  circuits for PolyBench are smaller (ours have 3.7× the LUTs, with the bus
  wrapper) and all route; 6 of our 27 don't
  ([comparison](../comparison/README.md)).
* **Difference:** (1) Vericert compiles *whole programs* (main must be
  hardware; no calls to external functions, no printf), so its theorem is
  about the final value, not about events. We compile
  *individual functions* and need the HW/SW boundary, MMIO and event
  forwarding. (2) We target Kôika rather than Verilog so that we can reuse
  Kôika's *verified* compiler from rules to circuits, and Kôika's
  cycle-accurate simulator (Cuttlesim). (3) Vericert's memory = on-chip
  RAM for the stack only. Our units use the *CPU's memory*: by upcalls
  (default), or through an adapter (`-fhw-fast`).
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

### Graphiti — Herklotz, Elakhras, Camaioni et al. (ASPLOS 2026)
"Graphiti: Formally Verified Out-of-Order Execution in Dataflow Circuits".
<https://vca.epfl.ch/papers/asplos26_fvo.pdf>
* Rewrites of dataflow circuits, proved in Lean 4, for dynamically scheduled
  HLS. It verifies an optimization of circuits, not a compiler from C, and
  compares with Vericert. Out-of-order execution is far beyond what our
  units do. *(from the abstract)*

### Other HLS verification
* LegUp (Canis et al., FPGA 2011 / TECS 2013): *hybrid flow* — user picks C
  functions to accelerate, rest runs on a soft processor; accelerators and
  CPU share memory over a bus. **This is the unverified ancestor of exactly
  our user model** (function-granularity partitioning, attribute/config
  marking). Nymble (TU Darmstadt) does sub-function partitioning.
* Translation validation of HLS (e.g. Kundu, Lerner, Gupta 2008).
  Melchert, Terrill, Perez-Lopez, Barrett, Raina (FMCAD 2025) validate a
  compiler for a CGRA across its software and hardware, for each program,
  with a solver. *(from abstracts)*
* 3LA / D2A (Huang et al., TODAES 2024): instruction-level abstractions
  (ILA) as a *formal SW/HW interface* for accelerators. Our MMIO protocol
  plays the role of their ILA; we could export an ILA-style spec of each
  generated accelerator.

---

## 2a. What hardware engineers use today: checking each design

Read from abstracts, vendors' pages and blogs; none of these tools was run on our circuits.

* **C-to-RTL equivalence checking.** Commercial: Siemens' [SLEC HLS](https://resources.sw.siemens.com/en-GB/white-paper-formally-ensuring-equivalence-between-c-and-rtl-designs/)
  for Catapult, Synopsys VC Formal DPV, Cadence Jasper C2RTL. For one design, the tool proves that the RTL computes what the C function does. *What it has that
  we don't*: it works on the output of any HLS tool, with pipelines and memories on the chip, whose circuits are better than
  ours. *What we have*: a proof once for all programs, and a statement that includes the driver, the bus wrapper, calls from the
  circuit to the CPU, and infinite runs. Pipelined loops are known to be hard for it, since the C has no clock
  ([arXiv 1712.09818](https://arxiv.org/pdf/1712.09818), on pipelined nested loops).
* **Model checking of accelerators.** A-QED ([DAC 2020](https://vast.cs.ucla.edu/sites/default/files/publications/AQED.DAC_.2020.pdf),
  [FMCAD 2021](https://trippel-lab.stanford.edu/pubs/Chattopadhyay-2021-fmcad.pdf)): bounded model checking of an accelerator, from HLS or not, for properties that
  need no specification, like that the same input gives the same output. It finds errors. Ours says that there is none, for the
  circuits of one compiler.
* **Protocol checking.** Properties of AXI for a model checker: commercial assertion IP, or
  [Gisselquist's for SymbiYosys](https://zipcpu.com/formal/2019/09/06/axi-story.html), which found errors in the AXI4-Lite slave that Vivado generates. They say that
  the handshake is right, and not that the right data goes through. `ursa_board_net` says the second. Properties of our own, for the rules of
  the protocol, are checked on our printed wrappers ([axi.sh](../ursa/tests/axi.sh)); his were not run.
* **Cosimulation** of C and RTL, the default in HLS flows. It is testing: we do it, too (`verilog.sh`).

### Proof-carrying hardware: Love, Jin, Makris (TIFS 2012); Jin, Makris (ICCAD 2013); Bidmeshki, Makris (VeriCoq)

*(unread, from abstracts)* The vendor of a hardware block delivers a Coq proof of agreed security
properties with it, and the buyer's checker verifies it ([TIFS 2012](https://unpaywall.org/10.1109%2FTIFS.2011.2160627)). The later paper is about
microprocessor blocks. VeriCoq ([poster, 2016](https://www.ieee-security.org/TC/SP2016/poster-abstracts/61-poster_abstract.pdf)) converts synthesizable Verilog to Coq for this.

* *The same*: machine-checked proofs in Coq about hardware that goes down to a description of the circuit, to need less trust.
* *Different*: they prove chosen properties of a given design, by hand, for each one. We prove a compiler once, and what it says is the full behavior of a C program with
  its software. Their hardware can be anything, and ours is what the compiler makes.
* *What we could use*: a converter from Verilog to Coq is what is missing between our netlists and the Verilog text, whose printer we trust.

---

## 3. End-to-end HW/SW verification and MMIO

### Lightbulb — Erbsen, Gruetter, Choi, Wood, Chlipala (PLDI 2021)
"Integration Verification across Software and Hardware for a Simple Embedded System".
<https://adam.chlipala.net/papers/LightbulbPLDI21/>
* **What:** a Bedrock2 program, its verified compiler and a RISC-V processor
  in Kami, in one Coq theorem: every I/O trace of the processor is a prefix
  of one that the application's specification allows. MMIO to the network
  card is a trace of I/O events, which the proofs of software and hardware
  share. The card itself is not verified.
* **They have:** a verified processor with a four-stage pipeline and an
  instruction cache. A flat, finite memory of bytes that holds code and data;
  our CPU is CompCert's assembly semantics, with blocks. A specification of
  what the application does. It ran on an FPGA.
* **We have:** hardware made from the program, and progress. Kami's
  specification has no liveness, so by the proofs alone their processor may
  never execute an instruction, which the paper says. `ursa_hardware_endless`
  is about infinite runs, with fair clocks as an assumption.
* **Neither has** interrupts, several cores or DMA. Their interface for
  external calls could model DMA, by the paper; it is not done.
* **Difference in MMIO:** theirs is external, so it is in the trace. Ours is
  inside the system: the units answer it, and it is no event.

### Silver Oak — Google Research (PLARCH 2023 talk; <https://github.com/project-oak/silveroak>)
* **What:** drivers in Bedrock2 and circuits in Cava, a structural HDL in
  Coq, for parts of OpenTitan (AES, HMAC). Driver and circuit replaced the
  originals in OpenTitan.
* **The closest theorem to ours about time.**
  `bedrock2_and_cava_system_correct`
  (`firmware/RiscvMachineWithCavaDevice/Bedrock2ToCava.v`): a compiled
  driver on RISC-V's ISA next to a circuit ends, with the result that was
  proved of its source. In each CPU instruction the circuit has any number
  of cycles (`sched: nat -> nat`, universally quantified), and the CPU polls
  a status that can say busy. So it has a device on its own clock next to
  compiled software, which is what `ursa_free_clock` has.
* **They have:** RISC-V machine code on bytes, the bus protocol (TileLink)
  in the model, and termination.
* **We have:** the circuit and the driver from one C function; circuits that
  call the CPU, re-entrantly; programs with events, that need not end. Their
  proof is per device: someone writes the driver, the circuit, and the
  state machine between them.
* The parts are at different stages: `Bedrock2StateMachineToCavaHmac.v` has
  axioms and an `Admitted` instance (seen 2026-12-23). The CPU is the ISA's
  semantics, not a processor.

### Comrade and Nymble — Lange & Koch (FPL 2007); Huthmann, Liebig, Oppermann, Koch (ReCoSoC 2013)
[Comrade](https://www.esa.informatik.tu-darmstadt.de/assets/publications/materials/2007/aisle_fpl07.pdf),
[Nymble](https://www.esa.informatik.tu-darmstadt.de/assets/publications/materials/2013/02_Hardwaresoftwareco-compilationwiththeNymblesystem.pdf).
C compilers for a CPU next to an FPGA. **Our upcalls are their "software
services"**: the accelerator halts and keeps its state, the CPU runs an
operation or a call for it, and the accelerator goes on. The reasons are ours
too: rare or unsuitable operations, libraries and the operating system, and a
program that always runs while it is moved to hardware piece by piece.
* Nymble marks regions, not only whole functions, shares memory through
  caches, and pipelines loops. We do none of the three.
* **What is left as ours:** the proof, and re-entry: neither paper speaks of
  recursion, or of a service that calls the same accelerator again.
* Garp's compiler (Callahan, Hauser, Wawrzynek, 2000) leaves the array for the
  CPU on rare paths, and comes back at the next iteration of the loop.

### Verified emulation of a missing instruction — Gruetter, Bourgeat, Chlipala (ITP 2024)
"Verifying Software Emulation of an Unsupported Hardware Instruction",
doi:10.4230/LIPIcs.ITP.2024.17.
* A RISC-V machine without a multiplier traps, and a handler computes the
  product. Programs behave as on a machine that has it. In Coq, down to
  machine code.
* **The closest verified work to our upcalls:** hardware that hands an
  instruction to software and goes on, proved transparent. There, one
  instruction of a fixed CPU, whose handler is handwritten and runs on that
  same CPU. Here, any RTL instruction of a generated circuit, calls
  included, so the handler can re-enter the circuit.

### Timing that does not depend on secrets

| work | observed | checked on | proof mechanized | same artefact correct | software |
|---|---|---|---|---|---|
| [Iodine](https://arxiv.org/abs/1910.03111) (2019), [Xenon](https://doi.org/10.1145/3460120.3484810) (2021) | each cycle: which inputs have reached the outputs | Verilog, to 8468 lines | no; trusts tool, Z3 | no | no |
| [Clepsydra](https://par.nsf.gov/servlets/purl/10366189) (2017) | timing labels | HDL | no | no | no |
| [ASSURE](https://par.nsf.gov/servlets/purl/10101295) (2018) | public ports | C, in HLS | no | no | no |
| [CompCert-CT](https://doi.org/10.1145/3371075) (2020) | branches, addresses | every program | Coq | yes | yes, to assembly |
| [Knox](https://www.usenix.org/conference/osdi22/presentation/athalye) (2022), [Parfait](https://doi.org/10.1145/3694715.3695956) (2024) | all wires, each cycle | processor and program | in parts | yes | yes |
| [Granite](https://arxiv.org/abs/2607.27480) (2026) | bus handshake, each cycle | processor; a binary | Rocq | processor only | yes |
| ours | state, addresses, bus, each cycle | each netlist | Rocq | yes | correct, timing not covered |

**Iodine, Xenon.** Their property is not ours. A computation starts at any
cycle and has no end. Two runs must have its influence at the outputs in the
same cycles; values, such as addresses, are not compared. This suits
pipelines. The user states what is public, and which registers start equal;
Xenon proposes it (34 rounds for a RISC-V core). The solver can fail on
good designs. We take leftover registers as secret.

**SecVerilog, Caisson, Sapper**: types or labels for information flow in
hardware languages. Our checker is of this kind: for each state of the machine,
a set of registers that are public. What we add is a mechanized proof that it
is sound, for the netlist, and not the method.

**ASSURE** takes labelled C and removes timing leaks, where we refuse.
SecVerilog's types check its output.

**Knox, Parfait** are stronger in most ways. Whatever is done to the input
wires, the outputs could be computed from answers of the specification alone.
- Theirs: one property for results and timing, a hostile host, the
  processor's Verilog, start-up code, persistent state, a short specification
  (ECDSA: 40 lines). Knox includes handwritten SHA accelerators.
- `ursa_board_ct`: two runs have the same bus trace, but for data, from START
  to DONE, if the bus and the CPU's polls have the same timing. The CPU is
  assembly without a clock. The specification is the C program.
- Ours: circuits made from C; one Rocq theorem for all programs, and a check
  for each design. Parfait verifies each program on each processor by SMT (up
  to 100 hours), and joins its F\*, Rosette and Coq parts on paper.

**Granite** proves in one theorem that a Salsa20 binary has no timing leak on
a pipelined core with branch prediction, without cache.

**New here**, as far as we found: a proved checker for circuits that a proved
compiler makes from C, with correctness of the same system. Neither the
property nor checking circuits made from C is new.

**Read** in full, without appendices: Iodine, Xenon, ASSURE, Knox, Parfait,
Granite, CSF 2018, contracts. In part: Clepsydra, LeaVe. CompCert-CT: only
[slides](https://wp.doc.ic.ac.uk/vetss/wp-content/uploads/sites/122/2019/10/Blazy-Formal-Verification-of-a-Constant-Time.pdf)
and abstract. Compilers and processors:
[constant-time.md](constant-time.md#related-work).

### Correct hardware/software partitioning by algebra
* Silva, Sampaio & Barros, "A Constructive Approach to Hardware/Software
  Partitioning", Formal Methods in System Design 24(1), 2004,
  doi:10.1023/B:FORM.0000004787.52329.98: a program in occam is split
  automatically, by laws that preserve its meaning.
* Qin, He, Qiu & Zhang, "An Algebraic Hardware/Software Partitioning
  Algorithm", J. Computer Science and Technology 17(3), 2002,
  doi:10.1007/BF02947306: the same aim, with a program algebra.
* **The oldest work with our goal**: split one program between hardware and
  software, and prove the split correct. So "the first verified partitioning"
  is not a claim to make. As far as their abstracts say, the proofs are
  algebraic laws at the level of source languages. We have not found a
  mechanized one, or one that reaches netlists and assembly.
  *(from abstracts)*

### Cache coherence — Hemiola: Choi, Chlipala, Arvind (CAV 2022)
<https://adam.chlipala.net/papers/HemiolaCAV22/>
* Hierarchical MSI and MESI protocols, proved in Coq and synthesized. This is
  the kind of proof that would discharge what we assume of a board's memory
  for `-fhw-fast`: that a unit's load sees the CPU's stores.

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
