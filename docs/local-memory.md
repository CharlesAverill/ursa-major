# Memory inside the unit: a design note

A design note, with a prototype of its cheapest parts at the end ("Measured before
proving"). Nothing here is proved. What it would take to keep two kinds of data in the unit
instead of in the CPU's memory: arrays of the function's own stack frame whose
address does not escape, and constant tables. Line numbers are estimates from
the sizes of the proofs that are most like each part.

## Why

One load or store at a time goes to the CPU's memory, through the wrapper. In
ML-KEM-768's decryption (`indcpa_dec`, everything inlined, one load port),
counted with `URSA_TRACE`, per call:

| | loads | stores |
|---|---|---|
| to the unit's own frame | 17,920 (85%) | 14,464 (98%) |
| elsewhere (ciphertext, key, message, tables) | 3,196 | 288 |

A frame access costs a round trip on AXI and an input of the wrapper's address
multiplexer. A store also stops the unit (status 0, `HWFast.xstore`).
PolyBench is the extreme case: all arrays are in the frame of `main`, and
Bambu and Vericert keep them on the chip.

There is already `-fhw-partition=N` (`HWFast.partition_of`), which turns small
frames into registers. It needs the memory ports and is not proved.

## What the semantics and the proof have now

- The source of the split is RTL. The frame is a block of `Mem.mem`,
  allocated by the call and freed by the return. After `HWAddr` a unit has
  the frame's address in one register, and all accesses are `Iload`/`Istore`
  from registers.
- The value-level unit (`UrsaXtick.xtick`) has **no memory of its own**: a
  `vunit` is status, command, pc, `ret` and registers. A load reads the `mem` of the
  CPU (`Mem.loadv` in `xtick_load`). A store is the adapter's.
- The stub has the same `fn_stacksize` as the function, so the frame exists on the
  CPU's side as well, and the split's simulation (`UrsaSplitFastproof`) keeps
  the memories of the source and the target **equal**. Everything below it
  (`UrsaKAsm*`, `UrsaAdapter*`, `UrsaBoard*`, `UrsaMain`) builds on one memory.
- KIR has no memory. A load is `KEext code address 0`, answered in the same
  cycle by `st (KRext ..)`.

So the cheapest place is *before* the split, as RTL passes that make the
accesses disappear: then nothing below changes.

## The cheap version: small arrays into registers

A pass on hardware functions, `HWFrame`, after inlining and the RTL
optimizations and before `HWAddr` (`Ainstack` is still visible).

1. **The certificate** (from an oracle, as for the scheduler): a list of slots
   `(offset, chunk)`, each with a fresh register; and for every node, what each
   register holds: nothing, or "frame + offset", with the offset known or
   `base + scale * index` with `index` in a range. `HWSchedCheck` has facts of
   the same kind (`HWBase.fact`), and its `transfer` can be reused.
2. **The check**: a register that holds a frame address is only an address of a
   load or a store, or copied, or moved by `Oaddr_plus`. It is not passed to a call or a
   builtin, stored, compared or returned. Every access hits exactly one
   slot with that slot's chunk, or, with a variable index, slots of one array
   and one chunk.
3. **The rewriting.** Constant offset: the load is a move, the store is the
   conversion of its chunk (`Ocast8signed`, ...). Variable index, arrays of at
   most 16 slots: `Osel` operations, which `HWArch` translates to
   multiplexers on all three CPUs. A load takes n - 1 of them (depth log n if
   they are arranged as a tree), a store n. An index out of range is
   undefined behaviour in the source; but the check cannot see that, so the
   proof uses that the source's access succeeded.
4. `fn_stacksize` stays if other data is left in the frame, and is 0 otherwise.

**The proof** is a forward simulation with an injection that leaves the slots
out (the frame's block is unmapped if the whole frame goes), as SimplLocals does for scalar
variables. The invariant: for every slot, `Mem.load chunk m sp ofs` is
injected into the slot's register; every other register is injected
into itself. At a call to the CPU, the injection of the arguments holds because no
register that is live and not an address holds a frame pointer. CompCertO's
`injp` guarantees that the callee does not change an unmapped block.

| part | lines | like |
|---|---|---|
| the pass and its check | 250 | `HWSchedCheck` 264 |
| analysis is sound (facts hold in the step relation) | 300 | in `HWSchedproof0`/`1`, 472 together |
| simulation with constant offsets, `injp`, calls and returns | 900 | `HWInlineproof` 1,890, SimplLocals 3,398 (both do much more) |
| variable index: `Osel` trees | 250 | |
| in the pipeline: `UrsaFastEnd`, `UrsaBackward`, `UrsaBusWhole`, `UrsaFrontOC` | 100 | the same as for `HWUnroll` |
| oracle in OCaml | 200 | `Ursacoalesce` 230 |
| **total** | **about 2,000** | |

*What stays*: every theorem, word for word. The pass is one more step in
front of the split, with a convention (`c_injp`) that `cc_front` already
absorbs, as it does for inlining and unrolling. `UrsaSplitFastproof` and all
that comes after don't change. No new trusted part.

A smaller first step is constant offsets only, with everything in the frame or
nothing: about 1,300 lines. It does little for ordinary C, where indices vary,
unless the loop is unrolled first (`-fhw-unroll`, proved), which makes them
constant.

*What it can't do*: arrays of more than some tens of elements. A register file of
n slots costs about n multiplexers per bit for reads and n for writes: a
polynomial of ML-KEM (256 × 16 bits) would be 4,096 flip-flops and some 2,000
LUTs per read port. So it serves state arrays (AES, SHA, ChaCha: 4 to 25 words),
small matrices, and frames that only exist because a small helper takes a
pointer. It does nothing for ML-KEM or PolyBench.

## Constant tables

Read-only globals (S-boxes, twiddle factors) are simpler: no store and no
escape matter, since anybody may read them.

- *As logic.* An RTL load from a `const` global at `base + scale * i` becomes
  a tree of `Osel` or, better, a KIR multiplexer tree over constants, which
  Yosys maps to LUTs: 256 × 8 bits is about 200 LUTs, a 128 × 16 table of
  zetas about the same. That is less than what one load costs now, and it
  takes no cycle.
- *The semantics*: the value is that of the initial memory. CompCertO has the
  invariant `ro` for this (constant propagation and CSE use it through
  `ValueAnalysis`), and `cc_front` ends with `ro @ c_injp`. If the pass
  is one of RTL it can use the same: the load's result is
  `ValueAnalysis.loadbytes`-like, by `romatch`.
- *Estimate*: with `Osel` trees 600 lines, nothing after the split changes.
  With a KIR operator (`KEext` with a code of its own, answered by a function
  of the design instead of the adapter) the step relation needs a case: `UrsaXtick`,
  `HWFastproof`, `UrsaSplitFastproof`, `KoikaUnit`, `UrsaAdapterUnit`; about
  1,000 lines.

This is the best value of all here for table lookups in ordinary C, and `Osel`
trees over constants need no new hardware.

## The full version: block RAM

**The machine.** A local memory next to the registers, per unit: one or more
banks, each with one read and one write port.

- `vunit` gets a field `vu_loc`, a map from offsets to bytes (or a
  `Mem.mem` with the single block of the frame, which gives `Mem.loadv` and its lemmas for
  free).
- `xtick` gets two constructors, `xtick_lload` and `xtick_lstore`, for accesses
  whose base is the frame's register: they read and write `vu_loc`, need no
  answer of the CPU's memory, and **don't stop the unit**, unlike
  `xtick_store`.
- `kdesign` gets `kd_local`, the size and banks. A read in KIR can be a
  `KEext` with a code of its own (the reference semantics
  models it already as an answer to an address). A write is new: the simplest is three
  more registers, `lw_en`, `lw_addr` and `lw_data`, that the unit writes and
  the RAM takes in the next cycle, with a bypass in the read.
- *Synchronous reads.* A block RAM answers a cycle later, and `KEext` in the same
  one. Either the wrapper stops the unit's clock for one cycle, as it does for the
  CPU's memory (nothing new to prove about the unit; each cycle with a load
  costs two), or the read is issued in one state and used in the
  next, which `HWFast.chain` had for memory ports (wait states, not proved).
  Start with the first.
- *A second load in a cycle* is a second port. A true dual-port RAM gives two.

**The proof.**

| part | change | lines |
|---|---|---|
| analysis and check: which accesses are local, no escape | as above, shared with the cheap version | 550 |
| `UrsaXtick`, `UrsaDevice`: `vu_loc` and two steps | every lemma that destructs a `vunit` or a tick | 300 |
| `HWFast*`, `HWNarrowproof`: local reads and writes in a chain | `pinv` gets the pending write; two loads in a cycle see it | 500 |
| `UrsaSplitFastproof`: source frame = `vu_loc`, target frame unused | **the hard part**, below | 1,200 |
| `KoikaUnit`, `UrsaBusNet`, `UrsaPorts`: the RAM next to the registers | as a register array in Kôika it needs no new semantics but gives no block RAM; as an external module it is one more part of the wrapper | 400 |
| `UrsaAdapterFsm`, `UrsaAdapterUnit`, `UrsaBoard*`: the wrapper's state with the RAM | a new FSM state and an invariant "RAM = `vu_loc`"; the endless runs again | 1,000 |
| `board.ml`, `hwgen`, the C++ model, tests | | 300 |
| **total** | | **about 4,250** |

*The hard part.* The split keeps memories equal. With a local frame the
source's block `sp` has the data, and the target's copy, which the stub still
allocates, has not. Two ways:

1. Weaken the split's invariant to "equal but for the contents of private
   frames". It then goes through every call to the CPU, and the callee sees different memories: an
   injection again, inside the proof that is the largest already.
2. A pass before the split that moves the frame to **another place of the
   source language**: RTL with a local store, an extension of RTL's state by
   a private memory that calls cannot reach. The pass is proved with an injection (as the
   cheap version, with "slot = register" replaced by "slot = byte of the store"),
   and the split keeps equal memories *and* equal local stores. A
   language of its own costs its semantics and the interfaces (`RTLL`, some 400
   lines), and the software functions never use it.

The second is better: it keeps the injection out of the split, and the cheap
version is its first half.

*What stays*: the statements of the end-to-end theorems (source C and the
behaviour of the whole system do not mention where a frame is); the
default units without `-fhw-fast` (they don't use the adapter); the bus,
its words and the clock; all proofs about `Asm`. *What
changes*: the definition of the machine in `ursa_board` gets the RAM as a
part, so a reader has to read a little more. The memory assumption gets
weaker: fewer accesses go through the CPU's memory.

*What is trusted*: nothing new if the RAM is modelled in the wrapper as an
array with the read and write of `UrsaAdapterFsm`; but the printed Verilog must be in the form that
synthesis recognizes as a block RAM, which only a test can show.

## Recommendation

1. Constant tables as `Osel` trees (600 lines) and `HWFrame` with slots in
   registers (2,000): nothing behind the split changes, and each is an RTL pass with
   a check. They help small state arrays and lookups, which are frequent in
   ordinary C.
2. Then RTL with a local store, reusing `HWFrame`'s analysis and injection, and the RAM in the wrapper
   (3,500 more). It is what ML-KEM and PolyBench need. An upper bound of
   the gain for ML-KEM's decryption: 85% of the loads and 98% of the stores
   leave the bus. The stores alone take more than one cycle each on AXI.
3. Not: caches or copies of globals (`-fhw-local-globals`). They
   need coherence with the CPU at every call.

## Measured before proving (2026-12-25)

Does ordinary, unchanged code pay off if small data stays inside the unit? By
[evaluation.md](evaluation.md) §10.4, 0 of 1236 functions beat the CPU without it.

### Protocol (written before the measurement)

**The prototype.** Two flags, off by default, **not proved**, on the path of
`-fhw-fast` without `-fhw-memport`:

- `-fhw-tables=BYTES`: a load from a `const` global of at most so many bytes becomes logic.
- `-fhw-frame-regs=WORDS`: arrays of the unit's own frame, if no address of the frame
  escapes, become registers, at most so many in all. A constant index is a move, a
  variable one multiplexers.

**Functions.** Of the functions that §10 measured (all but OpenSSL's), those that

1. execute at least 1,000 instructions per call in software (*W*, callees included);
2. have a share of at least 90% in the unit, with callees inlined (setting A below);
3. have a loop, or a load from a `const` global, after inlining.

All domains, by the same rule. Crypto is reported apart.

**Settings**, at most six per function. All have `-fhw-fast -fhw-inline
-fhw-inline-loops -fhw-inline-size=5000 -fhw-load-ports=1 -fhw-sched -fhw-simp
-fhw-cut-loops`, and

- A: `-fhw-chain=12`
- B: `-fhw-chain=12 -fhw-unroll=1000`
- C: `-fhw-chain=24 -fhw-unroll=4000`

*Before*: the best of A, B and C. *After*: the best of the same three with
`-fhw-tables=4096 -fhw-frame-regs=128`. A setting that does not compile in 20 minutes or
does not end in the time limit of the run does not count.

**The estimate** is that of §10.4: the same formula, constants, software counts, and L = 2, 10, 20.
71 MHz first. What is then within a factor of 2 of software at L = 2 is placed and routed
(ECP5-85k, `ursa/perf/synth.sh` with `--router2-alt-weights`, seeds 1, 9 and 5, 25 minutes
each), and gets its own clock. A design that does not route does not win.

**Right**: every program that is measured has to print what the software build prints.
