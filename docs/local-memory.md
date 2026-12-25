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

*Written before the measurement. After it, neither pass is worth a proof for speed: see "What it means for a proof" at the end.*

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

### Departures from the protocol

- *The selection.* Setting A was run on the functions where it leaves other calls to the CPU than
  §10's `inline`; for the others the share is that of §10. Of 520 functions with 1,000
  instructions per call, 285 were settled that way, and one did not end in the time limit.
- *A setting counts only if the unit does at least half of the work*, as in the table of §10.4. Without this,
  `test` of nsievebits would show 0.59: in setting C its loop is unrolled, its one callee then has two
  call sites and is not inlined any more, and the CPU does everything (8 cycles of the unit, 325 million
  instructions of the CPU).
- *B+ and C+ (B and C with the new flags) were not run for 133 of the 206 functions*, where the flags find nothing: no array of the
  frame that can move, no const table. For them B and C stand for B+ and C+. In A+, which was run for
  all, 120 of the 133 were identical to A, and 13 differed by up to 18% of the cycles (the optimizations run once more).
- *Three runs of C+ have no result*: `gsm_enc_encode` and `gsm_enc_main` (their `.kir` is up to 67 MB; ursa-hwgen was stopped at 6 GB of memory, on
  a machine of 16 GB that others use), and `speed_test` of siphash24 (10 minutes). Their A+ and B+ count.
- *Synthesis* has the flow of `comparison/polybench.py`, without Yosys' `share` pass, not that of `synth.sh`:
  that pass limits the clock. LUTs were measured for the ten best functions only. Two circuits were routed
  although nothing came within a factor of 2, for a real clock.
- *One function is not counted*, `do_bench` of CompCert's AES. It encrypts a block a million times and
  does not use the result. After inlining, the compiler sees that and removes the encryption: the unit (`.kir`)
  has three states, no exclusive or and no load: an empty loop, 6 cycles per block. The software build
  does the work, since `gcc` does not see it. That gives 2.9, with and without the new flags. No other
  function has this effect: next comes `aes_decrypt` with 39 A53 instructions per cycle, whose result is checked by its program.

### Results

`ursa/perf/local.py`; the numbers are in `ursa/perf/results/local-2026-12-25.json`. Every run that ended gave the right
output, 206 functions in up to six settings.

**No unchanged function wins.** Of 205 (75 of them crypto):

| | L | faster than software | > 0.5 | > 0.1 | best | median |
|---|---|---|---|---|---|---|
| before | 2 | **0** | 0 | 0 | 0.043 | 0.0048 |
| before | 10 | 0 | 0 | 0 | 0.030 | 0.0031 |
| before | 20 | 0 | 0 | 0 | 0.022 | 0.0023 |
| after | 2 | **0** | 0 | 3 | 0.117 | 0.0059 |
| after | 10 | 0 | 0 | 0 | 0.073 | 0.0039 |
| after | 20 | 0 | 0 | 0 | 0.049 | 0.0027 |

Read the numbers in this table and the next as fractions of the CPU's speed: 0.117 is 8.5 times *slower* than software.
For crypto the medians are 0.0056 before and 0.0093 after, at L = 2.

**The flags do what they should**, where they apply: in 72 of the 205. Those get 1.9 times faster (geometric mean), 22 more
than twice as fast, `aes_decrypt` 23 times. 67 functions have fewer loads and stores, 24 at most half,
none gets rid of all. In 125 of the 206 there is no array in the frame at all: they work on what a pointer or a global gives them.
In 24 the address of the frame escapes (to a volatile access, `memcpy`, `memset`, `memcmp`, a function that is not inlined,
Monocypher's `crypto_wipe`), and then everything stays in memory.
Two functions get slower: around each call to the CPU, the stub saves the new registers. `ludcmp_test` goes from 125 to
1,109 bus accesses.

The ten best (cycles without the memory's; per call; LUTs of Yosys and nextpnr's packer, for the unit with its wrapper; the FPGA has 83,640):

| program | function | cycles | loads | stores | LUTs | software, µs | unit, µs | fraction of the CPU's speed, L=2 | L=10 | L=20 |
|---|---|---|---|---|---|---|---|---|---|---|
| crypto/aes | `aes_decrypt` | 3,278 → 126 | 1,164 → 76 | 704 → 16 | no figure → no circuit | 1.85 | 15.76 | 0.005 → 0.117 | 0.071 | 0.047 |
| crypto/sha | `sha_transform` | 597 → 76 | 356 → 26 | 85 → 5 | 99,542 → 78,307 | 0.67 | 5.77 | 0.009 → 0.117 | 0.073 | 0.049 |
| crypto/des | `three_des_crypt` | 2,843 → 491 | 786 → 312 | 652 → 24 | 46,405 → 25,399 | 5.10 | 50.36 | 0.017 → 0.101 | 0.058 | 0.038 |
| crypto/aes | `aes_encrypt` | 2,158 → 113 | 560 → 63 | 532 → 16 | no figure → no circuit | 1.41 | 14.09 | 0.006 → 0.100 | 0.061 | 0.041 |
| crypto/des | `des_crypt` | 945 → 165 | 262 → 104 | 216 → 8 | 18,054 → 10,508 | 1.71 | 18.12 | 0.017 → 0.094 | 0.055 | 0.037 |
| crypto/sha256 | `sha256_transform` | 602 → 285 | 336 → 80 | 72 → 8 | 42,550 → 58,654 | 1.14 | 15.74 | 0.017 → 0.073 | 0.045 | 0.030 |
| crypto/monocypher | `chacha20_rounds` | 155 → 155 | 16 → 16 | 16 → 16 | 9,311 → 9,027 | 0.38 | 8.80 | 0.043 → 0.043 | 0.030 | 0.022 |
| dsp/gsm_enc | `gsm_enc_Reflection_coefficients` | 623 → 203 | 238 → 74 | 100 → 12 | 21,678 → 12,373 | 0.52 | 15.03 | 0.008 → 0.035 | 0.021 | 0.014 |
| crypto/sha | `sha_update` | 104,641 → 24,414 | 49,570 → 7,412 | 19,037 → 4,729 | 108,744 → 84,765 | 90.27 | 2,679 | 0.007 → 0.034 | 0.022 | 0.016 |
| crypto/sha | `sha_final` | 829 → 201 | 389 → 59 | 152 → 40 | 208,457 → 142,280 | 0.70 | 22.59 | 0.007 → 0.031 | 0.021 | 0.015 |

All ten are setting C → C+. The two of AES have no circuit in any of the six settings: with the flags, ursa-hwgen did not write the Verilog in 20 minutes or
needed more than 6 GB; without, Yosys did not end in 20 minutes. Their row is a simulation. On the eight others the flags save a quarter of the
LUTs (geometric mean; from ×0.55 to ×1.38), but the last two designs are larger than the FPGA, and `sha_transform` fills 94% of it.

**What stops them.** One cost alone is longer than the whole function in software, in the best setting after: the logic in 204 of 205,
memory in 202, the bus in 188. For the best, in µs at 71 MHz and L = 2:

| function | software | logic | memory | bus |
|---|---|---|---|---|
| `aes_decrypt` | 1.85 | 1.77 | 10.37 | 3.60 |
| `sha_transform` | 0.67 | 1.07 | 3.49 | 1.20 |
| `three_des_crypt` | 5.10 | 6.92 | 37.86 | 5.55 |
| `sha256_transform` | 1.14 | 4.01 | 9.92 | 1.80 |

- *Memory comes first*, and what is left there cannot move into the unit: the block, the key schedule, the state in the caller's
  structure. These functions compute for 30 to 60 A53 instructions per access, and one access costs as much as 300 of them (8 cycles at 71 MHz, at two instructions
  per CPU cycle), a store 700. Of the 205, two reach 300 per access, and these ask the CPU for 1,900 divisions each.
- *The logic comes next.* With a free bus, memory and stub, one function would win: `aes_decrypt`, 1.04, on the assumed 71 MHz, without a circuit.
- *The real clock is lower* (outside the protocol; it asks for routing only within a factor of 2, and nothing was):
  `sha_transform` in setting A+ (20,877 LUTs, 330 cycles) routes at 37.4, 41.3 and 39.6 MHz with seeds 1, 9 and 5. It then takes 15.2 µs, 0.044 of the CPU's
  speed. `three_des_crypt` in C+ routes with none of the three seeds in 25 minutes each.
  `des_crypt` in C+ (10,508 LUTs) has 40.1 MHz with seed 1, the only one tried: 29.6 µs, 0.058.

**Bambu on the same source** (2026.11, `comparison/compare.py`, kernels `aes-dec`, `des3`, `sha-tacle`; 8 chained calls, AES with 128 bits; its default setting and
`bambu-ext`, the faster of the two; clock with seed 1 of nextpnr and the flow of `compare.py`):

| | software, µs | ours, µs | fraction | Bambu: cycles, clock, LUTs | Bambu, µs | fraction | with our memory costs |
|---|---|---|---|---|---|---|---|
| `aes_decrypt` | 1.31 | 13.7 (no circuit, 71 MHz assumed) | 0.096 | 561, 43.8 MHz, 26,361 | 13.4 | 0.098 | 26.2 µs, 0.050 |
| `three_des_crypt` | 5.10 | 50.4 (no route, 71 MHz assumed) | 0.10 | 415, 93.0 MHz, 5,653 | 5.1 | **1.0** | 30.3 µs, 0.17 |
| `sha_transform` | 0.72 | 5.8 (71 MHz assumed), 15.2 (A+, real clock) | 0.12, 0.047 | 673, 84.1 MHz, 5,757 (`bambu-ext`) | 8.6 | 0.083 | 11.6 µs, 0.062 |

"Bambu, µs" is favorable to it: its simulated cycles, which contain its memory accesses at a latency of 2, and 0.6 µs for the
bus accesses of an empty call. It has no wrapper. The last column adds what our estimate charges for an access beyond that, 6 cycles, and 150 ns for a store,
for as many accesses as our unit makes (Bambu's were not counted). Software is `gcc -O3`'s instructions on the A53 for these calls, the driver's loop included.
So the unverified compiler doesn't win either on two of the three, and is even on the third if its memory costs nothing extra. On DES and SHA its circuits
are 4 to 14 times smaller than ours, and they route.
Bambu's test bench does not compile with TACLeBench's `sha.h`, which defines `size_t`: it got `sha_transform` and its structure in a file of their own.

**The answer.** Would ordinary, unchanged code pay off if small data stayed inside the unit? No. Local data was one obstacle, and with it gone two others are
as high: the arguments in the CPU's memory, one access at a time, and the logic at its real clock. It would take

1. a wider or pipelined port to the CPU's memory: whole blocks at once, without stopping the unit's clock. That is the largest part of the time of the best functions;
2. calls that carry more work, such as a loop over many blocks with the key schedule in the unit; the functions that programs have are smaller, or call others;
3. faster logic: in the table above it takes 1 to 6 times as long as software at the assumed 71 MHz, and the two real clocks are 40 and 41. The best settings are too large to route, so it also has to get smaller.

Without the first, neither pass changes the result of §10.4.

### What it means for a proof

- *`-fhw-frame-regs`: not now.* It would be larger than estimated above. Beyond the slots, it needs the ranges of the indices (an invariant that a checker can
  establish, over some 25 operations of each CPU), and words and bytes of the same memory: some 3,000 lines instead of 2,000. No function pays with it.
- *`-fhw-tables`* is simple as an analysis: CompCert's `ValueAnalysis` gives the table and its contents. As built here it uses a lookup in the logic (`KEext` with a code of the table's own), which needs a
  case in the unit's step relation, and in everything that is proved about it. With multiplexers in plain RTL (`Osel`) nothing after
  the pass changes, but the circuits get worse. `rijndaelEncrypt` of CompCert's AES (tables of 256 words of 32 bits), chain 12:

| | RTL instructions | compile time | cycles, with 60 loads at one cycle | LUTs | flip-flops |
|---|---|---|---|---|---|
| lookup in the logic | 507 | 0.2 s | 175 | 23,866 | 1,366 |
| `Osel` trees over words of 64 bits | 13,035 | 42 s | 255 | 37,644 | 2,810 |
| the same, with the size limit of the proved translation (`HWFast.size_max`, 400) | 13,035 | 43 s | 495 | 168,001 | 4,706 |

  crypto-algorithms' `aes_encrypt`, with its inlined lookups, compiles in 6 s with the lookup in the logic, and not in 150 s with the trees.
