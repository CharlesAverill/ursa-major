# Ursa Major against other HLS compilers: real runs

This directory runs Ursa Major and other C-to-hardware compilers on the
**same C code**, and measures each with the tools' own simulators and a
common synthesis flow. `docs/heterogeneous-compilers.md` compares the
compilers' strategies and published numbers; this directory produces
numbers of our own.

## What is compared

Each kernel in `kernels/<name>/` is two files:

* `kernel.c` includes the corpus source **unchanged** (from
  `ursa/tests/fuzz/corpora`; TACLeBench's `main` is renamed);
* `driver.c` calls the top function `NCALLS` times (default 8) on
  fixed inputs, then prints a checksum (`common.h`).

The top function is the one the perf suite moves to hardware
(`kernels.json`). Every tool's checksum must equal gcc's.

| tool | what runs | cycles per call from |
|---|---|---|
| `ursa-hw` | verified Ursa Major (default flags) | the unit's cycle counter (`URSA_STATS`) |
| `ursa-fast` | `-fhw-fast` | same |
| `ursa-fast-inl` | `-fhw-fast -fhw-inline -fhw-inline-loops` | same |
| `bambu` | PandA Bambu 2026.11, `-O2`, default memories | Verilator co-simulation, start/end of each call |
| `bambu-ext` | Bambu with every object in external memory (`--memory-allocation-policy=NO_BRAM`), as Ursa's units have it | same |
| `vericert` | Vericert (master), whole program | Icarus simulation: (cycles with NCALLS calls − cycles with none) / NCALLS |

**Memory.** Ursa's units run with `URSA_MEM_LATENCY=2`, Bambu's
default external read latency (writes: 1).

**What the cycle counts leave out.** Ursa's unit cycles do not include
the CPU's side of an upcall (calls, float operations), nor the MMIO
transfers of arguments and results: the tables count them separately
(upcalls and MMIO accesses per call). Bambu's and Vericert's counts
are of the accelerator alone, with arguments on ports. A system using
them would also pay for an interface to the CPU.

**Synthesis** (`--synth`) uses the same open flow for every tool:
Yosys `synth_ecp5` and nextpnr-ecp5 (Lattice ECP5-85k), giving Fmax,
LUTs, flip-flops, DSPs and block RAMs. An Ursa unit has only a clock
and a reset (the simulator reaches its registers directly), so
`ursa_bus.py` first adds the register bus a board would use, with the
CPU stubs' register map. Without it, synthesis would remove the whole
unit.

## Running

Tools are not vendored. Download them into a directory of your choice:

* OSS CAD Suite (Verilator, Icarus, Yosys, nextpnr):
  `https://github.com/YosysHQ/oss-cad-suite-build/releases` (linux-x64 tarball);
* Bambu: `https://release.bambuhls.eu/bambu-2026.11.AppImage`, then
  `./bambu-2026.11.AppImage --appimage-extract` (no FUSE needed);
* Vericert: `https://github.com/ymherklotz/vericert`, built in its
  own opam switch: OCaml 4.14, Coq 8.17.1, menhir 20230608, ocamlgraph,
  num. Then `make` (the man page needs emacs; skip `make install`, copy
  `_build/default/driver/VericertDriver.exe`, and copy `compcert.ini`
  next to it with `arch=verilog` replaced by `arch=x86`).

```
export OSS_CAD=.../oss-cad-suite BAMBU_HLS=.../squashfs-root/usr VERICERT=.../vericert
python3 compare.py run [--tools ursa-fast,bambu] [--kernels sha256,md5] [--synth]
python3 compare.py report results/<date>.json
```

Results are written to `results/`.

## Results (2026-12-20, `results/2026-12-20.json`)

Cycles per call of the top function. All runs are correct (checksum =
gcc's) unless marked *fails*. Ursa's memory latency is 2. Upcalls are
CPU work that the cycle counts do not include.

| kernel | ursa-hw | ursa-fast | ursa-fast-inl | bambu | bambu-ext | vericert |
|---|---|---|---|---|---|---|
| sha256 | 6611 (474 upcalls) | 1265 | 1265 | 384 | 660 | fails |
| md5 | 1026 (109 upcalls) | 342 | 342 | 100 | 158 | fails |
| aes | 295 (105 upcalls) | 178 (40 upcalls) | 1426 (9 upcalls) | 393 | 1122 | fails |
| tiny-aes | 2 (1 upcall: everything) | 2 (1 upcall) | 4007 | 1650 | 2288 | fails |
| matrix1 | 17352 (4103 upcalls) | 9112 | 9112 | 1112 | 4522 | fails |
| adpcm-enc | 830 (208 upcalls) | 416 (16 upcalls) | 620 | 194 | fails | fails |
| fir2dim | 2947 (893 upcalls) | 1911 (293 upcalls) | 1911 (293 upcalls) | 2082 | 2572 | fails |
| iir | 252 (87 upcalls) | 173 (84 upcalls) | 173 (84 upcalls) | 119 | 178 | fails |

**Vericert** compiled none of the unmodified kernels:
- sha256 and tiny-aes: "translate_arr_access unsupported addressing";
- aes: an exception in `transf_globdefs`;
- md5: still compiling after an hour;
- the TACLeBench kernels: "check_present_blocks failed". Vericert
  handles only data in `main`'s own frame, not globals.

Its published results use PolyBench rewritten to fit these
restrictions.

**bambu-ext** failed on adpcm-enc (a Bambu error with every object in
external memory).

### What this says about our passes

1. **Loads are serialized.** Under `-fhw-fast`, cycles ≈ 3 × loads (a
   load ends a cycle, then waits the latency). For example, sha256 has
   400 loads and 1265 cycles, and matrix1 has 3000 loads and 9112
   cycles. With the same external memory, Bambu is 1.3–2.2× faster:
   - sha256: 660 against our 1265;
   - md5: 158 against 342;
   - matrix1: 4522 against 9112;
   - tiny-aes: 2288 against 4007.

   It overlaps loads with computation and with each other. **Next
   pass: issue loads early and keep several in flight** (a pipelined
   load port).
2. **On-chip memory is Bambu's other big lever.** Its default (frame
   arrays and tables on chip) is 1.4–4× faster than its own
   external-memory configuration:
   - sha256: 660 → 384, with `m[64]` and `k[64]` on chip;
   - aes: 1122 → 393;
   - matrix1: 4522 → 1112.

   **Next pass: local memories for frame arrays, and ROMs for constant
   tables** (sbox, k).
3. **Floating point upcalls** (fir2dim: 293 per call; iir: 84). Bambu
   builds soft-float units in the fabric. **Next: float operators in
   hardware.**
4. **Calls** (aes: 40 upcalls). With callee inlining the upcalls go
   away, but the inlined loops then pay pass 1's load cost (1426
   cycles). Passes 1 and 2 make inlining pay off.
5. **Area.** Our md5 unit synthesizes to about 21k LUT4 and 3.9k
   carry cells. Every value is 64 bits wide, and chaining duplicates
   logic. Synthesis results for every tool (`--synth`) are being
   collected. **Next: narrow `int` datapaths to 32 bits.**
