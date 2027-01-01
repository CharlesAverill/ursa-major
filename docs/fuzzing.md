# Differential fuzzing of Ursa Major

Ursa Major is tested on real C projects that CompCert already compiles.
Each project is built twice:

* all in software (`ccomp -fno-hardware`, the reference);
* with one or more of its functions moved to hardware
  (`-fhardware-functions=f,...`). Hardware functions run as their Kôika
  units in the Cuttlesim simulator, connected to the CPU-side stub over
  the MMIO bus.

The two outputs (stdout and exit status) must be identical. The harness is
`ursa/tests/fuzz/fuzz.py`. The corpus, with pinned commits, is
`ursa/tests/fuzz/corpus.py`, and the OpenSSL driver is
`ursa/tests/fuzz/openssl.py`.

```
python3 ursa/tests/fuzz/fuzz.py --fetch              # download the corpus
python3 ursa/tests/fuzz/fuzz.py -j 4                 # every program, one function at a time
python3 ursa/tests/fuzz/fuzz.py --openssl --fetch    # OpenSSL (built once with ccomp, ~15 min)
dune test                                            # unit tests + the smoke subset
dune build @fuzz                                     # the full campaign
```

Outcomes:
* PASS: same output.
* MISMATCH: different output, i.e. a miscompilation.
* CRASH: the hardware build crashed.
* HWFAIL: Ursa Major could not build the configuration.
* HWTIMEOUT: the hardware build timed out.
* SKIP: CompCert itself cannot compile or run the program.

## Corpus

| domain | programs |
|---|---|
| crypto | crypto-algorithms (AES, ARCFOUR, base64, Blowfish, DES, MD2, MD5, ROT-13, SHA-1, SHA-256), tiny-AES-c, Monocypher (the TIS-CI test driver), TACLeBench rijndael enc/dec, ndes, md5, sha, CompCert's sha1/sha3/aes/siphash24 |
| flight control | ROSACE longitudinal flight controller (Airbus/ONERA case study), 5 thread configurations |
| space | DEBIE-1 (ESA satellite instrument software, TACLeBench) |
| automotive | TACLeBench statemate, lift, powerwindow |
| DSP | TACLeBench adpcm, audiobeam, fft, filterbank, fir2dim, fmref, g723, gsm, iir, lms |
| multimedia | cjpeg, epic, h264, huffman, jfdctint, mpeg2, susan |
| other | TACLeBench kernels (sorting, math, matrices), petrinet, dijkstra, ammunition, anagram; CompCert's own test programs |
| **OpenSSL 3.6.5** | libcrypto: SHA-2, AES-GCM, ChaCha20, Poly1305, SipHash, DES, RC4, block-cipher modes, SM3, SM4, Curve448, bignum |

## Results (mode `each`: one hardware function per configuration)

Final results, after the fixes below. Files:
`ursa/tests/fuzz/results/each.json` (the full campaign), plus `rerun*.json`
(the programs rerun after the fixes) and `openssl.json`.

| domain | programs | configurations | PASS | CRASH | MISMATCH |
|---|---|---|---|---|---|
| automotive | 3 | 74 | 74 | 0 | 0 |
| CompCert tests | 20 | 66 | 66 | 0 | 0 |
| control | 1 | 3 | 3 | 0 | 0 |
| crypto | 20 | 342 | 341 | 1 (benchmark bug) | 0 |
| DSP | 12 | 187 | 187 | 0 | 0 |
| flight control | 5 | 420 | 420 | 0 | 0 |
| general | 2 | 98 | 98 | 0 | 0 |
| kernels | 21 | 180 | 180 | 0 | 0 |
| multimedia | 9 | 116 | 116 | 0 | 0 |
| networking | 1 | 7 | 7 | 0 | 0 |
| space | 1 | 185 | 185 | 0 | 0 |
| **OpenSSL libcrypto** | 12 self-tests | 149 | 149 | 0 | 0 |
| **total** | **107** | **1827** | **1826** | **1** | **0** |

No configuration produced different output, and every function tested
could be compiled to hardware: floating-point, recursive and
pointer-heavy code included. `main` and variadic functions stay in
software and are not among them. A mode `all` run of a program that has only
those (`compcert/mandelbrot`) has no unit, and says nothing. Non-native operations become upcalls.

The OpenSSL build is itself a test of the compiler. OpenSSL 3.6.5 (no
assembly, static, no threads) compiled entirely with Ursa Major's ccomp
passes all **4051** tests of its own test suite (`make test`).

## Bugs found

| bug | found by | fix |
|---|---|---|
| **Re-entrancy.** A hardware function that is called again while it is suspended in a call (recursion) overwrote its own registers in the unit. | CompCert test `fib.c` | The stub saves the registers live across the call in its own frame and restores them afterwards (`HWStub.live_after`, strict liveness). |
| **Separate compilation.** Duplicate bus symbols and duplicate Cuttlesim definitions when two files have hardware functions. | `ursa/tests/multi` | A registry-based bus with weak entry points; unique module names; the bus is merged into each object with `ld -r`. |
| **Reserved C++ identifiers.** Kôika renames identifiers containing `__` (reserved in C++), so the generated bus referred to a class that did not exist. 95 HWFAILs, on libm functions such as `__copysignf`. | ROSACE, TACLeBench | Module names collapse runs of underscores (`ursa-hwgen`). |
| **Generator scalability.** `ursa-hwgen` took more than 10 minutes on large unrolled functions (e.g. OpenSSL's `sha256_block_data_order`, 1166 pseudo-registers). | OpenSSL, Monocypher | Hardware register allocation (design.md §5b): 1166 → 24 registers, 3 s. |
| **Implicit declarations truncate pointers** (in third-party builds). An undeclared function returns `int`, so the upper half of a returned pointer was lost (`fdopen` in OpenSSL). | OpenSSL `test_rand_config` | `ccomp-gcc.sh` makes `-Wimplicit-function-declaration` an error. |
| **Constants of 64 bits in the Verilog.** `(0 - 2) & 15` was printed as 1. Kôika's circuit optimizer, which is proved, folds constants with Rocq's integers, and Kôika's extraction made them OCaml's `int` of 63 bits. So an operation on constants of more than 62 bits could be wrong in the printed Verilog, and not in the C++ model. The theorems are about the netlist, and don't see it. Kôika upstream has the same line (8921e30). `check_verilog.py` finds the error, but had said "not decided" for the only circuit that had it | Monocypher's SHA-512, the first time that it ran on its Verilog (2027-01-01) | Integers of any size (`ExtrOcamlZBigInt`); [wide.c](../ursa/tests/unit/wide.c); `check_verilog.py` also compares the two circuits in a simulation |
| `-fhw-simp`: `x * -1` became `(x << 64) - x`, and the simulated unit computed 0. **Below the theorems, not a gap in their statement**: in KIR and in Kôika's semantics the shift is 0 (proved), and in Verilog too: the same compiler passes the test in Verilator. Cuttlesim's C++, which is trusted, shifts a `uint64_t` by 64, which is undefined and gives `x` (correctness.md, "Kôika circuits → Verilog") | Monocypher, `crypto_elligator_rev` (2026-12-24) | `KIRsimp.shl` writes 0 for a shift by the width or more. `unit/constants.c` fails before the fix and passes after. Then Cuttlesim's shifts were fixed too, with a test of their own (`tests/shifts.cpp`) |

## The CRASH: a bug in the benchmark (patched)

`crypto/rijndael_enc` with `rijndael_enc_encfile` in hardware crashed. This
is undefined behaviour in the benchmark, not a miscompilation. In
TACLeBench's `aes.c`, `rijndael_enc_encrypt` stores the 16-byte output
block as four `unsigned long`s (`*(unsigned long *)(out_blk + 12) = ...`),
written for 32-bit `long`. On x86-64 the last store writes 4 bytes past
the end of the caller's 16-byte `outbuf`. In the software build those
bytes land in unused frame space. In the hardware build the stub's frame
places them over the return address. Both frame layouts are legitimate.
The same code reads 4 bytes past the input block, in `rijndael_dec` too,
and `rijndael_enc_fillrand` stores 8 bytes into a `char[4]`.

`ursa/tests/fuzz/patches/tacle-bench.patch` makes these accesses 32-bit
(`unsigned int`), as the authors intended; `fuzz.py` applies it to the
checkout on every run. With it, both programs pass in every
configuration. The results recorded before the patch show this CRASH.

## Mode `all`: every function of a program in hardware at once

This mode exercises calls *between* hardware units and nested upcalls
(unit A calls unit B, which calls back into software, and so on).
`main` and variadic functions stay in software. Results are in
`ursa/tests/fuzz/results/all.json`.

| programs | PASS | CRASH | MISMATCH |
|---|---|---|---|
| 96 | 95 | 1 (`rijndael_enc`, the benchmark overflow above) | 0 |

These include DEBIE (185 hardware units in one program), Monocypher
(183) and all five ROSACE configurations (84 each).

## Final campaign with the verified compiler (2026-12-20)

`dist` (the compiler `ursa_correct` is about), all modes; results in
`ursa/tests/fuzz/results/final-*.{json,log}`.

| mode | configurations | PASS | CRASH | MISMATCH |
|---|---|---|---|---|
| `each` | 1743 | 1742 | 1 (`rijndael_enc`, before the benchmark patch) | 0 |
| `all` | 96 | 95 | 1 (`rijndael_enc`, before the patch) | 0 |
| `random` (`--samples 20 --seed 1`) | 1900 | 1900 | 0 | 0 |
| OpenSSL (`--openssl`), 12 self-tests | 177 | 177 | 0 | 0 |

With the patch, `rijndael_enc` and `rijndael_dec` pass in modes `each`
(25/25) and `all` (2/2).

## The fast units (`-fhw-fast`)

`fuzz.py --hw-flags=-fhw-fast` builds the HW/SW programs with the
prototype translation (ursa/theories-oc/HWFast.v). In mode `each`, the
first version (chaining, a single memory port) had 1742 PASS and 1
HWFAIL: a 10-minute build timeout on TACLeBench ammunition's
`ammunition_arithm_test`. The cause: with the memory port, every global
the function reads gets a base register live across the whole function,
and the stub saved and restored all of them around each of its many
calls. Register allocation of the stub never finished. Global base
addresses are the same in every activation of a unit, so the stub no
longer saves them; the build now takes 10 s.

The second run (chaining, if-conversion, two ports) had 1742 PASS and
1 CRASH: TACLeBench anagram's `anagram_FindAnagram`, which is recursive.
Register coalescing had reused a global base register's number for
another value after the base's last use. The stub did not save it
around the recursive call, so the outer activation got the inner one's
value back. Now the stub skips only base registers that nothing else
writes, and the coalescing oracle (`Ursacoalesce.ml`) gives each base
register a number of its own.

## The verified compiler (`dist`, the default)

`ursa_correct` is about the CompCertOC instance of Ursa Major, which
`dune build` extracts to `_build/default/dist/bin/ccomp`, the default
(docs/correctness.md §3.5). The same corpus in mode `each` (one function
in hardware at a time), with that compiler: results are in
`ursa/tests/fuzz/results/verified-each.json`.

| programs | configurations | PASS | CRASH | MISMATCH |
|---|---|---|---|---|
| 96 | 1743 | 1742 | 1 (`rijndael_enc_encfile`, the benchmark overflow above) | 0 |

All 96 programs compile with it. Its front end is CompCert 3.13's, with
CompCert 3.18's handling of unknown pragmas.

**After the fixes (2026-12-20).** These fixes were the anagram stub
fix, the cap on hoisted globals in the verified pipeline, and making
`-fhw-inline` opt-in. Rerun of both campaigns: verified compiler
**1743/1743 PASS**; `-fhw-fast` **1743/1743 PASS**.

**The HLS-style optimizations (2026-12-20).** `-fhw-fast -fhw-sched
-fhw-load-ports=4 -fhw-local-mem`: **1743/1743 PASS**.

A run with every flag (store ports, local globals, FPU, narrowing, and
inlining with `-fhw-inline-size=2000`) gave **1742 PASS and 1 build
timeout**:
- the timeout was monocypher's `crypto_eddsa_check_equation`, which,
  with its whole call tree inlined, is about 44,000 RTL instructions
  and 3,388 unit states (a 4 MB `.kir`, and 11 minutes to build);
- with the default inlining limit, all 198 monocypher functions pass.

A budget on inlined call trees (8 × `-fhw-inline-size`) and inlining into
hardware functions only fixed that timeout. Two later runs:
- with every flag: **1743/1743 PASS**;
- the same plus `-fhw-unroll`: **1743/1743 PASS**.

**Scheduling with renaming (2026-12-21).** Run f8 used every flag plus
`-fhw-unroll`, with the scheduler of c5b9a8f4 (memory disambiguation,
dead-store elimination, register renaming, segment scheduling). It gave
**1741 PASS and 2 build timeouts**: base64's `base64_test` and
monocypher's `crypto_eddsa_check_equation`. No output was wrong.

The cause was compile time on large functions (base64_test is 12,600
RTL nodes after unrolling and inlining):
- *The main cause: register pressure.* Unbounded list scheduling moved
  every independent instruction of the unrolled loop to the start of its
  run. After renaming, all their results were live at once: 6,188 unit
  registers, which Kôika's compiler, quadratic in registers, could not
  finish. The scheduler now moves an instruction up by at most
  `-fhw-sched-window` positions (48), which gives 78 registers.
- *Quadratic or worse costs in the compiler*, also fixed:
  - `stub_bounds_ok` (`max_pc_function` once per instruction);
  - HWFast's per-state recomputation of `max_reg_function` and of the
    state set;
  - the scheduler's dependence lists;
  - the coalescing oracle's hashing.
- *An orphaned process.* A timed-out build left an orphaned `ursa-hwgen`
  running for 3 hours at 12 GB. The harness now kills the whole process
  group.

base64_test now builds in 68 s.

Run f9, with the same flags as f8, the fixes above, and the prologue
stub that saves every live register around calls: **1742 PASS and 1
build timeout**, in 3,916 s (f8: 5,734 s). No output was wrong.
- base64 and monocypher now pass.
- The timeout is TACLeBench ammunition's `ammunition_arithm_test`. Its
  stub now saves the prologue's global-address registers around each of
  its many calls: 96,186 RTL nodes, against 19,308 before. CompCert's
  register allocator (IRC's George coalescing) does not finish on it.
  The fix is to recompute those registers after a call rather than save
  them: a global's address is a constant, and the frame address is the
  same within an activation.

**The proved optimizations (2026-12-22).** Three runs:

| run | flags | result |
|---|---|---|
| f10 | proved configuration, before `-fhw-sched` was proved: `-fhw-fast -fno-hw-memport -fhw-inline -fhw-inline-loops -fhw-unroll -fhw-narrow` | **1743/1743 PASS** |
| f11 | the same with the verified `-fhw-sched` | **1743/1743 PASS** |
| f12 | every flag, including the unproved memory and FPU ports | 1742 PASS, 1 build timeout (`ammunition_arithm_test`, as in f9) |

The timeout is fixed since: the stub keeps the registers that only the
CPU defines instead of reading them back at every upcall. The stub of
`ammunition_arithm_test` went from 96,186 to 56,133 RTL nodes, and it
builds in 160 s.

**Loads, stores and floating point in verified units (2026-12-22).**

| run | what | result |
|---|---|---|
| f13 | proved configuration, with the stubs that keep registers | **1743/1743 PASS** |
| f14 | every flag, including the unproved ports | **1743/1743 PASS** (the f9 and f12 timeout is gone) |
| f16 | `-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll -fhw-sched -fhw-narrow`: verified loads and floating point | **1743/1743 PASS** |
| f17 | the same, with verified stores (no upcalls for loads, stores or floating point) | **1743/1743 PASS** |

After f17, one change to the proved conversion to Kôika: zero-extension no
longer prints as an out-of-range slice, which is undefined in Verilog
(it was right in the simulator). `dune test` passes with it, and yosys
reads the Verilog of sha256 without warnings, for the default units and
for `-fhw-fast`.

The full run on that build (f18, same flags as f17) passes: **1743/1743
PASS**.

**Wrong, found on 2027-01-01: the runs v1 to v4 below were not on the Verilog.** `fuzz.py` gives `-fno-hardware-verilog` to the compiler, and then `ursa-hwgen` uses the C++ model, whatever `URSA_VERILATOR` says. So they repeat f16 to g2. The unit tests of
`verilog.sh` did use the Verilog, and so did the whole system in simulation. Now `ursa-hwgen` refuses the two together, and `fuzz.py` counts the units that run on their Verilog. The first real run is [below](#the-corpus-on-the-verilog-2027-01-01).

**On the generated Verilog (2026-12-22; see above).** The same corpus, with each
unit running as its emitted Verilog in Verilator instead of the Cuttlesim
model, behind the simulated bus and `ursa/board/ursa_fpu_sim.v`:

| run | what | result |
|---|---|---|
| v1 | the flags of f16 (every verified option) | **1743/1743 PASS** |
| v2 | the default compiler | **1743/1743 PASS** |

This tests the parts that the theorems trust: the `.kir` printer and
reader, and Kôika's Verilog printer.

**On the CompCert 3.18 base (2026-12-22).** The first full runs of the
proved compiler after its move from CompCert 3.13 to 3.18, on the
Cuttlesim models:

| run | what | result |
|---|---|---|
| g1 | the default compiler | **1743/1743 PASS** |
| g2 | the flags of f16 (every verified option) | **1743/1743 PASS** |

The same on the generated Verilog, repeating v1 and v2 with the 3.18
compiler (also not on the Verilog, see above):

| run | what | result |
|---|---|---|
| v3 | the flags of f16 (every verified option) | **1743/1743 PASS** |
| v4 | the default compiler | **1743/1743 PASS** |

## The corpus on the Verilog (2027-01-01)

One function at a time, `-fhw-fast`, memory latency 2 and random stalls. Each unit runs as its printed Verilog behind the printed wrapper, in Verilator, next to the program as a process on the PC. `fuzz.py` looks for the Verilog in each program that it runs.

| result | configurations |
|---|---|
| the same output as in software | 1,727 |
| a wrong output | 0 |
| a crash | 0 |
| not finished in 30 minutes | 11 |
| not built | 5 |

Those not finished are programs of CompCert's own tests with large inputs (`fft`, `fftsp`, `fftw`, `sha3`, `aes`, `almabench`, `fannkuch`, `nbody`) and three functions of ROSACE's second thread. All of them pass on the C++ model.
Of those not built, two had lines too long for Verilator, and three, in Monocypher, put a function of a header into two files, so that the simulator's library was linked twice. Neither is about the circuits.

## All verified optimizations, three CPUs (2026-12-23)

The corpus of 96 programs, one hardware function at a time (`--mode each`),
with `-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll
-fhw-sched -fhw-narrow` and the smaller inlining budget. ARM and RISC-V
programs run under QEMU. There are fewer configurations than on x86-64.

| CPU | default options | all verified optimizations |
|---|---|---|
| x86-64 | 1743 of 1743 | 1743 of 1743 |
| AArch64 | 1683 of 1683 | 1683 of 1683 |
| RV64 | 1683 of 1683 | 1683 of 1683 |

The default runs used an earlier compiler: the changes since then concern
only the optimizations. The first run of the optimizations on RV64 found
no wrong output, but four functions of mpeg2 took too long to compile. That
is why the inlining budget is smaller now.

The generated Verilog, with random delays of the memory and random pauses of
the CPU (`tests/verilog.sh`, `URSA_JITTER` 1, 2 and 3): all 27 runs of the
unit tests and all 60 functions of the corpus programs, each time.
