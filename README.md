# Ursa Major — heterogeneous CompCert

Ursa Major is a fork of [CompCert](https://github.com/AbsInt/CompCert) that
compiles selected C functions to hardware described in
[Kôika](https://github.com/mit-plv/koika) (a Bluespec-like rule-based HDL
with a formally verified compiler), and the rest of the program to x86-64,
connected by memory-mapped I/O:

```c
#include <stdio.h>
#include <stdint.h>

__attribute((hardware))          // or HARDWARE, from <ursa.h>
uint32_t is_even_and_print_hello(uint32_t x) {
    printf("Hello, %d!\n", x);   // forwarded to the CPU as an "upcall"
    return x % 2 == 0;           // computed by the hardware unit
}

int main(int argc, char *argv[]) {
    printf("Hello, World!\n");
    printf("is_even(%d) = %u\n", argc, is_even_and_print_hello(argc));
    return 0;
}
```

The goal is an end-to-end correctness theorem: the observable behavior
(CompCert event trace) of the CPU + hardware system equals that of the
source program. The central lemma is proved in Rocq, with no admits
(`ursa/theories/UrsaSplitproof.v`, `ursa_split_correct`). It is a
CompCertO open simulation: the source RTL program is simulated by the
split program running with value-level hardware units. The second layer
is also proved with no admits (`ursa/theories/UrsaLayer2.v`,
`ursa_split_circuits_correct`): the generated circuits (KIR rules, one
cycle per clock tick, 64-bit registers on the bus) refine those units,
under a stated assumption that memory blocks sit at distinct non-null
addresses. The third layer (`ursa/theories/UrsaLayer3.v`,
`ursa_split_koika_correct`) converts the rules to Kôika's typed syntax in
Rocq and proves the result against Kôika's own `interp_cycle`, so the
source program is simulated by the split program running with Kôika
units. The end-to-end theorem is proved too
(`ursa/theories-oc/UrsaEnd.v`, `ursa_correct`), on CompCertOC (CompCertO
with big-step simulations, PLDI 2025, ported to Rocq 9.3 in
`compcertoc/`). For every program accepted by `transf_c_program_hw`, the
C program is simulated by the compiled assembly program running next to
the generated Kôika circuits, which answer its MMIO calls. The state of
the circuits is passed through the interface, so callbacks into the
program while a unit is suspended are covered. `dune build` checks the
theorem's axioms against an allowlist. The default compiler,
`_build/default/dist/bin/ccomp`, is extracted from exactly the proved
definitions (CompCertOC, CompCert 3.13 base). The same Ursa Major passes
on CompCert 3.18 are built too, as `dist-3.18/bin/ccomp`; `dune test`
runs the tests with both. The generator `ursa-hwgen` converts the
designs to Kôika with the extraction of the proved conversion
(`KoikaPackage.v`), and the hardware register allocation is a proved
pass of `ccomp` (`HWCoalesce.v`). What remains trusted is mostly the
`.kir` printer, Kôika's Verilog and C++ printers, the bus, and the
address-placement assumption. See [`docs/correctness.md`](docs/correctness.md)
§3 and §6 for the chain and its assumptions.

## Repository layout

| directory | what |
|---|---|
| [`compcert/`](compcert/) | the CompCert fork (upstream history preserved). Ursa Major changes to CompCert itself are small: the `hardware` attribute (`cfrontend/C2C.ml`), the driver (`driver/Driver.ml`), build/extraction glue. |
| [`koika/`](koika/) | vendored Kôika (mit-plv/koika `8921e30`), ported to Rocq 9.3 / OCaml 5.5 |
| [`ursa/`](ursa/) | Ursa Major proper |
| `ursa/theories/` | Rocq: KIR hardware IR, RTL→KIR translation, RTL driver stubs, the heterogeneous pipeline, proofs (built as `compcert.ursa.*`) |
| [`compcertoc/`](compcertoc/) | CompCertOC (SJTU-PLV, PLDI 2025 artifact), ported to Rocq 9.3, for the end-to-end proof |
| `ursa/theories-oc/` | Rocq on CompCertOC: the split proofs, front end, back end, the assembly-level Kôika lifting and the end-to-end theorem `ursa_correct` |
| `ursa/ocaml/` | OCaml glue linked into `ccomp` (attribute table, KIR printer) |
| `ursa/hwgen/` | `ursa-hwgen`: KIR → Kôika (the extracted, proved conversion, `ursa/hwgen/pkg`) → Cuttlesim C++ / Verilog, and the simulated MMIO bus |
| `ursa/include/` | `ursa.h` |
| `ursa/tests/` | differential tests (all-software vs. HW/SW), fuzzing harness and corpus definition |
| `ursa/build/` | the dune ↔ CompCert-Makefile bridge |
| `ursa/examples/` | examples (`example.c`) |
| [`docs/`](docs/) | [design](docs/design.md), [correctness plan](docs/correctness.md), [related work](docs/related-work.md), [demo](docs/demo.md), [fuzzing results](docs/fuzzing.md), [venues](docs/venues.md), [roadmap](docs/roadmap.md), [real-hardware evaluation](docs/evaluation.md) |

## Building

```sh
opam switch create ursa-major ocaml-base-compiler.5.5.2
opam install --switch=ursa-major rocq-core.9.3.1 rocq-stdlib menhir dune zarith \
    base core core_unix hashcons parsexp ppx_jane stdio
eval $(opam env --switch=ursa-major)
# also needed: g++ and Boost (Cuttlesim's wide integers), rsync, git

dune build          # Kôika, ursa-hwgen, the proofs, and ccomp (CompCertOC; and 3.18)
dune test           # differential tests (see below)
```

`dune build` checks the proofs and installs the compiler in
`_build/default/dist`: `dist/bin/ccomp` (with `ursa-hwgen` next to it) and
its runtime in `dist/lib/compcert`. This `ccomp` is extracted from the
proved CompCertOC instance. The CompCert 3.18 instance is installed the
same way in `_build/default/dist-3.18`. CompCert's own Makefiles do the
CompCert parts, in incremental work trees (`_build/ursa-compcertoc`,
`_build/ursa-compcert`) that are kept in sync with the sources, deletions
included.

## Running on the simulator

```sh
export PATH=$PWD/_build/default/dist/bin:$PATH
cd ursa/examples
ccomp example.c -o example
URSA_TRACE=1 ./example a b     # URSA_TRACE shows the CPU <-> hardware MMIO protocol
```

Options (see `ccomp -help`):
* `-fno-hardware` ignores the attribute (the all-software reference build).
* `-fhardware-functions=f,g` (or `=*`) moves functions to hardware without
  editing the source.
* `-fno-hardware-verilog` generates only the simulation model.

Multi-file programs and separate compilation (`ccomp -c`) work. Each
object carries the simulation model of its units.

## Testing and fuzzing

Every test builds a program twice, all-software and HW/SW, and requires
identical output and exit status.

* `dune test` runs the hand-written tests (`ursa/tests/unit`: arithmetic,
  loops, memory, calls, re-entrancy), the multi-file separate-compilation
  test, and a fuzzing smoke test with one program per domain.
* `dune build @fuzz` (or `ursa/tests/fuzz/fuzz.py`) runs the full campaign
  over real code: crypto (Brad Conte's crypto-algorithms, tiny-AES-c,
  Monocypher), flight control (ROSACE), space (DEBIE-1), automotive, DSP
  and multimedia kernels (TACLeBench), and CompCert's benchmarks. Each
  function is moved to hardware in turn (`--mode each`), all at once
  (`--mode all`), or in random subsets (`--mode random`). The corpus is
  fetched at pinned commits. Results: [`docs/fuzzing.md`](docs/fuzzing.md).

## Performance

`ursa/perf/perf.py` (or `dune build @perf`) builds a suite of corpus
workloads all-software (gcc, ccomp) and HW/SW, times them, collects the
hardware units' counters and estimates times on FPGA platforms; the same
tools target a board over ssh. See [`docs/performance.md`](docs/performance.md), and
[`docs/heterogeneous-compilers.md`](docs/heterogeneous-compilers.md) for a comparison with
other CPU + accelerator compilers.

## Merging upstream CompCert

```sh
git fetch compcert master
git merge -X subtree=compcert compcert/master
```

## Licenses

CompCert: INRIA Non-Commercial License / GPL (see `compcert/LICENSE`).
Kôika: GPL-3.0 (`koika/LICENSE`). Ursa Major additions: GPL-3.0-or-later.
