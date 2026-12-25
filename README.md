# Ursa Major

A C compiler that moves functions into hardware without rewriting them, and without breaking the program.
Mark a function with `__attribute((hardware))`, and it is compiled to a circuit in [Kôika](https://github.com/mit-plv/koika).
Everything else is compiled to x86-64, AArch64 or RV64 by [CompCert](https://github.com/AbsInt/CompCert).
What the circuit can't do, like a call to `printf`, it asks the CPU to do.
So nearly any C function can be marked, recursive ones and ones that call `malloc` included: [evaluation.md](docs/evaluation.md) counts 1573.

There is a proof that the program still does what its source does, down to the circuits' netlists.
[UrsaBoard.v](ursa/theories-oc/UrsaBoard.v) contains the main theorem: next to its circuits, the wrappers that connect them to memory, and one memory, the compiled program does what a well-defined source does, unless it runs out of addresses.
[UrsaBoardEndless.v](ursa/theories-oc/UrsaBoardEndless.v) adds that if the bus always answers, the program only runs forever if the source does.
They are about `-fhw-fast` circuits without floating point.
[UrsaWords.v](ursa/theories-oc/UrsaWords.v) contains the theorem for every verified setting, without the wrappers.
They are for sequential one-file programs on x86-64 and AArch64, built atop CompCertOC, on CompCert 3.18.
For both, the compiler that is installed is extracted from the proof. [arm.md](docs/arm.md) says what differs on AArch64.
The bus, the memory and the FPU behind it, and the Verilog printer are trusted.
[UrsaTheorem.v](ursa/theories-oc/UrsaTheorem.v) contains the theorems for open programs and linked files.
[models.md](docs/models.md) describes the system that the theorems are about.
[correctness.md](docs/correctness.md) describes the proof, its trusted base, and what it doesn't say.

Few functions get faster: [performance.md](docs/performance.md).
A circuit that asks the CPU often is slow, and a big one may not fit an FPGA.
[heterogeneous-compilers.md](docs/heterogeneous-compilers.md) compares Ursa Major with others of its kind, and says why people use them.

`-fhw-constant-time` checks that a circuit's timing doesn't depend on its secrets: [constant-time.md](docs/constant-time.md).

## Example

[example.c](ursa/examples/example.c) contains a hardware function that calls `printf`:

```c
__attribute((hardware))
uint32_t is_even_and_print_hello(uint32_t x) {
    printf("Hello, %d!\n", x);
    return x % 2 == 0;
}
```

The hardware can't run `printf`, so it asks the CPU to.
`URSA_TRACE=1` prints the MMIO traffic:

```
$ ccomp ursa/examples/example.c -o example
$ URSA_TRACE=1 ./example a b
Hello, World!
[ursa]   cpu -> MMIO[0x40000088] is_even_and_print_hello.x1 = 0x3
[ursa] cpu -> MMIO[0x40000000] is_even_and_print_hello.cmd = START
...
[ursa]   hw is_even_and_print_hello: ran 3 cycle(s) (total 5) -> status UPCALL at RTL node 3: 3:	x4 = "printf"(x3, x1)
Hello, 3!
...
[ursa]   hw is_even_and_print_hello: ran 3 cycle(s) (total 8) -> status DONE
[ursa]   cpu <- MMIO[0x40000018] is_even_and_print_hello.ret = 0x0
is_even(3) = 0
```

## Architecture

Solid boxes are part of the proof, dashed ones are trusted.

Compiling a program:

```mermaid
flowchart TB
    src["C source"] --> front["CompCert front end and<br>RTL optimizations"]
    front -->|other functions| back["CompCert back end"]
    front -->|hardware functions| stub["Stub<br>starts the circuit, answers its requests"]
    front -->|hardware functions| kir["State machine in KIR<br>(optimized with -fhw-fast)"]
    stub --> back
    back --> asm["Assembly"]
    kir --> koika["Kôika design"]
    koika --> net["Netlist"]
    net --> verilog["Verilog"]
    koika --> sim["C++ simulation (Cuttlesim)"]
    classDef trusted stroke-dasharray: 5 5
    class verilog,sim trusted
```

Running it, where each hardware function has a circuit and a wrapper:

```mermaid
flowchart LR
    cpu["CPU<br>assembly and stubs"]
    wrap["Wrapper"]
    circuit["Circuit"]
    bus["Bus"]
    mem["Memory"]
    cpu <-->|"MMIO: arguments, start,<br>status, requests, result"| wrap
    wrap <--> circuit
    cpu <--> bus
    wrap <-->|"loads and stores<br>(-fhw-fast)"| bus
    bus <--> mem
    classDef trusted stroke-dasharray: 5 5
    class bus,mem trusted
```

Without `-fhw-fast`, the circuit asks the CPU for its loads and stores too.
[design.md](docs/design.md) has the details.

## Building

```bash
# Install Dependencies (also needs g++, Boost, and rsync)
opam switch create ursa-major ocaml-base-compiler.5.5.2
opam install rocq-core.9.3.1 rocq-stdlib menhir dune zarith \
    base core core_unix hashcons parsexp ppx_jane stdio

# Clone and build
git clone https://github.com/CharlesAverill/ursa-major && cd ursa-major
dune build
export PATH=$PWD/_build/default/dist/bin:$PATH

# Run tests
dune test

# Run the fuzzer (slow)
dune build @fuzz

# Run the generated Verilog in Verilator
ursa/tests/verilog.sh

# Cross-compilers (need g++-aarch64-linux-gnu, g++-riscv64-linux-gnu)
dune build @aarch64 @riscv64

# Run their tests under QEMU
dune build @test-aarch64 @test-riscv64
```

## Optimizations

`-fhw-fast` enables an optimizing hardware backend, with its own correctness theorem in [UrsaFastEnd.v](ursa/theories-oc/UrsaFastEnd.v).
[Benchmarks](comparison/) against other HLS compilers are provided.

Currently-verified optimizations:
- [x] Chaining and if-conversion
- [x] Loads, stores, and floating-point requested by hardware (the memory and FPU themselves are trusted)
- [x] Inlining (`-fhw-inline`)
- [x] Loop unrolling (`-fhw-unroll`)
- [x] Scheduling (`-fhw-sched`)
- [x] Narrow registers (`-fhw-narrow`)
- [x] Simplified expressions (`-fhw-simp`)
- [x] Cycles that end at loop headers (`-fhw-cut-loops`)
- [x] Registers shared by lifetime (`-fhw-bind`)
- [ ] Overlapping memory accesses and on-chip memories (`-fhw-memport`)

## Layout

- [ursa/theories-oc](ursa/theories-oc/) - compiler passes and proofs
- [ursa/theories](ursa/theories/) - the same passes for plain CompCert, the compiler for RV64 (no end-to-end theorem)
- [ursa/arch](ursa/arch/) - what the passes need to know about each CPU: x86-64, AArch64, and RV64
- [ursa/hwgen](ursa/hwgen/) - simulator and Verilog generation
- [ursa/tests](ursa/tests/) - unit tests and fuzzer
- [comparison](comparison/) - benchmarks
- [docs](docs/) - design notes, related work, fuzzing results; [storyline.md](docs/storyline.md) tells how the project developed
- [compcert](compcert/), [compcertoc](compcertoc/), [koika](koika/) - vendored dependencies

## License

Ursa Major is under [CompCert's license](ursa/LICENSE), which only allows non-commercial use.
[Kôika](koika/LICENSE) is under the LGPL.
