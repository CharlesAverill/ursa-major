# Ursa Major

A C compiler that puts functions in verified hardware on demand.
Mark a function with `__attribute((hardware))`, and it is compiled to a circuit in [Kôika](https://github.com/mit-plv/koika).
Everything else is compiled to x86-64, AArch64 or RV64 by [CompCert](https://github.com/AbsInt/CompCert).
What the circuit can't do, like a call to `printf`, it asks the CPU to do.
So nearly any C function can be marked: [evaluation.md](docs/evaluation.md) counts 1573.

There is a proof that the program still does what its source does, down to the circuit's netlist.
A circuit has no cache or branch predictor, so its timing can be proved too.
[constant-time.md](docs/constant-time.md) describes a check that a circuit's timing doesn't depend on its secrets, for circuits that don't call the CPU.
X25519, ML-KEM decryption and bitsliced AES pass it, the first after small changes to the source.
[threat-model.md](docs/threat-model.md) says what this protects against.
Few functions get faster: [performance.md](docs/performance.md).
The constant-time ones are much slower than constant-time software: by estimate, 35 times for X25519 and 46 or more for AES, after rewriting both to fit an FPGA.

[UrsaWords.v](ursa/theories-oc/UrsaWords.v) contains the main theorem: next to its hardware, the compiled program does what a well-defined source does, unless it runs out of addresses.
If the hardware's clocks are fair, it only runs forever if the source does.
The hardware is the generated netlists with their bus ports.
[UrsaBoard.v](ursa/theories-oc/UrsaBoard.v) adds the wrappers that connect them to memory.
[UrsaBoardCT.v](ursa/theories-oc/UrsaBoardCT.v) adds timing: next to that memory, a call to a checked circuit looks the same on the bus for any secrets.
They are for sequential one-file programs on x86-64 and AArch64, built atop CompCertOC, on CompCert 3.18.
For both, the compiler that is installed is extracted from the proof. [arm.md](docs/arm.md) says what differs on AArch64.
The bus, the memory and the FPU behind it, and the Verilog printer are trusted.
[UrsaTheorem.v](ursa/theories-oc/UrsaTheorem.v) contains the theorems for open programs and linked files.
[models.md](docs/models.md) describes the system that the theorems are about.
[correctness.md](docs/correctness.md) describes the proof, its trusted base, and what it doesn't say.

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
