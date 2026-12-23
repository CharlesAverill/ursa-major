# Ursa Major

A formally-verified heterogeneous C compiler.
Functions marked with `__attribute((hardware))` are compiled to circuits in [Kôika](https://github.com/mit-plv/koika), and everything else is compiled to x86-64 by [CompCert](https://github.com/AbsInt/CompCert).
The two sides communicate over MMIO.

[UrsaCircuitsWhole.v](ursa/theories-oc/UrsaCircuitsWhole.v) contains the main theorem: next to its circuits, the compiled program has no behaviors that a well-defined source doesn't, except that it stops if it runs out of addresses.
It is for sequential one-file programs on x86-64, built atop CompCertOC, on CompCert 3.18, and holds for any delay of the hardware's answers.
The source semantics is CompCert C's.
The bus that connects the CPU to the circuits' ports is trusted, and with `-fhw-fast`, so are the memory and FPU that answer the circuits.
[UrsaMain.v](ursa/theories-oc/UrsaMain.v) has the same for the generated netlists with their bus ports, which run on their own clock while the CPU executes, for finite runs without `-fhw-fast`.
[UrsaEnd.v](ursa/theories-oc/UrsaEnd.v) contains the forward simulation that it is built on, for open programs.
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
- [ursa/theories](ursa/theories/) - the same passes for plain CompCert, for CPUs other than x86-64 (no end-to-end theorem)
- [ursa/arch](ursa/arch/) - what the passes need to know about each CPU: x86-64, AArch64, and RV64
- [ursa/hwgen](ursa/hwgen/) - simulator and Verilog generation
- [ursa/tests](ursa/tests/) - unit tests and fuzzer
- [comparison](comparison/) - benchmarks
- [docs](docs/) - design notes, related work, fuzzing results
- [compcert](compcert/), [compcertoc](compcertoc/), [koika](koika/) - vendored dependencies

## License

Ursa Major is under [CompCert's license](ursa/LICENSE), which only allows non-commercial use.
[Kôika](koika/LICENSE) is under the LGPL.
