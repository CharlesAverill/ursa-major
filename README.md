# Ursa Major

A formally-verified heterogeneous C compiler, built atop [CompCert](https://github.com/AbsInt/CompCert) and [Kôika](https://github.com/mit-plv/koika).
Mark a function `__attribute((hardware))` and it's compiled to a circuit, the rest of the program is compiled to x86-64, and the two talk over MMIO.

The [end-to-end theorem](ursa/theories-oc/UrsaEnd.v) says that the compiled assembly, running next to the generated Kôika circuits, behaves like the original C program.
It's proved in [Rocq](https://rocq-prover.org/) with no admits, on top of [CompCertOC](compcertoc/).
[These notes](docs/correctness.md) cover the proof and what it leaves trusted.

## Example

[`example.c`](ursa/examples/example.c) runs one function in hardware:

```c
__attribute((hardware))
uint32_t is_even_and_print_hello(uint32_t x) {
    printf("Hello, %d!\n", x);
    return x % 2 == 0;
}
```

Circuits can't call `printf`, so the hardware asks the CPU to do it and then picks up where it left off.
Set `URSA_TRACE=1` to watch the conversation:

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

The hardware runs in a simulator for now, but Verilog is generated too.

## Building

```bash
# Install Dependencies (you'll also need g++, Boost, and rsync)
opam switch create ursa-major ocaml-base-compiler.5.5.2
opam install rocq-core.9.3.1 rocq-stdlib menhir dune zarith \
    base core core_unix hashcons parsexp ppx_jane stdio

# Clone and build
git clone https://github.com/CharlesAverill/ursa-major && cd ursa-major
dune build # checks the proofs and builds ccomp

# Run tests
dune test
dune build @fuzz # moves every function of some real C projects to hardware, takes a while

# Use it
export PATH=$PWD/_build/default/dist/bin:$PATH
```

## Optimizations

The default compiler is verified but slow.
`-fhw-fast` turns on the optimizing one, which is [competitive with HLS tools like Bambu](comparison/).
Its verified parts have [their own theorem](ursa/theories-oc/UrsaFastEnd.v):

- [x] Chaining and if-conversion (`-fhw-fast`)
- [x] Inlining (`-fhw-inline`)
- [x] Loop unrolling (`-fhw-unroll`)
- [x] Scheduling (`-fhw-sched`)
- [x] Narrow registers (`-fhw-narrow`)
- [ ] Floating-point units (`-fhw-fpu`)
- [ ] Memory ports (on by default with `-fhw-fast`)

> [!WARNING]
> Memory ports are where most of the speed comes from, but they aren't verified yet.
> Pass `-fhw-fast -fno-hw-memport` to stay within the theorem.

## Layout

- [ursa/theories-oc](ursa/theories-oc/) - the compiler passes and their proofs
- [ursa/theories](ursa/theories/) - the same passes on CompCert 3.18
- [ursa/hwgen](ursa/hwgen/) - generates the simulator and Verilog from Kôika
- [ursa/tests](ursa/tests/) - unit tests and the [fuzzer](docs/fuzzing.md)
- [comparison](comparison/) - benchmarks against other C-to-hardware compilers
- [compcert](compcert/), [compcertoc](compcertoc/), [koika](koika/) - vendored, with small changes
- [docs](docs/) - start with the [design](docs/design.md), then maybe [related work](docs/related-work.md)

## License

GPL-3.0-or-later, except for the vendored projects.
Note that CompCert is [free for research, education, and evaluation only](compcert/LICENSE).
