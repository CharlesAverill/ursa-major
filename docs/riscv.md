# The theorems for RISC-V, 64 bits

`dune build @riscv64-proof` builds CompCertOC and all of `ursa/theories-oc`
for RV64 (not part of the default build). The theorems are those of x86-64
and AArch64, with the same text ([arm.md](arm.md) lists them). The instance is
`riscv64 : cpu` with `riscv64_run : cpu_run riscv64`
(`ursa/arch/riscV/UrsaCpuName.v`), and `ursa_open_riscv64` and
`ursa_circuits_riscv64` are the theorems about it.

`dune build @riscv64` extracts the compiler of the theorems and installs it as
`dist-riscv64`. `dune build @test-riscv64` tests it under QEMU. No board has
run it.

Axioms: those of x86-64 without `Archi.win64`, and none of RISC-V's own.
`SelectOp.symbol_is_relocatable` is a parameter on all three CPUs.

As on the other CPUs, memory is sequential. The fences that RISC-V's weak memory order (RVWMO)
needs on a board are written, and checked outside of the proof ([arm.md](arm.md), "Barriers").

RV32 is not supported: `Archi.ptr64` is `true`.

## The assembly semantics

A reader has to believe `compcertoc/riscV/Asm.v`. It is `riscV/Asm.v` of
CompCert 3.18, except for the points below.

1. **The two halves of a symbol's address.** CompCert has two unknown
   functions, `high_half` and `low_half`, and an axiom that they add up to the
   address. Here they are defined, behind an opaque proof that such functions
   exist. Again only the sum is known, and the axiom is gone.
2. **Return.** `jr ra` (`Pj_r RA`) is a return: the program goes back to the
   code that called the module when `sp` is back in a block that was there at
   the call, and gets stuck if `sp` is not a pointer. RISC-V has no return
   instruction, and CompCert has one `jr` for returns and tail calls. So a
   jump through any other register is a jump inside the program or a tail
   call, never a return. The compiler never makes a tail call through `ra`:
   it is no register of Mach. This is part of the proof (`AsmgenproofC.v`).
   Assembly from elsewhere that returns through another register, as with
   `-msave-restore` (`jr t0`), does not have this semantics.
3. **Freeing a frame** (`Pfreeframe`), **calls out of the program**, and
   **entry**: as on AArch64 ([arm.md](arm.md), points 3 to 5), with `ra` for
   `X30`.

The rest is CompCert's, and so are its assumptions about what the assembler
makes of the instructions that stand for several:

* **`auipc` is relative to the PC.** A half of an address is printed as
  `%pcrel_hi` in an `auipc`, and `%pcrel_lo` in the load or store. In the
  semantics the high half depends on the symbol only. On the machine it also
  depends on where the `auipc` is. Only the sum is the same. The compiler
  puts the high half in `x31` and uses it in the next instruction, and the
  printer stops if the two don't belong together.
* **`x31` and `x6` are lost** in `Pbtbl`, and `x31` in `Pallocframe`,
  `Pfreeframe`, `Ploadli`, `Ploadfi`, `Ploadsi`, `Pcsel` and `Pj_s`. `x31` is
  the assembler's and no register of Mach. A builtin loses `x1` and `x31`,
  and what `destroyed_by_builtin` lists. `Pallocframe` leaves the old `sp`
  in `x30`.
* **`tail f` overwrites `x6`.** That is what GNU `as` makes of it
  (`auipc t1; jr t1`), and the semantics of `Pj_s` keeps `x6` and loses `x31`.
  A stub of the dynamic linker overwrites temporaries too, also in a `call`.
  No difference is seen by code that follows the calling conventions: `x5`
  to `x7` and `x28` to `x31` hold no arguments, and a callee may change them.
  It is trusted here as in CompCert.
* A load or store has a 12-bit offset, and a branch reaches 4 KB. Neither is
  in the semantics. The compiler keeps to the first, and the assembler
  rejects or expands the rest.

## Files

As for AArch64 ([arm.md](arm.md)), in `compcertoc/riscV` and
`ursa/arch/riscV`. Two proofs differ:

* The prologue is two instructions: `Pallocframe` stores the link to the
  caller's frame, and an ordinary store the return address. On AArch64
  `Pallocframe` does both.
* `riscV/Asmrel.v` lacks what `aarch64/Asmrel.v` lacks, for the same reason
  (`low_half` and `high_half`).
