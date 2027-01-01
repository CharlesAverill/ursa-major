# Case study: a boot loader that checks a signature

[ursa/tests/boot/lms_boot.c](../ursa/tests/boot/lms_boot.c) is the stage of a boot loader that checks the signature of the next stage, and
starts it or refuses. The signature is LMS, a post-quantum scheme made of hashes only (RFC 8554, NIST SP 800-208), with SHAKE256/192
(RFC 9858). Its hash chains are in hardware, and the rest is software. All of it is one C program, so `ursa_processor` covers it.

## Why here

The circuits of the proved setting are coprocessors: the CPU waits for them, one thread uses them, and they get their data from the CPU's memory one word at a time. For most
code this is a poor deal. In a boot loader it is not:

| what the theorem or the circuit needs | in a boot loader |
|---|---|
| one program, compiled as a whole | it is one, in ROM |
| one core, one thread | the others are not started yet |
| the program's addresses are the memory's | there is no virtual memory yet |
| the CPU waits, and takes no interrupt meanwhile | it has nothing else to do |
| little traffic to memory | a chain has 5 loads and 3 stores, and up to 255 hashes |
| no floating point | there is none |

What remains assumed is in [overview.md](overview.md): that the CPU does what CompCert's assembly says, and that the circuit sees its stores.

And an error costs much here. A wrong circuit starts firmware that nobody signed, or refuses all that is signed. [NIST SP 800-208](https://doi.org/10.6028/NIST.SP.800-208), the standard,
says that these signatures are for systems with a long lifetime, and of updates to firmware that "it may not be practical to change the code for verifying signatures on updates once the
devices have been deployed". SHAKE256/192 is one of its approved hash functions. We use it, since a round of it is little logic for a circuit and many instructions for a CPU.

Others do this without a proof. The first stage of [Trusted Firmware-M](https://trustedfirmware-m.readthedocs.io/en/latest/design_docs/booting/bl1.html) is designed to check an LMS signature
in software. [Wagner, Oberhansl and Schink](https://eprint.iacr.org/2022/1198) add an accelerator for LMS, XMSS and SPHINCS+ to OpenTitan's secure boot.

## What is checked

- **The result.** The program has the RFC's test vector (A.2), and five copies with one bit changed: in the image, in a chain, in the path of the tree, in the key, and in the
  leaf's number. It starts the first and refuses the others, as software and with the circuit (`ursa/tests/run-boot.sh`, part of `dune test`).
- **The circuit.** `check_verilog.py`: the printed unit, wrapper and wires are the same as in the theorem. `axi.sh`: the wrapper keeps the rules of AXI4-Lite, for runs of any length. Nothing
  is left undecided.
- **The CPU's part.** The circuit never stops for the CPU.

What the theorem adds: for every image, key and signature, the system starts what this C program starts, and refuses what it refuses. It doesn't say that the C program is a right
implementation of LMS. The test vector is all that there is for that.

## What it costs

The unit, with its wrapper, is compiled with verified options only: `-fhw-fast -fhw-load-ports=1 -fhw-sched -fhw-simp -fhw-cut-loops -fhw-chain=16`.

| | |
|---|---|
| cycles for a hash | 26.15, counted in the printed Verilog, with a memory that answers after 10 cycles, all accesses included |
| size | 7,729 LUTs and 2,592 flip-flops, 9% of an ECP5-85k |
| of that, the wrapper | about a fifth: 1,688 of 8,368 LUTs, if yosys keeps the two modules apart |
| clock | 50.3 MHz, the median of three placements: 47.9, 50.3 and 51.1 MHz (seeds 4, 8 and 2). Seed 1 did not route in 40 minutes, and seed 9 was stopped after 25. Yosys and nextpnr |

The test vector has 3,060 hashes in its chains, and 12 others. Its chains take 1.6 ms in the circuit, and 4.1 ms on one Cortex-A53 core at 1.33 GHz (1,768 cycles for a hash, from the published
13 cycles per byte of OpenSSL's assembly). That is 2.6 times less.

The memory hardly matters here, since a chain has 8 accesses and up to 255 hashes (2026-12-30, the printed Verilog, all six signatures):

| memory answers after | 2 | 5 | 10 | 20 | 30 | 50 cycles |
|---|---|---|---|---|---|---|
| cycles for a hash | 25.6 | 25.8 | 26.2 | 26.8 | 27.4 | 28.7 |

The image has to be hashed too, and that stays in software: a block of 136 bytes needs 17 words from memory, and a circuit that gets them one at a time would take 3.0 to 5.7 µs for it, against
1.3 µs on the CPU. So what is gained depends on the size of the image:

| image | all in software | chains in the circuit | |
|---|---|---|---|
| 16 KB | 4.2 ms | 1.8 ms | 2.4× |
| 64 KB | 4.7 ms | 2.2 ms | 2.1× |
| 256 KB | 6.6 ms | 4.2 ms | 1.6× |
| 1 MB | 14.3 ms | 11.9 ms | 1.2× |

These are estimates. The CPU's time is computed and not measured, the clock is that of a Lattice FPGA, and the CPU is that of another chip.

## The whole system, in simulation

Here the compiled program runs on a CPU that is not ours, with our driver, wrapper and circuit, and one memory for all (2026-12-31, [run.sh](../ursa/tests/boot/system/run.sh)). It is a simulation of Verilog, cycle by cycle, with one clock. The CPU is [VexiiRiscv](https://github.com/SpinalHDL/VexiiRiscv), RV64IM, one instruction at a time, with 16 KB of instruction cache.
Next to the circuit it has no data cache, since the theorem asks that both see the same memory. For the software alone the same CPU has a data cache of 16 KB.

| cycles for the check of the test vector | memory without waits | 10 wait cycles |
|---|---|---|
| all in software, with a data cache | 26,264,271 | 26,264,891 |
| chains in the circuit, `-fhw-fast` | 341,009 | 609,143 |
| chains in the circuit, default settings | 20,858,638 | 21,206,831 |

So with `-fhw-fast` the check takes 77 times fewer cycles, or 43 times with the slower memory, where the CPU without a data cache loses the most. A default unit does one instruction in a cycle and has the CPU do its loads and stores, and is hardly faster than software.
The software is compiled by CompCert. gcc 11 -O3 needs 36.1 million cycles. The CPU has no instructions for rotation, which would help the software. The number of cycles says nothing about the clock: the circuit's is 50 MHz on an ECP5.

The system accepts the right signature and refuses the five wrong ones, in both settings. Of eight changes of one operator in the circuit, yosys shows that four don't change the function. Of the other four, this run notices three.

Other programs run on the same system, too: [evaluation.md](evaluation.md), section 14.

**A smaller core, and better software.** On [VexRiscv](https://github.com/SpinalHDL/VexRiscv), 32 bits, in its fastest configuration without caches and with a memory that answers in the next cycle, always, the check as software takes 97,977,996 cycles in C (gcc -O2), and 47,332,134 with the hash in
[Stoffelen's assembly](https://github.com/Ko-/riscvcrypto), 15,323 for a hash ([run.sh](../ursa/tests/boot/softcore/run.sh)). Our driver needs a 64-bit CPU, so there is no such system with a circuit.

## What an argument for certification would use

Without the theorem, somebody has to argue that the circuit computes the hash chains, that the wrapper connects it to the bus correctly, that the driver uses the registers as the wrapper has them, and that the three fit together for every timing of the bus. Each of these is written or generated apart from the C code.
With it, these four are one statement about the C program, for every input and every timing. What has to be reviewed or tested about the function is C.

What is left to show, for the device:

| | how |
|---|---|
| the C program accepts only good signatures | not our subject: a proof or a review of the C code |
| the printed Verilog is the circuit of the theorem | checked for this design, by a script and yosys and ABC, which are trusted |
| synthesis, place and route keep the circuit's function | the vendor's tools, or an equivalence check of the netlist |
| the CPU executes the binary as CompCert's assembly says | as for any program that CompCert compiles. For RISC-V: `riscv_runs` and the comparison with the simulator ([isa-check.md](isa-check.md)) |
| the CPU and the circuit see the same memory | the board's memory attributes, or a coherent port, and the barriers of [ursa_mmio.c](../ursa/board/ursa_mmio.c) |
| the clock and the bus go on | the board |

Nobody has made such an argument for a real device with this compiler.

## Limits

- Nothing ran on a board. The simulation has one clock and a simple memory.
- A real stage has more to do: get the image, check its version, defend against glitches. A proof about C says nothing about faults in the hardware.
- LMS keys can sign a fixed number of times, and signing needs state. That is on the signer's side, and not in this program.
