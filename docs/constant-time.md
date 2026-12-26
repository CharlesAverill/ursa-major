# Constant-time units

A unit is a circuit with its own state machine: it has no cache, no branch
predictor and no other program on it. How long it runs, and where it reads
and writes memory, is decided by its design alone. This can be checked for
each design. `-fhw-constant-time` does it; a checker proved sound in Rocq
decides, on the design that is made into the netlist. Against whom this
helps, and what else is needed: [threat-model.md](threat-model.md).

No pass of the compiler is involved. Our simulations are about one run, so
nothing is claimed about the C code, or about how constant time gets from C to
the circuit. If a pass breaks it, the check fails. A proof that the compiler
preserves it is possible, with another kind of simulation: see
[related work](#related-work).

## The notion

Two runs of the same netlist (`ursa/theories-oc/UrsaCTNet.v`). A run has one
step for each clock cycle of the unit, and one for each instruction that the
CPU executes for it.

**What is observed** of each step (`leak`), from the state at its beginning:
- `cmd`, `status` and `pc`, the state of the unit. A real observer sees less;
  this makes the claim stronger, and some rejections unnecessary;
- the wires of every request: its code (the size of a load) and both
  operands (a load's address, 0 if the load is not made; the operands of a
  floating-point operation);
- the address and the size of a posted store, not its data;
- at an upcall, what the software gets from the unit (below).

**What may differ** between the runs: every register that is not listed as
public (secret parameters, and what earlier calls have left: units are not
reset between calls), every answer to a load, in every cycle, and what the
CPU writes back at an upcall, unless it is public.

**What must be the same** (`started`): the public parameters, and `cmd`,
`status` and `pc` when the CPU has just written START.

**Theorems.** All are about any design `d`, certificate `c`, description `y`
of the upcalls, and list `pub` of public registers with
`ct_check d y c pub = true`.

| theorem | says |
|---|---|
| `ct_run` | two runs that start from `started` units, with any answers and with the same services of the CPU (`same_service`, below): the leakage of step n is the same, for every n |
| `ct_same_end` | so both have the same status and state at every step: both stop at the same one, or neither stops |
| `ct_sound` | for a unit that never asks the CPU (`no_cpu`), without any assumption on software |
| `ct_calls` | after the same calls from reset, and with calls within calls, the next call with equal public inputs leaks the same. `status` and `pc` are no assumption any more, nor are leftovers |
| `ct_wrapper` (`UrsaCTPort.v`) | the unit with its bus port, in its wrapper, from START or RESUME to its next stop for the CPU: if the bus has the same timing in both runs, its wires are the same in every clock cycle, but for data |
| `ct_start` (`UrsaCTStart.v`) | the same from START, without any assumption on what earlier calls have left in the unit and the wrapper, `status` and `pc` included |
| **`ursa_board_ct`** (`UrsaBoardCT.v`) | the same in a run of the compiled program, next to its correctness (below) |
| `ursa_board_erase` (`UrsaBoardErase.v`) | with `-fhw-erase`, also: at DONE all registers that can be read are the same, but for `ret` |
| `ursa_board_one` (`UrsaBoardOne.v`) | all of this for the wrapper that keeps one answer, which `ursa-hwgen` prints for a unit that makes at most one load in a cycle |
| `ursa_board_words` (`UrsaBoardArgs.v`) | `ursa_board_ct`, if the CPU has written the same words to the public registers |

The first four use no axioms, `ct_wrapper` and `ct_start` only functional
extensionality. The last four use the axioms of `ursa_board`.

### Upcalls

A unit stops with status UPCALL at an instruction that it leaves to the CPU.
The stub reads the operands from the unit, executes the instruction, writes
the results back, and resumes the unit at the next instruction.

What is secret between the two is decided in two definitions of `UrsaCT.v`,
`result_public` and `handed`. The defaults:

1. **What the CPU writes back is secret.** The user can declare the results
   of a call public. The result of an operation (a division, the address of a
   global) is public without that: it is a function of its operands, which
   have to be public.
2. **The operands have to be public**, since the theorem does not say what the
   software does with them. For a condition, they decide where the unit goes
   on, and for a division, how long the CPU takes.
3. **The data of a store may be secret**, its address not. The CPU reads the
   word from the unit and moves it to memory, where it goes in any case. A
   store that the adapter makes is treated in the same way.
4. **What the stub keeps around a call has to be public.** The registers that
   are live after a call are kept on the CPU's stack, and written back. This
   is only moved too, so the unit's timing is not at risk; but a secret that
   was only in the unit is then in memory. The option `keep` allows it, and
   the tool lists these registers.

`same_service` is what is assumed of the software in the two runs: it resumes
the unit at the same instruction and with the same status, and the results
that count as public are the same. The operands are not assumed: that they are
the same is a part of the theorem, and why this assumption is reasonable. How
long the software takes may differ; the theorem counts the unit's steps.

**Calls that use the unit again.** During a call, the unit can serve other
calls, of itself too. So after a call every register that the stub does not
keep is taken to be arbitrary (and secret), and the status may be DONE. What
it keeps has the value and the label that it had. The inner call is a run of
its own: `ct_calls` covers it, from a unit that is stopped at an upcall
(`after_stop`). Its public inputs have to be the same in both runs.

**Release.** The user can declare the operands of a call public at this point,
for instance a hash that is to be published. Then the theorem is about pairs
of runs in which these operands are equal. This is an assumption on the
secrets, not a check: a wrong declaration hides a leak.

### Public data in memory

What a unit loads is secret. For lengths and pointers in memory, the user can
declare that what is loaded from a parameter plus a constant is public
(`mem=`, below). **This is an assumption on the contents of memory, and the
check does not look at them**:

- `same_loads` (`UrsaCTNet.v`): each declared request gets the same answer in
  both runs, if it has the same address. It is a hypothesis of `ct_run`,
  `ct_sound`, `ct_calls`, and as `same_data` of `ct_wrapper` and `ct_start`.
  Without a declaration there is nothing to assume (`no_data`).
- `ursa_board_ct` and `ursa_board_erase` **do not cover** units that were
  accepted in this way: `accepted` asks for a certificate without
  declarations. The tool gives them another verdict, *accepted under an
  assumption*, and lists the states with such loads.
- The theorems are about requests in the design. The tool finds those that
  belong to "parameter plus constant" by following addresses through the
  registers. This is OCaml code and not proved: it decides what the
  assumption is about, so read the list.
- The assumption is false if the unit itself stores a secret at such an
  address and loads it again. Nothing warns of this.

### On the bus

The wrapper stops the unit's clock while it makes loads, and makes the
posted stores. `ct_wrapper` assumes that in each clock cycle the bus is
ready, and answers, in both runs or in neither (`same_timing`), and that the
CPU only reads while the unit works (between two stops for the CPU). The data on the bus and the contents of
the memory may differ. Then these are the same in each clock cycle (`seen`):
the unit's clock enable, the valid and ready signals that the wrapper
drives, the addresses, the byte strobes, when a read of the CPU is answered,
and the answer, if it is a read of `status`.

So a CPU that polls `status` sees when each of its reads is answered: after
each posted store (with status 0), after a fixed waiting time, and when the
unit stops. The number of these answers and their clock cycles do not depend
on secrets. The answers to reads of `ret` and of other registers do.

It covers the clock cycles from START or RESUME to the next stop for the CPU.
The writes of the CPU in between are not in it. The designs have to pass
`bus_ok`, `reqs_ok` and `no_fpu` (no floating point); the tool checks this.

### In the program

`ursa_board` says that the compiled program, next to the wrappers of its
units and one flat memory (`board`), does what its source does.
`ursa_board_ct` says that and, of the same system under the same strategy,
`secret_free`:

- Take two runs, up to a point where a unit has just got START, and on from
  there. The unit is of an accepted design, and never stops for the CPU.
- Its public registers are the same in both. Nothing is asked of the runs
  before (other inputs, other calls, with other secrets, or none), of the
  other registers, or of the memories.
- As long as the bus has the same timing, and the CPU asks for the status in
  the same clock cycles of the wrapper (`same_bus`), what is seen of each
  cycle is the same (`seen`), up to the one in which the CPU gets DONE. So
  it gets DONE in the same cycle.

`ursa_boards_ct` is the same for two programs, or one compiled in two ways.

Two things that `ct_wrapper` assumes are proved here. The CPU only reads the
status while the unit works, and writes nothing (`works_on`): this comes from
the invariants of `ursa_board`. And leftovers have no effect: the first cycle
after START writes constants to `pc`, `status` and `cmd`, makes no request
and does not depend on what was there. The tool checks this of the design
(`start_ok`).

**This is about one call, and the unit's side of it.** The CPU's code that
makes the arguments, writes START and uses the result handles the same
secrets, and nothing is said about its timing. That code still has to be
constant time.

That the CPU asks in the same cycles stays an assumption. The board's CPU has
no clock; how long the stub's few instructions take between two reads is not
in the model.

## Two results

A unit that never stops for the CPU is **constant time**: from START to DONE it
takes the same clock cycles whatever its secrets are, if the memory's latency
does not depend on data. This is what `-fhw-constant-time` accepts.

A unit that stops for the CPU can't be called that. Its own cycles are the
same, and so is what it hands to the software at each stop (`ct_run`). But the
total time has the software's in it. The software gets no secret in its
arguments, and can still depend on one: it can read memory where the unit has
stored it, or find it in registers, on the stack or in a cache. Nothing here
checks this. So such a unit is rejected, and `with-calls` accepts it with
another message, **no leak through the unit**, that lists the software that
the rest depends on. Default units, for which the CPU does every load and
store, are of this kind.

## How to use it

```
ccomp -fhw-fast -fhw-constant-time=FUNC:public=n,p prog.c
```

- `public=x,y`: the public parameters, by name or by position from 1. All
  others are secret. Addresses of globals and of the stack frame, which the
  CPU sends before START, are public.
  The tool prints which parameters it takes for public and which for secret,
  with their positions and C declarations: check this line. For example,
  `public parameters: 5 (unsigned int n), 6 (unsigned long long *h); secret: ...`.
- `mem=x+k`: what the unit loads from the address `x+k` is public, `x` being a
  public parameter, or `&g` for a global `g`. `mem=x` is `x+0`, and
  `mem=x+k..l` a range of addresses. This is an assumption (above).
- `result=g`: the results of the calls of `g` are public.
- `release=g`: the operands of the calls of `g` are public at that point.
- `keep`: calls may keep secrets on the CPU's stack.

  In `result` and `release`, an upcall is given by the function that is
  called, by its kind (`load`, `call`, `builtin`), or by its state. A function
  that is inlined is not called: see `-fno-inline`.
- The build fails if the check fails, or if the file has no unit `FUNC`. The
  message has the state and a register that made it fail. The message is a
  guess at the reason; the verdict is not.
- `-fhw-memport` is refused: its adapter writes registers while the unit runs.
- `ursa-hwgen -constant-time SPEC` is the same on a `.kir` file.

The tool finds, for each state of the machine, the registers that are public
there (registers are reused, so this differs from state to state). This
certificate is computed in OCaml and not trusted. The extracted `ct_errors`
checks it.

**From the parameters to the registers.** The theorems are about a list `pub`
of registers. The tool computes it with the extracted `public_regs`
(`UrsaPublic.v`): the registers in `fn_params` of the RTL function, at the
public positions, and those that the CPU sets to addresses. Why these are the
right ones is proved in two parts:

- `public_same` (`UrsaStubArgs.v`), about the stub in RTL: the register at
  position k gets argument k of the call before START. If two calls have the
  same arguments at the public positions, and the globals and the stack frame
  are at the same addresses, the units have the same in all of `pub`.
  `split_stubs`: the stubs that the compiler makes are such stubs.
- `ursa_board_words` (`UrsaBoardArgs.v`), about the board: a register holds the
  word that the CPU has written to it last. So `secret_free` holds if the CPU has
  written the same words to the registers of `pub`.

No proof connects the two: that the writes of the assembly are those of the
stub in RTL. The compiler's correctness is proved through such a relation, but
its theorems about whole programs do not state it.

Trusted, beyond the proofs: this connection; the extraction of the checker; the
OCaml code that maps a name to a position (printed), that writes `fn_params` and
the base registers to the `.kir` and reads them (`PrintKIR.ml`, `hwgen.ml`),
that describes the upcalls (`PrintKIR.service`,
from the functions with which the stub is made) and passes this to the
checker (`ursa/hwgen/ct.ml`). `writeback_serves` shows that the
writes of the stub are a service as in the theorem; that the stub does these
writes is not connected to it by a proof.

## Verdicts

`ursa/tests/run-ct.sh` (part of `dune test`) expects these.

| unit | public | verdict |
|---|---|---|
| SHA-3 chain, with the flags of [performance.md](performance.md) | count, pointer | accepted, 16 states; also with its round constants in a table |
| the same | pointer only | rejected: the count decides when it ends |
| SHA-3 with checkpoints, `-fno-inline` | all but the message | rejected: the call that records a hash gets a secret; with `release=record:with-calls`, no leak through the unit |
| x^e with a mask (`select.c`) | number of bits | accepted |
| swap of two arrays (`cswap.c`) | pointers, length | accepted |
| the same, without `-fhw-fast` (the CPU loads and stores) | pointers, length | with `with-calls`, no leak through the unit; with a secret pointer rejected |
| words of input from a call (`absorb`, `calls.c`) | number of words | rejected: the state is kept on the stack; with `keep:with-calls`, no leak through the unit |
| a branch on the result of a call (`retry`) | none | rejected; with `result=more:keep:with-calls`, no leak through the unit |
| a unit that calls itself (`depth`) | depth | with `keep:with-calls`, no leak through the unit |
| x^e with a branch on a bit of e (`power.c`) | number of bits | accepted: CompCert makes the branch a conditional move |
| the same with two statements under the branch (`branch.c`) | number of bits | rejected: the branch stays, and one side needs more cycles |
| multiplication in GF(2^64) with a branch (`gf.c`) | number of bits | accepted with `-fhw-fast -fhw-branches=1`; rejected with the default |
| comparison that stops at a difference (`compare.c`) | pointers, length | rejected |
| S-box in memory (`sbox.c`) | none | rejected: the address of the load |
| addition of numbers with their length in word 0 (`length.c`) | pointers | rejected; with `mem=a`, accepted under an assumption |
| loop bound that is not initialized (`leftover.c`) | its only parameter | rejected: the register holds what the last call left |

**If-conversion.** `-fhw-fast` computes both sides of a branch in one cycle
if they fit. Then the branch is a multiplexer and takes no time. This is not
enough by itself: the two sides must also end the cycle in the same state. In
`gf.c`, with up to one branch per cycle, each cycle ends with the test of the
loop, on both sides. With two, some cycle goes on to the next bit of the
secret, and ends with a branch on it. In 2000 runs of the rejected circuit
there are calls of 65 and of 66 cycles. So a source with a branch on a secret
can pass, but whether it does depends on the flags. Code without such
branches is the safer way, and the check is needed in both cases.

**Runs.** `ursa/tests/ct/sample.py` runs a unit's Cuttlesim model with random
secrets and random values in all other registers, and compares status, state
and store addresses in each cycle (not load addresses). At an upcall it
answers with random results, after a call it changes all registers that are
not kept, and it compares the operands. SHA-3 chain, 100,000
runs for each length: one trace each; 61, 157 and 973 cycles for 1, 3 and 20
hashes. The rejected `branch.c` takes 47 to 57 cycles, and `leftover.c` 6 to
254 with the same input.

## On real code

112 functions of Monocypher, BearSSL, OpenSSL, the reference ML-KEM and
ML-DSA, tiny-AES-c, crypto-algorithms and TACLeBench, each compiled alone as a
unit (`ursa/perf/ct_study.py`; results in `ursa/perf/results/ct_study.json`).
Labels and public parameters (`ct_cases.py`) are from the documentation and
the source, and were committed before the check was run (4eda8798): 80
functions are constant time by design; 8 branch on something that is public
by its use, but is marked secret here; 24 are known not to be constant time
(tables, early exits, division). Only proved settings, no `-fhw-memport`.

**Flags only: 42 of the 80 are accepted.** With changes to the source, 62.
Another 11 are accepted under an assumption about memory.

| the 80 that are constant time by design | accepted | stops for the CPU | rejected |
|---|---|---|---|
| flags only (`-fhw-fast -fhw-inline -fhw-inline-loops -fhw-sched`) | **42** | 19 | 19 |
| and `memcpy`, `memset`, `memmove` in C, no `volatile`, no limit on inlining | 62 | 2 | 16 |
| and public data in memory declared (`mem=`) | 62, and 11 **under an assumption** | 3 | 4 |

| the others, flags only | accepted | stops for the CPU | rejected |
|---|---|---|---|
| 8 that branch on public data | 1 (`use_hint`, below) | 1 | 6 |
| 24 that are not constant time | 2 (division by q, below) | 0 | 22 |

Every function compiled to a unit. Accepted with flags only are among others
Monocypher's comparisons and field multiplication, BearSSL's bitsliced AES
and DES, OpenSSL's inverse NTT,
all 14 functions of ML-KEM with this label, up to the whole decryption
(`indcpa_dec`), and all 7 of ML-DSA.

**"No leak through the unit" is not a pass.** Three AES implementations with an
S-box in a table (`br_aes_small_encrypt`, crypto-algorithms, tiny-AES-c) get
this verdict if they are compiled without inlining. Their secret-dependent
loads are in a function that the unit leaves to the CPU. The unit leaks
nothing, and the program leaks the key as before. With inlining the loads are
in the unit, and it is rejected. The verdict names the calls that remain, and
says nothing about them. It is counted as not accepted here.

**Why 38 of the 80 are not accepted with flags only**, by what is in the way:

| cause | functions | what helps |
|---|---|---|
| a public length, number of rounds or pointer is loaded from memory | 12 | `mem=`: 11 accepted under the assumption; the 12th then stops for a call through a pointer |
| the code calls `memcpy` or `memset` | 8 | their source in C in the same file |
| `volatile`: wipes, barriers against the compiler | 6 | without it (below) |
| callees over the size limit of `-fhw-inline`, mostly with one of the last two | 6 | a larger `-fhw-inline-size` |
| public data that the code keeps in its own stack frame, next to secrets (block counter, buffer index) | 4 | nothing yet: the checker would have to know what is in the frame |
| a call through a pointer | 1 | nothing |
| copies of structures (`p256_mul`) | 1 | copying the fields, or units that do it |

Not among the causes: comparisons that a unit lacks, and if-conversion that
ends in different states. They occur in code with branches on secrets.

**Changes to the source** for the 62. `memcpy`, `memset` and `memmove` are
byte loops, with the same results. `-Dvolatile=` removes the word `volatile`
in the whole file, and this is not harmless in general. Its purpose in
`crypto_wipe` is that the compiler must not remove the wipe. Without it,
nothing guarantees the wipe any more. In the unit of `fe_tobytes` it is still
there (40 stores, seen in the RTL); the others were not looked at. In
OpenSSL's `value_barrier` it keeps a compiler from making a branch of a mask.
Here that is checked: a branch would be rejected. In `CRYPTO_memcmp` it is
such a guard too. OpenSSL's `OPENSSL_cleanse` was replaced by `memset`.

**False accepts.** None was found. Each accepted unit was run in the setting
in which it was accepted, with random secrets (also all 0 and all 1), random
memory but for what is public, and random values in the registers that the CPU
does not write: 400 calls, 60 for the largest. Cycles, states, and the
addresses of loads and stores were the same in all calls, for 75 of the 76.
Ed25519's base multiplication was not run: its model is too large for g++. Runs of the 22 rejected functions that are not
constant time do show a difference for 20. The other two are
`check_equation`, whose model was too large to compile, and a division
(below). So the runs would notice an ordinary leak.

### Where C and the circuit disagree

By the usual rule, no branch on a secret and no secret index, 83 of the 112
functions are clean. Flags only, 44 of these are accepted, and 39 not, for the
causes above and one more. Of the 29 others, one is accepted.

- **A division that is none.** Older versions of ML-KEM divide a secret by
  q = 3329 (KyberSlash). In `poly_tomsg` and `poly_compress`, C's promotions
  make it a signed division, and CompCert makes a multiplication of it
  (`mulhs` in the RTL). The unit has a multiplier and no division: accepted,
  1602 and 1666 cycles in all runs. So the label is about what some compilers
  do, not about this circuit.
- **The same division, and it stays.** In `polyvec_compress` it is unsigned.
  CompCert's method needs a multiplier of at most 32 bits, and for 3329 it
  would take 33, so the instruction stays (`x47 /u x23`). Units have no
  division: this one stops, and would give the secret to the CPU's divider.
  Rejected, although the C code has no branch and no index. The runs do not
  show it, since the time of the CPU is not in them. The corrected versions of
  all three are accepted.
- **A branch that is none.** ML-DSA's `use_hint` branches on its input. With
  `-fhw-chain=16` all sides fit in one cycle and end in the same state:
  accepted, 3 cycles in 400 runs. With the default depth it is rejected, and
  takes 4 or 5 cycles.
- In none of the 80 did the compiler or the schedule of the unit make the time
  variable. So the study says how much the check accepts, and not that
  compilers often break constant time here. The check is still what shows that
  they did not.

### Primitives, end to end

Units for a whole primitive, that never stop for the CPU. The first two are
accepted with the source changes above, the others with flags only (they were
run with the changes too).

| unit | states | cycles | loads | output |
|---|---|---|---|---|
| X25519, Monocypher (`crypto_x25519`) | 3922 | 274,141 | 87,538 | 3 vectors of RFC 7748, right |
| X25519, BearSSL (`ec_c25519_m31.c`) | 1755 | 855,075 | 244,265 | the same, right |
| ML-KEM-768 decryption (`indcpa_dec`) | 199 | 71,677 | 21,116 | no published vector for this function; 3 random messages encrypted and decrypted, right |
| bitsliced AES-128, BearSSL (two blocks) | 197 | 1,237 | 408 | FIPS 197, C.1, right |

Cycles are of the unit's clock, with one for each store, and without the time
that the bus takes for loads; the verdicts and cycles are from the default two load
ports. OpenSSL's X25519 (1949 states), Ed25519's base
multiplication and Elligator's map (Monocypher) are accepted too, and were
not compared with vectors.

**On an FPGA: AES and X25519 fit after rewriting their source. As they are,
none routes in the 12 minutes that we allow; BearSSL's AES does in 20.** `aes-fit` and `x25519-fit` compute the same functions, are whole
primitives like the others (no call to the CPU), and use proved options only.
Place and route on an ECP5-85k with the board wrapper, 12 minutes per seed,
the seeds of [performance.md](performance.md); the first is reported, and the
range over all six. All six routed, for both.

| | `aes-fit`, two blocks | `x25519-fit` |
|---|---|---|
| options, after those above | `-fhw-load-ports=1 -fhw-erase -fhw-chain=16` | `-fhw-load-ports=1 -fhw-erase -fhw-chain=6 -fhw-branches=1` |
| verdict | accepted, 54 states, clears its registers | accepted, 68 states, clears its registers |
| 400 calls with random secrets | equal cycles, states and addresses | equal |
| vectors, on the model and on the Verilog | FIPS 197 C.1, right | 3 of RFC 7748, right |
| loads, stores | 96, 8 | 64, 32 |
| LUTs, flip-flops, multipliers (18 × 18) | 12,610, 1,620, 0 | 42,023, 6,446, 42 |
| clock (range) | 42.8 MHz (38.7 to 45.2) | 31.0 MHz (27.2 to 31.5) |
| cycles at L = 2, 10, 20 | 821, 1,653, 2,693 | 119,001, 119,773, 120,733 |
| time | 19, 39, 63 µs | 3.84, 3.87, 3.90 ms |
| constant-time software, Cortex-A53 at 1.33 GHz | 0.42 µs | 0.11 ms |
| **the unit is slower by** | **46, 92, 150 times** | **35 times** |

Cycles include the stalls for loads (L is the memory's latency in cycles) and
the stores, in Verilator. The bus accesses of a call are left out. Software:
bit-sliced AES at 17.5 cycles per byte, from the header of OpenSSL's
`vpaes-armv8.pl` (it needs 8 blocks at once; `vpaes` does one block at a time
at 21.5), and X25519 in about 145,000 cycles, which
[its author](https://github.com/Emill/X25519-AArch64) reports. The A53's AES
instructions take 1.32 cycles per byte (`aesv8-armx.pl`), another 13 times
less. So these units are no accelerators. For AES most of the time is the loading of
the expanded key, one 32-bit word at a time. For X25519 the number of cycles
is below that of the software, and the clock is 43 times slower.

**What was changed in the source.** This is more than flags, and the
verdicts and vectors above are for the changed code.
- `aes-fit`: `ct_hard.py` makes it from BearSSL's text (`aes_scalars`). The
  state `q[8]` is in eight variables instead of memory, `shift_rows`' loop is
  unrolled, and the last round is in the loop, with a test of the round number
  in front of `mix_columns`.
- `x25519-fit`: `ursa/perf/ct_fit/x25519.c`, written by us after Monocypher:
  its limbs, sums and ladder. Field elements are in variables. There is one
  multiplication, in a loop of ten products per turn, and a public counter
  chooses the operands. Carries are in a loop. The inverse is a plain
  square-and-multiply with p − 2. It agrees with Monocypher on 2000 random
  inputs. This is C written for a circuit, not a library compiled as it is.

**The others, unchanged.**

| | LUTs, flip-flops (Yosys) | |
|---|---|---|
| AES, BearSSL | 24,328, 1,773 (`-fhw-chain=16`) | not placed in this setting; with `-fhw-chain=2 -fhw-branches=1` (26,110, 1,867) seed 1 does not route in 12 minutes, but in 20: 30,136 LUTs, 29.4 MHz |
| ML-KEM-768 decryption | 22,584, 1,490 (`-fhw-chain=8`) | seeds 1 and 9 do not route in 12 minutes; nor seed 1 with `-fhw-chain=4 -fhw-branches=1` (21,388) |
| X25519, Monocypher and BearSSL | not finished | 4.6 and 1.5 MB of Verilog, field multiplication inlined at every call |

The AES unit that routed is accepted (282 states, clears its registers), with
right vectors and equal traces in 400 runs. It takes 7,692, 13,516 and 20,796
cycles at L = 2, 10, 20, with 408 loads and 320 stores: 0.26, 0.46 and 0.71 ms,
600 to 1,700 times slower than the software.

All with `-fhw-load-ports=1 -fhw-erase`. The other seeds were not tried.
They are about a third of the device, and `x25519-fit` is larger and routes,
so what is hard is the wiring and not the number of LUTs.

**Where the area goes.** Yosys, with the wrapper kept apart (total larger than
above, since nothing is optimized across):

| LUTs, flip-flops | unit | wrapper |
|---|---|---|
| AES, BearSSL | 24,022, 1,615 | 7,562, 414 |
| `aes-fit` | 10,610, 1,547 | 3,048, 361 |
| ML-KEM decryption | 20,516, 1,310 | 6,371, 404 |
| `x25519-fit` | 34,410, 6,192 | 845, 316 |

- *The wrapper had 64 flip-flops per load in the program* (at 80 loads 5,120 of 6,326 for
  AES), and Yosys took them for a memory with several write ports per load.
  With 8 GB it ran out of memory. Now a unit that makes at most one load per
  cycle has one register for the answer (`board.ml`), and Yosys needs a minute
  and 0.8 GB for AES or ML-KEM. Units with two loads per cycle (the default)
  still have a register per load, and Yosys did not finish AES in 30 minutes. This changes no clock cycle: `board.sh`
  compares it with the proved machine.
- *Each load has its own address adder*, and its own input to the
  wrapper's choice of the address: 78 for AES, 83 for ML-KEM.
- *Few registers with many sources.* Register allocation makes the number of
  registers small: 21 for the whole ML-KEM decryption, one of them with a
  multiplexer of over 150 inputs of 64 bits. That is likely why it does not
  route. There is no option to share less.
- *Chaining copies operations into every state that may start with them*:
  `x25519-fit` has one multiplication by ten in the source, and 333 `*` in the
  Verilog. Yosys shares them
  again, down to 42 multipliers. Its longest path starts at the state and goes through the
  condition of a load to the clock enable of all registers.
- `-fhw-narrow` saves flip-flops for some units, but then the check cannot see that the
  registers are cleared (it says so); it is not used.

### What was changed after the first verdicts

- No label, no `view` and no set of public parameters. Two functions
  (`crypto_verify32`, `crypto_x25519`) had been checked before the labels were
  committed, to try the tools.
- The declarations (`decl`) are new, and written after the rejections. That
  the data is public was in the table before (`mem`), except for ChaCha20's
  pointer to its constant, which was found by the rejection.
- Harness: the names of the functions of ML-KEM and ML-DSA got their prefix
  (there was no unit before, and the driver said nothing; this is now an
  error); `crypto_eddsa_mul_add` names its parameters by position; BearSSL's
  X25519 got the file with `br_ccopy`, and OpenSSL's an `OPENSSL_cleanse`; the
  address range in the declaration for TACLeBench's AES. The settings with
  source changes were added after the first round.
- The verdicts are from before `-fhw-erase`. With the compiler of today, which
  turns it on, 472 of them were computed again: the settings `inline`, `libc`,
  `novol` and `chain16` for all functions, `mem` where there is a declaration,
  and `big` for 9. All are the same, but for two of BearSSL's X25519, which
  were from before the added file; it was checked again in all settings.

### Not covered

Functions with many structures or function tables (TLS records, RSA with
padding, whole signatures), P-256 beyond the stops above, HACL*, floating
point, and a real square-and-multiply with branches: none is in the corpora
(`power.c` above is our own). One reader made the labels.

## Precision

The check is sound, not complete. Rejected although nothing leaks, or
nothing that matters:

- **All loaded data is secret.** A loop bound or a pointer that is loaded
  from memory is rejected, even if it is public. Pass it as a parameter, or
  declare it with `mem=`. Public data that the code keeps in its own stack
  frame and loads again can't be declared.
  (`result=load` declares all loads public that the CPU makes, but not those
  that the unit makes.)
- **Secret arguments of a call** are rejected, even if the function called is
  constant time itself, for instance another unit. There is no option for it;
  `release` would be a wrong declaration.
- **Secrets that cancel**: `(s ^ t ^ s ^ t) + n` is secret. There is no
  algebra; only constants are computed.
- **The same address on both sides of a secret branch.** Each load has its
  own wires, and which of them is used depends on the secret. On the bus the
  two may look the same.
- **Two loops of equal length on the sides of a secret branch.** They have
  different states, and the state is observed.
- **Floating point.** The tool refuses units with floating-point operations.
  Whether a floating-point unit takes the same time for all operands is not
  known here.
- **What two sides of a secret branch write** stays public only if it is the
  same constant or the same expression.

## What it does not say

- **The CPU's side.** Before START, the CPU computes and sends the
  parameters; after DONE, it uses the result. That code can leak like any
  other, and has to be constant time by itself.
- **What the software does at an upcall.** It gets nothing secret in the
  operands, but the time it takes, and what it does with secrets in memory,
  are not covered.
- **Secrets in memory.** A unit may store secrets, and call a function with a
  pointer to them. The pointer is public, so this is accepted. SHA-3 with
  checkpoints shows it: if the function that records a hash is inlined, the
  unit stores the hash in the stack frame and calls the one that prints it,
  and it passes with `keep:with-calls`, without `release`.
- **Memory whose latency depends on data**, or on what else uses it, such as
  a cache or DRAM that others share. `ct_wrapper` assumes equal timing. The
  addresses are the same in both runs, so a memory whose latency depends on
  the addresses and times of all accesses is fine if the other accesses are
  the same too.
- **Registers on the port.** Software that can access the unit's bus window
  can read `ret`, `pc` and the registers of `kd_port`, with what a call has
  left in them. With `-fhw-erase`, which the check turns on, the last cycle of a call writes 0 to all
  registers of the function, and only `ret` is left (`nothing_left`); the
  verdict then says so (`erase_ok`). During a call, and for `ret`, access has
  to be restricted, by the MMU or on the bus.
- **Physical observation**: power, electromagnetic emission, temperature,
  glitches within a clock cycle, and faults.
- **Below the netlist**: the Verilog printer, synthesis, and place and route
  are trusted, as they are for correctness. The board's wrapper is proved as
  a state machine (`UrsaAdapterFsm.v`, `UrsaOneAnswer.v`), and its netlist is that machine (`UrsaWrapperNet.v`).
  The timing theorems are about the machine, not carried over to the board of netlists (`UrsaBoardNet.v`).
- **Values.** It is no statement that the result, or the data of loads and
  stores, does not reveal the secret.
- **The public inputs.** The time may depend on them in any way.

## Related work

Checkers for hardware, Knox and Parfait are compared in
[related-work.md](related-work.md).

**Proving that the compiler preserves it.** Ordinary simulations do not carry
properties of two runs, but CT-simulations do
([Barthe, Grégoire, Laporte, CSF 2018](https://members.loria.fr/VLaporte/files/CSF2018_ConstantTimePreservation.pdf)).
They relate two source and two target runs: equal leakage of the source steps
gives equal leakage, and an equal number of steps, in the target. The source
must be safe and deterministic.
[CompCert-CT](https://doi.org/10.1145/3371075) (POPL 2020) does this in Coq for
a modified CompCert, down to branches and addresses in assembly.

This could work from RTL to our circuits; we have not tried.
- *It would give* a contract: C without secret branches and addresses becomes
  a constant-time unit, whatever the flags. The CPU's code would be covered
  down to assembly.
- *It fits*: a source step may take no target step (chaining) or many. The
  CSF paper treats loop peeling, and reordering by an untrusted pass with a
  proved checker, so our scheduling oracle is no obstacle in principle.
- *It needs* a leakage semantics for RTL and each pass, memory whose answers
  are not deterministic ([Conoly et al., PLDI 2025](https://arxiv.org/abs/2504.15550)
  allow that in a compiler to RISC-V), and CompCertOC's passes redone. To accept secret
  branches that become multiplexers (`gf.c`), the source model must say which
  do. That depends on flags and on what fits in a cycle.

We check the result instead. The check needs no safe source, accepts such
branches, and covers all passes at once. Parfait too uses the standard
CompCert and checks the circuit. What is lost: the contract. A good source
can be refused, the verdict can change with flags or versions, and the error
is about a state of the circuit, not a line of C.

**Constant-time software on a CPU** is the alternative to a unit. It needs a
promise about the CPU.
- *Contracts* ([Guarnieri et al., S&P 2021](https://arxiv.org/abs/2006.03841)):
  runs with equal contract traces look the same to an attacker who sees
  caches, predictors and the reorder buffer. Proved for a model of a
  processor. [LeaVe](https://arxiv.org/abs/2305.06979) checks contracts on
  RISC-V cores in Verilog; Granite proves one in Rocq.
- *Modes*: [Intel's DOITM](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html)
  makes the latency of listed instructions independent of their data.
  Addresses still show, speculation needs its own care, and data-dependent
  prefetching "might" go off. Arm's
  DIT is similar, for loaded and stored data and some instructions (from
  secondary sources). These are vendors' promises, not proofs.
