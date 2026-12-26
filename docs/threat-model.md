# Threat model

For a program with a secret-processing function in a unit, compiled with
`-fhw-fast -fhw-constant-time=FUNC:public=...` and accepted as **constant
time** (the unit never stops for the CPU). This turns on `-fhw-erase`. A unit that is only accepted with
`with-calls` has weaker guarantees: see [constant-time.md](constant-time.md).

**Assets.** The secret parameters, everything in memory that the unit reads,
what it computes from them, and what a call leaves in the unit. Not assets:
the public parameters, addresses, how long a call takes, and which unit is
called when.

**Trusted.** The operating system and its page tables, the CPU, the memory,
the bus, synthesis, and what [correctness.md](correctness.md) §6 lists.

## Attackers

| attacker | proved | prevented by configuration | not covered |
|---|---|---|---|
| **Software next to the victim** that measures time, shares caches and memory, or sees contention on the memory bus | What the unit does on the bus, and when, and when the CPU gets its answers, is the same for all secrets, in the same system in which the program is correct (`ursa_board_ct`): from START to DONE, whatever ran before. It is assumed that the bus answers with the same timing, and that the CPU asks for the status in the same cycles | | The CPU's code before START and after DONE. A bus or cache whose timing depends on data |
| **Software that can access the unit's window** | After a call, every register that can be read is the same for all secrets, but for `ret` (`ursa_board_erase`, with `-fhw-erase`) | Only the owner has the window mapped (MMU). It is on pages of its own | Such software *during* a call: it can read the registers on the port, change them, stop the CPU's protocol, or start the unit on addresses of its choice. `ret`, until the next call returns |
| **Other bus masters** (DMA, other units) | The program next to its own units only | An IOMMU, or no such master, for the victim's memory and for the window | A master that reads the victim's memory, or writes to it: then correctness is lost too. The unit's own accesses are at the CPU's addresses, so it needs the victim's mappings |
| **Physical** | | | Power, electromagnetic emission, probing, faults, cold boot. Erased registers help against a later read-out, but the wrapper keeps the last word that it stored, and memory keeps everything |
| **A hostile operating system** | | | It can map the window, and read the memory |

## One owner

The theorems have one program, which is the only one to use its units. So:

- **One process has a unit at a time.** Nothing in the hardware checks this.
  If two processes have the window mapped, neither correctness nor secrecy
  is claimed.
- **To give a unit to another process**, wait until no call is in progress,
  and take care of `ret`: call the unit once more with inputs that are not
  secret, or reset it. Without `-fhw-erase` a reset is needed.
- A process that is preempted in a call leaves its secrets in the unit. The
  window has to stay its own.

**Why the registers are erased, and not hidden.** A port that gives 0 for a
register unless the unit has stopped for the CPU would stop software that
only reads. Software with the window can also write: it sets `pc` to a state
of its choice and resumes the unit, which then loads, stores or returns what
the last call has left. After erasing there is nothing left but `ret`. For a
unit that never stops for the CPU, `pc` is the same for all secrets.

`ret` is the function's result, which its caller gets in any case. A function
that writes its result to memory and returns `void` leaves 0 there.

## The CPU waits

A read of the status is held by the wrapper until the unit stops or stores,
or for 4096 clock cycles of the unit; the loads of the cycle that has begun
are finished first. Then the CPU gets BUSY, and the stub reads again.

- **Interrupts.** Most cores can't take one while such a load is
  outstanding. So a unit can add up to 4096 of its clock cycles, and the
  time of a few memory accesses, to the interrupt latency (41 µs at
  100 MHz). If that is too much, `hold` in `ursa/hwgen/board.ml` has to be
  smaller. The theorems hold for any value below 2^16. With `ursa-hwgen -poll` a read takes at most
  32 cycles, but the constant-time theorem is not about that wrapper ([polling.md](polling.md)).
- **An interrupt between two reads** stops the unit, which only runs under a
  read. The total time then depends on the interrupts, and not on secrets.
- **Observers.** Others see that the core is stalled, for how long, and the
  unit's traffic. That is what the theorem is about: the number of these
  reads and their clock cycles do not depend on secrets. They do depend on
  the public parameters.
- A memory that never answers stalls the core for good. This is a denial of
  service by the memory, and not covered.
