/* Ursa Major: the order of the CPU's memory accesses around a unit's run.

   The theorems have a sequential memory (docs/correctness.md, section 6).  A
   real CPU can reorder, so a board needs two barriers:

   URSA_BEFORE_COMMAND  before the write of START or RESUME.  What the CPU
     loaded and stored before is done when the unit begins.  Loads count too:
     the unit may write a place that the CPU has just read.  Linux' writel()
     orders only the stores, and is not enough.
   URSA_AFTER_STATUS  after the read of the status.  What the CPU loads and
     stores next comes after what the unit did.

   tests/litmus.py checks both against the CPUs' memory models with herd7, and
   that nothing weaker does.  It reads the instructions from this file: one
   per macro and line.

   The registers have to be mapped as device memory (nGnRE or stricter; on
   RISC-V as I/O), and the unit's memory port has to be coherent with the
   CPU's caches. */
#ifndef _URSA_BARRIERS_H
#define _URSA_BARRIERS_H
#if defined(__aarch64__)
#define URSA_BEFORE_COMMAND "dmb osh"
#define URSA_AFTER_STATUS "dmb oshld"
#elif defined(__riscv)
#define URSA_BEFORE_COMMAND "fence rw,o"
#define URSA_AFTER_STATUS "fence i,rw"
#elif defined(__x86_64__)
/* accesses to uncached memory are not reordered with others: the compiler only */
#define URSA_BEFORE_COMMAND ""
#define URSA_AFTER_STATUS ""
#else
#error "ursa_barriers.h: which barriers does this CPU need?"
#endif
#endif
