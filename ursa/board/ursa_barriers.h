/* Ursa Major: the order of the CPU's memory accesses around a unit's run.

   The theorem about a processor (ursa/theories-oc/UrsaProcessor.v) assumes
   that the memory behind the unit's port is what the CPU sees when the CPU is
   at a register of a unit ([synced]), and that the CPU sees that memory when
   it has read one ([pr_answer]).  A real CPU can reorder, so a board needs
   barriers:

   URSA_BEFORE_COMMAND  before each write to a unit.  What the CPU loaded and
     stored before is done when the unit begins.  Loads count too: the unit may
     write a place that the CPU has just read.  Linux' writel() orders only the
     stores, and is not enough.  Only the write of START or RESUME needs it; the
     theorem's rule is for all.
   URSA_BEFORE_READ  before each read.  What the CPU has stored since the last
     write to the unit is not the unit's, like the frame of the function
     that reads.  But the theorem's rule is about the whole memory.
   URSA_AFTER_STATUS  after the read of the status.  What the CPU loads and
     stores next comes after what the unit did.

   tests/litmus.py checks the first and the last against the CPUs' memory models with herd7, and
   that nothing weaker does.  It reads the instructions from this file: one
   per macro and line.

   The registers have to be mapped as device memory (nGnRE or stricter; on
   RISC-V as I/O), and the unit's memory port has to be coherent with the
   CPU's caches. */
#ifndef _URSA_BARRIERS_H
#define _URSA_BARRIERS_H
#if defined(__aarch64__)
#define URSA_BEFORE_COMMAND "dmb osh"
#define URSA_BEFORE_READ "dmb osh"
#define URSA_AFTER_STATUS "dmb oshld"
#elif defined(__riscv)
#define URSA_BEFORE_COMMAND "fence rw,o"
#define URSA_BEFORE_READ "fence rw,i"
#define URSA_AFTER_STATUS "fence i,rw"
#elif defined(__x86_64__)
/* writes to uncached memory are not reordered with others: the compiler only.
   A read could pass a store that is still in the store buffer. */
#define URSA_BEFORE_COMMAND ""
#define URSA_BEFORE_READ "mfence"
#define URSA_AFTER_STATUS ""
#else
#error "ursa_barriers.h: which barriers does this CPU need?"
#endif
#endif
