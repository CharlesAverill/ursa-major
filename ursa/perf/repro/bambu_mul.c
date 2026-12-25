/* Bambu 2026.11 makes a wrong circuit of `top` with -m64 (found with
   setup_bodies of compcert/nbody, docs/evaluation.md section 9): two
   multiplications of doubles by different constants. The exponents of the
   results are 1024 too small. Right without -m64, but then pointers have 32
   bits; wrong with it at -O0, -O2 and -O3, and with --disable-bitvalue-ipa.
   Right if there is only one constant, or if the factors are variables.

     bambu bambu_mul.c --top-fname=top -m64 --generate-tb=bambu_mul_tb.c \
       --tb-param-size=b:16 --simulate --simulator=VERILATOR

   C:     0x1.6d3d70a3d70a4p+7 0x1.3bd2f1a9fbe77p+3
   Bambu: 0x1.6d3d70a3d70a4p-1017 0x1.3bd2f1a9fbe77p-1021
   Bambu's own testbench reports the difference. (To see the values, add
   --tb-memory-mapping=SHARED.) */
void top(double *b)
{
  b[0] *= 365.24;
  b[1] *= 39.478;
}
