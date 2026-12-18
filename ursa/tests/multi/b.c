#include <stdio.h>
#include "../../include/ursa.h"
static HARDWARE int helper(int x) { return x ^ 0x55; }
HARDWARE int b_entry(int x) { printf("b_entry(%d)\n", x); return helper(x) - x; }
