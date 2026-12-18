#include <stdio.h>
#include <stdint.h>

// runs in hardware, receives input and returns answers over MMIO
__attribute((hardware))
uint32_t is_even_and_print_hello(uint32_t x) {
    printf("Hello, %d!\n", x);
    return x % 2 == 0;
}

// runs in software, receives answers over MMIO
int main(int argc, char* argv[]) {
    printf("Hello, World!\n");
    uint32_t r = is_even_and_print_hello(argc);
    printf("is_even(%d) = %u\n", argc, r);
    return 0;
}
