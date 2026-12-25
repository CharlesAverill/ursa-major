// The shifts, sign extensions and signed comparisons of Koika's C++ simulator
// (cuttlesim.hpp) against Koika's semantics (Primitives.v), one bit at a time:
// also shifts by the width or more, which C++ leaves undefined on its own
// integers, and widths that are not those of C++'s integers.
// More than 64 bits only where Boost is installed, as in the simulator itself.
#if __has_include(<boost/multiprecision/cpp_int.hpp>)
#define NEEDS_BOOST_MULTIPRECISION
#endif
#include "cuttlesim.hpp"
#include <algorithm>
#include <cstdio>
#include <random>

using namespace prims;

static std::mt19937_64 rng(1);
static int bad = 0;
static long tests = 0;

template <bitwidth sz, bitwidth ssz> void check() {
  for (int round = 0; round < 40; round++) {
    bool in[sz];
    bits<sz> x{0};
    for (unsigned i = 0; i < sz; i++) {
      in[i] = round == 0 || (round > 1 && (rng() & 1));
      if (in[i]) x = x | (bits<sz>{1} << size_t{i});
    }
    unsigned long max = ssz >= 9 ? 300 : (1ul << ssz) - 1;
    for (unsigned long s = 0; s <= max; s++) {
      bits<ssz> sh{static_cast<bits_t<ssz>>(s)};
      bits<sz> l = x << sh, r = x >> sh, a = asr(x, sh);
      bits<sz> l2 = x << size_t{s}, r2 = x >> size_t{s};
      for (unsigned i = 0; i < sz; i++) {
        bool el = i >= s && in[i - s];
        bool er = i + s < sz && in[i + s];
        bool ea = i + s < sz ? in[i + s] : in[sz - 1];
        auto bit = [i](bits<sz> v) { return ((v >> size_t{i}).v & 1) != 0; };
        tests++;
        if (bit(l) != el || bit(l2) != el || bit(r) != er || bit(r2) != er ||
            bit(a) != ea) {
          if (bad++ < 5) printf("width %u, shift by %lu, bit %u: wrong\n", (unsigned)sz, s, i);
        }
      }
    }
  }
}

template <bitwidth sz, bitwidth w> void sign() {
  for (int round = 0; round < 2000; round++) {
    bool a[sz], b[sz];
    bits<sz> x{0}, y{0};
    for (unsigned i = 0; i < sz; i++) {
      a[i] = rng() & 1;
      b[i] = round % 3 ? rng() & 1 : a[i];
      if (a[i]) x = x | (bits<sz>{1} << size_t{i});
      if (b[i]) y = y | (bits<sz>{1} << size_t{i});
    }
    int c = 0;  // the sign of x - y
    for (unsigned i = 0; i < sz; i++)
      if (a[i] != b[i]) c = (a[i] != (i == sz - 1)) ? 1 : -1;
    tests += 4;
    bool ok = slt(x, y).v == (c < 0) && sle(x, y).v == (c <= 0) &&
              sgt(x, y).v == (c > 0) && sge(x, y).v == (c >= 0);
    auto e = sext<w>(x);
    for (unsigned i = 0; i < std::max(sz, w); i++, tests++)
      ok = ok && ((e >> size_t{i}).v & 1) == a[std::min<unsigned>(i, sz - 1)];
    if (!ok && bad++ < 5) printf("width %u to %u: signs wrong\n", (unsigned)sz, (unsigned)w);
  }
}

template <bitwidth sz> void widths() {
  sign<sz, 8>(); sign<sz, 13>(); sign<sz, 32>(); sign<sz, 64>();
#ifdef NEEDS_BOOST_MULTIPRECISION
  sign<sz, 128>();
#endif
  check<sz, 3>(); check<sz, 7>(); check<sz, 64>(); }

int main() {
  widths<1>(); widths<5>(); widths<8>(); widths<13>(); widths<32>();
  widths<33>(); widths<64>();
#ifdef NEEDS_BOOST_MULTIPRECISION
  widths<65>(); widths<100>(); widths<128>();
#endif
  printf("%ld checks, %d wrong\n", tests, bad);
  return bad != 0;
}
