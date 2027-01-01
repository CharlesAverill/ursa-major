/* Does a circuit touch a saved register?  (docs/isa-check.md)

   ursa_processor_real and riscv_runs are about runs in which no circuit reads
   or writes a stack slot where the compiled software has put a return address,
   a saved register or the link to the caller's frame.  That is not proved.
   This header tests it: with URSA_WATCH=<this file> ursa-hwgen includes it in
   the simulator, and each access of a circuit to memory is compared with all
   such slots of the functions that are active on the CPU.  x86-64 only.

   The layout of the frames is read from the program itself, with objdump.
   A function of CompCert begins with
       sub $N,%rsp; lea N+8(%rsp),%rax; mov %rax,L(%rsp); mov %rbx,K(%rsp); ...
   so the return address is at N, the link at L, and the saved registers are in
   the moves that follow.  The link has to have the value that the frame's size
   says; else the walk is wrong, and the program stops.

   A walk that does not get to main (a call back from the C library) counts as partial.

   URSA_WATCH_LOG=FILE: one line is added at the end of each run.  A hit is
   also printed on stderr, and the exit status is 86. */
#include <algorithm>
#include <string>
#include <vector>
#include <unistd.h>
#if !defined(__x86_64__)
#error "saved.h: x86-64 only"
#endif
extern "C" char __executable_start[];

struct ursa_watch_t {
  struct fun { std::uint64_t from, to; long size; std::vector<long> slots; long link; bool main; };
  struct slot { std::uint64_t at, pc; };
  std::vector<fun> funs; std::vector<slot> slots;      // both sorted
  std::uint64_t sp = 0, pc = 0, lo = 0, hi = 0; bool fresh = false;
  unsigned long long accesses = 0, on_stack = 0, walks = 0, frames = 0, saved = 0, partial = 0, hits = 0;

  [[noreturn]] static void stop(const char* s) { std::fprintf(stderr, "[saved.h] %s\n", s); std::_Exit(87); }

  ursa_watch_t() {
    char exe[4096]; FILE* l = popen(("readlink -f /proc/" + std::to_string((long) getpid()) + "/exe").c_str(), "r");
    if (!l || !std::fgets(exe, sizeof exe, l)) stop("no name of the program");
    pclose(l); exe[std::strcspn(exe, "\n")] = 0;
    FILE* f = popen(("objdump -d --no-show-raw-insn '" + std::string(exe) + "'").c_str(), "r");
    if (!f) stop("no objdump");
    char b[4096]; std::uint64_t base = 0; fun g{}; int step = 0; bool pie = false;
    // in a PIE the addresses of the file begin at 0
    auto done = [&] { if (step >= 3) funs.push_back(g); step = 0; };
    while (std::fgets(b, sizeof b, f)) {
      unsigned long long a; char c; long n, k; char r[16];
      if (std::sscanf(b, "%llx <%*[^>]>%c", &a, &c) == 2 && c == ':') { done(); g = fun{}; g.from = a; g.main = std::strstr(b, " <main>:") != nullptr; step = 0; continue; }
      if (std::sscanf(b, " %llx:", &a) != 1) continue;
      g.to = a + 15; if (!pie && a < 0x400000) pie = true;
      const char* i = std::strchr(b, ':') + 1; while (*i == ' ' || *i == '\t') i++;
      if (step == 0) step = std::sscanf(i, "sub $0x%lx,%%rsp", &n) == 1 ? (g.size = n, 1) : -1;
      else if (step == 1) step = std::sscanf(i, "lea 0x%lx(%%rsp),%%rax", &k) == 1 && k == g.size + 8 ? 2 : -1;
      else if (step == 2) {
        k = 0; step = std::sscanf(i, "mov %%rax,0x%lx(%%rsp)", &k) == 1 || !std::strncmp(i, "mov    %rax,(%rsp)", 18) || !std::strncmp(i, "mov %rax,(%rsp)", 15) ? 3 : -1;
        g.link = k; g.slots = {g.size, k};
      } else if (step == 3) {
        k = 0; int m = std::sscanf(i, "mov %%%15[a-z0-9],0x%lx(%%rsp)", r, &k); std::string s = m >= 1 ? r : "";
        if ((s == "rbx" || s == "rbp" || s == "r12" || s == "r13" || s == "r14" || s == "r15") && (m == 2 || std::strstr(i, ",(%rsp)"))) g.slots.push_back(k);
        else step = 4;
      }
    }
    done(); pclose(f);
    if (pie) base = (std::uint64_t) __executable_start;
    for (auto& x : funs) { x.from += base; x.to += base; }
    std::sort(funs.begin(), funs.end(), [](const fun& x, const fun& y) { return x.from < y.from; });
    if (funs.empty()) stop("no function of CompCert in the program");
  }
  void walk() {
    fresh = true; slots.clear(); walks++; std::uint64_t s = sp, p = pc; lo = sp; bool whole = false;
    for (;;) {
      auto it = std::upper_bound(funs.begin(), funs.end(), p, [](std::uint64_t x, const fun& y) { return x < y.from; });
      if (it == funs.begin() || p > (--it)->to) break;       // the C library, or g++'s code
      auto at = [&](long k) { std::uint64_t v; std::memcpy(&v, (const void*)(s + k), 8); return v; };
      if (at(it->link) != s + it->size + 8) stop("the link of a frame is not the caller's stack pointer");
      for (long k : it->slots) slots.push_back({s + k, it->from});
      frames++; p = at(it->size); s += it->size + 8; whole = it->main;
    }
    hi = s; if (!whole) partial++;
    std::sort(slots.begin(), slots.end(), [](const slot& x, const slot& y) { return x.at < y.at; }); saved += slots.size();
  }
  void touch(std::uint64_t a, std::uint64_t n, bool w, const char* who) {
    accesses++; if (!fresh) walk();
    if (a + n <= lo || a >= hi) return;
    on_stack++;
    auto it = std::upper_bound(slots.begin(), slots.end(), a, [](std::uint64_t x, const slot& y) { return x < y.at + 8; });
    if (it != slots.end() && it->at < a + n) {
      if (!hits++) std::fprintf(stderr, "[saved.h] %s %s %llu byte(s) at 0x%llx, a saved register of the function at 0x%llx\n", who, w ? "writes" : "reads",
                                (unsigned long long) n, (unsigned long long) a, (unsigned long long) it->pc);
    }
  }
  void end() {
    const char* f = std::getenv("URSA_WATCH_LOG");
    if (f && *f) if (FILE* o = std::fopen(f, "a")) {
      std::fprintf(o, "accesses %llu stack %llu walks %llu frames %llu slots %llu partial %llu hits %llu\n", accesses, on_stack, walks, frames, saved, partial, hits); std::fclose(o); }
    if (hits) { std::fflush(nullptr); std::_Exit(86); }
  }
};
inline ursa_watch_t& ursa_watch() {
  static ursa_watch_t* w = [] { auto* x = new ursa_watch_t; std::atexit([] { ursa_watch().end(); }); return x; }();
  return *w;
}
/* at each access of the CPU to a unit: the caller's stack pointer and where it goes on */
#define URSA_ENTER do { auto& w_ = ursa_watch(); w_.sp = (std::uint64_t) __builtin_frame_address(0) + 16; w_.pc = (std::uint64_t) __builtin_return_address(0); w_.fresh = false; } while (0);
#define URSA_TOUCH(a, n, w, who) ursa_watch().touch(a, n, w, who);
