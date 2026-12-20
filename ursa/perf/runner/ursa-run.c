/* ursa-run: run a program N times and time each run.  The same runner
   is used on every target (the local simulator, a board over ssh), so
   all measurements are taken the same way.

   usage: ursa-run [-n N] [-C DIR] [-p PREFIX] [-m CMD] -- PROGRAM ARGS...

   Run i (0 <= i < N) executes PROGRAM in DIR with
     stdout  -> PREFIX.<i>.out
     stderr  -> PREFIX.<i>.err
     URSA_STATS=PREFIX.<i>.stats.json   (the hardware units' counters)
   and prints one JSON line on stdout:
     {"rep": i, "rc": EXIT, "signal": SIG, "ns": WALL, "utime_ns": U,
      "stime_ns": S, "maxrss_kb": K}
   WALL is CLOCK_MONOTONIC_RAW from fork to wait4.  With -m CMD, CMD is
   run through sh before and after each run with argument "start <i>" or
   "stop <i>": a hook for an external power meter or a GPIO marker. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long long now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC_RAW, &t);
  return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}

static void hook(const char *cmd, const char *what, int i) {
  if (!cmd) return;
  char buf[4096];
  snprintf(buf, sizeof buf, "%s %s %d", cmd, what, i);
  if (system(buf) != 0) fprintf(stderr, "ursa-run: hook failed: %s\n", buf);
}

int main(int argc, char **argv) {
  int n = 1, opt;
  const char *dir = NULL, *prefix = "run", *meter = NULL;
  while ((opt = getopt(argc, argv, "n:C:p:m:")) != -1) {
    switch (opt) {
    case 'n': n = atoi(optarg); break;
    case 'C': dir = optarg; break;
    case 'p': prefix = optarg; break;
    case 'm': meter = optarg; break;
    default: fprintf(stderr, "usage: ursa-run [-n N] [-C DIR] [-p PREFIX] [-m CMD] -- PROGRAM ARGS...\n"); return 2;
    }
  }
  if (optind >= argc) { fprintf(stderr, "ursa-run: no program\n"); return 2; }
  char **prog = argv + optind;
  for (int i = 0; i < n; i++) {
    char out[4096], err[4096], stats[4096];
    snprintf(out, sizeof out, "%s.%d.out", prefix, i);
    snprintf(err, sizeof err, "%s.%d.err", prefix, i);
    snprintf(stats, sizeof stats, "%s.%d.stats.json", prefix, i);
    unlink(stats);
    hook(meter, "start", i);
    long long t0 = now_ns();
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (pid == 0) {
      int fo = open(out, O_WRONLY | O_CREAT | O_TRUNC, 0644);
      int fe = open(err, O_WRONLY | O_CREAT | O_TRUNC, 0644);
      if (fo < 0 || fe < 0) { perror("open"); _exit(126); }
      dup2(fo, 1); dup2(fe, 2);
      setenv("URSA_STATS", stats, 1);
      if (dir && chdir(dir) != 0) { perror("chdir"); _exit(126); }
      execv(prog[0], prog);
      perror("execv");
      _exit(127);
    }
    int status;
    struct rusage ru;
    if (wait4(pid, &status, 0, &ru) < 0) { perror("wait4"); return 2; }
    long long t1 = now_ns();
    hook(meter, "stop", i);
    printf("{\"rep\": %d, \"rc\": %d, \"signal\": %d, \"ns\": %lld, \"utime_ns\": %lld, "
           "\"stime_ns\": %lld, \"maxrss_kb\": %ld}\n",
           i, WIFEXITED(status) ? WEXITSTATUS(status) : -1,
           WIFSIGNALED(status) ? WTERMSIG(status) : 0, t1 - t0,
           (long long)ru.ru_utime.tv_sec * 1000000000LL + ru.ru_utime.tv_usec * 1000LL,
           (long long)ru.ru_stime.tv_sec * 1000000000LL + ru.ru_stime.tv_usec * 1000LL,
           ru.ru_maxrss);
    fflush(stdout);
  }
  return 0;
}
