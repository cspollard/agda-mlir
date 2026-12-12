// Minimal C runtime for agda-mlir generated programs.
// Declared in MLIR as `func.func private @rt_*`; handles are !llvm.ptr.
#include <stdint.h>
#include <stdio.h>

void rt_puts(const char *s) { fputs(s, stdout); }
void rt_eputs(const char *s) { fputs(s, stderr); }

void rt_print_f32(float x) { printf("%.9g\n", (double)x); }
void rt_print_f64(double x) { printf("%.17g\n", x); }
void rt_print_i64(int64_t x) { printf("%lld\n", (long long)x); }

void *rt_stdout(void) { return stdout; }
void *rt_stderr(void) { return stderr; }
void *rt_open(const char *path, const char *mode) { return fopen(path, mode); }
void rt_fputs(void *h, const char *s) { fputs(s, (FILE *)h); }
int32_t rt_close(void *h) { return fclose((FILE *)h); }

#include <time.h>
// Monotonic wall-clock seconds (benchmarks).
double rt_clock(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}
