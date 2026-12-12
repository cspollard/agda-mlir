// Minimal C runtime for agda-mlir generated programs.
// Declared in MLIR as `func.func private @rt_*`; handles are !llvm.ptr.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <ctype.h>

void rt_puts(const char *s) { fputs(s, stdout); }
void rt_eputs(const char *s) { fputs(s, stderr); }

void rt_print_f32(float x) { printf("%.9g\n", (double)x); }
void rt_print_f64(double x) { printf("%.17g\n", x); }
void rt_print_i64(int64_t x) { printf("%lld\n", (long long)x); }

void *rt_stdout(void) { return stdout; }
void *rt_stderr(void) { return stderr; }
void *rt_open(const char *path, const char *mode) {
  FILE *f = fopen(path, mode);
  if (!f) { perror(path); exit(1); }
  return f;
}
void rt_fputs(void *h, const char *s) { fputs(s, (FILE *)h); }
int32_t rt_close(void *h) { return fclose((FILE *)h); }

// Scalars without a newline (Codegen.Prog: print).
void rt_fprint_i64(void *h, int64_t x) { fprintf((FILE *)h, "%lld", (long long)x); }
void rt_fprint_f32(void *h, float x) { fprintf((FILE *)h, "%.9g", (double)x); }
void rt_fprint_f64(void *h, double x) { fprintf((FILE *)h, "%.17g", x); }

#include <time.h>
// Monotonic wall-clock seconds (benchmarks).
double rt_clock(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

// Tensor elements (Codegen.Prog: readT): numbers separated by commas
// or whitespace.  A missing or malformed number is fatal.
static void rt_skip_sep(FILE *f) {
  int c;
  while ((c = getc(f)) != EOF && (c == ',' || isspace(c))) {}
  if (c != EOF) ungetc(c, f);
}
static void rt_read_failed(void) {
  fputs("rt: expected a number\n", stderr);
  exit(1);
}
int64_t rt_fread_i64(void *h) {
  long long x;
  rt_skip_sep((FILE *)h);
  if (fscanf((FILE *)h, "%lld", &x) != 1) rt_read_failed();
  return (int64_t)x;
}
float rt_fread_f32(void *h) {
  float x;
  rt_skip_sep((FILE *)h);
  if (fscanf((FILE *)h, "%f", &x) != 1) rt_read_failed();
  return x;
}
double rt_fread_f64(void *h) {
  double x;
  rt_skip_sep((FILE *)h);
  if (fscanf((FILE *)h, "%lf", &x) != 1) rt_read_failed();
  return x;
}
