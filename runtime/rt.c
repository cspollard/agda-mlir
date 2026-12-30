// Minimal C runtime for agda-mlir generated programs.
// Declared in MLIR as `func.func private @rt_*`; handles are !llvm.ptr.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <ctype.h>
#include <string.h>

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
static void rt_reader_drop(FILE *f);
int32_t rt_close(void *h) { rt_reader_drop((FILE *)h); return fclose((FILE *)h); }

// Scalars without a newline (Codegen.Prog: print).
void rt_fprint_i64(void *h, int64_t x) { fprintf((FILE *)h, "%lld", (long long)x); }
void rt_fprint_f32(void *h, float x) { fprintf((FILE *)h, "%.9g", (double)x); }
void rt_fprint_f64(void *h, double x) { fprintf((FILE *)h, "%.17g", x); }

// Raw binary tensor element I/O (host endian, exact bit-for-bit).
static void rt_bin_failed(void) {
  fputs("rt: binary I/O error\n", stderr);
  exit(1);
}
void rt_fwrite_bin_i64(void *h, int64_t x) { if (fwrite(&x, sizeof(x), 1, (FILE *)h) != 1) rt_bin_failed(); }
void rt_fwrite_bin_f32(void *h, float x)   { if (fwrite(&x, sizeof(x), 1, (FILE *)h) != 1) rt_bin_failed(); }
void rt_fwrite_bin_f64(void *h, double x)  { if (fwrite(&x, sizeof(x), 1, (FILE *)h) != 1) rt_bin_failed(); }
int64_t rt_fread_bin_i64(void *h) { int64_t x; if (fread(&x, sizeof(x), 1, (FILE *)h) != 1) rt_bin_failed(); return x; }
float   rt_fread_bin_f32(void *h) { float   x; if (fread(&x, sizeof(x), 1, (FILE *)h) != 1) rt_bin_failed(); return x; }
double  rt_fread_bin_f64(void *h) { double  x; if (fread(&x, sizeof(x), 1, (FILE *)h) != 1) rt_bin_failed(); return x; }

#include <time.h>
// Monotonic wall-clock seconds (benchmarks).
double rt_clock(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

// Tensor elements (Codegen.Prog: readT): numbers separated by commas
// or whitespace.  A missing or malformed number is fatal.
//
// Each token is copied into a small buffer and parsed by a fast path
// that is exactly as accurate as strtof/strtod (Clinger: a mantissa
// below 2^53 and a power of ten up to 10^22 are both exact doubles, so
// one IEEE multiplication or division is correctly rounded); anything
// else (long mantissas, huge exponents, inf, nan, hex, and the rare
// double rounding to f32) goes to strtof/strtod.  This is ~20x faster
// than fscanf, which dominated the MNIST training run.
static void rt_read_failed(void) {
  fputs("rt: expected a number\n", stderr);
  exit(1);
}
// Per-handle read buffers (reads only go through the functions below),
// so a token is scanned in memory instead of character by character
// through stdio.  Entries are created on the first read of a handle and
// dropped by rt_close.
#define RT_BUF (1 << 18)
#define RT_MAXTOK 128
typedef struct { FILE *f; char *buf; size_t pos, end; int eof; } rt_reader;
static rt_reader rt_readers[16];
static rt_reader *rt_last;
static rt_reader *rt_reader_of(FILE *f) {
  if (rt_last && rt_last->f == f) return rt_last;
  rt_reader *free_slot = NULL;
  for (int i = 0; i < 16; i++) {
    if (rt_readers[i].f == f) return rt_last = &rt_readers[i];
    if (!rt_readers[i].f && !free_slot) free_slot = &rt_readers[i];
  }
  if (!free_slot) { fputs("rt: too many files open for reading\n", stderr); exit(1); }
  free_slot->f = f;
  free_slot->buf = malloc(RT_BUF + 1);
  free_slot->pos = free_slot->end = 0;
  free_slot->eof = 0;
  return rt_last = free_slot;
}
static void rt_reader_drop(FILE *f) {
  for (int i = 0; i < 16; i++)
    if (rt_readers[i].f == f) { free(rt_readers[i].buf); rt_readers[i].f = NULL; if (rt_last == &rt_readers[i]) rt_last = NULL; }
}
// Make at least RT_MAXTOK bytes available (fewer at end of file); the
// buffer is NUL-terminated at `end`.
static void rt_refill(rt_reader *r) {
  size_t left = r->end - r->pos;
  memmove(r->buf, r->buf + r->pos, left);
  r->pos = 0;
  r->end = left;
  while (!r->eof && r->end < RT_BUF) {
    size_t n = fread(r->buf + r->end, 1, RT_BUF - r->end, r->f);
    if (n == 0) r->eof = 1;
    r->end += n;
  }
  r->buf[r->end] = 0;
}
// Separators: comma and C whitespace (and the NUL that ends the buffer).
static const unsigned char rt_sep[256] = {[0] = 1, ['\t'] = 1, ['\n'] = 1, ['\v'] = 1, ['\f'] = 1, ['\r'] = 1, [' '] = 1, [','] = 1};
static inline int rt_is_sep(char c) { return rt_sep[(unsigned char)c]; }
// Fast path for the commonest token, a short unsigned integer (pixels,
// one-hot labels): up to 7 digits, followed by a separator.  Returns 1
// and consumes it, or 0 and consumes nothing.
static inline int rt_small_uint(FILE *f, unsigned *out) {
  rt_reader *r = rt_reader_of(f);
  if (r->end - r->pos < RT_MAXTOK) return 0;
  const unsigned char *s = (const unsigned char *)r->buf + r->pos, *s0 = s;
  while (s - s0 < 16 && rt_sep[*s] && *s) s++;
  unsigned m = 0, d;
  const unsigned char *b = s;
  while ((d = (unsigned)*s - '0') < 10 && s - b < 8) { m = m * 10 + d; s++; }
  if (s == b || s - b > 7 || !rt_sep[*s] || (*s == 0)) return 0;
  r->pos = (size_t)((const char *)s - r->buf);
  *out = m;
  return 1;
}
// The next token of the handle, NUL-terminated in place (the byte after
// it is restored by rt_untoken); fatal if there is none.
static char *rt_token(FILE *f, rt_reader **rp, char *saved) {
  rt_reader *r = rt_reader_of(f);
  *rp = r;
  if (r->end - r->pos < RT_MAXTOK && !r->eof) rt_refill(r);
  char *s = r->buf + r->pos, *e = r->buf + r->end;
  while (s < e && rt_is_sep(*s)) s++;
  if (e - s < RT_MAXTOK && !r->eof) { r->pos = (size_t)(s - r->buf); rt_refill(r); s = r->buf + r->pos; e = r->buf + r->end; }
  char *q = s;
  while (q < e && !rt_is_sep(*q)) q++;
  if (q == s || q - s >= RT_MAXTOK) rt_read_failed();
  *saved = *q;
  *q = 0;
  r->pos = (size_t)(q - r->buf);
  return s;
}
static inline void rt_untoken(rt_reader *r, char saved) { r->buf[r->pos] = saved; }
static const double rt_pow10[] = {1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
                                  1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22};
// Fast path: [+-]digits[.digits][(e|E)[+-]digits] with a mantissa below
// 2^53 and a decimal exponent within +-22.  Returns 1 and sets *out.
static int rt_fast_double(const char *s, double *out) {
  int neg = 0;
  if (*s == '-' || *s == '+') neg = *s++ == '-';
  uint64_t m = 0;
  int nd = 0, frac = 0, any = 0;
  for (; *s >= '0' && *s <= '9'; s++, any = 1) {
    if (nd < 19) m = m * 10 + (uint64_t)(*s - '0');
    nd += m != 0 || nd > 0;
  }
  if (*s == '.') {
    for (s++; *s >= '0' && *s <= '9'; s++, any = 1, frac++) {
      if (nd < 19) m = m * 10 + (uint64_t)(*s - '0');
      nd += m != 0 || nd > 0;
    }
  }
  if (!any || nd > 19) return 0;
  int e = 0;
  if (*s == 'e' || *s == 'E') {
    int eneg = 0, ed = 0;
    s++;
    if (*s == '-' || *s == '+') eneg = *s++ == '-';
    for (; *s >= '0' && *s <= '9'; s++, ed++) {
      if (ed > 3) return 0;
      e = e * 10 + (*s - '0');
    }
    if (!ed) return 0;
    if (eneg) e = -e;
  }
  if (*s) return 0;
  e -= frac;
  if (m >= (1ULL << 53) || e < -22 || e > 22) return 0;
  double d = e < 0 ? (double)m / rt_pow10[-e] : (double)m * rt_pow10[e];
  *out = neg ? -d : d;
  return 1;
}
// Is (float)d what strtof would return for the decimal that gave d?
// Not if d is outside the f32 normal range, or exactly halfway between
// two floats (where rounding twice could differ from rounding once).
static inline int rt_f32_exact(double d) {
  union { double d; uint64_t u; } v = {d};
  double a = d < 0 ? -d : d;
  return a == 0 || (a > 1.2e-38 && a < 3.0e38 && (v.u & 0x1FFFFFFFULL) != 0x10000000ULL);
}
int64_t rt_fread_i64(void *h) {
  unsigned u;
  if (rt_small_uint((FILE *)h, &u)) return (int64_t)u;
  rt_reader *r; char sv;
  char *s = rt_token((FILE *)h, &r, &sv);
  char *end;
  long long x = strtoll(s, &end, 10);
  if (*end) rt_read_failed();
  rt_untoken(r, sv);
  return (int64_t)x;
}
float rt_fread_f32(void *h) {
  unsigned u;
  if (rt_small_uint((FILE *)h, &u)) return (float)u;
  rt_reader *r; char sv;
  char *s = rt_token((FILE *)h, &r, &sv);
  float x;
  double d;
  if (rt_fast_double(s, &d) && rt_f32_exact(d)) x = (float)d;
  else {
    char *end;
    x = strtof(s, &end);
    if (*end) rt_read_failed();
  }
  rt_untoken(r, sv);
  return x;
}
double rt_fread_f64(void *h) {
  unsigned u;
  if (rt_small_uint((FILE *)h, &u)) return (double)u;
  rt_reader *r; char sv;
  char *s = rt_token((FILE *)h, &r, &sv);
  double d;
  if (!rt_fast_double(s, &d)) {
    char *end;
    d = strtod(s, &end);
    if (*end) rt_read_failed();
  }
  rt_untoken(r, sv);
  return d;
}

// memref.copy between buffers that are not both contiguous (copies of
// tiles after tiling) lowers to a call of memrefCopy, which MLIR ships
// in its C runner utils; this is that function (same ABI), so that
// generated programs need no MLIR runtime library.  Descriptors are
// {allocated, aligned, offset, sizes[rank], strides[rank]}.
typedef struct { int64_t rank; int64_t *desc; } rt_unranked_memref;
void memrefCopy(int64_t elem, rt_unranked_memref *src, rt_unranked_memref *dst) {
  int64_t rank = src->rank;
  char *s = (char *)((void **)src->desc)[1] + src->desc[2] * elem;
  char *d = (char *)((void **)dst->desc)[1] + dst->desc[2] * elem;
  const int64_t *sz = src->desc + 3, *ss = src->desc + 3 + rank, *ds = dst->desc + 3 + rank;
  if (rank == 0) { memcpy(d, s, (size_t)elem); return; }
  for (int64_t i = 0; i < rank; i++) if (sz[i] == 0) return;
  int64_t idx[16] = {0};
  if (rank > 16) { fputs("rt: memrefCopy: rank too large\n", stderr); exit(1); }
  for (;;) {
    char *sp = s, *dp = d;
    for (int64_t i = 0; i < rank - 1; i++) { sp += idx[i] * ss[i] * elem; dp += idx[i] * ds[i] * elem; }
    if (ss[rank - 1] == 1 && ds[rank - 1] == 1) memmove(dp, sp, (size_t)(sz[rank - 1] * elem));
    else for (int64_t j = 0; j < sz[rank - 1]; j++) memmove(dp + j * ds[rank - 1] * elem, sp + j * ss[rank - 1] * elem, (size_t)elem);
    int64_t i = rank - 2;
    for (; i >= 0; i--) if (++idx[i] < sz[i]) break; else idx[i] = 0;
    if (i < 0) return;
  }
}
