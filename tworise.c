/* C version of tworise.py (same method, see its docstring): M(N) = max over odd n < 2^N of
   orun(n) + orun(next odd minimum).  For each a: w = 3^(-a) mod 2^W (2-adic exact division by 3),
   s = N - a; for each l: z = w - (w << l) mod 2^W, p = lowest set bit of z at position >= s
   (for s = 0: of z - 1), candidate a + p - l when p >= l + 1.
   l only needs to run up to q_w = lowest set bit of w at position >= s (for l > q_w, z has the bit
   q_w set, so p = q_w < l + 1; for s = 0 use w - 1 and z - 1 instead), and up to N + 0.585 a + 2.
   Usage: ./tworise N...   prints  N M a l */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static int lowbit_from(const uint64_t *z, int nw, int s) {   /* lowest set bit >= s, or -1 */
  int i = s >> 6;
  if (i >= nw) return -1;
  uint64_t x = z[i] & (~0ULL << (s & 63));
  while (!x) { if (++i >= nw) return -1; x = z[i]; }
  return i * 64 + __builtin_ctzll(x);
}
int main(int argc, char **argv) {
  const uint64_t INV3 = 0xAAAAAAAAAAAAAAABULL;               /* 3^{-1} mod 2^64 */
  for (int ai = 1; ai < argc; ai++) {
    int N = atoi(argv[ai]);
    int W = 2 * N + 2 * (N * 585 / 1000) + 512, nw = (W + 63) / 64; W = nw * 64;
    uint64_t *w = calloc(nw, 8), *z = calloc(nw, 8);
    w[0] = 1;                                                 /* w = 3^0 */
    int best = 0, ba = 0, bl = 0, fail = 0;
    for (int a = 1; a <= N; a++) {
      /* w <- w / 3 (2-adically, mod 2^W) */
      uint64_t c = 0;
      for (int i = 0; i < nw; i++) {
        uint64_t x = w[i], b = x < c; uint64_t q = (x - c) * INV3;
        u128 t = (u128)q * 3; c = (uint64_t)(t >> 64) + b;
        w[i] = q;
      }
      int s = N - a;
      int qw;
      if (s >= 1) qw = lowbit_from(w, nw, s);
      else {                       /* s = 0: the relevant number is z - 1, whose low bits are those of w - 1 */
        memcpy(z, w, 8 * nw); uint64_t br = 1; for (int i = 0; i < nw && br; i++) { br = z[i] == 0; z[i] -= 1; }
        qw = lowbit_from(z, nw, 0);
      }
      if (qw < 0) { fail = 1; break; }
      int lmax = N + (a * 585) / 1000 + 2; if (lmax > qw) lmax = qw;
      for (int l = 1; l <= lmax; l++) {
        /* z = w - (w << l) */
        int ws = l >> 6, bs = l & 63; uint64_t borrow = 0;
        for (int i = 0; i < nw; i++) {
          uint64_t sh = 0;
          if (i - ws >= 0) { sh = w[i - ws] << bs; if (bs && i - ws - 1 >= 0) sh |= w[i - ws - 1] >> (64 - bs); }
          uint64_t x = w[i], r = x - sh - borrow;
          borrow = (x < sh) || (x - sh < borrow);
          z[i] = r;
        }
        int p;
        if (s >= 1) p = lowbit_from(z, nw, s);
        else {                                               /* z - 1 */
          uint64_t br = 1; for (int i = 0; i < nw && br; i++) { br = z[i] == 0; z[i] -= 1; }
          p = lowbit_from(z, nw, 0);
        }
        if (p < 0) { fail = 1; break; }
        if (p >= l + 1 && a + p - l > best) { best = a + p - l; ba = a; bl = l; }
      }
      if (fail) break;
    }
    if (fail) printf("%d FAIL (increase W)\n", N);
    else printf("%d %d %d %d\n", N, best, ba, bl);
    fflush(stdout); free(w); free(z);
  }
  return 0;
}
