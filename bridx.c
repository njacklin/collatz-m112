/* Exact r-rise bound B_r(N) (usage: ./bridx r N...), generalising b3idx.c (r = 3).
   Exact three-rise bound B_3(N), multiplication-free version of b3fast.c.
   State at a level: the current minimum is nu + 3^o u (0 <= u <= U), and its run length is
   v2(u - w), where w = -(nu+1) 3^-o in Z_2.  Transitions (all 2-adic, mod 2^W):
     run exactly a:      u == c := (w + 2^a) mod 2^(a+1);  U1 = (U - c) >> (a+1);
                         halving number D = (((w - c) >> a) + 3^-(o+a)) >> 1,  o1 = o + a
     e more halvings:    u' == d := D mod 2^e;  U2 = (U1 - d) >> e;  next w = (D >> e) - 3^-o1
   (derived from nu + 1 = -3^o w; see the write-up).  Max run over the AP: lam = bitlen(U):
   lam - 1 if (w mod 2^lam) > U, else the lowest set bit of w at position >= lam.
   Last level uses the window test of b3fast.c.  Small U (< 16) is enumerated from the 2-adic data:
   for each u <= U the remaining runs are read off directly (v2(u - w) etc.).
   Usage: ./b3nm N...  prints "N B_3(N)" */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int NW;              /* words in a 2-adic number */
static int UW;              /* words in a U value */
static uint64_t *I3;        /* I3[o*NW ...] = 3^-o mod 2^(64 NW) */
static int OMAX, best, fail;
static int R = 3;
#define KB 12
static int QMAX;                 /* positions indexed: 1..QMAX */
static int *bstart;              /* bstart[o*(1<<KB) + key] .. bstart[...+1] into bpos (per o block) */
static int *bpos;
static long long cand_total;
/* ---- helpers on NW-word numbers (mod 2^(64NW)) ---- */
static inline void sub_n(uint64_t *r, const uint64_t *a, const uint64_t *b, int n) {
  uint64_t br = 0; for (int i = 0; i < n; i++) { uint64_t x = a[i], y = b[i]; uint64_t t = x - y - br; br = (x < y) || (x - y < br); r[i] = t; } }
static inline void add_n(uint64_t *r, const uint64_t *a, const uint64_t *b, int n) {
  uint64_t c = 0; for (int i = 0; i < n; i++) { u128 s = (u128)a[i] + b[i] + c; r[i] = (uint64_t)s; c = (uint64_t)(s >> 64); } }
static inline void shr_n(uint64_t *r, const uint64_t *a, int k, int n) {      /* r = a >> k (zero fill) */
  int ws = k >> 6, bs = k & 63;
  for (int i = 0; i < n; i++) {
    uint64_t lo = (i + ws < n) ? a[i + ws] : 0, hi = (i + ws + 1 < n) ? a[i + ws + 1] : 0;
    r[i] = bs ? (lo >> bs) | (hi << (64 - bs)) : lo;
  } }
static inline int getbit(const uint64_t *a, long p) { return (a[p >> 6] >> (p & 63)) & 1; }
static inline uint64_t get64(const uint64_t *a, int n, long pos) {
  long i = pos >> 6; int s = pos & 63;
  uint64_t lo = i < n ? a[i] : 0, hi = (i + 1 < n) ? a[i + 1] : 0;
  return s ? (lo >> s) | (hi << (64 - s)) : lo; }
static long scan1(const uint64_t *a, int n, long from) {          /* lowest set bit >= from, or -1 */
  long i = from >> 6; if (i >= n) return -1;
  uint64_t x = a[i] & (~0ULL << (from & 63));
  while (!x) { if (++i >= n) return -1; x = a[i]; }
  return i * 64 + __builtin_ctzll(x); }
static int bitlen(const uint64_t *U, int n) { for (int i = n - 1; i >= 0; i--) if (U[i]) return i * 64 + 64 - __builtin_clzll(U[i]); return 0; }
/* compare (a mod 2^k) with U (UW words) : returns >0 if greater */
static int cmp_mod(const uint64_t *a, int k, const uint64_t *U) {
  for (int i = UW - 1; i >= 0; i--) {
    uint64_t x;
    if (i * 64 >= k) x = 0; else if (i * 64 + 64 <= k) x = a[i]; else x = a[i] & ((1ULL << (k - i * 64)) - 1);
    if (x != U[i]) return x > U[i] ? 1 : -1;
  }
  return 0; }
static int maxrun(const uint64_t *w, const uint64_t *U) {
  int lam = bitlen(U, UW);
  if (cmp_mod(w, lam, U) > 0) return lam - 1;
  long p = scan1(w, NW, lam);
  if (p < 0 || p > 64L * NW - 600) { fail = 1; return -1; }
  return (int)p; }
/* U' = (U - (x mod 2^k)) >> s  ; caller guarantees x mod 2^k <= U */
static void u_update(uint64_t *Ur, const uint64_t *U, const uint64_t *x, int k, int s) {
  uint64_t t[UW]; uint64_t br = 0;
  for (int i = 0; i < UW; i++) {
    uint64_t y; if (i * 64 >= k) y = 0; else if (i * 64 + 64 <= k) y = x[i]; else y = x[i] & ((1ULL << (k - i * 64)) - 1);
    uint64_t a = U[i]; uint64_t r = a - y - br; br = (a < y) || (a - y < br); t[i] = r; }
  shr_n(Ur, t, s, UW); }
static int small(const uint64_t *U) { for (int i = 1; i < UW; i++) if (U[i]) return 0; return U[0] < 16; }
/* runs left from state (w, o, U) for one fixed u: walk the 2-adic data */
static int walk(const uint64_t *w0, int o, uint64_t u, int runs) {
  uint64_t w[NW], c[NW], D[NW], t[NW]; memcpy(w, w0, 8 * NW); int tot = 0;
  for (int r = 0; r < runs; r++) {
    /* run length a = v2(u - w) */
    memset(t, 0, 8 * NW); t[0] = u; sub_n(t, t, w, NW);
    long a = scan1(t, NW, 0); if (a <= 0) return -1000000;   /* a = 0: even, not a minimum */
    if (a > 64L * NW - 600) { fail = 1; return -1000000; }
    tot += a; if (r == runs - 1) break;
    /* c = u mod 2^(a+1) (since u == w + 2^a mod 2^(a+1)), u' = u >> (a+1) */
    memset(c, 0, 8 * NW); c[0] = (a + 1 >= 64) ? u : (u & ((1ULL << (a + 1)) - 1));
    sub_n(t, w, c, NW); shr_n(t, t, a, NW); o += a; if (o > OMAX) { fail = 1; return -1000000; }
    add_n(t, t, I3 + (long)o * NW, NW); shr_n(D, t, 1, NW);
    uint64_t up = (a + 1 >= 64) ? 0 : u >> (a + 1);
    /* halvings: e = v2(u' - D) */
    memset(t, 0, 8 * NW); t[0] = up; sub_n(t, t, D, NW);
    long e = scan1(t, NW, 0); if (e < 0 || e > 64L * NW - 600) { fail = 1; return -1000000; }
    shr_n(t, D, e, NW); sub_n(w, t, I3 + (long)o * NW, NW);
    u = (e >= 64) ? 0 : up >> e;
  }
  return tot; }
static void enumerate(const uint64_t *w, int o, const uint64_t *U, int runs, int sum) {
  for (uint64_t u = 0; u <= U[0]; u++) { int s = walk(w, o, u, runs); if (s > 0 && sum + s > best) best = sum + s; } }

static void level(int j, const uint64_t *w, int o, const uint64_t *U, int sum) {
  if (fail) return;
  if (small(U)) { enumerate(w, o, U, R - j, sum); return; }
  int amax = maxrun(w, U); if (amax < 0) return;
  if (j == R - 1) { if (amax >= 1 && sum + amax > best) best = sum + amax; return; }
  uint64_t c[NW], t[NW], D[NW], U1[UW], U2[UW], w2[NW];
  for (int a = 1; a <= amax; a++) {
    /* c = (w + 2^a) mod 2^(a+1) */
    memcpy(c, w, 8 * NW);
    { uint64_t add[NW]; memset(add, 0, 8 * NW); add[a >> 6] = 1ULL << (a & 63); add_n(c, c, add, NW); }
    int k = a + 1;
    if (cmp_mod(c, k, U) > 0) continue;
    for (int i = 0; i < NW; i++) { if (i * 64 >= k) c[i] = 0; else if (i * 64 + 64 > k) c[i] &= (1ULL << (k - i * 64)) - 1; }
    u_update(U1, U, c, k, k);
    int o1 = o + a; if (o1 > OMAX) { fail = 1; return; }
    sub_n(t, w, c, NW); shr_n(t, t, a, NW); add_n(t, t, I3 + (long)o1 * NW, NW); shr_n(D, t, 1, NW);
    const uint64_t *I = I3 + (long)o1 * NW;
    int sA = sum + a;
    if (small(U1)) {
      for (uint64_t up = 0; up <= U1[0]; up++) {          /* halvings then remaining runs */
        uint64_t tt[NW]; memset(tt, 0, 8 * NW); tt[0] = up; sub_n(tt, tt, D, NW);
        long e = scan1(tt, NW, 0); if (e < 0) { fail = 1; return; }
        shr_n(tt, D, e, NW); sub_n(w2, tt, I, NW);
        int s = walk(w2, o1, (e >= 64) ? 0 : up >> e, R - 1 - j);
        if (s > 0 && sA + s > best) best = sA + s;
      }
      continue;
    }
    int emax = maxrun(D, U1); if (emax < 0) return;
    int lam1 = bitlen(U1, UW);
    if (j == R - 2) {
      /* e with need - lam3hi < KB (window too short for the index) or lam3hi < 1: test linearly;
         otherwise e must have I's KB-bit window at q = lam1 - e equal to D's window at lam1 (minus a borrow). */
      int need = best - sA + 1;
      for (int e = 0; e <= emax; e++) {
        long lam3hi = lam1 - e;
        int linear = (lam3hi < 1) || (need - lam3hi < KB) || (lam3hi > QMAX);
        if (!linear) continue;
        if (lam3hi < 1) lam3hi = 1;
        if (need > lam3hi + 1) {
          long pos = lam3hi; int len = need - (int)lam3hi; if (len > 63) len = 63;
          uint64_t dw = get64(D, NW, pos + e), iw = get64(I, NW, pos);
          int decided = 0; uint64_t br = 0;
          if (pos >= 64) { uint64_t db = get64(D, NW, pos - 64 + e), ib = get64(I, NW, pos - 64);
                           if (db != ib) { br = db < ib; decided = 1; } }
          else { uint64_t mk = (1ULL << pos) - 1; br = (get64(D, NW, e) & mk) < (get64(I, NW, 0) & mk); decided = 1; }
          if (decided && (((dw - iw - br) & ((1ULL << len) - 1)) != 0)) continue;
        }
        u_update(U2, U1, D, e, e); shr_n(t, D, e, NW); sub_n(w2, t, I, NW);
        level(j + 1, w2, o1, U2, sA); if (fail) return;
        need = best - sA + 1;
      }
      /* indexed part: e in [0, emax] with lam3hi = lam1 - e in [1, QMAX] and need - lam3hi >= KB */
      uint32_t dk = (uint32_t)(get64(D, NW, lam1) & ((1u << KB) - 1));
      for (int bb = 0; bb < 2; bb++) {
        uint32_t key = (dk - bb) & ((1u << KB) - 1);
        const int *lo = bpos + bstart[(long)o1 * ((1 << KB) + 1) + key], *hi = bpos + bstart[(long)o1 * ((1 << KB) + 1) + key + 1];
        for (const int *q = lo; q < hi; q++) {
          long lam3hi = *q; int e = lam1 - (int)lam3hi;
          if (e < 0 || e > emax) continue;
          int needc = best - sA + 1;
          if (needc - lam3hi < KB) {
            /* best has dropped? (best only grows, so need only grows) -> cannot happen, but be safe */
          }
          if (bb == 1) { /* only relevant if the borrow below is 1; the full test below decides */ }
          if (needc > lam3hi + 1) {
            long pos = lam3hi; int len = needc - (int)lam3hi; if (len > 63) len = 63;
            uint64_t dw = get64(D, NW, pos + e), iw = get64(I, NW, pos);
            int decided = 0; uint64_t br = 0;
            if (pos >= 64) { uint64_t db = get64(D, NW, pos - 64 + e), ib = get64(I, NW, pos - 64);
                             if (db != ib) { br = db < ib; decided = 1; } }
            else { uint64_t mk = (1ULL << pos) - 1; br = (get64(D, NW, e) & mk) < (get64(I, NW, 0) & mk); decided = 1; }
            if (decided && (uint64_t)bb != br) continue;          /* this key assumed the other borrow */
            if (decided && (((dw - iw - br) & ((1ULL << len) - 1)) != 0)) continue;
          }
          cand_total++;
          u_update(U2, U1, D, e, e); shr_n(t, D, e, NW); sub_n(w2, t, I, NW);
          level(j + 1, w2, o1, U2, sA); if (fail) return;
        }
      }
    } else {
      for (int e = 0; e <= emax; e++) {
        u_update(U2, U1, D, e, e); shr_n(t, D, e, NW); sub_n(w2, t, I, NW);
        level(j + 1, w2, o1, U2, sA); if (fail) return;
      }
    }
  }
}
int main(int argc, char **argv) {
  R = atoi(argv[1]);
  for (int ai = 2; ai < argc; ai++) {
    int N = atoi(argv[ai]); int W = N + 1024;
    /* optional seed  N:S  with S a proven lower bound for B_r(N) (e.g. B_{r-1}(N) + 1); output = max(S, true) */
    int seed = N + 1; { char *c = strchr(argv[ai], ':'); if (c) seed = atoi(c + 1); }
    for (;;) {
      NW = (W + 63) / 64; UW = (N + 64) / 64 + 1; OMAX = R * N + 64;
      I3 = malloc(8L * NW * (OMAX + 1));
      /* inverse of 3 mod 2^(64NW): 0xAAAB...  then powers by exact division by 3 */
      memset(I3, 0, 8L * NW); I3[0] = 1;
      for (int o = 1; o <= OMAX; o++) {
        uint64_t *prev = I3 + (long)(o - 1) * NW, *cur = I3 + (long)o * NW; uint64_t cin = 0;
        for (int i = 0; i < NW; i++) { uint64_t x = prev[i], b = x < cin; uint64_t q = (x - cin) * 0xAAAAAAAAAAAAAAABULL;
          u128 t = (u128)q * 3; cin = (uint64_t)(t >> 64) + b; cur[i] = q; }
      }
      QMAX = N + 64;
      { long nb = (long)(OMAX + 1) * ((1 << KB) + 1);
        bstart = malloc(sizeof(int) * nb); bpos = malloc(sizeof(int) * (long)(OMAX + 1) * QMAX);
        int *cnt = calloc(1 << KB, sizeof(int));
        for (int o = 0; o <= OMAX; o++) {
          const uint64_t *I = I3 + (long)o * NW; memset(cnt, 0, sizeof(int) << KB);
          for (int q = 1; q <= QMAX; q++) cnt[get64(I, NW, q) & ((1u << KB) - 1)]++;
          int *bs = bstart + (long)o * ((1 << KB) + 1); int base = o * QMAX; bs[0] = base;
          for (int k = 0; k < (1 << KB); k++) bs[k + 1] = bs[k] + cnt[k];
          int *fillp = calloc(1 << KB, sizeof(int));
          for (int q = 1; q <= QMAX; q++) { int k = get64(I, NW, q) & ((1u << KB) - 1); bpos[bs[k] + fillp[k]++] = q; }
          free(fillp);
        }
        free(cnt); }
      uint64_t w[NW], U[UW]; memset(w, 0xFF, 8 * NW);           /* w = -1 */
      memset(U, 0, 8 * UW); for (int b = 0; b < N; b++) U[b >> 6] |= 1ULL << (b & 63);   /* 2^N - 1 */
      best = seed; fail = 0;
      level(0, w, 0, U, 0);
      free(I3); free(bstart); free(bpos);
      if (!fail) break;
      W *= 2;
    }
    printf("%d %d\n", N, best); fflush(stdout);
  }
  return 0;
}
