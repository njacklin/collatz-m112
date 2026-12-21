/* b4tab.c: exact B_r(N) with a joint lookup table for the last two levels (see the comment below).
   Usage: ./b4tab r N[:seed]...  where seed is a proven lower bound for B_r(N) (e.g. B_{r-1}(N)+1).
   Output: N max(seed, B_r(N)).  NOIDX=1 in the environment disables the table (plain search). */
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

/* ---------- joint table for the last two levels ----------
   At a node of level R-2 with state (w, o, U), lam = bitlen(U), s0 = o + lam, a run of length
   a <= lam - 1 (o' = o + a) followed by e halvings can only lead to a final run >= need' if
   W(w, lam) - key(o', e) lies in {-1, 0, 1, 2} (mod 2^KB), where W(x, q) = KB bits of x from q and
     family A (e <= P1 = lam - a - 1, p = P1 - e):  key = W(I_{o'}, p) - W(I_{o'}, lam - a)
     family B (e = P1 + d, 1 <= d < KB):          key = (W(I_{o'}, 0) << d) - W(I_{o'}, lam - a)
     family B (e >= P1 + KB):                     key = - W(I_{o'}, lam - a)
   valid whenever KB <= best - N + 4 (see README).  Entries: key << 32 | o' << 16 | code. */
static int KB;
static uint64_t **TAB; static long *TLEN; static int S0MAX;
#define DBMAX 14
static int DB, DSH; static uint32_t **TDIR; static int *TDB;
static int NOIDX = 0, NOLAZY = 0;
static long long hits_total, nodes2;
static inline uint32_t Wd(const uint64_t *x, long q) { return (uint32_t)(get64(x, NW, q) & ((1ULL << KB) - 1)); }
static int cmpu64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
static void build_tables(void) {
  uint32_t M = (uint32_t)((1ULL << KB) - 1);
  DB = KB < DBMAX ? KB : DBMAX; DSH = KB - DB; TDIR = calloc(S0MAX + 1, sizeof(uint32_t *)); TDB = calloc(S0MAX + 1, sizeof(int));
  TAB = calloc(S0MAX + 1, sizeof(uint64_t *)); TLEN = calloc(S0MAX + 1, sizeof(long));
  for (int s0 = 2; s0 <= S0MAX; s0++) {
    long n = 0; for (int op = 1; op <= s0 - 1; op++) n += (s0 - op) + KB;
    uint64_t *T = malloc(8 * n); long k = 0;
    for (int op = 1; op <= s0 - 1; op++) {
      const uint64_t *I = I3 + (long)op * NW; uint32_t base = Wd(I, s0 - op), i0 = Wd(I, 0);
      for (int p = 0; p <= s0 - op - 1; p++) { uint32_t key = (Wd(I, p) - base) & M; T[k++] = ((uint64_t)key << 32) | ((uint64_t)op << 16) | (uint64_t)p; }
      for (int d = 1; d <= KB; d++) { uint32_t x = d < KB ? (uint32_t)(((uint64_t)i0 << d) & M) : 0; uint32_t key = (x - base) & M;
        T[k++] = ((uint64_t)key << 32) | ((uint64_t)op << 16) | (uint64_t)(0x8000 | d); }
    }
    qsort(T, k, 8, cmpu64); TAB[s0] = T; TLEN[s0] = k;
    int db = 1; while (db < KB && (1L << db) < 2 * k) db++; TDB[s0] = db;
    uint32_t *dir = malloc(4 * ((1L << db) + 1)); long i = 0; int sh = KB - db;
    for (long b = 0; b <= (1L << db); b++) { while (i < k && (long)((T[i] >> 32) >> sh) < b) i++; dir[b] = (uint32_t)i; }
    TDIR[s0] = dir;
  }
}
static void free_tables(void) { for (int s0 = 0; s0 <= S0MAX; s0++) { free(TAB[s0]); free(TDIR[s0]); } free(TAB); free(TLEN); free(TDIR); free(TDB); }

static void level(int j, const uint64_t *w, int o, const uint64_t *U, int sum);
typedef struct { int e, lam, s0; uint32_t kq; uint64_t *U2; } Pend;
typedef struct { const uint64_t *D, *I; int e; uint64_t *buf; int done; } Lazy;
static void table_part(const uint64_t *w, Lazy *L, int o, const uint64_t *U, int sum, int lam, int alim, uint32_t kq, char *smalldone);
static Pend *PEND; static uint64_t *UBUF; static int NPEND_MAX;
static int node2(const uint64_t *D, int e, const uint64_t *I, int o1, const uint64_t *U1, int sA, Pend *pd);
/* one run length a at a node, then halvings e in [elo, ehi] (clipped to the feasible range) */
static void do_a(int j, const uint64_t *w, int o, const uint64_t *U, int sum, int a, int elo, int ehi, char *smalldone) {
  uint64_t c[NW], t[NW], D[NW], U1[UW], U2[UW], w2[NW];
  memcpy(c, w, 8 * NW);
  { uint64_t add[NW]; memset(add, 0, 8 * NW); add[a >> 6] = 1ULL << (a & 63); add_n(c, c, add, NW); }
  int k = a + 1;
  if (cmp_mod(c, k, U) > 0) return;
  for (int i = 0; i < NW; i++) { if (i * 64 >= k) c[i] = 0; else if (i * 64 + 64 > k) c[i] &= (1ULL << (k - i * 64)) - 1; }
  u_update(U1, U, c, k, k);
  int o1 = o + a; if (o1 > OMAX) { fail = 1; return; }
  sub_n(t, w, c, NW); shr_n(t, t, a, NW); add_n(t, t, I3 + (long)o1 * NW, NW); shr_n(D, t, 1, NW);
  const uint64_t *I = I3 + (long)o1 * NW;
  int sA = sum + a;
  if (small(U1)) {
    if (smalldone) { if (smalldone[a]) return; smalldone[a] = 1; }
    for (uint64_t up = 0; up <= U1[0]; up++) {
      uint64_t tt[NW]; memset(tt, 0, 8 * NW); tt[0] = up; sub_n(tt, tt, D, NW);
      long e = scan1(tt, NW, 0); if (e < 0) { fail = 1; return; }
      shr_n(tt, D, e, NW); sub_n(w2, tt, I, NW);
      int s = walk(w2, o1, (e >= 64) ? 0 : up >> e, R - 1 - j);
      if (s > 0 && sA + s > best) best = sA + s;
    }
    return;
  }
  int emax = maxrun(D, U1); if (emax < 0) return;
  if (ehi > emax) ehi = emax;
  if (!NOIDX && !NOLAZY && j + 1 == R - 2) {
    int np = 0;
    for (int e = elo; e <= ehi; e++) {
      if (np >= NPEND_MAX) { fail = 1; return; }
      Pend *pd = &PEND[np]; pd->U2 = UBUF + (long)np * UW;
      np += node2(D, e, I, o1, U1, sA, pd); if (fail) return;
    }
    uint32_t M = (uint32_t)((1ULL << KB) - 1);
    for (int i = 0; i < np; i++) {
      if (i + 2 < np) { Pend *q = &PEND[i + 2]; __builtin_prefetch(&TAB[q->s0][TDIR[q->s0][((q->kq - 2u) & M) >> (KB - TDB[q->s0])]]); }
      Pend *pd = &PEND[i]; uint64_t wb[NW]; Lazy L = { D, I, pd->e, wb, 0 };
      char smalldone[pd->lam + 2]; memset(smalldone, 0, pd->lam + 2);
      table_part(NULL, &L, o1, pd->U2, sA, pd->lam, pd->lam - 1, pd->kq, smalldone); if (fail) return;
    }
    return;
  }
  for (int e = elo; e <= ehi; e++) {
    u_update(U2, U1, D, e, e); shr_n(t, D, e, NW); sub_n(w2, t, I, NW);
    level(j + 1, w2, o1, U2, sA); if (fail) return;
  }
}

static const uint64_t *lazy_w(Lazy *L) {
  if (!L->done) { uint64_t t[NW]; shr_n(t, L->D, L->e, NW); sub_n(L->buf, t, L->I, NW); L->done = 1; }
  return L->buf; }
/* table lookups at a level-(R-2) node; w may be NULL (then taken from L when first needed) */
static void table_part(const uint64_t *w, Lazy *L, int o, const uint64_t *U, int sum, int lam, int alim, uint32_t kq, char *smalldone) {
  int j = R - 2;
  int s0 = o + lam; if (s0 > S0MAX) { fail = 1; return; }
  uint32_t M = (uint32_t)((1ULL << KB) - 1);
  const uint64_t *T = TAB[s0]; const uint32_t *dir = TDIR[s0];
  int sh = KB - TDB[s0];
  uint32_t k0 = (kq - 2u) & M;                     /* keys k0 .. k0 + 3 (mod 2^KB) */
  for (int part = 0; part < 2; part++) {
    uint32_t klo, khi;
    if (k0 + 3 <= M) { if (part) break; klo = k0; khi = k0 + 3; }
    else if (!part) { klo = k0; khi = M; } else { klo = 0; khi = (k0 + 3) & M; }
    for (long i = dir[klo >> sh]; i < (long)dir[(khi >> sh) + 1]; i++) {
      uint32_t key = (uint32_t)(T[i] >> 32); if (key < klo || key > khi) continue;
      int op = (int)((T[i] >> 16) & 0xFFFF), code = (int)(T[i] & 0xFFFF);
      int a = op - o; if (a < 1 || a > alim) continue;
      int P1 = lam - a - 1, elo, ehi;
      if (code & 0x8000) { int d = code & 0x7FFF; if (d < KB) elo = ehi = P1 + d; else { elo = P1 + KB; ehi = 1 << 30; } }
      else { elo = ehi = P1 - code; }
      hits_total++;
      if (!w) w = lazy_w(L);
      do_a(j, w, o, U, sum, a, elo, ehi, smalldone); if (fail) return;
    }
  }
}
/* borrow into bit q of (D >> e) - I */
static inline int borrow_at(const uint64_t *D, int e, const uint64_t *I, long q) {
  while (q > 0) { int len = q >= 64 ? 64 : (int)q; long s = q - len;
    uint64_t x = get64(D, NW, s + e), y = get64(I, NW, s);
    if (len < 64) { uint64_t m = (1ULL << len) - 1; x &= m; y &= m; }
    if (x != y) return x < y;
    q = s; }
  return 0; }
static long long lazy_full, lazy_ovf, lazy_small;
/* level-(R-2) node with w2 = (D >> e) - I, U2 = (U1 - (D mod 2^e)) >> e, computed from windows when possible */
static int node2(const uint64_t *D, int e, const uint64_t *I, int o1, const uint64_t *U1, int sA, Pend *pd) {
  uint64_t U2[UW], wb[NW]; Lazy L = { D, I, e, wb, 0 };
  u_update(U2, U1, D, e, e);
  if (small(U2)) {
    /* walk two runs for each u <= U2 using 128-bit windows */
    u128 w2lo = ((u128)get64(D, NW, e) | ((u128)get64(D, NW, 64 + e) << 64)) - ((u128)I[0] | ((u128)I[1] << 64));
    for (uint64_t u = 0; u <= U2[0]; u++) {
      u128 t = (u128)u - w2lo; uint64_t tl = (uint64_t)t; if (tl == 0) goto full;
      int a = __builtin_ctzll(tl); if (a == 0) continue; if (a > 60) goto full;
      int o2 = o1 + a; if (o2 > OMAX) goto full;
      const uint64_t *I2 = I3 + (long)o2 * NW; u128 I2w = (u128)I2[0] | ((u128)I2[1] << 64);
      u128 A = ((u128)get64(D, NW, a + e) | ((u128)get64(D, NW, a + 64 + e) << 64))
             - ((u128)get64(I, NW, a) | ((u128)get64(I, NW, a + 64) << 64)) - (u128)borrow_at(D, e, I, a) - (u128)((u >> a) & 1);
      u128 Dn = (A + I2w) >> 1;
      uint64_t up = u >> (a + 1);
      uint64_t dl = (uint64_t)((u128)up - Dn); if (dl == 0) goto full;
      int e2 = __builtin_ctzll(dl); if (e2 > 60) goto full;
      u128 w3 = (Dn >> e2) - I2w; uint64_t u3 = up >> e2;
      uint64_t xl = (uint64_t)((u128)u3 - w3); if (xl == 0) goto full;
      int a2 = __builtin_ctzll(xl); if (a2 + e2 > 120) goto full;
      if (a2 >= 1 && sA + a + a2 > best) best = sA + a + a2;
    }
    lazy_small++;
    return 0;
  }
  {
    int lam = bitlen(U2, UW); if (lam < 2) goto full;
    long lo = lam >= 64 ? lam - 64 : 0; int len = (int)(lam - lo);
    uint64_t mk = len == 64 ? ~0ULL : (1ULL << len) - 1;
    uint64_t chunk = (get64(D, NW, lo + e) - get64(I, NW, lo) - (uint64_t)borrow_at(D, e, I, lo)) & mk;
    uint64_t utop = get64(U2, UW, lo) & mk;
    if (chunk == utop && lo > 0) goto full;
    int ovf = chunk <= utop;                       /* w2 mod 2^lam <= U2: an overflow run is possible */
    uint64_t wl = get64(D, NW, lam + e) - get64(I, NW, lam) - (uint64_t)borrow_at(D, e, I, lam);
    nodes2++;
    if (ovf) {
      if (wl == 0) goto full;
      int p = lam + __builtin_ctzll(wl); int o2 = o1 + p; if (o2 > OMAX) goto full;
      const uint64_t *I2 = I3 + (long)o2 * NW;
      u128 Dw = (u128)get64(D, NW, p + e) | ((u128)get64(D, NW, p + 64 + e) << 64);
      u128 Iw = (u128)get64(I, NW, p) | ((u128)get64(I, NW, p + 64) << 64);
      u128 A = Dw - Iw - (u128)borrow_at(D, e, I, p);              /* w2 >> p, low 128 bits */
      u128 I2w = (u128)I2[0] | ((u128)(NW > 1 ? I2[1] : 0) << 64);
      u128 Dp = (A + I2w) >> 1;                                     /* low 127 bits valid */
      uint64_t dlo = (uint64_t)Dp; if (dlo == 0) goto full;
      int e2 = __builtin_ctzll(dlo);
      u128 w3 = (Dp >> e2) - I2w;                                   /* low 127 - e2 bits valid */
      uint64_t wlo = (uint64_t)w3; if (wlo == 0) goto full;
      int a3 = __builtin_ctzll(wlo); if (a3 + e2 > 120) goto full;
      lazy_ovf++;
      if (a3 >= 1 && sA + p + a3 > best) best = sA + p + a3;
    }
    uint32_t kq = (uint32_t)(wl & ((1ULL << KB) - 1));
    if (pd) {
      int s0 = o1 + lam; if (s0 > S0MAX) { fail = 1; return 0; }
      pd->e = e; pd->lam = lam; pd->s0 = s0; pd->kq = kq; memcpy(pd->U2, U2, 8 * UW);
      __builtin_prefetch(&TDIR[s0][((kq - 2u) & ((1u << KB) - 1)) >> (KB - TDB[s0])]);
      return 1;
    }
    char smalldone[lam + 2]; memset(smalldone, 0, lam + 2);
    table_part(NULL, &L, o1, U2, sA, lam, lam - 1, kq, smalldone);
    return 0;
  }
full:
  lazy_full++;
  level(R - 2, lazy_w(&L), o1, U2, sA);
  return 0;
}
static void level(int j, const uint64_t *w, int o, const uint64_t *U, int sum) {
  if (fail) return;
  if (small(U)) { enumerate(w, o, U, R - j, sum); return; }
  int amax = maxrun(w, U); if (amax < 0) return;
  if (j == R - 1) { if (amax >= 1 && sum + amax > best) best = sum + amax; return; }
  if (j < R - 2 || NOIDX) {
    for (int a = 1; a <= amax; a++) { do_a(j, w, o, U, sum, a, 0, 1 << 30, NULL); if (fail) return; }
    return;
  }
  /* j == R - 2 */
  nodes2++;
  int lam = bitlen(U, UW);
  char smalldone[lam + amax + 2]; memset(smalldone, 0, lam + amax + 2);
  for (int a = lam > 1 ? lam : 1; a <= amax; a++) { do_a(j, w, o, U, sum, a, 0, 1 << 30, smalldone); if (fail) return; }
  if (lam < 2) return;
  table_part(w, NULL, o, U, sum, lam, lam - 1 < amax ? lam - 1 : amax, Wd(w, lam), smalldone);
}
int main(int argc, char **argv) {
  R = atoi(argv[1]);
  if (getenv("NOIDX")) NOIDX = 1;
  if (getenv("NOLAZY")) NOLAZY = 1;
  for (int ai = 2; ai < argc; ai++) {
    int N = atoi(argv[ai]); int W = N + 1024;
    int seed = N + 1; { char *c = strchr(argv[ai], ':'); if (c) seed = atoi(c + 1); }
    KB = seed - N + 3; if (KB > 30) KB = 30;
    if (KB < 6 && !NOIDX) { fprintf(stderr, "seed too small for the index (KB=%d)\n", KB); return 1; }
    for (;;) {
      NW = (W + 63) / 64; UW = (N + 64) / 64 + 1; OMAX = R * N + 64;
      I3 = malloc(8L * NW * (OMAX + 1));
      memset(I3, 0, 8L * NW); I3[0] = 1;
      for (int o = 1; o <= OMAX; o++) {
        uint64_t *prev = I3 + (long)(o - 1) * NW, *cur = I3 + (long)o * NW; uint64_t cin = 0;
        for (int i = 0; i < NW; i++) { uint64_t x = prev[i], b = x < cin; uint64_t q = (x - cin) * 0xAAAAAAAAAAAAAAABULL;
          u128 t = (u128)q * 3; cin = (uint64_t)(t >> 64) + b; cur[i] = q; }
      }
      S0MAX = N + 8; if (!NOIDX) build_tables();
      NPEND_MAX = 2 * N + 256; PEND = malloc(sizeof(Pend) * NPEND_MAX); UBUF = malloc(8L * UW * NPEND_MAX);
      uint64_t w[NW], U[UW]; memset(w, 0xFF, 8 * NW);
      memset(U, 0, 8 * UW); for (int b = 0; b < N; b++) U[b >> 6] |= 1ULL << (b & 63);
      best = seed; fail = 0; hits_total = nodes2 = lazy_full = lazy_ovf = lazy_small = 0;
      level(0, w, 0, U, 0);
      free(I3); if (!NOIDX) free_tables(); free(PEND); free(UBUF);
      if (!fail) break;
      W *= 2;
    }
    printf("%d %d\n", N, best); fflush(stdout);
    fprintf(stderr, "N=%d KB=%d nodes2=%lld hits=%lld full=%lld ovf=%lld small=%lld\n", N, KB, nodes2, hits_total, lazy_full, lazy_ovf, lazy_small);
  }
  return 0;
}
