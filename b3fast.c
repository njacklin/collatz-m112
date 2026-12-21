/* Fast exact three-rise bound B_3(N) (same method as brise.c with r = 3), with the innermost loop
   (over the number e of extra halvings after the second run) done on 64-bit windows.
   After the second run (state: minimum-to-be  nu1 + 3^o1 u', 0 <= u' <= U1), put
   D = -nu1 * 3^-o1 and I = 3^-o1 in Z_2 (mod 2^W).  For e halvings the third minimum is
   nu2 + 3^o1 u'' with U2 = (U1 - (D mod 2^e)) >> e, and the third run's 2-adic number is
   w3 = (D >> e) - I  (because nu1 + 3^o1 D = 0 in Z_2).  The third run's maximum is then read off
   w3 exactly as in brise.c.  A window test skips e when the needed zero run is absent; any doubtful
   case falls back to exact GMP arithmetic.
   Usage: ./b3fast N...   prints "N B_3(N) nodes" */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <gmp.h>
static int W, OMAX;
static mpz_t *P3, *I3;
static int best;
static long long nodes, slow;
static int fail;
static inline uint64_t get64(const mp_limb_t *l, long n, long pos) {   /* bits [pos, pos+64), pos >= 0 */
  long i = pos >> 6; int s = pos & 63;
  uint64_t lo = i < n ? l[i] : 0, hi = (i + 1 < n) ? l[i + 1] : 0;
  return s ? (lo >> s) | (hi << (64 - s)) : lo;
}
static int maxv2_w(const mpz_t w, const mpz_t U) {      /* w already reduced mod 2^W */
  int lam = mpz_sgn(U) ? (int)mpz_sizeinbase(U, 2) : 0;
  mpz_t v; mpz_init(v); mpz_fdiv_r_2exp(v, w, lam); int res;
  if (mpz_cmp(v, U) > 0) res = lam - 1;
  else { unsigned long p = mpz_scan1(w, lam); res = (p >= (unsigned long)W) ? -1 : (int)p; }
  mpz_clear(v); return res;
}
static int simulate_runs(const mpz_t n0, int runs) {
  mpz_t x, t; mpz_init_set(x, n0); mpz_init(t); int tot = 0;
  for (int i = 0; i < runs; i++) {
    mpz_add_ui(t, x, 1); int a = mpz_scan1(t, 0);
    if (a == 0) { tot = -1000000; break; }
    tot += a; mpz_tdiv_q_2exp(t, t, a); mpz_ui_pow_ui(x, 3, a); mpz_mul(t, t, x);
    mpz_sub_ui(t, t, 1); mpz_tdiv_q_2exp(x, t, mpz_scan1(t, 0));
  }
  mpz_clear(x); mpz_clear(t); return tot;
}
/* generic small-U enumeration: current minimum nu + 3^o u, u <= U (< 16), `runs` runs left */
static void enumerate(const mpz_t nu, int o, const mpz_t U, int runs, int sum) {
  mpz_t t; mpz_init(t); unsigned long Uv = mpz_get_ui(U);
  for (unsigned long u = 0; u <= Uv; u++) {
    mpz_mul_ui(t, P3[o], u); mpz_add(t, t, nu);
    int s = simulate_runs(t, runs); if (s > 0 && sum + s > best) best = sum + s;
  }
  mpz_clear(t);
}
/* last run from state (nu, o, U): exact, GMP */
static void last_exact(const mpz_t nu, int o, const mpz_t U, int sum) {
  if (mpz_cmp_ui(U, 16) < 0) { enumerate(nu, o, U, 1, sum); return; }
  mpz_t w; mpz_init(w); mpz_add_ui(w, nu, 1); mpz_neg(w, w); mpz_mul(w, w, I3[o]); mpz_fdiv_r_2exp(w, w, W);
  int a = maxv2_w(w, U); if (a < 0) fail = 1; else if (a >= 1 && sum + a > best) best = sum + a;
  mpz_clear(w);
}
/* level 2: second minimum nu + 3^o u, u <= U; sum = a1 */
static void level2(const mpz_t nu, int o, const mpz_t U, int sum) {
  if (mpz_cmp_ui(U, 16) < 0) { enumerate(nu, o, U, 2, sum); return; }
  mpz_t t, w, c, nu1, U1, D, d, U2, nu2, w3;
  mpz_inits(t, w, c, nu1, U1, D, d, U2, nu2, w3, NULL);
  mpz_add_ui(t, nu, 1);
  mpz_neg(w, t); mpz_mul(w, w, I3[o]); mpz_fdiv_r_2exp(w, w, W);
  int amax = maxv2_w(w, U); if (amax < 0) { fail = 1; goto out; }
  for (int a = 1; a <= amax; a++) {
    mpz_set_ui(c, 0); mpz_setbit(c, a); mpz_sub(c, c, t); mpz_mul(c, c, I3[o]); mpz_fdiv_r_2exp(c, c, a + 1);
    if (mpz_cmp(c, U) > 0) continue;
    mpz_mul(nu1, P3[o], c); mpz_add(nu1, nu1, t); mpz_tdiv_q_2exp(nu1, nu1, a); mpz_mul(nu1, nu1, P3[a]);
    mpz_sub_ui(nu1, nu1, 1); mpz_tdiv_q_2exp(nu1, nu1, 1);
    int o1 = o + a; if (o1 > OMAX) { fail = 1; goto out; }
    mpz_sub(U1, U, c); mpz_tdiv_q_2exp(U1, U1, a + 1);
    int sA = sum + a; nodes++;
    if (mpz_cmp_ui(U1, 16) < 0) {        /* few u': simulate */
      mpz_t z; mpz_init(z); unsigned long Uv = mpz_get_ui(U1);
      for (unsigned long u = 0; u <= Uv; u++) {
        mpz_mul_ui(z, P3[o1], u); mpz_add(z, z, nu1);
        if (mpz_sgn(z) == 0) continue;
        int e0 = mpz_scan1(z, 0); mpz_tdiv_q_2exp(z, z, e0);     /* next minimum */
        int s = simulate_runs(z, 1); if (s > 0 && sA + s > best) best = sA + s;
      }
      mpz_clear(z); continue;
    }
    mpz_neg(D, nu1); mpz_mul(D, D, I3[o1]); mpz_fdiv_r_2exp(D, D, W);
    int emax = maxv2_w(D, U1); if (emax < 0) { fail = 1; goto out; }
    const mp_limb_t *Dl = mpz_limbs_read(D); long Dn = mpz_size(D);
    const mp_limb_t *Il = mpz_limbs_read(I3[o1]); long In = mpz_size(I3[o1]);
    long lam1 = mpz_sizeinbase(U1, 2);
    for (int e = 0; e <= emax; e++) {
      /* U2 = (U1 - (D mod 2^e)) >> e ; lam3 = bitlen(U2) is lam1 - e or lam1 - e - 1 (or smaller near 0) */
      long lam3hi = lam1 - e;                        /* bitlen(U2) <= lam1 - e */
      int need = best - sA + 1;                      /* a3 must reach this to improve */
      if (lam3hi < 1) lam3hi = 1;      /* testing bits [max(lam3,1), need) is still a necessary condition */
      if (need > lam3hi + 1) {
        /* a3 >= need requires w3's bits [lam3, need) to be zero for lam3 in {lam3hi-1, lam3hi} (or the
           v > U2 case, where a3 = lam3 - 1 < need); so bits [lam3hi, need) of w3 must be zero. */
        long pos = lam3hi; int len = need - (int)lam3hi; if (len > 63) len = 63;
        uint64_t dw = get64(Dl, Dn, pos + e), iw = get64(Il, In, pos);
        int decided = 0; uint64_t br = 0;
        if (pos >= 64) {
          uint64_t db = get64(Dl, Dn, pos - 64 + e), ib = get64(Il, In, pos - 64);
          if (db != ib) { br = db < ib; decided = 1; }
        } else {
          uint64_t mk = (1ULL << pos) - 1;
          uint64_t db = get64(Dl, Dn, e) & mk, ib = get64(Il, In, 0) & mk;
          br = db < ib; decided = 1;
        }
        if (decided) {
          uint64_t win = dw - iw - br;
          if ((win & ((1ULL << len) - 1)) != 0) continue;   /* cannot improve */
        }
      }
      /* exact evaluation */
      slow++;
      mpz_fdiv_r_2exp(d, D, e);
      mpz_sub(U2, U1, d); mpz_tdiv_q_2exp(U2, U2, e);
      if (mpz_cmp_ui(U2, 16) < 0) {
        mpz_mul(nu2, P3[o1], d); mpz_add(nu2, nu2, nu1); mpz_tdiv_q_2exp(nu2, nu2, e);
        enumerate(nu2, o1, U2, 1, sA); continue;
      }
      mpz_tdiv_q_2exp(w3, D, e); mpz_sub(w3, w3, I3[o1]); mpz_fdiv_r_2exp(w3, w3, W);
      /* bits of w3 above W - e are not reliable (D was reduced mod 2^W): maxv2 must stay below W - e */
      int a3 = maxv2_w(w3, U2);
      if (a3 < 0 || a3 >= W - e - 1) { fail = 1; goto out; }
      if (a3 >= 1 && sA + a3 > best) best = sA + a3;
    }
  }
out:
  mpz_clears(t, w, c, nu1, U1, D, d, U2, nu2, w3, NULL);
}
/* level 1: n = u, 0 <= u <= 2^N - 1 */
static void level1(int N) {
  mpz_t U, t, w, c, nu1, U1, d, nu2, U2, zero;
  mpz_inits(U, t, w, c, nu1, U1, d, nu2, U2, zero, NULL);
  mpz_set_ui(U, 0); mpz_setbit(U, N); mpz_sub_ui(U, U, 1);
  mpz_set_ui(t, 1);                       /* nu + 1 with nu = 0, o = 0 */
  for (int a = 1; a <= N; a++) {
    mpz_set_ui(c, 0); mpz_setbit(c, a); mpz_sub_ui(c, c, 1); mpz_fdiv_r_2exp(c, c, a + 1);  /* 2^a - 1 */
    if (mpz_cmp(c, U) > 0) continue;
    mpz_add_ui(nu1, c, 1); mpz_tdiv_q_2exp(nu1, nu1, a); mpz_mul(nu1, nu1, P3[a]); mpz_sub_ui(nu1, nu1, 1);
    mpz_tdiv_q_2exp(nu1, nu1, 1);
    mpz_sub(U1, U, c); mpz_tdiv_q_2exp(U1, U1, a + 1);
    int o1 = a;
    int emax;
    if (mpz_cmp_ui(U1, 16) < 0) { enumerate_lvl: ; }
    mpz_neg(w, nu1); mpz_mul(w, w, I3[o1]); mpz_fdiv_r_2exp(w, w, W);
    if (mpz_sgn(nu1) == 0) emax = 0; else emax = maxv2_w(w, U1);
    if (emax < 0) { fail = 1; break; }
    for (int e = 0; e <= emax; e++) {
      mpz_fdiv_r_2exp(d, w, e);
      if (mpz_cmp(d, U1) > 0) continue;
      mpz_mul(nu2, P3[o1], d); mpz_add(nu2, nu2, nu1); mpz_tdiv_q_2exp(nu2, nu2, e);
      mpz_sub(U2, U1, d); mpz_tdiv_q_2exp(U2, U2, e);
      level2(nu2, o1, U2, a);
      if (fail) break;
    }
    if (fail) break;
  }
  mpz_clears(U, t, w, c, nu1, U1, d, nu2, U2, zero, NULL);
}
int main(int argc, char **argv) {
  for (int ai = 1; ai < argc; ai++) {
    int N = atoi(argv[ai]);
    W = N + 512; OMAX = 3 * N + 64;
    for (;;) {
      P3 = malloc(sizeof(mpz_t) * (OMAX + 1)); I3 = malloc(sizeof(mpz_t) * (OMAX + 1));
      mpz_t inv3, M; mpz_inits(inv3, M, NULL); mpz_setbit(M, W); mpz_set_ui(inv3, 3); mpz_invert(inv3, inv3, M);
      for (int i = 0; i <= OMAX; i++) {
        mpz_init(P3[i]); mpz_init(I3[i]);
        if (!i) { mpz_set_ui(P3[0], 1); mpz_set_ui(I3[0], 1); }
        else { mpz_mul_ui(P3[i], P3[i-1], 3); mpz_mul(I3[i], I3[i-1], inv3); mpz_fdiv_r_2exp(I3[i], I3[i], W); }
      }
      best = N + 1; fail = 0; nodes = 0; slow = 0;   /* B_3(N) >= N + 1 for N >= 2 (seed only prunes; checked vs brute) */
      level1(N);
      for (int i = 0; i <= OMAX; i++) { mpz_clear(P3[i]); mpz_clear(I3[i]); }
      free(P3); free(I3); mpz_clears(inv3, M, NULL);
      if (!fail) break;
      W *= 2;
    }
    printf("%d %d %lld %lld\n", N, best, nodes, slow); fflush(stdout);
  }
  return 0;
}
