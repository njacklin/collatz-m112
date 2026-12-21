/* Exact r-rise maximum B_r(N) = max over odd n < 2^N of k_0 + ... + k_{r-1}, the lengths of the
   first r maximal runs of odd steps of T(n) = n/2, (3n+1)/2.   (GMP)
   Method: the set of n in [0, 2^N) with a fixed prefix of parity bits of length L is
   {rho + 2^L u : 0 <= u <= U}, and on it T^L(n) = nu + 3^o u (o = odd bits in the prefix).
   Level j (current minimum nu + 3^o u):
     - last run: max over u <= U of v2(nu + 1 + 3^o u), read off the 2-adic digits of
       w = -(nu+1) 3^-o: with lam = bitlen(U), it is lam-1 if (w mod 2^lam) > U, else the
       index of the lowest set bit of w at position >= lam.
     - otherwise, for each exact run length a (1 <= a <= that maximum): u == c mod 2^(a+1),
       c = (2^a - (nu+1)) 3^-o; this also forces the first halving.  Then for each number e >= 0 of
       further halvings (0 <= e <= max v2 of the new value): u' == d mod 2^e, d = -nu1 3^-o1.
       The next level's exact-run congruence makes the next minimum odd, so cases are disjoint.
     - when U < SMALLU, enumerate u directly and simulate.
   Usage: ./brise r N1 N2 [step]   prints "N B_r(N)" */
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
#define SMALLU 16
static int R, W;
static mpz_t *P3, *I3, MOD;   /* 3^o, 3^-o mod 2^W */
static int OMAX;
static int best;
static int simulate_runs(mpz_t n0, int runs) {     /* sum of the next `runs` run lengths from odd-or-even n0 */
  mpz_t x, t; mpz_init_set(x, n0); mpz_init(t); int tot = 0;
  for (int i = 0; i < runs; i++) {
    mpz_add_ui(t, x, 1); int a = mpz_scan1(t, 0);
    if (a == 0) { tot = -1000000; break; }          /* x even: not a minimum (invalid branch) */
    tot += a; mpz_tdiv_q_2exp(t, t, a); mpz_mul(t, t, P3[a] ? P3[a] : P3[0]);
    /* careful: P3 indexed by exponent; a <= OMAX ensured by caller sizes */
    mpz_sub_ui(t, t, 1); mpz_tdiv_q_2exp(x, t, mpz_scan1(t, 0));
  }
  mpz_clear(x); mpz_clear(t); return tot;
}
/* max over 0<=u<=U of v2(base + 3^o u), base > 0; returns -1 if W too small */
static int maxv2(const mpz_t base, int o, const mpz_t U) {
  mpz_t w, v; mpz_init(w); mpz_init(v);
  mpz_neg(w, base); mpz_mul(w, w, I3[o]); mpz_fdiv_r_2exp(w, w, W);
  int lam = mpz_sgn(U) ? (int)mpz_sizeinbase(U, 2) : 0;
  mpz_fdiv_r_2exp(v, w, lam); int res;
  if (mpz_cmp(v, U) > 0) res = lam - 1;
  else { unsigned long p = mpz_scan1(w, lam); res = (p >= (unsigned long)W) ? -1 : (int)p; }
  mpz_clear(w); mpz_clear(v); return res;
}
static int fail = 0;
static void rec(int j, mpz_t nu, int o, mpz_t U, int sum) {
  if (fail) return;
  mpz_t t; mpz_init(t);
  if (mpz_cmp_ui(U, SMALLU) < 0) {                   /* enumerate u */
    unsigned long Uv = mpz_get_ui(U);
    for (unsigned long u = 0; u <= Uv; u++) {
      mpz_mul_ui(t, P3[o], u); mpz_add(t, t, nu);
      int s = simulate_runs(t, R - j);
      if (s > 0 && sum + s > best) best = sum + s;
    }
    mpz_clear(t); return;
  }
  mpz_add_ui(t, nu, 1);
  int amax = maxv2(t, o, U);
  if (amax < 0) { fail = 1; mpz_clear(t); return; }
  if (j == R - 1) { if (amax >= 1 && sum + amax > best) best = sum + amax; mpz_clear(t); return; }
  mpz_t c, nu1, U1, d, nu2, U2, b;
  mpz_inits(c, nu1, U1, d, nu2, U2, b, NULL);
  for (int a = 1; a <= amax; a++) {
    /* c = (2^a - (nu+1)) * 3^-o mod 2^(a+1) */
    mpz_set_ui(c, 0); mpz_setbit(c, a); mpz_sub(c, c, t); mpz_mul(c, c, I3[o]); mpz_fdiv_r_2exp(c, c, a + 1);
    if (mpz_cmp(c, U) > 0) continue;
    /* nu1 = (3^a (nu + 1 + 3^o c)/2^a - 1)/2 ; o1 = o + a ; U1 = (U - c) >> (a+1) */
    mpz_mul(nu1, P3[o], c); mpz_add(nu1, nu1, t); mpz_tdiv_q_2exp(nu1, nu1, a); mpz_mul(nu1, nu1, P3[a]);
    mpz_sub_ui(nu1, nu1, 1); mpz_tdiv_q_2exp(nu1, nu1, 1);
    int o1 = o + a; if (o1 > OMAX) { fail = 1; break; }
    mpz_sub(U1, U, c); mpz_tdiv_q_2exp(U1, U1, a + 1);
    int emax;
    if (mpz_sgn(nu1) == 0) emax = 0; else { emax = maxv2(nu1, o1, U1); if (emax < 0) { fail = 1; break; } }
    for (int e = 0; e <= emax; e++) {
      /* d = -nu1 * 3^-o1 mod 2^e ; need d <= U1 */
      mpz_neg(d, nu1); mpz_mul(d, d, I3[o1]); mpz_fdiv_r_2exp(d, d, e);
      if (mpz_cmp(d, U1) > 0) continue;
      mpz_mul(nu2, P3[o1], d); mpz_add(nu2, nu2, nu1); mpz_tdiv_q_2exp(nu2, nu2, e);
      mpz_sub(U2, U1, d); mpz_tdiv_q_2exp(U2, U2, e);
      rec(j + 1, nu2, o1, U2, sum + a);
    }
  }
  mpz_clears(c, nu1, U1, d, nu2, U2, b, NULL); mpz_clear(t);
}
int main(int argc, char **argv) {
  R = atoi(argv[1]); int N1 = atoi(argv[2]), N2 = atoi(argv[3]), step = argc > 4 ? atoi(argv[4]) : 1;
  for (int N = N1; N <= N2; N += step) {
    W = 3 * N + 64 * R + 256; OMAX = 3 * N + 64;
    for (;;) {
      P3 = malloc(sizeof(mpz_t) * (OMAX + 1)); I3 = malloc(sizeof(mpz_t) * (OMAX + 1));
      mpz_t inv3, M; mpz_init(inv3); mpz_init(M); mpz_set_ui(M, 0); mpz_setbit(M, W);
      mpz_set_ui(inv3, 3); mpz_invert(inv3, inv3, M);
      for (int i = 0; i <= OMAX; i++) {
        mpz_init(P3[i]); mpz_init(I3[i]);
        if (i == 0) { mpz_set_ui(P3[0], 1); mpz_set_ui(I3[0], 1); }
        else { mpz_mul_ui(P3[i], P3[i-1], 3); mpz_mul(I3[i], I3[i-1], inv3); mpz_fdiv_r_2exp(I3[i], I3[i], W); }
      }
      best = 0; fail = 0;
      mpz_t nu, U; mpz_init_set_ui(nu, 0); mpz_init(U); mpz_set_ui(U, 0); mpz_setbit(U, N); mpz_sub_ui(U, U, 1);
      rec(0, nu, 0, U, 0);
      for (int i = 0; i <= OMAX; i++) { mpz_clear(P3[i]); mpz_clear(I3[i]); }
      free(P3); free(I3); mpz_clear(nu); mpz_clear(U); mpz_clear(inv3); mpz_clear(M);
      if (!fail) break;
      W *= 2; OMAX *= 2;
    }
    printf("%d %d\n", N, best); fflush(stdout);
  }
  return 0;
}
