/* Brute force B_r(N) = max over odd n < 2^N of the sum of the first r odd-run lengths
   (run, halvings, run, halvings, ...).  Uses 128-bit arithmetic (fine for N <= 30, r <= 4).
   Usage: ./brute_r r Nmax */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv){
  int r = atoi(argv[1]), Nmax = atoi(argv[2]);
  int best[64] = {0};
  for (unsigned long long n = 1; n < (1ULL << Nmax); n += 2) {
    u128 x = n; int tot = 0;
    for (int i = 0; i < r; i++) {
      int a = __builtin_ctzll((unsigned long long)((x + 1) & 0xFFFFFFFFFFFFFFFFULL)); /* x+1 < 2^64 assumed for low bits */
      if (((x + 1) & (((u128)1 << 64) - 1)) == 0) a = 64;
      tot += a;
      u128 t = (x + 1) >> a; u128 P = t; for (int j = 0; j < a; j++) P *= 3; P -= 1;
      while ((P & 1) == 0) P >>= 1;
      x = P;
    }
    int N = 64 - __builtin_clzll(n);          /* n < 2^N for N >= bitlen */
    for (int M = N; M <= Nmax; M++) if (tot > best[M]) best[M] = tot;
  }
  for (int M = 1; M <= Nmax; M++) printf("%d %d\n", M, best[M]);
  return 0;
}
