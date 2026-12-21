"""Independent computation of the two-rise maximum
    M(N) = max over odd n <= 2^N - 1 of  orun(n) + orun(n'),
where orun(x) = v2(x+1) is the length of the run of odd steps of T(x) = (3x+1)/2 starting at odd x,
and n' is the next odd value (the next local minimum) after that run and the following halvings.

Method (2-adic, written from scratch):  n = 2^a t - 1 with t odd, 2^a t <= 2^N.  After the run,
3^a t - 1 = 2^l u with u odd, n' = u, and b = orun(n') = v2(u + 1).
Fix a and l.  "b >= beta" is equivalent to  t == z (mod 2^(l+beta)),  z = 3^(-a) (1 - 2^l) in Z_2
(this congruence also forces v2(3^a t - 1) = l).  The least positive t in that class is
c = z mod 2^(l+beta), which is odd.  So beta is feasible iff c <= 2^(N-a).
  * if N - a >= 1: c < 2^(N-a) iff bits N-a .. l+beta-1 of z are 0  (or l+beta <= N-a);
  * if N = a: c must be 1, i.e. z == 1 mod 2^(l+beta).
So b_max(a,l) = p - l, with p = lowest set bit of z at position >= N-a (resp. p = v2(z-1)),
provided p >= l+1.  M(N) = max over a in [1,N], l in [1, N + a(delta-1) + 1] of a + b_max(a,l).
Usage: python3 tworise.py N1 N2   -> prints N, M(N), and the maximising (a, l)."""
import sys
def M(N):
    best = (0, None)
    for a in range(1, N + 1):
        lmax = N + (a * 585) // 1000 + 2          # v2(3^a t - 1) <= log2(3^a 2^(N-a)) < N + 0.585a
        W = 2 * N + 2 * a + 256
        while True:
            mask = (1 << W) - 1
            w = pow(3, -a, 1 << W)
            s = N - a
            ok = True
            for l in range(1, lmax + 1):
                z = (w - (w << l)) & mask
                if s >= 1:
                    y = z >> s
                    if y == 0: ok = False; break
                    p = s + (y & -y).bit_length() - 1
                else:
                    y = (z - 1) & mask
                    if y == 0: ok = False; break
                    p = (y & -y).bit_length() - 1
                if p >= l + 1 and a + p - l > best[0]:
                    best = (a + p - l, (a, l))
            if ok: break
            W *= 2                                 # long zero run: widen and redo this a
    return best
if __name__ == "__main__":
    for N in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        print(N, *M(N), flush=True)
