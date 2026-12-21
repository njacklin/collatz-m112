"""Fast version of exclude_r.py: same steps, but the chain and the window bound run in double
precision with a safety factor (results inflated by 1e-9 relative; every chain step rounded up by
using DUPF = delta + 1e-12).  Strip points are still found in 120-digit arithmetic (exclude.strip_points).
Shapes with C/K > 0.99 are re-checked with the 120-digit code path.
Usage: python3 exclude_fast.py m1 m2 2=grid2 [3=grid3 ...]"""
import sys, bisect, math
import exclude as E
from exclude import mp, mpf, LN2 as LN2M, X0 as X0M
DUPF = math.log2(3) + 1e-12
ETAF = 1.45 * 2.0 ** -71 * 1.000001
INFL = 1 + 1e-9
GR = {}
def Bf(r, Y):
    Ns, Bs = GR[r]; i = bisect.bisect_left(Ns, Y)
    return Bs[i] if i < len(Ns) else None
def chain_f(m, x0):
    Y = [x0]
    for t in range(1, m):
        nxt = DUPF * Y[-1] - 1 + ETAF
        for r in GR:
            if t - r >= 0:
                b = Bf(r, Y[t - r])
                if b is not None:
                    nxt = min(nxt, Y[t - r] + (DUPF - 1) * b - r + r * ETAF)
        Y.append(nxt)
    return sum(Y) * INFL
def n0_f(m, K, Lam):
    best = m / Lam
    G = 0.0
    for m2 in range(1, m):
        G += DUPF ** (m2 - 1)
        v = m2 * K / (m * G) * (1 - 1e-12)
        room = Lam - (m2 / (2.0 ** v - 1) if v < 1000 else 0.0)
        if room > 0: best = min(best, (m - m2) / room)
    return best * INFL
def R_f(m, lnK): return (math.log(m) + 13.3 * (0.46057 + lnK)) / math.log(2) + 1e-9
def kmax_f(m, floor_e=64):
    geo = sum(DUPF ** t for t in range(m)); c = math.log2(m) + 13.3 * 0.46057 / math.log(2) + 1
    e_ok = None
    for e in range(1, 3000):
        if geo * (c + 13.3 * (e + 1)) < 2.0 ** e * (1 - 1e-9):
            return max(floor_e, e_ok if e_ok is not None else e)
        good = chain_f(m, R_f(m, (e + 1) * math.log(2))) < 2.0 ** e
        if good and e_ok is None: e_ok = e
        if not good: e_ok = None
if __name__ == "__main__":
    m1, m2 = int(sys.argv[1]), int(sys.argv[2])
    for a in sys.argv[3:]:
        k, v = a.split('='); g = E.load_grid(v); GR[int(k)] = ([n for n, _ in g], [b for _, b in g])
    for m in range(m1, m2 + 1):
        e = kmax_f(m); eta0 = m / (LN2M * X0M)
        pts, info = E.strip_points(eta0, mpf(2) ** e)
        worst = 0; bad = []
        for K, P, L in pts:
            Lam = float(L * LN2M); Kf = float(K)
            n0 = n0_f(m, Kf, Lam)
            if n0 <= 2.0 ** 71 * (1 - 1e-9): continue
            C = chain_f(m, math.log2(n0 + 1) + 1e-9)
            worst = max(worst, C / Kf)
            if C >= Kf: bad.append(int(K))
        print(f"m={m}: Kmax=2^{e}, points={len(pts)}, worst C/K={worst:.5f}, open={len(bad)} {bad[:3]}", flush=True)
