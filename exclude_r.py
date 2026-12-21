"""exclude.py with r-rise bounds: x_{t+r} <= x_t + (delta-1) B_r(N) - r + r*eta when x_t <= N.
Grids: files with lines 'N B' for r = 2, 3, ... given as r=path arguments.
Usage: python3 exclude_r.py m1 m2 2=grid2.txt 3=grid3.txt ...   (optional 'guess3=OFFSET' for a what-if)"""
import sys, bisect
import exclude as E
from exclude import mp, mpf, log, LN2, DUP, ETA, X0
def make_Br(grid):
    Ns = [n for n, _ in grid]; Bs = [b for _, b in grid]
    def B(Y):
        i = bisect.bisect_left(Ns, Y)
        return Bs[i] if i < len(Ns) else None
    return B
BR = {}
def chain_sum(m, x0, B_unused=None):
    Y = [x0]
    while len(Y) < m:
        t = len(Y)
        nxt = DUP * Y[-1] - 1 + ETA
        for r, B in BR.items():
            if t - r >= 0:
                b = B(Y[t - r])
                if b is not None:
                    nxt = min(nxt, Y[t - r] + (DUP - 1) * b - r + r * ETA)
        Y.append(nxt)
    return sum(Y[:m]), Y
E.chain_sum = chain_sum
if __name__ == "__main__":
    m1, m2 = int(sys.argv[1]), int(sys.argv[2])
    for a in sys.argv[3:]:
        k, v = a.split('=')
        if k.startswith('guess'):
            r = int(k[5:]); off = int(v); g2 = E.load_grid(BR_src[2])
            BR[r] = make_Br([(n, b + off) for n, b in g2])
        else:
            BR_src = globals().setdefault('BR_src', {}); BR_src[int(k)] = v
            BR[int(k)] = make_Br(E.load_grid(v))
    import io, contextlib
    for m in range(m1, m2 + 1):
        e = E.kmax(m, None); Kmax = mpf(2) ** e
        eta0 = m / (LN2 * X0)
        pts, info = E.strip_points(eta0, Kmax)
        worst = 0; bad = 0
        for K, P, L in pts:
            n0max = E.n0_bound(m, K, L * LN2)
            if n0max <= X0 + 1: continue
            C = chain_sum(m, log(n0max + 1) / LN2)[0]
            worst = max(worst, C / K); bad += C >= K
        print(f"m={m}: Kmax=2^{e}, points={len(pts)}, worst C/K={mp.nstr(worst,5)}, open shapes={bad}", flush=True)
