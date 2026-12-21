"""Exclusion of Collatz m-cycles via the two-rise chain, written from first principles.

Shortcut map T(n) = n/2 (n even), (3n+1)/2 (n odd).  Take a positive cycle with K odd elements,
period P = K + L, m local minima (odd elements whose predecessor is even), all elements > X0 = 2^71
(Barina 2025).  Let n_0 be its least element (a local minimum) and n_0, n_1, ..., n_{m-1} its minima
in cycle order, k_t the length of the odd run starting at n_t, x_t = log2(n_t + 1).

(A) Product identity:  Lambda := P ln2 - K ln3 = sum_{odd n} ln(1 + 1/(3n)) < sum_t 1/n_t <= m/n_0.
    Hence n_0 < m/Lambda and x_0 < log2(m/Lambda + 1).  Sharper, with Hercher's window (n0_bound):
    n_0 < (m - m2) / (Lambda - m2/(2^v - 1)).
(B) Lemma 8: k_t <= x_t, so K = sum k_t <= sum_{t<m} x_t.
(C) One step:  x_{t+1} <= x_t + (delta-1) k_t - 1 + eta <= delta x_t - 1 + eta,  eta = 1.45 * 2^-71.
    Two steps: x_{t+2} <= x_t + (delta-1)(k_t + k_{t+1}) - 2 + 2 eta, and k_t + k_{t+1} <= B(N)
    whenever x_t <= N, where B(N) = max over odd n < 2^N of k(n) + k(next minimum)  (two-rise bound,
    computed exactly in ../tworise/).
(D) So x_t <= Y_t with Y_0 = x0max, Y_1 = delta Y_0 - 1 + eta,
    Y_{t+2} = min(delta Y_{t+1} - 1 + eta, Y_t + (delta-1) B(N(Y_t)) - 2 + 2 eta), N(Y) = least grid N >= Y,
    and the cycle needs  K <= C_m(x0max) := sum_{t<m} Y_t.
(E) Rhin's measure in the form of Simons-de Weger (2005), Lemma 12: Lambda > exp(-13.3 (0.46057 + ln K)).
    It bounds x0max by R(K) = log2(m exp(13.3(0.46057 + ln K)) + 1), so K <= C_m(R(K)); this fails for
    all K beyond some Kmax, checked dyadically.
(F) Every remaining K <= Kmax needs 0 < P - K delta < eta0 := m / (ln2 * 2^71) (from n_0 > 2^71 and (A)).
    All lattice points (K, P) in that strip are enumerated exactly in a convergent basis, and each is
    tested with (A)-(D).
Arithmetic: mpmath at 120 digits; delta is replaced by DUP >= delta in the chain (rounding up).
"""
import sys
from mpmath import mp, mpf, log, exp, ceil, floor
mp.dps = 120
LN2, LN3 = log(2), log(3)
DELTA = LN3 / LN2
DUP = DELTA + mpf(10) ** -100            # upper bound used in the chain
ETA = mpf('1.45') * mpf(2) ** -71
X0 = mpf(2) ** 71

def load_grid(path):
    g = sorted(tuple(map(int, l.split()[:2])) for l in open(path) if l.strip())
    return g
def make_B(grid):
    Ns = [n for n, _ in grid]; Bs = [b for _, b in grid]
    import bisect
    def B(Y):
        i = bisect.bisect_left(Ns, Y)       # least grid N >= Y   (Y may be fractional; N >= Y means x <= N)
        return Bs[i] if i < len(Ns) else None
    return B

def chain_sum(m, x0, B):
    Y = [x0, DUP * x0 - 1 + ETA]
    while len(Y) < m:
        a, b = Y[-2], Y[-1]
        nxt = DUP * b - 1 + ETA
        bb = B(a)
        if bb is not None:
            nxt = min(nxt, a + (DUP - 1) * bb - 2 + 2 * ETA)
        Y.append(nxt)
    return sum(Y[:m]), Y

_G_cache = {}
def n0_bound(m, K, Lam):
    """Upper bound for the least element n_0.  m2 = 0: n_0 < m/Lambda, from (A).
    m2 >= 1 (Hercher, Thm 21, window part): some m2 cyclically consecutive minima all have
    log2(n+1) >= v = m2 K / (m G),  G = sum_{d<m2} delta^d  (uses only x_{t+1} < delta x_t and
    K <= sum x_t); so Lambda < m2/(2^v - 1) + (m - m2)/n_0.  We use DLO <= delta in G (G smaller => v larger
    is NOT safe), so G is computed with DUP >= delta, which makes G larger and v smaller (safe)."""
    best = m / Lam
    Gs = _G_cache.setdefault(m, [sum(DUP ** d for d in range(m2)) for m2 in range(m)])
    for m2 in range(1, m):
        G = Gs[m2]
        v = m2 * mpf(K) / (m * G)
        room = Lam - m2 / (mpf(2) ** v - 1)
        if room > 0:
            best = min(best, (m - m2) / room)
    return best

def R(m, K): return log(m * exp(mpf('13.3') * (mpf('0.46057') + log(K))) + 1) / LN2

def kmax(m, B, floor_e=64):
    """Returns e with: for every K >= 2^e, C_m(R(K)) < K  (so such K are impossible).
    Dyadic: on [2^e', 2^(e'+1)) it suffices that C_m(R(2^(e'+1))) < 2^e'  (C_m and R are nondecreasing).
    Tail: C_m(x) <= x * geo, geo = sum_{t<m} DUP^t (every chain step is <= DUP * previous), and
    R(2^y) <= c + 13.3 y with c = log2(m) + 13.3*0.46057*log2(e) + 1.  If geo*(c + 13.3(e'+1)) < 2^e' at e' = e1,
    it holds for all e' >= e1 (the left side grows by a factor < 2 per step).  We return the least e >= floor_e
    such that all e' in [e, e1) pass the dyadic chain test and e1 passes the tail test.
    floor_e = 64: we only rely on Rhin's bound for K >= 2^64."""
    geo = sum(DUP ** t for t in range(m))
    c = log(m) / LN2 + mpf('13.3') * mpf('0.46057') / LN2 + 1
    e_ok = None
    for e in range(1, 2000):
        if geo * (c + mpf('13.3') * (e + 1)) < mpf(2) ** e:
            return max(floor_e, e_ok if e_ok is not None else e)
        good = chain_sum(m, R(m, mpf(2) ** (e + 1)), B)[0] < mpf(2) ** e
        if good and e_ok is None: e_ok = e
        if not good: e_ok = None
    raise RuntimeError("no Kmax found")

def cf_convergents(n=80):
    x = DELTA; a = []
    for _ in range(n):
        ai = int(floor(x)); a.append(ai); x = 1 / (x - ai)
    p0, p1, q0, q1 = 1, a[0], 0, 1
    out = [(p1, q1)]
    for ai in a[1:]:
        p0, p1 = p1, ai * p1 + p0; q0, q1 = q1, ai * q1 + q0
        out.append((p1, q1))
    return out

def strip_points(eta0, Kmax):
    """All (K, P), 1 <= K <= Kmax, with 0 < P - K delta < eta0.  Basis u = (q_n, p_n), v = (q_{n+1}, p_{n+1}),
    consecutive convergents with |theta_n| > eta0 (theta = p - q delta), det = +-1.  Any (K,P) = i u + j v;
    L = i th_n + j th_{n+1} and K = i q_n + j q_{n+1} give  j = s (L q_n - K th_n) with s = +-1, so
    |j| <= Kmax |th_n| + eta0 q_n.  For each j, i lies in an interval of length eta0/|th_n| < 1."""
    conv = cf_convergents()
    for n in range(len(conv) - 1):                  # last n with |theta_n| > eta0
        pn, qn = conv[n]; th = pn - qn * DELTA
        pn1, qn1 = conv[n + 1]; th1 = pn1 - qn1 * DELTA
        if abs(th) > eta0 and abs(th1) <= eta0: break
    J = int(ceil(Kmax * abs(th) + eta0 * qn)) + 2
    pts = []
    for j in range(-J, J + 1):
        # need 0 < i th + j th1 < eta0
        a_, b_ = (0 - j * th1) / th, (eta0 - j * th1) / th
        lo, hi = min(a_, b_), max(a_, b_)
        for i in range(int(floor(lo)), int(ceil(hi)) + 1):
            L = i * th + j * th1
            K = i * qn + j * qn1; P = i * pn + j * pn1
            if 0 < L < eta0 and 1 <= K <= Kmax: pts.append((K, P, L))
    return sorted(set(pts)), (qn, qn1, J)

if __name__ == "__main__":
    grid = load_grid(sys.argv[1]); B = make_B(grid)
    for m in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
        e = kmax(m, B); Kmax = mpf(2) ** e
        eta0 = m / (LN2 * X0)
        pts, info = strip_points(eta0, Kmax)
        worst = 0; ok = True
        for K, P, L in pts:
            Lam = L * LN2
            n0max = n0_bound(m, K, Lam)
            if n0max <= X0 + 1:
                continue                                    # least element would be <= 2^71
            x0max = log(n0max + 1) / LN2
            C = chain_sum(m, x0max, B)[0]
            worst = max(worst, C / K)
            if C >= K: ok = False; print(f"  m={m}: NOT excluded: K={K} P={P} x0max={mp.nstr(x0max,8)} C/K={mp.nstr(C/K,6)}")
        print(f"m={m}: Kmax=2^{e}, strip points={len(pts)}, worst C/K={mp.nstr(worst,5)} -> {'EXCLUDED' if ok else 'open'}", flush=True)
