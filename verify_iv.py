"""Rigorous re-check of the exclusion of m-cycles, m <= M, with outward-rounded arithmetic.

Same argument as exclude.py / exclude_r.py, but every quantity that enters a decision is a proven bound:
  * delta, ln 2, ln 3, Lambda = P ln2 - K ln3, R(K), v, 2^v, the window bound on n_0 and log2(n_0+1)
    are computed with mpmath interval arithmetic (mpmath.iv, 600-bit endpoints, outward rounding);
  * the chain Y_t (only additions, subtractions of exact integers, multiplications by positive
    constants and min) runs in binary64, and every operation is followed by nextafter(., +inf), so each
    computed value is >= the exact value of the same expression (round-to-nearest error <= ulp/2);
    DUP and ETA are binary64 numbers proven >= delta and >= eta;
  * the final tests compare a proven upper bound with an exact integer (Python int/float compare is exact).
  * The lattice-point enumeration keeps every point that is not provably outside the strip.
Only the choice of m2 in the window bound uses unproven floating point, and any m2 gives a valid bound.

Usage: python3 verify_iv.py m1 m2 2=grid2 3=grid3 4=grid4   ->  one line per m, 'PROVED' or 'FAILED'.
"""
import sys, math, bisect
from mpmath import mp, iv, mpf
iv.prec = 600
mp.prec = 600
UP = math.inf
def lo_(x): return mpf(x.a)
def hi_(x): return mpf(x.b)
def up(x): return math.nextafter(x, UP)
def fup(x):
    """binary64 number >= x (x an mpf or an iv interval: its upper end)."""
    b = x.b if hasattr(x, 'b') else x
    b = mpf(b)
    f = float(b)
    while mpf(f) < b: f = up(f)
    return f
def fdown(x):
    a = mpf(x.a if hasattr(x, 'a') else x)
    f = float(a)
    while mpf(f) > a: f = math.nextafter(f, -UP)
    return f

LN2 = iv.log(2); LN3 = iv.log(3); DELTA = LN3 / LN2
DUP = fup(DELTA)                       # binary64 >= delta
ETA_EXACT = iv.mpf('1.45') * iv.mpf(2) ** -71
ETA = fup(ETA_EXACT)                   # >= 1.45 * 2^-71  >= log2(1 + 2^-71)
assert hi_(iv.log(1 + iv.mpf(2) ** -71) / LN2) < lo_(ETA_EXACT)
X0 = 2 ** 71
DM1 = up(DUP - 1.0)                     # >= delta - 1

GR = {}
def Bgrid(r, Y):
    Ns, Bs = GR[r]; i = bisect.bisect_left(Ns, Y)
    return Bs[i] if i < len(Ns) else None

def chain_up(m, x0):
    """Upper bound for sum_{t<m} Y_t, Y_0 = x0 (binary64 upper bound for x_0)."""
    Y = [x0]
    for t in range(1, m):
        nxt = up(up(up(DUP * Y[-1]) - 1.0) + ETA)
        for r in GR:
            if t - r >= 0:
                b = Bgrid(r, Y[t - r])
                if b is not None:
                    c = up(up(up(Y[t - r] + up(DM1 * b)) - r) + up(r * ETA))
                    if c < nxt: nxt = c
        Y.append(nxt)
    s = 0.0
    for y in Y: s = up(s + y)
    return s

def R_up(m, K):
    """binary64 >= log2(m exp(13.3 (0.46057 + ln K)) + 1)   (Rhin via Simons-de Weger Lemma 12, x_0 < R)."""
    v = iv.log(m * iv.exp(iv.mpf('13.3') * (iv.mpf('0.46057') + iv.log(K))) + 1) / LN2
    return fup(v)

def kmax(m, floor_e=64):
    geo = 0.0; p = 1.0
    for t in range(m): geo = up(geo + p); p = up(p * DUP)
    c = fup(iv.log(m) / LN2 + iv.mpf('13.3') * iv.mpf('0.46057') / LN2 + 1)
    e_ok = None
    for e in range(1, 3000):
        if up(geo * up(c + fup(iv.mpf('13.3') * (e + 1)))) < 2.0 ** e:
            # tail test: holds for this e and (by induction) all larger e
            return max(floor_e, e_ok if e_ok is not None else e)
        good = chain_up(m, R_up(m, 2 ** (e + 1))) < 2 ** e
        if good and e_ok is None: e_ok = e
        if not good: e_ok = None
    raise RuntimeError

def convergents(n=90):
    # continued fraction of delta from a high-precision point value, then each convergent is
    # verified to alternate around the interval DELTA (so the basis property is exact).
    x = mp.log(3) / mp.log(2); a = []
    for _ in range(n):
        ai = int(mp.floor(x)); a.append(ai); x = 1 / (x - ai)
    p0, p1, q0, q1 = 1, a[0], 0, 1; out = [(p1, q1)]
    for ai in a[1:]:
        p0, p1 = p1, ai * p1 + p0; q0, q1 = q1, ai * q1 + q0; out.append((p1, q1))
    return out

def strip_points(eta0, Kmax):
    """Superset of all (K, P), 1 <= K <= Kmax, with 0 < P - K delta < eta0 (eta0 an iv upper bound).
    Basis (q_n,p_n), (q_{n+1},p_{n+1}) of Z^2 (det = +-1, checked exactly)."""
    conv = convergents()
    for n in range(len(conv) - 1):
        pn, qn = conv[n]; pn1, qn1 = conv[n + 1]
        th = pn - qn * DELTA; th1 = pn1 - qn1 * DELTA
        if lo_(abs(th)) > hi_(eta0) and hi_(abs(th1)) <= lo_(eta0): break
    assert abs(qn * pn1 - pn * qn1) == 1
    assert (lo_(th) > 0 and hi_(th1) < 0) or (hi_(th) < 0 and lo_(th1) > 0)   # opposite signs, proven
    J = int(mp.ceil(Kmax * hi_(abs(th)) + hi_(eta0) * qn)) + 2
    pts = []
    for j in range(-J, J + 1):
        a_ = (0 - j * th1) / th; b_ = (eta0 - j * th1) / th
        lo = min(lo_(a_), lo_(b_)); hi = max(hi_(a_), hi_(b_))
        for i in range(int(mp.floor(lo)) - 1, int(mp.ceil(hi)) + 2):
            K = i * qn + j * qn1; P = i * pn + j * pn1
            if not (1 <= K <= Kmax): continue
            L = P - K * DELTA
            if hi_(L) <= 0 or lo_(L) >= hi_(eta0): continue          # provably outside the strip
            pts.append((K, P))
    return sorted(set(pts))

def best_m2_float(m, K, Lam):
    d = math.log2(3); best = (m / Lam, 0); G = 0.0
    for m2 in range(1, m):
        G += d ** (m2 - 1); v = m2 * K / (m * G)
        room = Lam - (m2 / (2.0 ** v - 1) if v < 1000 else 0.0)
        if room > 0:
            b = (m - m2) / room
            if b < best[0]: best = (b, m2)
    return best[1]

_G = {}
def n0_upper(m, K, P, m2):
    """iv upper bound U with n_0 < U (window bound with this m2; m2 = 0 is the plain bound)."""
    Lam = P * LN2 - K * LN3
    assert lo_(Lam) > 0, (K, P)
    if m2 == 0: return m / Lam
    if (m, m2) not in _G: _G[(m, m2)] = sum(DELTA ** d for d in range(m2))
    G = _G[(m, m2)]
    v = m2 * iv.mpf(K) / (m * G)
    term = m2 / (iv.mpf(2) ** v - 1)
    room = Lam - term
    if lo_(room) <= 0: return None
    return (m - m2) / room

if __name__ == "__main__":
    m1, m2a = int(sys.argv[1]), int(sys.argv[2])
    for a in sys.argv[3:]:
        k, path = a.split('=')
        g = sorted(tuple(map(int, l.split()[:2])) for l in open(path) if l.strip())
        GR[int(k)] = ([n for n, _ in g], [b for _, b in g])
    allok = True
    for m in range(m1, m2a + 1):
        e = kmax(m); Kmax = 2 ** e
        eta0 = m / (LN2 * iv.mpf(X0))
        pts = strip_points(eta0, Kmax)
        worst = 0.0; bad = []; small = 0; wK = None
        for K, P in pts:
            Lf = float(mp.mpf(P) * mp.log(2) - K * mp.log(3))
            choice = best_m2_float(m, float(K), Lf)
            U = n0_upper(m, K, P, choice)
            if U is None: U = n0_upper(m, K, P, 0)
            if hi_(U) <= X0 + 1: small += 1; continue
            x0 = fup(iv.log(U + 1) / LN2)
            C = chain_up(m, x0)
            if C / K > worst: worst = C / K; wK = K
            if not (C < K): bad.append(K)
        ok = not bad; allok &= ok
        print(f"m={m}: Kmax=2^{e}, points={len(pts)} (n0<=2^71: {small}), worst C/K <= {worst:.6f} (K={wK}), "
              f"{'PROVED' if ok else 'FAILED ' + str(bad[:3])}", flush=True)
    print("ALL PROVED" if allok else "SOME FAILED")
