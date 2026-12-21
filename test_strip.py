"""Check strip_points against a direct scan over every K for small Kmax and wide strips."""
from exclude import *
import random
for eta0, Kmax in [(mpf('1e-3'), 10**6), (mpf('3e-5'), 3*10**6), (mpf('2e-6'), 5*10**6)]:
    pts, info = strip_points(eta0, mpf(Kmax))
    fast = {(int(K), int(P)) for K, P, L in pts}
    mp.dps = 40
    brute = set()
    for K in range(1, Kmax + 1):
        P = int(ceil(K * DELTA)); L = P - K * DELTA
        if L < eta0: brute.add((K, P))
    mp.dps = 120
    print(mp.nstr(eta0, 3), Kmax, len(fast), len(brute), 'MATCH' if fast == brute else 'DIFF')
