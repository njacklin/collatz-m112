"""Sanity test of the chain bounds (C)-(D) on real trajectories: for random odd n with long initial
runs (n = 2^a t - 1, to stress the bound), follow the successive local minima and check
x_t <= Y_t and sum of run lengths <= chain sum, while all minima stay above 2^71."""
import random
from exclude import *
B = make_B(load_grid('grid_full.txt'))
def orun(x): return ((x + 1) & -(x + 1)).bit_length() - 1
def nxt(n):
    a = orun(n); t = (n + 1) >> a; P = 3**a * t - 1
    return P >> ((P & -P).bit_length() - 1)
random.seed(1); worst = 0; tests = 0
for trial in range(3000):
    N = random.randint(72, 3000); a = random.randint(1, N - 1)
    n = (random.getrandbits(N - a) | 1) * 2**a - 1
    if n < 2**71: continue
    ms, ks = [n], [orun(n)]
    for _ in range(40):
        n = nxt(n); ms.append(n); ks.append(orun(n))
    L = 0
    while L < len(ms) and ms[L] > 2**71: L += 1     # bounds need all minima above 2^71
    if L < 3: continue
    x0 = log(ms[0] + 1) / LN2
    tot, Y = chain_sum(L, x0, B)
    for t in range(L):
        r = (log(ms[t] + 1) / LN2) / Y[t]
        assert r <= 1, (trial, t)
        worst = max(worst, r)
    assert sum(ks[:L]) <= tot
    tests += 1
print("trajectories tested:", tests, " max x_t/Y_t:", mp.nstr(worst, 6))
