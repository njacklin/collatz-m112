"""Brute force M(N) by iterating the map for every odd n < 2^N."""
import sys
def orun(x): return ((x + 1) & -(x + 1)).bit_length() - 1
def nxt(n):
    a = orun(n); t = (n + 1) >> a; P = 3**a * t - 1
    return P >> (((P & -P).bit_length()) - 1)
for N in range(1, int(sys.argv[1]) + 1):
    print(N, max(orun(n) + orun(nxt(n)) for n in range(1, 1 << N, 2)))
