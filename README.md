# collatz-m112

Code and data for the paper "An independent verification that there are no Collatz m-cycles with m <= 112"
by Neil A. Jacklin. License: MIT (see `LICENSE`).

Tested with gcc 13.3, GMP 6.3, Python 3.13 and mpmath 1.4.1 on Linux x86-64 (b4check also on Apple M1).
The C programs use only the standard library, except `brise.c` and `b3fast.c`, which need GMP (`-lgmp`).
Every output file the paper relies on is committed, so each one can be regenerated and compared.
`sha256sums.txt` lists checksums of the files as released (`make checksums`).

## Quick check

```sh
pip install -r requirements.txt   # mpmath
make                              # builds every program (macOS: make ARCH=-mcpu=native)
make verify                       # rigorous interval run for m = 1..112, compared with verify_iv_m1_112.txt
make controls                     # the three runs that should FAIL (see below)
```

`make verify` takes about two minutes on one core and reads only the committed tables. The rest of this file
says how to regenerate those tables. Building by hand instead of with make:

```sh
for f in tworise brute_r b3nm b3idx bridx b4tab; do gcc -O3 -march=native -o $f $f.c; done
for f in brise b3fast; do gcc -O3 -march=native -o $f $f.c -lgmp; done
gcc -O3 -march=native -pthread -o b4check b4check.c   # macOS: cc -O3 -mcpu=native -pthread ...
```

## Rise-bound tables (Section 5)

| File | What it computes |
|---|---|
| tworise.c, tworise.py | exact B_2(N): `./tworise N...` prints `N B_2(N) a l` |
| brute.py, brute_r.c | brute force for small N: `./brute_r r Nmax` |
| brise.c | plain GMP 2-adic recursion, any r (slow): `./brise r N1 N2` |
| b3fast.c | B_3(N), GMP, with window pruning of the innermost loop (the "pruned" GMP program of Section 5.3): `./b3fast N...` |
| b3nm.c | B_3(N), multiplication-free version of b3fast.c, no index: `./b3nm N...` |
| b3idx.c | B_3(N), b3nm.c plus a 12-bit window index (production program for grid3.txt): `./b3idx N...` |
| bridx.c | the same search for general r, with an optional seed `N:S`. With r = 4 this is the plain search that does not use the joint table |
| b4tab.c | B_r(N) with the joint table (Proposition and Corollary in Section 5.2): `./b4tab 4 N:seed`, seed = B_3(N)+1. `NOIDX=1` turns the table off |
| b4check.c | independent exhaustive B_4(N): no joint table, no index; every leaf visited, every recorded witness checked by direct iteration (Section 5.3; derivation in b4check_METHOD.md): `./b4check -j THREADS -o results.txt N...` |
| b4check_results.txt | b4check output for all 79 grid points (Apple M1, about 15 hours); equal to grid4.txt everywhere |
| grid_dense.txt | B_2: every N in 70..1200 plus Alick's grid points up to 23,446 |
| alick_grid_hi.txt, my_grid.txt | Alick's published B_2 values and ours at the same N (all equal) |
| grid3.txt | B_3, 177 values, N = 70..3169 |
| grid4.txt | B_4, 79 values, N = 70..620 |
| plain4_check.txt | B_4 from the plain search (`bridx 4`) at every grid point N <= 200; identical to grid4.txt there |

Regenerating the tables (each line of output is `N value`):

```sh
for N in $(cut -d' ' -f1 grid_dense.txt); do ./tworise $N | cut -d' ' -f1,2; done > grid_dense.new
for N in $(cut -d' ' -f1 grid3.txt);      do ./b3idx $N; done                   > grid3.new
awk 'NR==FNR{b3[$1]=$2; next} {print $1":"b3[$1]+1}' grid3.txt grid4.txt \
  | xargs -n1 ./b4tab 4 2>/dev/null                                                > grid4.new
awk 'NR==FNR{b3[$1]=$2; next} $1<=200{print $1":"b3[$1]+1}' grid3.txt grid4.txt \
  | xargs -n1 ./bridx 4                                                            > plain4_check.new
```

Single-core times for b4tab: N = 400 about 94 s, N = 600 about 10 minutes. The plain search `bridx 4` takes about
1 minute at N = 120 and grows roughly like N^5, so it is practical only for small N.
The large B_2 points (N up to 23,446) and B_3 points (N up to 3169) take much longer than the small ones.

## Exclusion (Sections 4 and 6)

| File | What it does |
|---|---|
| verify_iv.py | the rigorous run: interval arithmetic plus directed rounding. `python3 verify_iv.py 1 112 2=grid_dense.txt 3=grid3.txt 4=grid4.txt` (about two minutes on one core) |
| verify_iv_m1_112.txt, verify_iv_m1_113.txt | its output (m = 113 is reported FAILED, as expected). The m = 1..112 file was written before verify_iv.py began printing the `(K=...)` field; otherwise the two agree line for line |
| exclude.py, exclude_r.py | the same argument in 120-digit mpmath (non-interval); outputs run3_mp_m102_109.txt, run4_mp_m110_112.txt |
| exclude_fast.py | double-precision screening version; output run4_fast_m1_112.txt |
| test_strip.py, test_chain.py | checks of the strip enumeration against a direct scan, and of the chain bound on real trajectories |

Controls that should fail:

```sh
python3 verify_iv.py 102 102 2=grid_dense.txt                          # FAILED, ratio 1.153
python3 verify_iv.py 110 112 2=grid_dense.txt 3=grid3.txt              # FAILED without B_4
python3 verify_iv.py 113 113 2=grid_dense.txt 3=grid3.txt 4=grid4.txt  # FAILED, ratio 1.4296
```
