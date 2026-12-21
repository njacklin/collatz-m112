# How b4check computes B_4(N)

T(x) = x/2 for even x and (3x+1)/2 for odd x. For odd x, the *rise* ρ(x) = v₂(x+1) is the number of consecutive odd
iterates starting at x. After the rise comes the even number 3^k (x+1)/2^k − 1. Its *halving count* h is its 2-adic
valuation, and dividing by 2^h gives the next odd value. B_4(N) is the largest k₀+k₁+k₂+k₃ over odd n < 2^N.

The program does not use the parametrisation, the key or the joint table of Section 5 of the paper. It uses no index
or table of any kind. It visits every leaf of the tree below and screens each leaf on its own with the test in §3.
Every n whose total reaches the threshold is rebuilt as an actual integer and checked by iterating T directly with
plain big-integer arithmetic (§5).

## 1. Classes

A *class* is the set n = R + 2^M z, 0 ≤ z < 2^L, where every element has the same first d rises and halving counts.
We have R < 2^M, and n < 2^N exactly when z < 2^(N−M). So a class that is cut out from the odd n < 2^N has
L = N − M free bits. L = 0 means a single element. The current odd value of the element z is X + 2·3^o z, where
o is the sum of the rises so far. Put A = (X+1)/2, I_o = 3^(−o) ∈ Z₂, and

    g = −A·I_o  (a 2-adic integer).

Then x + 1 = 2·3^o (z − g), so **the next rise is 1 + v₂(z − g)**.

The root is n = 1 + 2z, z < 2^(N−1): R = 1, M = 1, o = 0, X = 1, and g = −1.

## 2. One step: rise k = j+1, then halving count h = e+1

Write b_t(x) for bit t of x, and set φ(x, t) = (1 − b_t(x)) − ⌊x/2^t⌋, which is an odd 2-adic integer.

* **Rise exactly j+1** means v₂(z − g) = j. That is z ≡ c (mod 2^(j+1)) with c = (g + 2^j) mod 2^(j+1).
  Write z = c + 2^(j+1) z₁. After the rise the value is y = 3^(o′)(z − g)/2^j − 1, where o′ = o + j + 1.
  With q = (c − g)/2^j = φ(g, j), this is y = 3^(o′)(q + 2z₁) − 1.
* Put **F = (I_(o′) − q)/2**. Since q + 2F = I_(o′), y = 2·3^(o′)(z₁ − F). So **the halving count is 1 + v₂(z₁ − F)**.
* **Halving count exactly e+1** means z₁ ≡ d (mod 2^(e+1)) with d = (F + 2^e) mod 2^(e+1). Write z₁ = d + 2^(e+1) z₂.
  The next odd value is x′ = 3^(o′)(φ(F, e) + 2z₂), so the new class has
  **g′ = −(φ(F, e) + I_(o′))/2**, o′ = o + j + 1, M′ = M + j + e + 2 and R′ = R + 2^M (c + 2^(j+1) d).

**Partition.** If z < 2^L, then v₂(z − g) takes each value j < L on a subclass with L − j − 1 free bits. The only
z left over is z = g mod 2^L, for which v₂(z − g) = j* is the lowest set bit of g at position L or above. That z
is a single element, a class with L = 0. The same holds for e. So the children of a class are j = 0 … L−1 plus j*,
and for each of those, e = 0 … L₁−1 plus e*. Together they cover every element exactly once.

**The last rise.** In a class at depth 3, max over z < 2^L of v₂(z − g) is the lowest set bit of g at position L or
above. The value z = g mod 2^L attains it, and nothing larger is possible below 2^L. So the leaf's best total is
k₀ + k₁ + k₂ + 1 + J, where J = lowbit_{≥L}(g₃).

There is no case analysis on the size of U as in the paper, because the bound on z is always exactly 2^L.

## 3. Screening a leaf (the only shortcut)

Fix a depth-2 class and j, so F and o′ are fixed, and let L₁ = L − j − 1. For a normal e (0 ≤ e < L₁), the leaf
has L₃ = L₁ − e − 1. It can reach the threshold θ only if J ≥ need = θ − s₃ − 1, where s₃ = k₀ + k₁ + k₂. That
means bits [L₃, need) of g₃ are all zero. Write Y = φ(F, e) + I_(o′), so that g₃ = −Y/2. The condition then says
bits [p, need + 1) of −Y are zero, where p = L₃ + 1 = L₁ − e ≥ 1.

Now −Y = 2⌊F/2^(e+1)⌋ − I_(o′) − σ, with σ = 1 − 2b_e(F) = ±1. For any integers a, i and σ = ±1,

    ⌊(a − i − σ)/2^p⌋ − ⌊a/2^p⌋ + ⌊i/2^p⌋  ∈  {−1, 0, 1},

because (a mod 2^p) − (i mod 2^p) − σ lies in [−2^p, 2^p]. Also ⌊2⌊F/2^(e+1)⌋/2^p⌋ = ⌊F/2^(L₁)⌋, which does not
depend on e. Take K ≤ need + 1 − p bits, so the K-bit windows Fw = bits [L₁, L₁+K) of F and Iw = bits [p, p+K) of
I_(o′) are defined. Then the leaf can reach θ only if

    (Fw − Iw) mod 2^K  ∈  {0, 1, 2^K − 1}.

Every leaf that passes this test is evaluated exactly. need + 1 − p = θ − N + (M₂ − s₂) + e is smallest at e = 0,
so the program uses K = min(θ − N + M₂ − s₂, 56). It also first tests the low 16 bits of the same window, which is
a weaker necessary condition.

This is a necessary condition checked leaf by leaf. Nothing is grouped across different (j, e) or across nodes.
The overflow leaf e* has a single element, and the program tests it exactly from the low 64 bits of Y.

**Audits.** In one of every 4096 (node, j) loops, the program evaluates one leaf exactly, whether or not it passed.
It checks the identity above on real data, and it checks that a leaf reaching θ passed the screen. It stops with
FATAL if either check fails. The `--exact` option turns the screen off and evaluates every leaf exactly. The self
test runs both modes against brute force.

## 4. The threshold

Every leaf whose total is ≥ θ is recorded. So if anything at all reaches θ, the largest total recorded is exactly
B_4(N). That holds whatever θ is: θ affects only speed and whether anything is found. By default, θ is the largest
value already proved at a smaller N in results.txt, re-verified from its witness. That value is ≤ B_4(N) because
B_4 is nondecreasing. Without such a value the program uses N + 3, because n = 2^N − 1 has k₀ = N. The table in
grid4.txt is **not** an input. It is used only by compare.sh, after the run.

## 5. Exactness

2-adic numbers are stored modulo 2^prec. The program tracks prec through every shift and never reads a bit at or
above prec. If a lowest-set-bit search would have to go beyond prec, the class's single best element is rebuilt
and handled by direct iteration (counted as a *fallback*; expect 0). The table 3^(−o) is built by multiplying by
3^(−1) = …AAAB, and checked by verifying 3·I_o = I_(o−1).

For each recorded leaf, the element n = R₃ + 2^(M₃)(g₃ mod 2^(L₃)) is rebuilt. The program checks n < 2^N and n
odd, then iterates T on n directly (multiply by 3, add 1, shift). The four rises and three halving counts must
equal the tree's path, and the total must equal the tree's total. If not, it stops with FATAL. The witness printed
in results.txt is the smallest n that attains B_4(N), and it is verified again in the same way when the file is read.
