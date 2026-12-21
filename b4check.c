/* b4check.c -- independent exhaustive computation of the four-rise bound
 *
 *   B_4(N) = max { k0+k1+k2+k3 : n odd, n < 2^N }
 *
 * where k_t is the length of the t-th maximal run of odd iterates of T(x) = x/2, (3x+1)/2
 * starting at n.  The program does NOT use the joint table of the paper (Proposition 11 /
 * Corollary 12) or any index.  It visits every leaf of the search tree (every choice of the
 * first three rises and halving runs), see METHOD.md for the derivation.
 *
 * Every n whose total reaches the threshold is rebuilt as an actual integer and re-checked
 * by iterating the Collatz map directly with plain big-integer arithmetic.
 *
 * Build:  cc -O3 -mcpu=native -pthread -o b4check b4check.c      (macOS / Apple clang)
 *         gcc -O3 -march=native -pthread -o b4check b4check.c    (Linux)
 * Usage:  see README.md, or run ./b4check with no arguments.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#include <errno.h>
#include <sys/stat.h>
#include <fcntl.h>

#define VERSION "b4check 1.0"
#define WM 22            /* words of a 2-adic number (+2 padding words below) */
#define CAP 128          /* bits of precision kept beyond the free bits of a node */
#define RWM 14           /* words of the residue R (< 2^N) */
#define DW 80            /* words for direct iteration */
#define KMAX 56          /* widest screening window */

typedef unsigned __int128 u128;

/* ---------------------------------------------------------------- 2-adic numbers */
typedef struct { uint64_t w[WM + 2]; int prec; } adic;   /* known modulo 2^prec */

static int N, THR, EXACT, NTHREADS = 1, AUDIT_SHIFT = 12;
static int PREC0;                       /* precision at the root, bits */
static int OMAX;
static uint64_t *I3;
static uint16_t *W16; static int W16P;  /* W16[o*W16P + p] = bits [p, p+16) of 3^-o */                    /* I3[o*(WM+2) ...] = 3^-o mod 2^(64 WM) */
#define IV(o) (I3 + (size_t)(o) * (WM + 2))

static inline int nwords(int prec) { return (prec + 63) >> 6; }
static inline int bitof(const uint64_t *a, int p) { return (a[p >> 6] >> (p & 63)) & 1; }
static inline uint64_t get64(const uint64_t *a, int p) {   /* bits [p, p+64) */
  int i = p >> 6, s = p & 63;
  return s ? (a[i] >> s) | (a[i + 1] << (64 - s)) : a[i];
}
static void fatal(const char *msg) { fprintf(stderr, "FATAL: %s\n", msg); exit(3); }

/* lowest set bit of x at position >= L, or -1 if none below x->prec */
static int lowbit_ge(const adic *x, int L) {
  if (L < 0) L = 0;
  if (L >= x->prec) return -1;
  int i = L >> 6;
  uint64_t v = x->w[i] & (~0ULL << (L & 63));
  for (;;) {
    if (v) { int p = i * 64 + __builtin_ctzll(v); return p < x->prec ? p : -1; }
    if (++i * 64 >= x->prec) return -1;
    v = x->w[i];
  }
}

/* phi(x,t) = (1 - bit_t(x)) - (x >> t).  Known modulo 2^(prec - t). */
static void phi(adic *out, const adic *x, int t) {
  if (t >= x->prec) fatal("phi: precision");
  int pr = x->prec - t, nw = nwords(pr);
  uint64_t c = 2 - bitof(x->w, t);              /* -(y) + (1-b) = ~y + 1 + (1-b) */
  for (int i = 0; i < nw; i++) {
    uint64_t s = ~get64(x->w, t + 64 * i) + c;
    c = (s < c);
    out->w[i] = s;
  }
  out->w[nw] = out->w[nw + 1] = 0;
  out->prec = pr;
}
/* out = (I - q) / 2  (exact: I - q is even) */
static void half_I_minus(adic *out, int o, const adic *q) {
  const uint64_t *I = IV(o);
  int pr = q->prec < 64 * WM ? q->prec : 64 * WM, nw = nwords(pr);
  uint64_t t[WM + 3], br = 0;
  for (int i = 0; i <= nw && i < WM + 2; i++) {
    uint64_t a = I[i], b = q->w[i];
    uint64_t d = a - b - br; br = (a < b) || (a - b < br); t[i] = d;
  }
  if (t[0] & 1) fatal("I - q odd");
  for (int i = 0; i < nw; i++) out->w[i] = (t[i] >> 1) | (t[i + 1] << 63);
  out->w[nw] = out->w[nw + 1] = 0;
  out->prec = pr - 1;
}
/* out = -(Q + I) / 2  (exact: Q + I is even) */
static void neg_half_plus_I(adic *out, int o, const adic *Q) {
  const uint64_t *I = IV(o);
  int pr = Q->prec < 64 * WM ? Q->prec : 64 * WM, nw = nwords(pr);
  uint64_t t[WM + 3], c = 0;
  for (int i = 0; i <= nw && i < WM + 2; i++) {
    u128 s = (u128)I[i] + Q->w[i] + c; t[i] = (uint64_t)s; c = (uint64_t)(s >> 64);
  }
  if (t[0] & 1) fatal("Q + I odd");
  uint64_t b = 1;                                 /* negate: ~t + 1 */
  for (int i = 0; i <= nw && i < WM + 2; i++) { uint64_t s = ~t[i] + b; b = (s < b); t[i] = s; }
  for (int i = 0; i < nw; i++) out->w[i] = (t[i] >> 1) | (t[i + 1] << 63);
  out->w[nw] = out->w[nw + 1] = 0;
  out->prec = pr - 1;
}
static void cap_prec(adic *x, int L) {
  int lim = (L > 0 ? L : 0) + CAP;
  if (x->prec > lim) x->prec = lim;
}

/* ------------------------------------------------------------- residues R < 2^N */
typedef struct { uint64_t w[RWM]; } res_t;
static void res_setbit(res_t *r, int p) { if (p >= 64 * RWM) fatal("R overflow"); r->w[p >> 6] |= 1ULL << (p & 63); }
/* r |= (x mod 2^nb) << pos.  The bit ranges never overlap the bits already set. */
static void res_or_bits(res_t *r, int pos, const uint64_t *x, int nb) {
  for (int k = 0; k < nb; k += 64) {
    int take = nb - k < 64 ? nb - k : 64;
    uint64_t v = get64(x, k); if (take < 64) v &= (1ULL << take) - 1;
    if (!v) continue;
    int p = pos + k, i = p >> 6, s = p & 63;
    if (i >= RWM) fatal("R overflow");
    r->w[i] |= v << s;
    if (s && (v >> (64 - s))) { if (i + 1 >= RWM) fatal("R overflow"); r->w[i + 1] |= v >> (64 - s); }
  }
}
static int res_bitlen(const res_t *r) {
  for (int i = RWM - 1; i >= 0; i--) if (r->w[i]) return 64 * i + 64 - __builtin_clzll(r->w[i]);
  return 0;
}
static int res_cmp(const res_t *a, const res_t *b) {
  for (int i = RWM - 1; i >= 0; i--) if (a->w[i] != b->w[i]) return a->w[i] > b->w[i] ? 1 : -1;
  return 0;
}
static void res_hex(const res_t *r, char *buf) {
  int i = RWM - 1; while (i > 0 && !r->w[i]) i--;
  char *p = buf; p += sprintf(p, "%llx", (unsigned long long)r->w[i]);
  for (i--; i >= 0; i--) p += sprintf(p, "%016llx", (unsigned long long)r->w[i]);
}
static int res_parse(res_t *r, const char *s) {
  memset(r, 0, sizeof *r);
  int len = strlen(s), bit = 0;
  for (int i = len - 1; i >= 0; i--, bit += 4) {
    int c = s[i], v = (c >= '0' && c <= '9') ? c - '0' : (c >= 'a' && c <= 'f') ? c - 'a' + 10 : -1;
    if (v < 0) return -1;
    if (v && bit >= 64 * RWM) return -1;
    if (v) r->w[bit >> 6] |= (uint64_t)v << (bit & 63);
  }
  return 0;
}

/* ------------------------------------------- direct iteration (independent check) */
/* rises k[0..3] and halvings h[0..2] of odd n, by plain big-integer arithmetic */
static int direct_rises(const res_t *n, int k[4], int h[3]) {
  uint64_t x[DW]; memset(x, 0, sizeof x); memcpy(x, n->w, sizeof n->w);
  if (!(x[0] & 1)) fatal("direct: even n");
  int tot = 0;
  for (int t = 0; t < 4; t++) {
    /* x odd: x + 1 */
    uint64_t c = 1; for (int i = 0; i < DW && c; i++) { x[i] += c; c = (x[i] == 0); }
    int a = 0; while (x[a >> 6] == 0) { a += 64; if (a >= 64 * DW) fatal("direct: zero"); }
    a += __builtin_ctzll(x[a >> 6]);
    k[t] = a; tot += a;
    if (t == 3) break;
    /* x = (x >> a) * 3^a - 1 */
    { int ws = a >> 6, bs = a & 63;
      for (int i = 0; i < DW; i++) {
        uint64_t lo = i + ws < DW ? x[i + ws] : 0, hi = i + ws + 1 < DW ? x[i + ws + 1] : 0;
        x[i] = bs ? (lo >> bs) | (hi << (64 - bs)) : lo; } }
    for (int r = 0; r < a; r++) {
      uint64_t cy = 0;
      for (int i = 0; i < DW; i++) { u128 s = (u128)x[i] * 3 + cy; x[i] = (uint64_t)s; cy = (uint64_t)(s >> 64); }
      if (cy || x[DW - 1] >> 60) fatal("direct: overflow");
    }
    { uint64_t b = 1; for (int i = 0; i < DW && b; i++) { b = (x[i] == 0); x[i] -= 1; } }
    int e = 0; while (x[e >> 6] == 0) { e += 64; if (e >= 64 * DW) fatal("direct: zero"); }
    e += __builtin_ctzll(x[e >> 6]);
    h[t] = e;
    { int ws = e >> 6, bs = e & 63;
      for (int i = 0; i < DW; i++) {
        uint64_t lo = i + ws < DW ? x[i + ws] : 0, hi = i + ws + 1 < DW ? x[i + ws + 1] : 0;
        x[i] = bs ? (lo >> bs) | (hi << (64 - bs)) : lo; } }
  }
  return tot;
}

/* ------------------------------------------------------------------ search state */
typedef struct {            /* class: n = R + 2^M z, 0 <= z < 2^L (L = 0: z = 0 only) */
  adic g;                   /* the next rise of the class element is 1 + v2(z - g) */
  int o, M, L, s;           /* o = sum of rises so far = s */
  res_t R;
  int path[6];              /* k0 h0 k1 h1 k2 h2 */
} node_t;

typedef struct {            /* per work item / per thread tallies */
  int best; res_t bestn; long long nbest;
  long long nrec, leaves, cand, exact, fallback, audits;
} tally_t;

static void tally_record(tally_t *t, int tot, const res_t *n) {
  t->nrec++;
  if (tot > t->best) { t->best = tot; t->bestn = *n; t->nbest = 1; }
  else if (tot == t->best) { t->nbest++; if (res_cmp(n, &t->bestn) < 0) t->bestn = *n; }
}

/* Check an n (from the tree) by direct iteration; 'expect' >= 0 is the tree's total */
static void check_and_record(tally_t *t, const res_t *n, int expect, const int *path) {
  if (res_bitlen(n) > N) fatal("element has more than N bits");
  int k[4], h[3]; int tot = direct_rises(n, k, h);
  if (expect >= 0) {
    if (tot != expect) fatal("tree total differs from direct iteration");
    if (path) for (int i = 0; i < 3; i++)
      if (k[i] != path[2 * i] || h[i] != path[2 * i + 1]) fatal("tree path differs from direct iteration");
  }
  if (tot >= THR) tally_record(t, tot, n);
}

/* child class after choosing rise k = j+1 and halving h = e+1.  F = (I_{o+j+1} - phi(g,j))/2. */
static void make_child(const node_t *nd, int j, const adic *F, int e, int Lc, node_t *ch, int depth) {
  int o1 = nd->o + j + 1;
  adic Q; phi(&Q, F, e);
  neg_half_plus_I(&ch->g, o1, &Q);
  ch->o = o1; ch->s = nd->s + j + 1; ch->M = nd->M + j + e + 2; ch->L = Lc;
  ch->R = nd->R;
  res_or_bits(&ch->R, nd->M, nd->g.w, j);                       /* c = g mod 2^j ...      */
  if (!bitof(nd->g.w, j)) res_setbit(&ch->R, nd->M + j);         /*   + 2^j (1 - bit_j g)  */
  res_or_bits(&ch->R, nd->M + j + 1, F->w, e);                   /* d = F mod 2^e ...      */
  if (!bitof(F->w, e)) res_setbit(&ch->R, nd->M + j + 1 + e);    /*   + 2^e (1 - bit_e F)  */
  memcpy(ch->path, nd->path, sizeof ch->path);
  ch->path[2 * depth] = j + 1; ch->path[2 * depth + 1] = e + 1;
  cap_prec(&ch->g, Lc);
}

/* n of the element z = (x mod 2^L) of the class (R, M) */
static void element(const res_t *R, int M, const uint64_t *x, int L, res_t *n) {
  *n = *R; if (L > 0) res_or_bits(n, M, x, L);
}

/* Leaf: class (nd = depth-2 node) with choices j, e; last-level class has Lc free bits. */
static void exact_leaf(tally_t *t, const node_t *nd, int j, const adic *F, int e, int Lc) {
  t->exact++;
  node_t ch; make_child(nd, j, F, e, Lc, &ch, 2);
  int J = lowbit_ge(&ch.g, Lc);
  if (J < 0) {                    /* precision exhausted: the best element is z = g mod 2^Lc */
    t->fallback++;
    res_t n; element(&ch.R, ch.M, ch.g.w, Lc, &n);
    check_and_record(t, &n, -1, NULL);
    return;
  }
  int tot = ch.s + 1 + J;
  if (tot >= THR) {
    res_t n; element(&ch.R, ch.M, ch.g.w, Lc, &n);   /* z = g mod 2^Lc attains v2(z-g) = J */
    int path[6]; memcpy(path, ch.path, sizeof path);
    check_and_record(t, &n, tot, path);
  }
}

static uint64_t audit_ctr;   /* per-thread copy is in the worker; this is only a seed */

/* The last two levels from a depth-2 node */
static void process_depth2(tally_t *t, const node_t *nd, uint64_t *actr) {
  for (int jj = 0; jj <= nd->L; jj++) {
    int j, L1;
    if (jj < nd->L) { j = jj; L1 = nd->L - j - 1; }
    else {
      j = lowbit_ge(&nd->g, nd->L);
      if (j < 0) { t->fallback++; res_t n; element(&nd->R, nd->M, nd->g.w, nd->L, &n); check_and_record(t, &n, -1, NULL); continue; }
      L1 = 0;
    }
    int o1 = nd->o + j + 1;
    if (o1 >= OMAX) fatal("o too large");
    adic q, F; phi(&q, &nd->g, j); half_I_minus(&F, o1, &q);
    int s3 = nd->s + j + 1, need = THR - s3 - 1;     /* need: last rise must be >= need + 1 */
    if (L1 >= 1) {
      int K0 = need - L1 + 1;
      if (!EXACT && K0 >= 1) {
        int K = K0 < KMAX ? K0 : KMAX;
        uint64_t mask = (1ULL << K) - 1;
        if (L1 + K > F.prec) fatal("F window precision");
        uint64_t Fw = get64(F.w, L1) & mask;
        const uint64_t *I = IV(o1);
        long long cand = 0;
        if (K >= 16 && L1 + 32 <= W16P) {
          /* Prefilter on the low 16 bits of the window (a weaker necessary condition), 32
             positions p = L1 - e at a time; positions beyond L1 are masked off. */
          const uint16_t *w16 = W16 + (size_t)o1 * W16P;
          uint16_t f16 = (uint16_t)Fw;
          for (int p0 = 1; p0 <= L1; p0 += 32) {
            uint32_t m = 0;
            for (int i = 0; i < 32; i++) m |= (uint32_t)((uint16_t)(f16 - w16[p0 + i] + 1) <= 2) << i;
            if (L1 - p0 + 1 < 32) m &= (1U << (L1 - p0 + 1)) - 1;
            while (m) {
              int p = p0 + __builtin_ctz(m); m &= m - 1;
              uint64_t x = (Fw - get64(I, p)) & mask;
              if (((x + 1) & mask) <= 2) { cand++; exact_leaf(t, nd, j, &F, L1 - p, p - 1); }
            }
          }
        } else {
          for (int e = 0; e < L1; e++) {
            uint64_t x = (Fw - get64(I, L1 - e)) & mask;
            if (((x + 1) & mask) <= 2) { cand++; exact_leaf(t, nd, j, &F, e, L1 - e - 1); }
          }
        }
        if (((++*actr) & ((1ULL << AUDIT_SHIFT) - 1)) == 0) {
          /* audit one leaf of this loop: compute it exactly.  The window of -Y = 2 g3 must
             differ from Fw - Iw by -1, 0 or +1, and if the leaf reaches the threshold it must
             have passed the screen. */
          t->audits++;
          int e = (int)((*actr >> AUDIT_SHIFT) % (uint64_t)L1), p = L1 - e;
          uint64_t x = (Fw - get64(I, p)) & mask;
          node_t ch; make_child(nd, j, &F, e, p - 1, &ch, 2);
          int J = lowbit_ge(&ch.g, p - 1);
          if (J >= 0 && ch.s + 1 + J >= THR && ((x + 1) & mask) > 2) fatal("audit: screened-out leaf reaches threshold");
          uint64_t wy = get64(ch.g.w, p - 1) & mask;
          uint64_t dlt = (wy - x) & mask;
          if (!(dlt == 0 || dlt == 1 || dlt == mask)) fatal("audit: window identity failed");
        }
        t->leaves += L1; t->cand += cand;
      } else {
        for (int e = 0; e < L1; e++) exact_leaf(t, nd, j, &F, e, L1 - e - 1);
        t->leaves += L1; t->cand += L1;
      }
    }
    /* overflow halving run: the single element z1 = F mod 2^L1 */
    int e = lowbit_ge(&F, L1);
    t->leaves++;
    if (e < 0) {
      t->fallback++;
      node_t tmp = *nd; res_t n = nd->R;
      res_or_bits(&n, nd->M, nd->g.w, j); if (!bitof(nd->g.w, j)) res_setbit(&n, nd->M + j);
      res_or_bits(&n, nd->M + j + 1, F.w, L1); (void)tmp;
      check_and_record(t, &n, -1, NULL);
      continue;
    }
    /* cheap exact test on the low 64 bits: total = s3 + 1 + v2(g3), g3 = -Y/2,
       Y = phi(F,e) + I, so v2(g3) = v2(Y) - 1 and we need v2(Y) >= need + 1 */
    if (!EXACT && need + 1 >= 1) {
      uint64_t ylo = ~get64(F.w, e) + (2 - bitof(F.w, e)) + IV(o1)[0];
      uint64_t m = need + 1 < 64 ? (1ULL << (need + 1)) - 1 : ~0ULL;
      if (ylo & m) continue;
    }
    t->cand++;
    exact_leaf(t, nd, j, &F, e, 0);
  }
}

/* expand a node of depth 'depth' (0 or 1) into its children, calling fn on each */
typedef void (*child_fn)(const node_t *, void *);
static void expand(const node_t *nd, int depth, tally_t *t, child_fn fn, void *arg) {
  for (int jj = 0; jj <= nd->L; jj++) {
    int j, L1;
    if (jj < nd->L) { j = jj; L1 = nd->L - j - 1; }
    else {
      j = lowbit_ge(&nd->g, nd->L);
      if (j < 0) { t->fallback++; res_t n; element(&nd->R, nd->M, nd->g.w, nd->L, &n); check_and_record(t, &n, -1, NULL); continue; }
      L1 = 0;
    }
    if (nd->o + j + 1 >= OMAX) fatal("o too large");
    adic q, F; phi(&q, &nd->g, j); half_I_minus(&F, nd->o + j + 1, &q);
    for (int ee = 0; ee <= L1; ee++) {
      int e, Lc;
      if (ee < L1) { e = ee; Lc = L1 - e - 1; }
      else {
        e = lowbit_ge(&F, L1);
        if (e < 0) {
          t->fallback++; res_t n = nd->R;
          res_or_bits(&n, nd->M, nd->g.w, j); if (!bitof(nd->g.w, j)) res_setbit(&n, nd->M + j);
          res_or_bits(&n, nd->M + j + 1, F.w, L1);
          check_and_record(t, &n, -1, NULL); continue;
        }
        Lc = 0;
      }
      node_t ch; make_child(nd, j, &F, e, Lc, &ch, depth);
      if (depth == 0) ch.g.prec = ch.g.prec;       /* depth-1 nodes keep full precision */
      fn(&ch, arg);
    }
  }
}

/* --------------------------------------------------------------- work items */
typedef struct { int j0, e0; double weight; int done; tally_t res; } item_t;
static item_t *items; static int nitems;
static node_t root;

static void root_init(void) {
  memset(&root, 0, sizeof root);
  for (int i = 0; i < WM + 2; i++) root.g.w[i] = ~0ULL;        /* g = -1 */
  root.g.prec = PREC0; root.o = 0; root.M = 1; root.L = N - 1; root.s = 0;
  root.R.w[0] = 1;                                              /* n = 1 + 2z */
}

typedef struct { int count; } collect_arg;
static void collect_fn(const node_t *ch, void *a) {
  (void)a;
  if (nitems % 4096 == 0) items = realloc(items, (nitems + 4096) * sizeof *items);
  item_t *it = &items[nitems++]; memset(it, 0, sizeof *it);
  it->j0 = ch->path[0]; it->e0 = ch->path[1];
  double L = ch->L + 2; it->weight = L * L * L * L * L * L;   /* ~ number of leaves below, up to a constant */
}

typedef struct { tally_t *t; uint64_t *actr; } d1arg;
static void depth2_fn(const node_t *ch, void *a) { d1arg *d = a; process_depth2(d->t, ch, d->actr); }
static void depth1_fn(const node_t *ch, void *a) { d1arg *d = a; expand(ch, 1, d->t, depth2_fn, d); }

/* rebuild the depth-1 node of item (j0, e0) and run it */
typedef struct { int j0, e0; tally_t *t; uint64_t *actr; int found; } runarg;
static void run_fn(const node_t *ch, void *a) {
  runarg *r = a;
  if (ch->path[0] != r->j0 || ch->path[1] != r->e0) return;
  r->found = 1;
  d1arg d = { r->t, r->actr };
  expand(ch, 1, r->t, depth2_fn, &d);
}

/* --------------------------------------------------------------- threads, checkpoint */
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static int next_item; static FILE *ckf; static double wdone, wtotal; static int ndone;
static int *order;

static void write_item(FILE *f, const item_t *it) {
  char hex[64 * RWM / 4 + 8]; hex[0] = '-'; hex[1] = 0;
  if (it->res.best >= 0) res_hex(&it->res.bestn, hex);
  fprintf(f, "item %d %d best %d nbest %lld nrec %lld leaves %lld cand %lld exact %lld fallback %lld audits %lld n %s\n",
          it->j0, it->e0, it->res.best, it->res.nbest, it->res.nrec, it->res.leaves, it->res.cand,
          it->res.exact, it->res.fallback, it->res.audits, hex);
}

static void *worker(void *arg) {
  (void)arg;
  uint64_t actr = (uint64_t)(uintptr_t)&actr;     /* any start value is fine */
  for (;;) {
    pthread_mutex_lock(&mtx);
    int k = next_item; while (k < nitems && items[order[k]].done) k++;
    next_item = k + 1;
    pthread_mutex_unlock(&mtx);
    if (k >= nitems) break;
    item_t *it = &items[order[k]];
    tally_t t; memset(&t, 0, sizeof t); t.best = -1;
    /* We redo the cheap root expansion to find the item's node; it costs O(N^2) small steps. */
    runarg r = { it->j0, it->e0, &t, &actr, 0 };
    {
      /* direct construction: walk root children j0, e0 only */
      node_t nd = root; int jj_found = 0;
      for (int jj = 0; jj <= nd.L && !jj_found; jj++) {
        int j, L1;
        if (jj < nd.L) { j = jj; L1 = nd.L - j - 1; } else { j = lowbit_ge(&nd.g, nd.L); L1 = 0; }
        if (j + 1 != it->j0) continue;
        adic q, F; phi(&q, &nd.g, j); half_I_minus(&F, j + 1, &q);
        for (int ee = 0; ee <= L1; ee++) {
          int e, Lc;
          if (ee < L1) { e = ee; Lc = L1 - e - 1; } else { e = lowbit_ge(&F, L1); Lc = 0; if (e < 0) fatal("root precision"); }
          if (e + 1 != it->e0) continue;
          node_t ch; make_child(&nd, j, &F, e, Lc, &ch, 0);
          run_fn(&ch, &r); jj_found = 1; break;
        }
      }
    }
    if (!r.found) fatal("work item not found");
    pthread_mutex_lock(&mtx);
    it->res = t; it->done = 1; ndone++; wdone += it->weight;
    write_item(ckf, it); fflush(ckf); fsync(fileno(ckf));
    pthread_mutex_unlock(&mtx);
  }
  return NULL;
}

static int cmp_weight(const void *a, const void *b) {
  double x = items[*(const int *)a].weight, y = items[*(const int *)b].weight;
  return x < y ? 1 : x > y ? -1 : 0;
}

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }

static void fmt_time(double s, char *b) {
  if (s < 0 || s > 1e9) { strcpy(b, "?"); return; }
  int h = (int)(s / 3600), m = (int)(s / 60) % 60, sec = (int)s % 60;
  if (h) sprintf(b, "%dh%02dm", h, m); else sprintf(b, "%dm%02ds", m, sec);
}

static void *progress_thread(void *a) {
  double *t0 = a; double w0 = wdone, last = 0;
  for (;;) {
    sleep(1);
    pthread_mutex_lock(&mtx);
    double wd = wdone, wt = wtotal; int nd = ndone;
    pthread_mutex_unlock(&mtx);
    if (nd >= nitems) break;
    double el = now() - *t0;
    if (el - last < 10 && last > 0) continue;
    last = el;
    double frac = wd / wt, rate = (wd - w0) / el;
    char e1[32], e2[32]; fmt_time(el, e1); fmt_time(rate > 0 ? (wt - wd) / rate : -1, e2);
    int bar = (int)(frac * 40);
    char bb[41]; for (int i = 0; i < 40; i++) bb[i] = i < bar ? '#' : '.'; bb[40] = 0;
    fprintf(stderr, "\rN=%d [%s] %5.1f%%  elapsed %s  ETA %s   ", N, bb, 100 * frac, e1, e2);
    fflush(stderr);
  }
  return NULL;
}

/* ------------------------------------------------------------------ setup */
static void setup_precision(void) {
  PREC0 = N + CAP + 192;
  if (PREC0 > 64 * WM) { fprintf(stderr, "N too large for WM=%d\n", WM); exit(2); }
  OMAX = 64 * WM + 2;
  free(I3); I3 = calloc((size_t)OMAX * (WM + 2), 8);
  /* inv3 = 3^-1 mod 2^(64 WM) = 0xAAAA...AB */
  uint64_t inv3[WM]; for (int i = 0; i < WM; i++) inv3[i] = 0xAAAAAAAAAAAAAAAAULL; inv3[0] = 0xAAAAAAAAAAAAAAABULL;
  IV(0)[0] = 1;
  for (int o = 1; o < OMAX; o++) {
    uint64_t *a = IV(o - 1), *r = IV(o);
    for (int i = 0; i < WM; i++) {
      uint64_t c = 0;
      for (int k = 0; i + k < WM; k++) {
        u128 s = (u128)a[i] * inv3[k] + r[i + k] + c; r[i + k] = (uint64_t)s; c = (uint64_t)(s >> 64);
      }
    }
  }
  W16P = N + 128;
  free(W16); W16 = calloc((size_t)OMAX * W16P, 2);
  for (int o = 0; o < OMAX; o++) for (int p = 0; p < W16P && p + 80 < 64 * WM; p++)
    W16[(size_t)o * W16P + p] = (uint16_t)get64(IV(o), p);
  /* check 3 * I_o = I_{o-1} */
  for (int o = 1; o < OMAX; o++) {
    uint64_t c = 0; const uint64_t *a = IV(o), *b = IV(o - 1);
    for (int i = 0; i < WM; i++) { u128 s = (u128)a[i] * 3 + c; if ((uint64_t)s != b[i]) fatal("3^-o table"); c = (uint64_t)(s >> 64); }
  }
}

/* ---------------------------------------------------------------- one value of N */
static char ckdir[1024] = ".";
static int keep_ckpt = 0;

static int run_N(int n, int thr, int *witness_ok, res_t *wit, long long *stats) {
  N = n; THR = thr;
  setup_precision();
  root_init();
  nitems = 0; free(items); items = NULL;
  tally_t t0; memset(&t0, 0, sizeof t0); t0.best = -1;
  expand(&root, 0, &t0, collect_fn, NULL);
  if (t0.fallback) fatal("fallback at root");
  /* checkpoint: read finished items */
  char ckname[1200]; snprintf(ckname, sizeof ckname, "%s/ckpt_N%d_T%d%s.txt", ckdir, N, THR, EXACT ? "_exact" : "");
  FILE *f = fopen(ckname, "r");
  int resumed = 0;
  if (f) {
    char line[4096], hdr[256];
    if (fgets(hdr, sizeof hdr, f)) {
      char want[256]; snprintf(want, sizeof want, "%s N %d thr %d exact %d items %d\n", VERSION, N, THR, EXACT, nitems);
      if (strcmp(hdr, want)) { fprintf(stderr, "checkpoint %s has a different header; delete it to restart\n", ckname); exit(2); }
    }
    while (fgets(line, sizeof line, f)) {
      if (line[strlen(line) - 1] != '\n') break;              /* torn last line */
      item_t r; memset(&r, 0, sizeof r); char hex[400];
      if (sscanf(line, "item %d %d best %d nbest %lld nrec %lld leaves %lld cand %lld exact %lld fallback %lld audits %lld n %399s",
                 &r.j0, &r.e0, &r.res.best, &r.res.nbest, &r.res.nrec, &r.res.leaves, &r.res.cand, &r.res.exact,
                 &r.res.fallback, &r.res.audits, hex) != 11) continue;
      if (r.res.best >= 0 && res_parse(&r.res.bestn, hex)) continue;
      for (int i = 0; i < nitems; i++)          /* items are few enough for a linear scan per line? use index */
        if (items[i].j0 == r.j0 && items[i].e0 == r.e0 && !items[i].done) { items[i].res = r.res; items[i].done = 1; resumed++; break; }
    }
    fclose(f);
    ckf = fopen(ckname, "r+"); fseek(ckf, 0, SEEK_END);
    /* rewrite cleanly to drop a torn line */
    fclose(ckf);
    ckf = fopen(ckname, "w");
    fprintf(ckf, "%s N %d thr %d exact %d items %d\n", VERSION, N, THR, EXACT, nitems);
    for (int i = 0; i < nitems; i++) if (items[i].done) write_item(ckf, &items[i]);
    fflush(ckf);
  } else {
    ckf = fopen(ckname, "w");
    if (!ckf) { perror(ckname); exit(2); }
    fprintf(ckf, "%s N %d thr %d exact %d items %d\n", VERSION, N, THR, EXACT, nitems);
    fflush(ckf);
  }
  order = realloc(order, nitems * sizeof *order);
  for (int i = 0; i < nitems; i++) order[i] = i;
  qsort(order, nitems, sizeof *order, cmp_weight);
  wtotal = 0; wdone = 0; ndone = 0;
  for (int i = 0; i < nitems; i++) { wtotal += items[i].weight; if (items[i].done) { wdone += items[i].weight; ndone++; } }
  if (resumed) fprintf(stderr, "N=%d: resuming, %d of %d work items already done\n", N, resumed, nitems);
  next_item = 0;
  double t0s = now();
  pthread_t th[256], pt;
  pthread_create(&pt, NULL, progress_thread, &t0s);
  for (int i = 0; i < NTHREADS; i++) pthread_create(&th[i], NULL, worker, NULL);
  for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);
  pthread_join(pt, NULL);
  fprintf(stderr, "\r%100s\r", "");
  fclose(ckf);
  /* aggregate */
  tally_t T = t0;
  for (int i = 0; i < nitems; i++) {
    tally_t *r = &items[i].res;
    if (r->best > T.best) { T.best = r->best; T.bestn = r->bestn; T.nbest = r->nbest; }
    else if (r->best == T.best && r->best >= 0) { T.nbest += r->nbest; if (res_cmp(&r->bestn, &T.bestn) < 0) T.bestn = r->bestn; }
    T.nrec += r->nrec; T.leaves += r->leaves; T.cand += r->cand; T.exact += r->exact; T.fallback += r->fallback; T.audits += r->audits;
  }
  *witness_ok = 0;
  if (T.best >= 0) {
    int k[4], h[3];
    *witness_ok = (direct_rises(&T.bestn, k, h) == T.best) && res_bitlen(&T.bestn) <= N;
    *wit = T.bestn;
  }
  stats[0] = T.nbest; stats[1] = T.nrec; stats[2] = T.leaves; stats[3] = T.cand; stats[4] = T.exact; stats[5] = T.fallback; stats[6] = T.audits;
  stats[7] = (long long)(now() - t0s);
  if (!keep_ckpt) unlink(ckname);
  return T.best;
}

/* ------------------------------------------------------------- brute force */
static int brute(int n) {
  int best = 0; res_t r;
  for (uint64_t m = 1; m < (1ULL << n); m += 2) {
    memset(&r, 0, sizeof r); r.w[0] = m;
    int k[4], h[3]; int t = direct_rises(&r, k, h);
    if (t > best) best = t;
  }
  return best;
}

/* -------------------------------------------------------- results file */
/* Lower bound for B_4(n): the largest verified value in the results file at any N' <= n,
   re-verified here from its witness by direct iteration. */
static int lower_bound_from_results(const char *fn, int n, int *have_exact) {
  int lb = n + 3;      /* n = 2^n - 1 has k0 = n, and every later rise is >= 1 */
  *have_exact = 0;
  FILE *f = fopen(fn, "r"); if (!f) return lb;
  char line[4096];
  while (fgets(line, sizeof line, f)) {
    int Nr, B; char hex[400];
    if (sscanf(line, "%d %d %399s", &Nr, &B, hex) != 3) continue;
    if (Nr > n) continue;
    res_t w; if (res_parse(&w, hex)) continue;
    int k[4], h[3];
    if (res_bitlen(&w) > Nr || !(w.w[0] & 1) || direct_rises(&w, k, h) != B) {
      fprintf(stderr, "warning: results line for N=%d does not verify; ignored\n", Nr); continue; }
    if (B > lb) lb = B;
    if (Nr == n) *have_exact = 1;
  }
  fclose(f);
  return lb;
}

static void usage(void) {
  fprintf(stderr,
    "%s\n"
    "usage: b4check [options] N [N ...]   compute B_4(N) exactly, appending to the results file\n"
    "       b4check --brute NMAX            brute force by direct iteration of every odd n < 2^N\n"
    "       b4check --selftest NMAX         compare the tree search with brute force for N <= NMAX\n"
    "options: -j THREADS   worker threads (default: all cores)\n"
    "         -o FILE      results file (default results.txt)\n"
    "         -d DIR       checkpoint directory (default .)\n"
    "         -t THR       threshold (default: the best verified value at a smaller N in the results file)\n"
    "         --exact      evaluate every leaf exactly (no screening; slow, for validation)\n"
    "         --keep       keep the checkpoint file after N finishes\n"
    "         --force      recompute N even if the results file has it\n", VERSION);
  exit(1);
}

int main(int argc, char **argv) {
  const char *resfile = "results.txt"; int thr_opt = -1, force = 0;
  long nc = sysconf(_SC_NPROCESSORS_ONLN); NTHREADS = nc > 0 ? (int)nc : 1;
  int ai = 1;
  if (argc < 2) usage();
  if (!strcmp(argv[1], "--brute")) {
    int nm = atoi(argv[2]);
    for (int n = 1; n <= nm; n++) { printf("%d %d\n", n, brute(n)); fflush(stdout); }
    return 0;
  }
  if (!strcmp(argv[1], "--selftest")) {
    int nm = atoi(argv[2]); int bad = 0; NTHREADS = 2; keep_ckpt = 0;
    snprintf(ckdir, sizeof ckdir, "/tmp");
    for (int n = 2; n <= nm; n++) {
      int b = brute(n), ok; res_t w; long long st[8];
      for (int mode = 0; mode < 3; mode++) {
        /* mode 0: thr 0, screened; mode 1: --exact; mode 2: thr = brute value, screened */
        EXACT = (mode == 1);
        int v = run_N(n, mode == 2 ? b : 0, &ok, &w, st);
        if (v != b || !ok) { printf("N=%d mode %d: tree %d brute %d  MISMATCH\n", n, mode, v, b); bad++; }
      }
      printf("N=%d B4=%d ok\n", n, b); fflush(stdout);
    }
    printf(bad ? "SELFTEST FAILED\n" : "SELFTEST PASSED\n");
    return bad != 0;
  }
  for (; ai < argc && argv[ai][0] == '-'; ai++) {
    if (!strcmp(argv[ai], "-j")) NTHREADS = atoi(argv[++ai]);
    else if (!strcmp(argv[ai], "-o")) resfile = argv[++ai];
    else if (!strcmp(argv[ai], "-d")) snprintf(ckdir, sizeof ckdir, "%s", argv[++ai]);
    else if (!strcmp(argv[ai], "-t")) thr_opt = atoi(argv[++ai]);
    else if (!strcmp(argv[ai], "--exact")) EXACT = 1;
    else if (!strcmp(argv[ai], "--keep")) keep_ckpt = 1;
    else if (!strcmp(argv[ai], "--force")) force = 1;
    else usage();
  }
  if (NTHREADS < 1 || NTHREADS > 256) NTHREADS = 1;
  if (ai >= argc) usage();
  for (; ai < argc; ai++) {
    int n = atoi(argv[ai]); if (n < 2 || n > 64 * WM - CAP - 192) { fprintf(stderr, "bad N %s\n", argv[ai]); continue; }
    int have; int lb = lower_bound_from_results(resfile, n, &have);
    if (have && !force && thr_opt < 0) { fprintf(stderr, "N=%d already in %s, skipping\n", n, resfile); continue; }
    int thr = thr_opt >= 0 ? thr_opt : lb;
    fprintf(stderr, "N=%d: threshold %d, %d threads\n", n, thr, NTHREADS);
    int ok; res_t w; long long st[8];
    int v = run_N(n, thr, &ok, &w, st);
    char hex[400] = "-"; if (v >= 0) res_hex(&w, hex);
    FILE *f = fopen(resfile, "a");
    if (v >= 0 && ok)
      fprintf(f, "%d %d %s thr %d nmax %lld nrec %lld leaves %lld cand %lld exact %lld fallback %lld audits %lld secs %lld%s\n",
              n, v, hex, thr, st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], EXACT ? " exact" : "");
    else
      fprintf(f, "# N=%d: no element reaches threshold %d (B_4(N) < %d)\n", n, thr, thr);
    fclose(f);
    printf("%d %d\n", n, v); fflush(stdout);
    fprintf(stderr, "N=%d: B_4 = %d  (witness verified: %s; %lld leaves, %lld exact, %lld fallbacks, %lld audits, %lld s)\n",
            n, v, ok ? "yes" : "NO", st[2], st[4], st[5], st[6], st[7]);
  }
  return 0;
}
