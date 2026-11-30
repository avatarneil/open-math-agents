"""Numerical audit for HelfgottMultipleExtremalCuts.html.

1. Root p(1+eps) of the balanced-cut equation versus the budget
   p* = eps/(2^(d-1)-1), for d = 50.
2. L0(d): the largest L with max_{2<=k<=L} (2^(k-1)-1)/(k^(d-1)-1) at k=2.
3. g(x) = x^d - 1 - d(x-1) - (x-1)^2 >= 0 on [0, 2^d] (spot check).
4. Exact finite-N symmetric LP: perfect matchings of N = 4m labels with
   four equal cells A,B,C,E, S = A u B, T = A u C.  Laws invariant under
   the cell-preserving group are laws on type-count vectors.  Every
   prescribed partial matching of at most d edges is constrained to
   (1 +- eps) times its uniform probability.  We maximize q_S, q_T + q_S,
   min(q_S, q_T) and P(S or T closed).  Finite-size effects dominate at
   these N (the theorem's error term is vacuous there); this only shows
   the trend of (q_S+q_T)/q_S downward from 2 (N=64 result: 1.618).
5. The four-class limiting relaxation for two orthogonal cuts: grid lower
   bounds on max q_S+q_T, showing the relaxation exceeds the root p while
   staying below p*.
"""
import itertools, math, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import brentq, linprog

def root_p(d, eps):
    """unique root of p 2^d + (1-p)(2-(D/(1-p))^(1/d))^d = D, D = 1+eps,
    by bisection in 80-digit decimal arithmetic (F is increasing in p)."""
    from decimal import Decimal as Dec, getcontext
    getcontext().prec = 80
    D = 1 + Dec(repr(eps)); one = Dec(1)
    F = lambda p: p * 2**d + (1 - p) * (2 - (D / (1 - p)) ** (one / d)) ** d - D
    lo, hi = Dec(0), D / 2**d
    for _ in range(300):
        mid = (lo + hi) / 2
        if F(mid) > 0: hi = mid
        else: lo = mid
    return float(lo)

def part1(d=50):
    print("Part 1: d =", d)
    for eps in [1e-6, 1e-3, 1/64, 1/16, 0.25, 1.0]:
        p = root_p(d, eps); ps = eps / (2**(d - 1) - 1)
        print(f"  eps={eps:<10g} p={p:.6e} p*={ps:.6e} p*/p-1={ps/p-1:.4e}  (eps/2={eps/2:.3e})")

def L0(d):
    best = lambda k: (2**(k - 1) - 1) / (k**(d - 1) - 1)
    base = Fraction(1, 2**(d - 1) - 1)
    k = 3
    while Fraction(2**(k - 1) - 1, k**(d - 1) - 1) <= base:
        k += 1
    return k - 1

def part3(d=50):
    xs = np.concatenate([np.linspace(0, 3, 300001), np.linspace(3, 2.0, 2)])
    g = xs**d - 1 - d * (xs - 1) - (xs - 1)**2
    return g.min()

# ---- exact symmetric LP --------------------------------------------------
TYPES = [(i, j) for i in range(4) for j in range(i, 4)]

def orbits(m):
    """type-count vectors n_{ij} (i<=j) of perfect matchings of 4 cells of size m"""
    out = []
    off = [(i, j) for (i, j) in TYPES if i != j]
    for vals in itertools.product(range(m + 1), repeat=6):
        n = dict(zip(off, vals))
        ok = True; diag = {}
        for i in range(4):
            r = m - sum(v for (a, b), v in n.items() if i in (a, b))
            if r < 0 or r % 2: ok = False; break
            diag[(i, i)] = r // 2
        if ok:
            n.update(diag); out.append(tuple(n[t] for t in TYPES))
    return out

def lp(m, d, eps):
    N = 4 * m
    O = orbits(m)
    ks = [k for k in itertools.product(range(d + 1), repeat=10) if 0 < sum(k) <= d]
    # feasibility of a type pattern k: vertex demand per cell <= m
    def demand(k):
        dem = [0] * 4
        for (i, j), c in zip(TYPES, k):
            dem[i] += c; dem[j] += c
        return dem
    ks = [k for k in ks if max(demand(k)) <= m]
    # uniform inclusion probability of a prescribed s-edge partial matching
    def u(s):
        r = Fraction(1)
        for i in range(s): r /= (N - 1 - 2 * i)
        return r
    def Nk(k):  # number of partial matchings with type pattern k
        num = 1
        for i, dm in enumerate(demand(k)): num *= math.perm(m, dm)
        den = 1
        for (i, j), c in zip(TYPES, k):
            den *= math.factorial(c) * (2**c if i == j else 1)
        return Fraction(num, den)
    On = np.array(O)
    A = np.array([[math.prod(math.comb(n_, k_) for n_, k_ in zip(n, k)) for n in O] for k in ks], float)
    ref = np.array([float(Nk(k) * u(sum(k))) for k in ks])
    A = A / ref[:, None]      # normalized: uniform law gives exactly 1
    idx = {t: a for a, t in enumerate(TYPES)}
    def closed(side):
        cross = [idx[(i, j)] for (i, j) in TYPES if (i in side) != (j in side)]
        return (On[:, cross].sum(1) == 0).astype(float)
    Sc, Tc = closed({0, 1}), closed({0, 2})
    # orbit sizes for the uniform law sanity check
    M = len(O)
    Aub = np.vstack([A, -A]); bub = np.r_[np.full(len(ks), 1 + eps), np.full(len(ks), -(1 - eps))]
    res = {}
    def solve(c, extra_ub=None, extra_b=None, nvar=M):
        Au, bu = Aub, bub
        if nvar > M: Au = np.hstack([Au, np.zeros((Au.shape[0], nvar - M))])
        if extra_ub is not None: Au = np.vstack([Au, extra_ub]); bu = np.r_[bu, extra_b]
        Aeq = np.zeros((1, nvar)); Aeq[0, :M] = 1
        r = linprog(c, A_ub=Au, b_ub=bu, A_eq=Aeq, b_eq=[1], bounds=[(0, None)] * nvar, method="highs")
        assert r.status == 0, r.message
        return -r.fun, r.x
    res["q_S"], _ = solve(-Sc)
    res["q_S+q_T"], _ = solve(-(Sc + Tc))
    res["P(S or T)"], _ = solve(-np.maximum(Sc, Tc))
    ex = np.vstack([np.r_[-Sc, 1], np.r_[-Tc, 1]])
    res["min(q_S,q_T)"], x = solve(np.r_[np.zeros(M), -1], ex, [0, 0], M + 1)
    return N, len(O), len(ks), res

def relaxation(d, eps, n):
    """Limiting four-class relaxation: classes (I, XS, XT, W) of pairs relative to
    two orthogonal balanced cuts (internal to both, crossing S only, crossing T
    only, crossing both), each of uniform weight 1/4; all monomials of degree
    <= d in the normalized class fractions within (1 +- eps).  Measures on the
    grid of mesh 1/n.  Grid optima are LOWER bounds for the relaxation optimum."""
    pts = [c for c in itertools.product(range(n + 1), repeat=3) if sum(c) <= n]
    P = np.array([[n - sum(c), *c] for c in pts], float) / n
    R = 4 * P
    mons = [k for k in itertools.product(range(d + 1), repeat=4) if 0 < sum(k) <= d]
    A = np.array([np.prod(R ** np.array(k), axis=1) for k in mons])
    Sc = ((P[:, 1] == 0) & (P[:, 3] == 0)) * 1.0
    Tc = ((P[:, 2] == 0) & (P[:, 3] == 0)) * 1.0
    r = linprog(-(Sc + Tc), A_ub=np.vstack([A, -A]),
                b_ub=np.r_[np.full(len(mons), 1 + eps), np.full(len(mons), -(1 - eps))],
                A_eq=np.ones((1, len(P))), b_eq=[1], method="highs")
    return -r.fun

if __name__ == "__main__":
    part1()
    print("Part 2: L0(50) =", L0(50), "  L0(d) for d=4..12:", [L0(d) for d in range(4, 13)])
    print("Part 3: min g on [0,3] for d=50:", part3())
    for (m, d, eps) in [(8, 3, 0.1), (12, 3, 0.1), (12, 4, 0.2)]:
        N, no, nk, res = lp(m, d, eps)
        ps = eps / (2**(d - 1) - 1)
        print(f"Part 4: N={N} d={d} eps={eps} orbits={no} patterns={nk} root p={root_p(d,eps):.5f} p*={ps:.5f}")
        for k, v in res.items(): print(f"     {k:14s} {v:.5f}")
    for (d, eps, n) in [(3, 0.1, 120), (4, 0.1, 80)]:
        print(f"Part 5: relaxation d={d} eps={eps} mesh 1/{n}: max q_S+q_T >= {relaxation(d, eps, n):.5f}"
              f"  root p={root_p(d, eps):.5f}  p*={eps/(2**(d-1)-1):.5f}")
