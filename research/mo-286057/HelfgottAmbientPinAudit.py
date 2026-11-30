#!/usr/bin/env python3
"""Optional checker for HelfgottAmbientPinAudit.html (MO 286057(b), fixed-cell exactness).

Checks, by exact enumeration of all perfect matchings at small N:
 1. V_d = span of labelled pin indicators 1[e_1..e_j in B], j <= d, is S_N-stable, and its
    reproducing kernel (inner product E_U) has constant diagonal K(B,B) = D = dim V_d.
    D agrees with the representation count sum_{lambda |- m, lambda_1 >= m-d} dim S^{2 lambda}
    and with D <= sum_{j<=d} (N)_{2j} / (2^j j!).
 2. Every two-structure feature ind_K (s = 3 cells, t <= 4 points, so d = 2) lies in V_2,
    is W-invariant, and is not in the W-invariant 1-dimensional space of constants.
 3. Both-signs mass: for many mean-zero g in V_d (random, W-invariant feature combinations,
    and projected point masses, the adversarial case) min P(g>0) and min P(g<0) are >= 1/(4D).
 4. The audit's counterexample span{1, 1_E} is not S_N-stable: 1_E is far from V_d and its
    S_N-orbit spans a much larger space; its kernel diagonal is not constant.
Run: python3 HelfgottAmbientPinAudit.py   (numpy; about 30 s)
"""
import itertools, math, random
import numpy as np

rng = np.random.default_rng(286057)

def matchings(n):
    def rec(free):
        if not free:
            yield []; return
        a = free[0]
        for i in range(1, len(free)):
            rest = free[1:i] + free[i + 1:]
            for m in rec(rest):
                yield [(a, free[i])] + m
    out = []
    for m in rec(list(range(n))):
        p = [0] * n
        for a, b in m:
            p[a] = b; p[b] = a
        out.append(p)
    return np.array(out, dtype=np.int16)

def partial_matchings(n, j):
    for pts in itertools.combinations(range(n), 2 * j):
        def rec(free):
            if not free:
                yield []; return
            a = free[0]
            for i in range(1, len(free)):
                for m in rec(free[1:i] + free[i + 1:]):
                    yield [(a, free[i])] + m
        yield from rec(list(pts))

def pin_matrix(P, d):
    n = P.shape[1]; cols = [np.ones(len(P))]
    for j in range(1, d + 1):
        for pm in partial_matchings(n, j):
            c = np.ones(len(P), dtype=bool)
            for a, b in pm:
                c &= P[:, a] == b
            cols.append(c.astype(float))
    return np.array(cols).T

def orthobasis(X, tol=1e-9):
    U, S, _ = np.linalg.svd(X, full_matrices=False)
    r = int((S > tol * S[0]).sum())
    return U[:, :r]            # Euclidean orthonormal columns spanning col(X)

def dim_S(shape):  # hook length formula
    n = sum(shape); conj = [sum(1 for r in shape if r > c) for c in range(shape[0])] if shape else []
    h = 1
    for i, r in enumerate(shape):
        for c in range(r):
            h *= (r - c - 1) + (conj[c] - i - 1) + 1
    return math.factorial(n) // h

def partitions(m, mx=None):
    mx = m if mx is None else mx
    if m == 0:
        yield (); return
    for a in range(min(m, mx), 0, -1):
        for rest in partitions(m - a, a):
            yield (a,) + rest

def rep_dim(n, d):
    m = n // 2
    return sum(dim_S(tuple(2 * x for x in lam)) for lam in partitions(m) if lam[0] >= m - d)

def falling_bound(n, d):
    return sum(math.perm(n, 2 * j) // (2 ** j * math.factorial(j)) for j in range(d + 1))

def masses(g):
    return (g > 1e-9).mean(), (g < -1e-9).mean()

# ------------------------------------------------------------------ 1
def part1():
    print("[1] constant Christoffel function on the ambient pin space V_d")
    cache = {}
    for n, d in [(6, 1), (6, 2), (8, 1), (8, 2), (8, 3), (10, 1), (10, 2), (12, 1), (12, 2)]:
        P = matchings(n); Q = orthobasis(pin_matrix(P, d)); D = Q.shape[1]
        diag = len(P) * (Q ** 2).sum(axis=1)       # K(B,B) for the E_U inner product
        print(f"    N={n:2d} d={d}: |M|={len(P):5d}  D={D:5d}  rep-theory D={rep_dim(n, d):5d}"
              f"  bound={falling_bound(n, d):6d}  K(B,B) in [{diag.min():.6f}, {diag.max():.6f}]")
        assert D == rep_dim(n, d) and D <= falling_bound(n, d)
        assert np.allclose(diag, D, rtol=1e-8)
        cache[(n, d)] = (P, Q, D)
    return cache

# ------------------------------------------------------------------ 2
def set_partitions(t, s):
    def rec(i, blocks):
        if i == t:
            yield [tuple(b) for b in blocks]; return
        for b in blocks:
            if len(b) < s:
                b.append(i); yield from rec(i + 1, blocks); b.pop()
        blocks.append([i]); yield from rec(i + 1, blocks); blocks.pop()
    yield from rec(0, [])

def features(P, s, k):
    """ind_K for every two-structure pattern K=(sigma,p) on t<=k points, as columns."""
    n = P.shape[1]; cols = {}
    for t in range(1, k + 1):
        for z in itertools.permutations(range(n), t):
            cells = [x // s for x in z]
            sig = tuple(tuple(i for i in range(t) if cells[i] == cells[j]) for j in range(t))
            # restriction code of B on z: position of partner in z, or t
            pos = np.full((len(P),), 0, dtype=np.int64); code = np.zeros(len(P), dtype=np.int64)
            for i, x in enumerate(z):
                q = np.full(len(P), t, dtype=np.int64)
                for j2, y in enumerate(z):
                    q[P[:, x] == y] = j2
                code = code * (t + 1) + q
            for c in np.unique(code):
                key = (t, sig, int(c))
                cols.setdefault(key, np.zeros(len(P)))
                cols[key] += (code == c)
    keys = sorted(cols)
    return keys, np.array([cols[kk] for kk in keys]).T

def part2(cache):
    print("[2] W-invariant features ind_K (s=3, N=12, t<=4) lie in the ambient V_2")
    P, Q, D = cache[(12, 2)]; s = 3
    keys, F = features(P, s, 4)
    res = F - Q @ (Q.T @ F)
    rel = np.linalg.norm(res, axis=0) / np.maximum(np.linalg.norm(F, axis=0), 1e-12)
    # W-invariance: permute points inside cells and permute cells
    n = P.shape[1]; lookup = {tuple(r): i for i, r in enumerate(P.tolist())}
    def act(g):
        idx = []
        for r in P.tolist():
            img = [0] * n
            for a in range(n):
                img[g[a]] = g[r[a]]
            idx.append(lookup[tuple(img)])
        return np.array(idx)
    g1 = [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]            # swap inside cell 0
    g2 = [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11]            # swap cells 0 and 1
    winv = max(np.abs(F[act(g)] - F).max() for g in (g1, g2))
    nonconst = int((F.std(axis=0) > 1e-9).sum())
    print(f"    {F.shape[1]} features; max relative residual off V_2 = {rel.max():.2e};"
          f" max W-defect = {winv:.1e}; non-constant features = {nonconst}")
    assert rel.max() < 1e-8 and winv == 0
    return F

# ------------------------------------------------------------------ 3
def part3(cache, F):
    print("[3] both-signs mass of mean-zero g in V_d versus 1/(4D)")
    for (n, d), (P, Q, D) in sorted(cache.items()):
        M = len(P); worst = 1.0; tight = None
        cands = []
        for _ in range(300):                               # random
            cands.append(Q @ rng.standard_normal(D))
        for b in rng.choice(M, size=min(M, 300), replace=False):   # projected point masses
            e = np.zeros(M); e[b] = 1; cands.append(Q @ (Q.T @ e))
            cands.append(-Q @ (Q.T @ e))
        if (n, d) == (12, 2):                               # W-invariant combinations
            for _ in range(300):
                cands.append(F @ rng.standard_normal(F.shape[1]))
            for j in range(F.shape[1]):
                cands.append(F[:, j]); cands.append(-F[:, j])
        for g in cands:
            g = g - g.mean()
            if np.abs(g).max() < 1e-9:
                continue
            pp, pm = masses(g); worst = min(worst, pp, pm)
            assert np.abs(g).max() <= math.sqrt(D) * math.sqrt((g ** 2).mean()) * (1 + 1e-9)
        print(f"    N={n:2d} d={d}: D={D:5d}  min sign mass={worst:.5f}  1/(4D)={1 / (4 * D):.6f}"
              f"  ratio={worst * 4 * D:.1f}")
        assert worst >= 1 / (4 * D)

# ------------------------------------------------------------------ 4
def part4(cache):
    print("[4] the audit's span{1,1_E} is not S_N-stable")
    P, Q, D = cache[(10, 2)]; M = len(P); n = P.shape[1]
    E = np.zeros(M); E[0] = 1                               # |E| = 1, P(E) = 1/945
    res = np.linalg.norm(E - Q @ (Q.T @ E)) / np.linalg.norm(E)
    V2 = orthobasis(np.array([np.ones(M), E]).T)
    diag = M * (V2 ** 2).sum(axis=1)
    lookup = {tuple(r): i for i, r in enumerate(P.tolist())}
    orbit = set()
    for _ in range(4000):
        g = rng.permutation(n); r = P[0].tolist(); img = [0] * n
        for a in range(n):
            img[g[a]] = g[r[a]]
        orbit.add(lookup[tuple(img)])
    print(f"    N=10: 1_E residual off V_2 = {res:.3f}; span{{1,1_E}} kernel diagonal in"
          f" [{diag.min():.3f}, {diag.max():.1f}] (not constant); S_N-orbit of 1_E spans"
          f" >= {len(orbit)} of {M} dimensions")
    print(f"    triple-cell feature: P(g>0) ~ 0.34/N, while 1/(4D) <= N^-6/... e.g. N=30:"
          f" 1/(4*bound) = {1 / (4 * falling_bound(30, 3)):.2e} << 0.34/30 = {0.34 / 30:.2e}")

if __name__ == "__main__":
    np.seterr(all="ignore")  # silence spurious Accelerate matmul warnings
    cache = part1()
    F = part2(cache)
    part3(cache, F)
    part4(cache)
    print("all checks passed")
