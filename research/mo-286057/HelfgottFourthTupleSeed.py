"""Checks for HelfgottFourthTupleSeed.html (MO 286057(b), strength four, affine class).

Labels are V = F_2^n (ints, XOR), N = 2^n, m = N/2, G = AGL(n,2).
For a perfect matching X: a_d(X) = #edges with difference d, par(X) = sum C(a_d,2),
lam(X) = (m + 2 par)/m, Lam(X) = max a_d.  X_r(X) = number of w-subsets of edges whose
2w endpoints have affine rank 2w-1-r.

1. Orbit-count identity: #{g in G : g q' = q} = |G|/F_rho or 0 (exhaustive, n = 3, 4).
2. Lemma X: X_r <= 3^(w-1) 4^((w-1)^2) lam^(r/2) m^(w-r/2)  (exact counts, n = 5, 6, w <= 3).
3. Averaging inequality: E_g c_w(A, gB) <= 2^(2w-1) w!(w-1)! sum_r X_r(A) X_r(B)/F_(2w-1-r)
   (all 322560 elements of AGL(4,2), w <= 4, several pairs, exact rationals).
4. Lemma P sanity: uniform-law mean of par is N(N-2)/(8(N-3)) (exact, N = 8, small check).
5. Illustration (sampled g): share of labels in width <= 4 components of A u gB.
Run: python3 -I HelfgottFourthTupleSeed.py   (standard library only)
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb, factorial
import random


def rank(vectors):
    basis = []  # xor basis with distinct leading bits
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def aff_rank(points):
    p0 = points[0]
    return rank([p ^ p0 for p in points[1:]])


def F(n, rho):
    N = 1 << n
    val = N * (N - 1)
    for i in range(1, rho):
        val *= N - (1 << i)
    return val if rho >= 1 else N


def gl_elements(n):
    """All invertible matrices as tuples of column images (images of e_0..e_{n-1})."""
    N = 1 << n
    out = []

    def rec(cols):
        if len(cols) == n:
            out.append(tuple(cols))
            return
        span = {0}
        for c in cols:
            span |= {s ^ c for s in span}
        for v in range(1, N):
            if v not in span:
                rec(cols + [v])

    rec([])
    return out


def apply(cols, t, x):
    y = t
    i = 0
    while x:
        if x & 1:
            y ^= cols[i]
        x >>= 1
        i += 1
    return y


def check_orbit_counts():
    for n in (3, 4):
        N = 1 << n
        G = [(c, t) for c in gl_elements(n) for t in range(N)]
        rng = random.Random(n)
        for _ in range(60):
            s = rng.randint(1, min(6, N))
            qp = rng.sample(range(N), s)
            # target: either the image of qp under a random g (same type) or random
            if rng.random() < 0.7:
                c, t = rng.choice(G)
                q = [apply(c, t, x) for x in qp]
            else:
                q = rng.sample(range(N), s)
            cnt = sum(1 for c, t in G if all(apply(c, t, a) == b for a, b in zip(qp, q)))
            rho = aff_rank(qp)
            if cnt:
                assert cnt * F(n, rho) == len(G), (n, qp, q, cnt)
                assert aff_rank(q) == rho
    return True


def random_matching(N, rng):
    xs = list(range(N))
    rng.shuffle(xs)
    return [(xs[2 * i], xs[2 * i + 1]) for i in range(N // 2)]


def translation_matching(N, u):
    return [(x, x ^ u) for x in range(N) if x < x ^ u]


def spike_matching(N, rng, k):
    """k edges with one common difference u (on a random set of <u>-cosets), rest random."""
    u = rng.randrange(1, N)
    cos = sorted({min(x, x ^ u) for x in range(N)})
    pick = rng.sample(cos, k)
    edges = [(c, c ^ u) for c in pick]
    used = {y for e in edges for y in e}
    rest = [x for x in range(N) if x not in used]
    rng.shuffle(rest)
    edges += [(rest[2 * i], rest[2 * i + 1]) for i in range(len(rest) // 2)]
    return edges


def stats(edges):
    a = {}
    for x, y in edges:
        a[x ^ y] = a.get(x ^ y, 0) + 1
    m = len(edges)
    par = sum(comb(v, 2) for v in a.values())
    return Fr(m + 2 * par, m), max(a.values())


def X_counts(edges, w):
    out = {}
    for sub in combinations(edges, w):
        pts = [p for e in sub for p in e]
        r = 2 * w - 1 - aff_rank(pts)
        out[r] = out.get(r, 0) + 1
    return out


def check_lemma_X():
    rng = random.Random(5)
    worst = Fr(0)
    for n in (5, 6):
        N = 1 << n
        m = N // 2
        cases = [random_matching(N, rng) for _ in range(3)]
        cases += [spike_matching(N, rng, int(m ** 0.5) + 1), translation_matching(N, 3)]
        for E in cases:
            lam, Lam = stats(E)
            for w in (1, 2, 3):
                for r, x in X_counts(E, w).items():
                    cw = 3 ** (w - 1) * 4 ** ((w - 1) ** 2)
                    # bound: cw * lam^(r/2) * m^(w - r/2); compare squares to stay rational
                    lhs = Fr(x) ** 2
                    rhs = Fr(cw) ** 2 * lam ** r * Fr(m) ** (2 * w - r)
                    assert lhs <= rhs, (n, w, r, x)
                    worst = max(worst, lhs / rhs)
    return worst


def partner_of(edges, N):
    p = [0] * N
    for x, y in edges:
        p[x], p[y] = y, x
    return p


def widths(pa, pb, N):
    seen = [False] * N
    out = []
    for s in range(N):
        if seen[s]:
            continue
        x, length = s, 0
        while True:
            seen[x] = True
            y = pa[x]
            seen[y] = True
            length += 1
            x = pb[y]
            if x == s:
                break
        out.append(length)
    return out


def check_averaging():
    n, N = 4, 16
    G = [(c, t) for c in gl_elements(n) for t in range(N)]
    assert len(G) == 322560
    rng = random.Random(11)
    pairs = [(random_matching(N, rng), random_matching(N, rng)) for _ in range(2)]
    pairs.append((random_matching(N, rng), spike_matching(N, rng, 3)))
    pairs.append((spike_matching(N, rng, 3), spike_matching(N, rng, 3)))
    report = []
    for A, B in pairs:
        pa = partner_of(A, N)
        tally = {}
        for c, t in G:
            gB = [(apply(c, t, x), apply(c, t, y)) for x, y in B]
            for wd in widths(pa, partner_of(gB, N), N):
                tally[wd] = tally.get(wd, 0) + 1
        assert sum(wd * k for wd, k in tally.items()) == len(G) * (N // 2)
        row = []
        for w in (1, 2, 3, 4):
            exact = Fr(tally.get(w, 0), len(G))
            XA, XB = X_counts(A, w), X_counts(B, w)
            bound = Fr(2 ** (2 * w - 1) * factorial(w) * factorial(w - 1)) * sum(
                Fr(XA.get(r, 0) * XB.get(r, 0), F(n, 2 * w - 1 - r)) for r in range(2 * w - 1) if 2 * w - 1 - r <= n)
            assert exact <= bound, (w, exact, bound)
            row.append((w, float(exact), float(bound)))
        report.append(row)
    return report


def check_lemma_P():
    # uniform law on PM(K_8): mean par = N(N-2)/(8(N-3)) for labels F_2^3
    N = 8
    tot, cnt = 0, 0

    def pms(xs):
        if not xs:
            yield []
            return
        a = xs[0]
        for i in range(1, len(xs)):
            rest = xs[1:i] + xs[i + 1:]
            for p in pms(rest):
                yield [(a, xs[i])] + p

    for M in pms(list(range(N))):
        lam, _ = stats(M)
        par = (lam * 4 - 4) / 2
        tot += par
        cnt += 1
    assert Fr(tot, cnt) == Fr(N * (N - 2), 8 * (N - 3))
    return Fr(tot, cnt)


def random_gl(n, rng):
    while True:
        cols = [rng.randrange(1, 1 << n) for _ in range(n)]
        if rank(cols) == n:
            return cols


def illustration(K=4, samples=60):
    rng = random.Random(3)
    rows = []
    for n in (6, 8, 10, 12):
        N = 1 << n
        m = N // 2
        A = random_matching(N, rng)
        Bs = {"random": random_matching(N, rng),
              "spike sqrt(m)": spike_matching(N, rng, int(m ** 0.5)),
              "translation": translation_matching(N, 1)}
        A_tr = translation_matching(N, 2)
        res = {}
        for name, B in Bs.items():
            pa = partner_of(A if name != "translation" else A_tr, N)
            short = 0
            for _ in range(samples):
                c, t = random_gl(n, rng), rng.randrange(N)
                gB = [(apply(c, t, x), apply(c, t, y)) for x, y in B]
                short += sum(2 * wd for wd in widths(pa, partner_of(gB, N), N) if wd <= K)
            res[name] = short / (samples * N)
        rows.append((n, res))
    return rows


if __name__ == "__main__":
    check_orbit_counts()
    print("1. #{g: g q' = q} = |AGL|/F_rho whenever nonzero (n = 3, 4; 120 random tuples)")
    print("2. Lemma X holds on all tested counts; worst squared ratio", float(check_lemma_X()))
    for row in check_averaging():
        print("3. E_g c_w exact vs bound at N = 16:", ", ".join(f"w={w}: {e:.4f} <= {b:.4f}" for w, e, b in row))
    print("4. uniform mean par on F_2^3 =", check_lemma_P())
    for n, res in illustration():
        print(f"5. n={n}: share of labels in width<=4 components:",
              ", ".join(f"{k} {v:.3f}" for k, v in res.items()))
    print("all checks passed")
