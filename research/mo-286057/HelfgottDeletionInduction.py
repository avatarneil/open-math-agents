#!/usr/bin/env python3
"""Checks for HelfgottDeletionInduction.html.

Two deletion laws for a pair (A, B) of matchings on N = 2m labels and a seed {u, v}:
  J  (joined projection): in each matching delete u, v and join their partners
     (if uv is an edge it is simply removed).  Deterministic per coordinate.
  E  (edge-conditioned):  J applied after conditioning A on uv in A.

Sections
  1. cycle surgery of J on A u B (merge / same-class shrink / opposite-class split)
  2. residual marginals: exact budget B -> B-1 (J and E), B -> B-k for a k-pair
     neutral set, and sharpness of the loss by LP
  3. the seed-averaging identity  m P(giant_m) = sum_uv P(uv in A) P_E,uv(giant_{m-1})
  4. product obstruction to lifting J (translation laws on F_2^3)
  5. uniform numbers at m = 103 (giant, giant', bad merge, split loss)
  6. profile LPs: v(m,B) along diagonals, and the profile form of E
Run:  python3 HelfgottDeletionInduction.py        (about a minute; needs numpy, scipy)
"""
import itertools, random, math
from fractions import Fraction as Fr
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

def g(m):  # giant width threshold: 2w > 0.9 * 2m  <=>  w > 0.9 m
    return (9 * m) // 10 + 1

# ---------------------------------------------------------------- matchings
def all_matchings(labels):
    labels = list(labels)
    if not labels:
        yield {}
        return
    a = labels[0]
    for i in range(1, len(labels)):
        b = labels[i]
        rest = labels[1:i] + labels[i + 1:]
        for M in all_matchings(rest):
            M2 = dict(M); M2[a] = b; M2[b] = a
            yield M2

def key(M):
    return frozenset(frozenset((x, y)) for x, y in M.items() if x < y)

def join(M, u, v):
    """Delete u, v from matching M and join their partners."""
    M2 = {x: y for x, y in M.items() if x not in (u, v)}
    if M[u] == v:
        return M2
    a, b = M[u], M[v]
    M2[a] = b; M2[b] = a
    return M2

def components(A, B):
    seen, comps = set(), []
    for x in A:
        if x in seen: continue
        c, y, side = [], x, 0
        while True:
            c.append(y); seen.add(y)
            y = A[y] if side == 0 else B[y]
            side ^= 1
            if y == x and side == 0: break
        comps.append(c)
    return comps  # each list is the cycle in order, leaving c[0] by A

def widths(A, B):
    return sorted((len(c) // 2 for c in components(A, B)), reverse=True)

def giant(A, B, t=None):
    """Largest width >= t (default the 0.9 rule g(m) at this order)."""
    m = len(A) // 2
    if t is None: t = g(m)
    return max(widths(A, B) + [0]) >= t

def rand_matching(labels, rng):
    L = list(labels); rng.shuffle(L)
    M = {}
    for i in range(0, len(L), 2):
        M[L[i]] = L[i + 1]; M[L[i + 1]] = L[i]
    return M

# ---------------------------------------------------------------- 1. surgery
def check_surgery(trials=20000, N=14, seed=1):
    rng = random.Random(seed)
    stats = {"merge": 0, "shrink": 0, "split": 0}
    for _ in range(trials):
        A = rand_matching(range(N), rng); B = rand_matching(range(N), rng)
        u, v = rng.sample(range(N), 2)
        comps = components(A, B)
        cu = next(c for c in comps if u in c); cv = next(c for c in comps if v in c)
        others = sorted(len(c) // 2 for c in comps if c is not cu and c is not cv)
        if cu is not cv:
            pred = others + [len(cu) // 2 + len(cv) // 2 - 1]; kind = "merge"
        else:
            i, j = cu.index(u), cu.index(v)
            d = (j - i) % len(cu)
            w = len(cu) // 2
            if d % 2 == 0:
                pred = others + [w - 1]; kind = "shrink"
            else:
                a = (d - 1) // 2; b = w - 1 - a
                pred = others + [x for x in (a, b) if x > 0]; kind = "split"
        A2, B2 = join(A, u, v), join(B, u, v)
        got = sorted(len(c) // 2 for c in components(A2, B2))
        pred = sorted(x for x in pred if x > 0)
        assert got == pred, (got, pred, kind)
        stats[kind] += 1
    # when uv in A the move is always a shrink by one width
    for _ in range(2000):
        A = rand_matching(range(N), rng); B = rand_matching(range(N), rng)
        u = rng.randrange(N); v = A[u]
        w0 = sorted(widths(A, B)); w1 = sorted(widths(join(A, u, v), join(B, u, v)))
        cu = next(c for c in components(A, B) if u in c)
        exp = sorted([x for x in w0] ); exp.remove(len(cu) // 2)
        if len(cu) // 2 > 1: exp.append(len(cu) // 2 - 1)
        assert sorted(exp) == w1
    return stats

# ---------------------------------------------------------------- 2. marginals
def pin_sets(labels, k):
    labels = list(labels)
    out = [frozenset()]
    edges = [frozenset(e) for e in itertools.combinations(labels, 2)]
    for r in range(1, k + 1):
        for es in itertools.combinations(edges, r):
            if len(frozenset().union(*es)) == 2 * r:
                out.append(frozenset(es))
    return out

def exact_constraints(mats, labels, B):
    """Rows: for every pin set P with |P| <= B,  sum_M x_M [P in M] = U(P)."""
    keys = [key(M) for M in mats]
    n = len(labels)
    rows, rhs = [], []
    for P in pin_sets(labels, B):
        r = len(P)
        U = Fr(1)
        for i in range(r):
            U /= (n - 1 - 2 * i)
        rows.append([1.0 if P <= K else 0.0 for K in keys]); rhs.append(float(U))
    return np.array(rows), np.array(rhs)

def max_deviation(N, B, Sigma, cond_edge=None):
    """Max over exact-B laws on N labels of |P(Q in A') - U(Q)| over pin sets Q,
    A' the projection through the neutral pairing Sigma (list of pairs).
    If cond_edge is given, A is conditioned on that edge (law E) before projecting.
    Returns {|Q|: max deviation}."""
    labels = list(range(N))
    mats = list(all_matchings(labels))
    Aeq, beq = exact_constraints(mats, labels, B)
    projs = []
    for M in mats:
        P = M
        for (u, v) in Sigma:
            P = join(P, u, v)
        projs.append(key(P))
    rest = [x for x in labels if all(x not in s for s in Sigma)]
    n2 = len(rest)
    res = {}
    for r in range(1, B + 1):
        best = 0.0
        Qs = pin_sets(rest, r)
        Qs = [Q for Q in Qs if len(Q) == r][:12]
        for Q in Qs:
            U = 1.0
            for i in range(r):
                U /= (n2 - 1 - 2 * i)
            c = np.array([1.0 if Q <= K else 0.0 for K in projs])
            if cond_edge is not None:
                e = frozenset(cond_edge)
                ind = np.array([1.0 if e in key(M) else 0.0 for M in mats])
                pe = 1.0 / (N - 1)  # exact for B >= 1
                c = c * ind / pe
            for sgn in (1, -1):
                lp = linprog(-sgn * c, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
                best = max(best, abs(-lp.fun * sgn - U) if lp.status == 0 else 0)
        res[r] = best
    return res

# ---------------------------------------------------------------- 3. identity
def averaging_identity(N=12, support=30, seed=3, t=5):
    """Exact identities for law E with absolute threshold t = g(m):
       (i)  m P(L >= t) >= sum_uv P(uv in A) P_E,uv(L' >= t)
       (ii) sum_uv P(uv in A) P_E,uv(L' >= t-1) = m P(L >= t) + E[(m - L) 1{L = t-1}]."""
    rng = random.Random(seed)
    labels = list(range(N)); m = N // 2
    mats = list(all_matchings(labels))
    A_sup = rng.sample(mats, support); B_sup = rng.sample(mats, support)
    a = [Fr(rng.randint(1, 9)) for _ in A_sup]; sa = sum(a); a = [x / sa for x in a]
    b = [Fr(rng.randint(1, 9)) for _ in B_sup]; sb = sum(b); b = [x / sb for x in b]
    pg = sum(pa * pb for A, pa in zip(A_sup, a) for B, pb in zip(B_sup, b) if giant(A, B, t))
    drift = sum(pa * pb * (m - max(widths(A, B))) for A, pa in zip(A_sup, a) for B, pb in zip(B_sup, b)
                if max(widths(A, B)) == t - 1)
    r_t, r_t1 = Fr(0), Fr(0)
    for u, v in itertools.combinations(labels, 2):
        for A, pa in zip(A_sup, a):
            if A[u] != v: continue
            A2 = join(A, u, v)
            for B, pb in zip(B_sup, b):
                B2 = join(B, u, v)
                if giant(A2, B2, t): r_t += pa * pb
                if giant(A2, B2, t - 1): r_t1 += pa * pb
    return m * pg, r_t, r_t1, m * pg + drift

# ---------------------------------------------------------------- 4. obstruction
def coset_obstruction(n=5, trials=4000, seed=7):
    """Exact strength-3 product on F_2^n (n = 5, N = 32, m = 16, g = 15):
    A = translation by a uniform nonzero a; B = independent uniform matchings inside the
    cosets of a uniform codimension-2 subspace W.  Every component lies in W+c u W+c+a,
    so L <= 8 < 15 on the whole support.  Law J at a fixed seed merges two such blocks
    into width 15 = g(16) at order 15; law E (uv in A) only shrinks a cycle."""
    rng = random.Random(seed)
    N = 2 ** n; m = N // 2; t = g(m)
    def rand_W():
        while True:
            f1, f2 = rng.randrange(1, N), rng.randrange(1, N)
            if f1 != f2: return f1, f2      # W = ker(x.f1) n ker(x.f2)
    dot = lambda x, f: bin(x & f).count("1") & 1
    u, v = 0, N - 1
    hitsJ = hitsE = 0; maxL = 0; condE = 0
    for _ in range(trials):
        a = rng.randrange(1, N); A = {x: x ^ a for x in range(N)}
        f1, f2 = rand_W()
        B = {}
        for c in range(4):
            cos = [x for x in range(N) if (dot(x, f1), dot(x, f2)) == (c >> 1, c & 1)]
            B.update(rand_matching(cos, rng))
        maxL = max(maxL, max(widths(A, B)))
        hitsJ += giant(join(A, u, v), join(B, u, v), t)
        if A[u] == v:
            condE += 1; hitsE += giant(join(A, u, v), join(B, u, v), t)
    return maxL, t, hitsJ / trials, condE, hitsE

# ---------------------------------------------------------------- 5. uniform numbers
@lru_cache(None)
def dfact(k):  # (2k-1)!!
    r = 1
    for i in range(1, 2 * k, 2): r *= i
    return r

def cyc(w):  # number of (A,B) on 2w labels forming one alternating cycle
    return dfact(w) * 2 ** (w - 1) * math.factorial(w - 1)

def uniform_numbers(m):
    N = 2 * m; tot = dfact(m) ** 2
    def EC(w):  # expected number of width-w components
        return Fr(math.comb(N, 2 * w) * cyc(w) * dfact(m - w) ** 2, tot)
    pg = sum(EC(w) for w in range(g(m), m + 1))
    # fixed seed u != v under the joined projection J
    # bad merge: u, v in distinct components, widths w1 + w2 - 1 >= g(m), no giant
    bad = Fr(0)
    for w1 in range(1, m):
        for w2 in range(1, m - w1 + 1):
            if w1 + w2 - 1 < g(m) or max(w1, w2) >= g(m): continue
            cnt = math.comb(N - 2, 2 * w1 - 1) * math.comb(N - 2 * w1 - 1, 2 * w2 - 1)
            bad += Fr(cnt * cyc(w1) * cyc(w2) * dfact(m - w1 - w2) ** 2, tot)
    # loss: u, v in the same giant component and no piece keeps width >= g(m)
    split = Fr(0)
    for w in range(g(m), m + 1):
        same = Fr(math.comb(N - 2, 2 * w - 2) * cyc(w) * dfact(m - w) ** 2, tot)
        # given u, v in the same width-w cycle, v is uniform among the other 2w-1 positions;
        # odd distance d=2a+1 (a = 0..w-1) splits into widths a, w-1-a
        kill = sum(1 for a in range(w) if a < g(m) and w - 1 - a < g(m))
        kill += (w - 1) if w - 1 < g(m) else 0   # even distance: shrink to w-1
        split += same * Fr(kill, 2 * w - 1)
    return dict(pg=pg, pg_prev=sum(Fr(math.comb(N - 2, 2 * w) * cyc(w) * dfact(m - 1 - w) ** 2, dfact(m - 1) ** 2)
                                    for w in range(g(m), m)),
                bad=bad, split=split)

# ---------------------------------------------------------------- 6. profile LPs
def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def b_weight(lam):
    from collections import Counter
    w = Fr(1)
    for j, c in Counter(lam).items():
        w *= Fr(1, (2 * j) ** c * math.factorial(c))
    return w

def uniform_profile(m):
    lams = list(partitions(m))
    K = Fr(4 ** m, math.comb(2 * m, m))
    q = {lam: K * b_weight(lam) for lam in lams}
    assert sum(q.values()) == 1
    return q

def test_value(lam, T):
    from collections import Counter
    c = Counter(lam); r = 1
    for j, t in Counter(T).items():
        r *= math.comb(c[j], t)
    return r

def tests(B):
    out = []
    for s in range(0, B + 1):
        out += list(partitions(s))
    return out

def profile_lp(m, B, t=None):
    if t is None: t = g(m)
    if t > m: return 0.0
    lams = list(partitions(m)); U = uniform_profile(m)
    Ts = tests(B)
    A = np.array([[float(test_value(l, T)) for l in lams] for T in Ts])
    rhs = np.array([float(sum(U[l] * test_value(l, T) for l in lams)) for T in Ts])
    c = np.array([1.0 if l[0] >= t else 0.0 for l in lams])
    lp = linprog(c, A_eq=A, b_eq=rhs, bounds=(0, None), method="highs")
    return lp.fun if lp.status == 0 else None

def edge_deletion_profile(q, m):
    """Profile form of E averaged over seeds: size-biased cycle loses one width."""
    out = {}
    for lam, p in q.items():
        for i, j in enumerate(lam):
            if i > 0 and lam[i - 1] == j: continue
            mult = lam.count(j)
            new = list(lam); new.remove(j)
            if j > 1: new.append(j - 1)
            new = tuple(sorted(new, reverse=True))
            out[new] = out.get(new, 0) + p * Fr(j * mult, m)
    return out

def profile_map_exactness(m, B):
    """Residual of each (B-1)-test of the pushed law against span of B-tests."""
    lams = list(partitions(m))
    Ts = tests(B); Ts2 = tests(B - 1)
    Amat = np.array([[float(test_value(l, T)) for l in lams] for T in Ts]).T
    worst = 0.0
    for T in Ts2:
        f = []
        for lam in lams:
            val = 0.0
            for i, j in enumerate(lam):
                if i > 0 and lam[i - 1] == j: continue
                new = list(lam); new.remove(j)
                if j > 1: new.append(j - 1)
                val += j * lam.count(j) / m * test_value(tuple(sorted(new, reverse=True)), T)
            f.append(val)
        f = np.array(f)
        coef, *_ = np.linalg.lstsq(Amat, f, rcond=None)
        worst = max(worst, float(np.max(np.abs(Amat @ coef - f))))
    return worst

if __name__ == "__main__":
    print("1. surgery classification:", check_surgery())
    print("2. residual marginals (max |P(Q in A') - U(Q)| by |Q|):")
    print("   J, N=8,  B=2, one pair    :", max_deviation(8, 2, [(6, 7)]))
    print("   E, N=8,  B=2, uv=67 in A  :", max_deviation(8, 2, [(6, 7)], cond_edge=(6, 7)))
    print("   J, N=10, B=3, two pairs   :", max_deviation(10, 3, [(6, 7), (8, 9)]))
    mpg, r_t, r_t1, rhs2 = averaging_identity()
    print("3. (N=12, absolute t=5) m P(L>=t) = %s >= sum_uv P(uv in A) P_E(L'>=g) = %s : %s" % (mpg, r_t, mpg >= r_t))
    print("   drift identity sum_uv P(uv in A) P_E(L'>=g-1) = m P(L>=g) + E[(m-L)1{L=g-1}]:", r_t1 == rhs2)
    print("4. coset product on F_2^5: max L on samples=%d < g=%d; P_J(L'>=g) at seed (0,31) ~ %.4f;"
          " E-conditioned samples %d with giant' %d" % coset_obstruction())
    for m in (103,):
        d = uniform_numbers(m)
        print("5. uniform m=%d, absolute g=93: P(L>=g)=%.4f  P(L'>=g at m-1)=%.4f  P(bad merge, fixed seed)=%.4f  P(giant lost, fixed seed)=%.4f"
              % (m, d["pg"], d["pg_prev"], d["bad"], d["split"]))
    print("6. profile map E sends exact-B to exact-(B-1): worst residual",
          max(profile_map_exactness(m, B) for m, B in [(8, 3), (10, 4), (12, 4)]))
    U = uniform_profile(12); D = edge_deletion_profile(U, 12); U2 = uniform_profile(11)
    print("   E pushes uniform(12) to uniform(11):", all(D.get(l, 0) == U2[l] for l in U2))
    print("   relative-law values v(m,B,t) = min P(L>=t) over exact profile laws; diagonals (m-k,B-k,t):")
    for (m, B, t) in [(12, 8, 11), (14, 8, 11), (16, 8, 12), (18, 8, 13), (20, 8, 14), (20, 8, 13)]:
        vals = [profile_lp(m - k, B - k, t) for k in range(0, 5)]
        print("    start (m,B,t)=(%d,%d,%d): " % (m, B, t) + "  ".join("%.4f" % x for x in vals))
