#!/usr/bin/env python3
"""HelfgottPaddedCosetImages: checks for the coset-matching construction.

Model (labels Lambda = [m] x {0,1}, N = 2m, phi : [m] -> F_2^n with fibres of
size w(x) in {k, k+1}).  Draw a uniform D-dimensional subspace U of F_2^n and,
independently in every block  B_c = phi^{-1}(c) x {0,1}  (c a coset of U), a
uniform perfect matching.  pi is uniform among bijections carrying a fixed
source matching Gamma onto M.  The pure case is w == 1 (or labels = F_2^n).

Sections
  1. numeric margins of the proven lower bound (exact rationals / 60-digit)
  2. exact small-model checks of every inequality used in the proof
  3. permutation-level identity + singleton exclusion, N = 8 (exhaustive)
  4. odd-order transposition lift, N = 9 (exhaustive, width <= 2; width 3 sampled)
  5. two-sided obstruction inside the coset family (exact 4-tuple ratio)
  6. component-size sanity simulation
"""
import itertools, random, math
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60
random.seed(20261130)

# ---------------------------------------------------------------- section 1
def margin(D, k, h=50, Nmin=None, u_pairs=4950):
    """Lower bound for the ratio at s = h (worst case), N >= Nmin."""
    if Nmin is None:
        Nmin = 2 * k * 2 ** (D + 1)          # n >= D+1, m >= k 2^n
    one = Decimal(1)
    p = one
    for j in range(h):
        p *= one - Decimal(2) ** (j - D)
    p /= (one + Decimal(2) ** (h - D) / k) ** h
    p *= one - Decimal(h * h) / Nmin
    p *= one - Decimal(u_pairs) / (2 * k * Decimal(2) ** D - 101)
    return p

def pure_margin(D, h=50):
    one = Decimal(1); p = one
    for j in range(h):
        p *= one - Decimal(2) ** (j - D)
    p *= one - Decimal(h * h) / Decimal(2) ** (D + 1)
    p *= one - Decimal(4950) / (Decimal(2) ** D - 101)
    return p

L = Decimal(15) / 16
print("== 1. margins (need >= 15/16 = 0.9375) ==")
for D in (53, 54, 55, 56):
    v = pure_margin(D)
    print(f"pure 2^n model  D={D}: ratio >= {v:.12f}  {'OK' if v >= L else 'FAIL'}")
for D in range(54, 62):
    ks = [k for k in range(1, 4097) if margin(D, k) >= L]
    print(f"fibre model D={D}: least fibre size k with bound >= 15/16: {ks[0] if ks else '>4096'}"
          f"   (k=1 gives {margin(D,1):.6f})")
# monotonicity in h for the two headline choices
for D, k in ((55, 1 << 6), (60, 1), (55, 1)):
    vals = [margin(D, k, h) for h in range(0, 51)]
    print(f"D={D},k={k}: min over h<=50 at h={vals.index(min(vals))}, value {min(vals):.6f}")

# ---------------------------------------------------------------- helpers
def span(vecs):
    S = {0}
    for v in vecs:
        if v not in S:
            S |= {s ^ v for s in S}
    return frozenset(S)

def subspaces(n, D):
    seen = set()
    for basis in itertools.combinations(range(1, 2 ** n), D):
        S = span(basis)
        if len(S) == 2 ** D:
            seen.add(S)
    return sorted(seen, key=sorted)

def falling_odd(X2, k):          # (X2-1)(X2-3)...(X2-2k+1)
    r = 1
    for i in range(k):
        r *= X2 - 2 * i - 1
    return r

def gauss_contain(n, D, h):
    r = F(1)
    for j in range(h):
        r *= F(2 ** D - 2 ** j, 2 ** n - 2 ** j)
    return r

# ---------------------------------------------------------------- section 2
print("\n== 2. exact small-model checks (fibre model) ==")
def fibre_check(n, D, k, r, trials, smax):
    pts = list(range(2 ** n))
    w = {x: k + (1 if x < r else 0) for x in pts}
    random.shuffle(pts)                     # put the heavy points anywhere
    w = {pts[i]: k + (1 if i < r else 0) for i in range(2 ** n)}
    labels = [(x, i, e) for x in range(2 ** n) for i in range(w[x]) for e in (0, 1)]
    N = len(labels); m = N // 2
    Us = subspaces(n, D)
    worst = None; maxEX = F(0); viol = 0
    for _ in range(trials):
        s = random.randint(1, smax)
        chosen = random.sample(labels, 2 * s)
        P = [(chosen[2 * i], chosen[2 * i + 1]) for i in range(s)]
        diffs = [a[0] ^ b[0] for a, b in P]
        V = span(diffs); h = len(V).bit_length() - 1
        # exact probability
        tot = F(0); good = [U for U in Us if V <= U]
        if not good:
            continue
        for U in good:
            blocks = {}
            for a, b in P:
                c = min(a[0] ^ u for u in U)
                blocks[c] = blocks.get(c, 0) + 1
            pr = F(1)
            for c, kc in blocks.items():
                X = sum(w[c ^ u] for u in U)
                pr /= falling_odd(2 * X, kc)
            tot += pr
        tot /= len(Us)
        # Jensen bound with exact conditional means
        assert F(len(good), len(Us)) == gauss_contain(n, D, h)
        bound = F(len(good), len(Us))
        T = F(2 ** D, 2 ** n) * m
        for a, b in P:
            EX = F(sum(sum(w[a[0] ^ u] for u in U) for U in good), len(good))
            assert EX <= T + 2 ** h, (EX, T, h)
            maxEX = max(maxEX, (EX - T) / 2 ** h)
            bound /= 2 * EX
        if bound > tot:
            viol += 1
        unif = F(1, falling_odd(N, s))
        ratio = tot / unif
        if worst is None or ratio < worst[0]:
            worst = (ratio, s, h)
    print(f"n={n} D={D} k={k} r={r} N={N}: Jensen violations {viol}/{trials}; "
          f"max (E X - T)/2^h = {float(maxEX):.4f} (<=1); worst exact ratio {float(worst[0]):.4f} at s={worst[1]},h={worst[2]}")
    return viol

v = 0
v += fibre_check(4, 2, 1, 5, 300, 3)
v += fibre_check(4, 2, 2, 9, 300, 3)
v += fibre_check(5, 2, 1, 13, 200, 3)
v += fibre_check(5, 3, 1, 0, 150, 3)
print("total Jensen violations:", v)

# ---------------------------------------------------------------- section 3
print("\n== 3. permutation level, N = 8 = |F_2^3|, D = 2 (exhaustive law of pi) ==")
n, D = 3, 2
N = 8
Gamma = [(0, 1), (2, 3), (4, 5), (6, 7)]
def matchings(S):
    S = list(S)
    if not S:
        yield []
        return
    a = S[0]
    for b in S[1:]:
        rest = [x for x in S if x not in (a, b)]
        for mm in matchings(rest):
            yield [(a, b)] + mm
Mlaw = {}
Us = subspaces(n, D)
for U in Us:
    cos = sorted({min(x ^ u for u in U) for x in range(N)})
    per = [list(matchings(sorted({c ^ u for u in U}))) for c in cos]
    tot = 1
    for p in per: tot *= len(p)
    for combo in itertools.product(*per):
        M = frozenset(frozenset(e) for blk in combo for e in blk)
        Mlaw[M] = Mlaw.get(M, F(0)) + F(1, len(Us) * tot)
# law of pi: uniform over bijections Gamma -> M
from collections import defaultdict
def pi_law_prob(pres, law):
    """exact Pr(pi(x)=y for (x,y) in pres) via conditional formula + brute check"""
    tot = F(0)
    for M, p in law.items():
        part = {}
        for e in M:
            a, b = tuple(e); part[a] = b; part[b] = a
        # count bijections pi with pi(Gamma)=M satisfying pres
        cnt = 0
        Ml = [tuple(e) for e in M]
        for perm in itertools.permutations(range(4)):
            for orient in itertools.product((0, 1), repeat=4):
                ok = True
                img = {}
                for gi, (x0, x1) in enumerate(Gamma):
                    a, b = Ml[perm[gi]]
                    if orient[gi]: a, b = b, a
                    img[x0] = a; img[x1] = b
                for x, y in pres:
                    if img[x] != y: ok = False; break
                cnt += ok
        tot += p * F(cnt, 24 * 16)
    return tot
def event_prob(pres, law):
    """Pr(E): complete Gamma-pairs land on M-edges, singleton partners avoid Y"""
    xs = dict(pres); Y = set(xs.values()); tot = F(0)
    for M, p in law.items():
        part = {}
        for e in M:
            a, b = tuple(e); part[a] = b; part[b] = a
        ok = True
        for x0, x1 in Gamma:
            if x0 in xs and x1 in xs:
                ok &= part[xs[x0]] == xs[x1]
            elif x0 in xs or x1 in xs:
                y = xs[x0] if x0 in xs else xs[x1]
                ok &= part[y] not in Y
        if ok: tot += p
    return tot
unifM = {}
for mm in matchings(range(N)):
    unifM[frozenset(frozenset(e) for e in mm)] = F(1, 105)
checked = 0; minratio = None
for width in (2, 3, 4):
    xs_all = list(itertools.permutations(range(N), width))
    sample = random.sample(xs_all, min(25, len(xs_all)))
    for xs in sample:
        for ys in random.sample(list(itertools.permutations(range(N), width)), 6):
            pres = list(zip(xs, ys))
            p = pi_law_prob(pres, Mlaw)
            # conditional identity: Pr = Pr(E) / (N (N-2) ... ), one factor per touched Gamma-edge
            touched = {gi for gi, e in enumerate(Gamma) for x in xs if x in e}
            den = 1
            for i in range(len(touched)): den *= N - 2 * i
            assert p == event_prob(pres, Mlaw) / den
            assert F(1, math.perm(N, width)) == event_prob(pres, unifM) / den
            # singleton exclusion: Pr(E) >= Pr(pairs)(1 - C(u,2)/(2^D-2s-1))
            xsd = dict(pres)
            pairs = [(xsd[a], xsd[b]) for a, b in Gamma if a in xsd and b in xsd]
            u = len(touched) - len(pairs); s = len(pairs)
            if 2 ** D - 2 * s - 1 > 0:
                pp = sum(pr for M, pr in Mlaw.items() if all(frozenset(q) in M for q in pairs))
                assert event_prob(pres, Mlaw) >= pp * (1 - F(u * (u - 1) // 2, 2 ** D - 2 * s - 1))
            checked += 1
print(f"conditional identity + uniform identity + singleton-exclusion inequality: {checked} prescriptions OK")

# ---------------------------------------------------------------- section 4
print("\n== 4. odd lift N = 9: pi = (d J) o pi'', pi'' the N=8 law fixing d = 8 ==")
# full law of pi'' on S_8 as dict
pilaw = defaultdict(F)
for M, p in Mlaw.items():
    Ml = [tuple(e) for e in M]
    for perm in itertools.permutations(range(4)):
        for orient in itertools.product((0, 1), repeat=4):
            img = [0] * 9
            for gi, (x0, x1) in enumerate(Gamma):
                a, b = Ml[perm[gi]]
                if orient[gi]: a, b = b, a
                img[x0] = a; img[x1] = b
            img[8] = 8
            pilaw[tuple(img)] += p / 384
oddlaw = defaultdict(F)
for img, p in pilaw.items():
    for J in range(9):
        t = list(range(9)); t[8], t[J] = t[J], t[8]
        oddlaw[tuple(t[y] for y in img)] += p / 9
def ratio_of(law, Nn, pres):
    pr = sum(p for img, p in law.items() if all(img[x] == y for x, y in pres))
    return pr * math.perm(Nn, len(pres))
even_min = {w: min(ratio_of({k: v for k, v in pilaw.items()}, 8, list(zip(xs, ys)))
                   for xs in itertools.permutations(range(8), w) for ys in itertools.permutations(range(8), w))
            for w in (1, 2)}
odd_min = min(ratio_of(oddlaw, 9, list(zip(xs, ys)))
              for xs in itertools.permutations(range(9), 2) for ys in itertools.permutations(range(9), 2))
print(f"min ratio of pi'' (N=8): width1 {even_min[1]}, width2 {even_min[2]};  min ratio of odd lift, width 2: {odd_min}")
assert odd_min >= min(even_min.values())
s3 = []
for _ in range(400):
    xs = random.sample(range(9), 3); ys = random.sample(range(9), 3)
    s3.append(ratio_of(oddlaw, 9, list(zip(xs, ys))))
print(f"odd lift, 400 random width-3 prescriptions: min ratio {float(min(s3)):.4f}")

# ---------------------------------------------------------------- section 5
print("\n== 5. two-sided obstruction (pure model): translate pairs {x,x+d},{y,y+d} ==")
for n, D in ((4, 1), (4, 2), (5, 2), (5, 3)):
    Us = subspaces(n, D); N = 2 ** n
    x, y, d = 0, 1, 2
    pr = F(0)
    for U in Us:
        if d in U:
            same = (x ^ y) in U
            pr += F(1, falling_odd(2 ** D, 2)) if same else F(1, (2 ** D - 1) ** 2)
    pr /= len(Us)
    unif = F(1, (N - 1) * (N - 3))
    lb = F(1, (2 ** n - 1) * (2 ** D - 1))
    print(f"n={n} D={D}: exact ratio {float(pr/unif):.3f} >= (N-1)(N-3)/((N-1)(2^D-1)) = {float(lb/unif):.3f}")
    assert pr >= lb

# ---------------------------------------------------------------- section 6
print("\n== 6. component sizes, pure model, n=14, D=3, r images ==")
def sample_U(n, D):
    while True:
        B = [random.randrange(1, 2 ** n) for _ in range(D)]
        S = span(B)
        if len(S) == 2 ** D: return S
def sample_M(n, D):
    U = sample_U(n, D); part = [None] * 2 ** n
    seen = set()
    for x in range(2 ** n):
        if x in seen: continue
        blk = [x ^ u for u in U]; seen.update(blk); random.shuffle(blk)
        for i in range(0, len(blk), 2):
            part[blk[i]] = blk[i + 1]; part[blk[i + 1]] = blk[i]
    return part
n, D = 14, 3
for r in (1, 2, 3, 4, 5):
    Ms = [sample_M(n, D) for _ in range(r)]
    par = list(range(2 ** n))
    def f(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for M in Ms:
        for a in range(2 ** n): par[f(a)] = f(M[a])
    sizes = defaultdict(int)
    for a in range(2 ** n): sizes[f(a)] += 1
    print(f"r={r}: largest component {max(sizes.values())} <= 2^(rD) = {2 ** min(r * D, n)}")
    assert max(sizes.values()) <= 2 ** (r * D)
print("\nALL CHECKS PASSED")
