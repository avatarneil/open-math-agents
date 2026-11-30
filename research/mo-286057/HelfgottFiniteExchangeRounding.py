"""Checker for HelfgottFiniteExchangeRounding.html  (python3 -I HelfgottFiniteExchangeRounding.py, ~20 s)

[1] Binary moment rigidity (exact Fractions): a 0/1 vector whose subset product
    moments are u^|I| is i.i.d. Bernoulli(u); upper-only moments give a Bernoulli(p)
    mgf domination.
[2] Records: exact record probabilities u_k vs brute force; the uniform-transport lift
    P(sigma in T | sigma M0 = A) depends only on the record of A on the target set,
    with nonnegative coefficients (exhaustive over S_6 and S_8 slices).
[3] A dependent exact multi-copy law (star law with 3 copies, N=8, single-edge pins):
    counts C_T are exactly Binomial(3,1/7) although the copies are far from independent.
[4] Chernoff check against exact binomial tails.
[5] Calibration table q*(N) (sufficient) vs q_min(N) (necessary for empirical rounding)
    at strength t=100, compared with the adaptive depth log_52 log N.
[6] Upper-only input cannot give a lower bound: matchings avoiding one edge.
"""
import itertools, math
from fractions import Fraction as F
from collections import Counter

ok_all = True
def check(cond, msg):
    global ok_all
    ok_all &= bool(cond)
    print(("  ok  " if cond else "  FAIL") + " " + msg)

# ---------------------------------------------------------------- [1]
print("[1] binary moment rigidity")
for q in range(1, 7):
    for u in (F(1, 7), F(2, 9), F(1, 105)):
        good = True
        for pat in itertools.product((0, 1), repeat=q):
            ones = [i for i in range(q) if pat[i]]
            zeros = [i for i in range(q) if not pat[i]]
            # Moebius inversion: P(pattern) = sum_{J subset zeros} (-1)^|J| m_{ones u J}
            p = sum((-1) ** j * math.comb(len(zeros), j) * u ** (len(ones) + j) for j in range(len(zeros) + 1))
            good &= (p == u ** len(ones) * (1 - u) ** len(zeros))
        check(good, f"q={q} u={u}: joint law forced to be iid Bernoulli")
# upper-only: E prod(1+x Y_i) = sum_I x^|I| m_I <= (1+x p)^q for x>=0 whenever m_I <= p^|I|
import random
rng = random.Random(1)
good = True
for trial in range(200):
    q = rng.randint(1, 5); p = F(rng.randint(1, 20), 40)
    # random law on {0,1}^q with m_I <= p^|I|: mixture of product laws with coordinate probs <= p
    comps = [[F(rng.randint(0, 40), 40) * p for _ in range(q)] for _ in range(3)]
    w = [F(1, 3)] * 3
    def m(I):
        return sum(wk * math.prod([c[i] for i in I], start=F(1)) for wk, c in zip(w, comps))
    for x in (F(1, 2), F(3), F(10)):
        lhs = sum(x ** len(I) * m(I) for r in range(q + 1) for I in itertools.combinations(range(q), r))
        good &= lhs <= (1 + x * p) ** q
check(good, "upper-only moments => factorial-mgf domination by Bin(q,p) (200 random laws)")

# ---------------------------------------------------------------- [2]
print("[2] records and the uniform-transport lift")
def matchings(s):
    if not s:
        yield (); return
    a = s[0]
    for i in range(1, len(s)):
        rest = s[1:i] + s[i + 1:]
        for mm in matchings(rest):
            yield ((a, s[i]),) + mm
def dfact(n):
    r = 1
    while n > 1: r *= n; n -= 2
    return r
def falling(n, k):
    return math.prod(range(n - k + 1, n + 1)) if k > 0 else 1
def u_rec(N, y, k):  # record with k internal edges on a y-set, others matched outside
    return F(falling(N - y, y - 2 * k) * dfact(N - 2 * y + 2 * k - 1), dfact(N - 1))
for N, y in ((10, 4), (10, 6), (12, 4)):
    Ms = list(matchings(tuple(range(N))))
    Y = set(range(y)); cnt = Counter()
    for mm in Ms:
        rec = frozenset(e for e in mm if e[0] in Y and e[1] in Y)
        cnt[rec] += 1
    good = all(F(c, len(Ms)) == u_rec(N, y, len(r)) for r, c in cnt.items())
    check(good and len(cnt) == sum(math.comb(y, 2 * k) * dfact(2 * k - 1) for k in range(y // 2 + 1) if y - 2 * k <= N - y),
          f"N={N} |Y|={y}: {len(cnt)} records, u_k formula exact")
for N in (6, 8):
    M0 = [(2 * i, 2 * i + 1) for i in range(N // 2)]
    perms = itertools.permutations(range(N))
    by_img = {}
    for s in perms:
        img = frozenset(frozenset((s[a], s[b])) for a, b in M0)
        by_img.setdefault(img, []).append(s)
    good = True; coeff_nonneg = True
    pres = [((0, 1), (0, 3)), ((0, 2, 5), (1, 2, 4)), ((1, 2, 3), (4, 5, 0))]
    for xs, ys in pres:
        Yset = set(ys); table = {}
        for img, ss in by_img.items():
            pr = F(sum(all(s[x] == yv for x, yv in zip(xs, ys)) for s in ss), len(ss))
            rec = frozenset(e for e in img if e <= Yset)
            if rec in table and table[rec] != pr: good = False
            table[rec] = pr
            coeff_nonneg &= pr >= 0
    check(good and coeff_nonneg, f"N={N}: lift probability is a nonnegative function of the record ({len(by_img)} images)")

# ---------------------------------------------------------------- [3]
print("[3] dependent exact 3-copy law: counts exactly binomial")
N = 8
Ms = [frozenset(frozenset(e) for e in mm) for mm in matchings(tuple(range(N)))]
R = frozenset(frozenset((2 * i, 2 * i + 1)) for i in range(4))
def compsize(*Ms_):
    adj = {v: set() for v in range(N)}
    for Mm in Ms_:
        for e in Mm:
            a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    seen = set(); best = 0
    for v in range(N):
        if v in seen: continue
        st = [v]; seen.add(v); c = 0
        while st:
            x = st.pop(); c += 1
            for z in adj[x]:
                if z not in seen: seen.add(z); st.append(z)
        best = max(best, c)
    return best
share0 = [X for X in Ms if not (X & R) and compsize(R, X) <= 4]
lawX = {R: F(1, 7)}
for X in share0: lawX[X] = F(6, 7) / len(share0)
edges = sorted({e for X in Ms for e in X}, key=sorted)
marg_ok = all(sum(p for X, p in lawX.items() if e in X) == F(1, 7) for e in edges)
check(len(share0) == 12 and marg_ok, "X law (1/7 on R, 6/7 uniform on 12 share-zero matchings) is single-edge exact, cap(R u X)=4")
# copies sigma_0 = gR, sigma_j = gX_j (X_j iid); g uniform => pin e' = g^{-1}e uniform over 28 edges
dist = Counter(); cross = Counter(); joint2 = F(0)
for X1, p1 in lawX.items():
    for X2, p2 in lawX.items():
        w = p1 * p2
        for e in edges:
            c = (e in R) + (e in X1) + (e in X2)
            dist[c] += w / len(edges)
        cross[compsize(X1, X2)] += w
binom = {c: math.comb(3, c) * F(1, 7) ** c * F(6, 7) ** (3 - c) for c in range(4)}
check(all(dist[c] == binom[c] for c in range(4)), f"C_T law {dict((c, str(dist[c])) for c in range(4))} == Bin(3,1/7)")
check(max(cross) <= 8 and cross[2] + cross[4] > 0 and sum(v for k, v in cross.items() if k <= 4) > F(1, 2),
      f"copies dependent: cap(sigma_1 u sigma_2) law {dict((k, str(v)) for k, v in sorted(cross.items()))}; iid uniform has P(cap 8)=" +
      str(F(sum(compsize(A, B) == 8 for A in Ms for B in Ms), len(Ms) ** 2)))

# ---------------------------------------------------------------- [4]
print("[4] Chernoff vs exact binomial tails")
def _pmf(q, u, c):
    return math.exp(math.lgamma(q + 1) - math.lgamma(c + 1) - math.lgamma(q - c + 1) + c * math.log(u) + (q - c) * math.log1p(-u))
def binom_upper(q, u, thr):
    return sum(_pmf(q, u, c) for c in range(math.ceil(thr), q + 1))
def binom_lower(q, u, thr):
    return sum(_pmf(q, u, c) for c in range(0, math.floor(thr) + 1))
eps = 1 / 16
good = True
for q, u in ((20000, 0.01), (100000, 0.005), (4000, 0.2)):
    mu = q * u
    up = binom_upper(q, u, (1 + eps) * mu); lo = binom_lower(q, u, (1 - eps) * mu)
    good &= up <= math.exp(-eps ** 2 * mu / (2 + eps)) and lo <= math.exp(-eps ** 2 * mu / 2)
    print(f"      q={q} u={u}: upper {up:.3e} <= {math.exp(-eps**2*mu/(2+eps)):.3e}, lower {lo:.3e} <= {math.exp(-eps**2*mu/2):.3e}")
check(good, "Chernoff tails dominate exact tails")

# ---------------------------------------------------------------- [5]
print("[5] calibration at strength t=100 (records on 100-sets, k <= 50 internal edges)")
def telephone(n):
    a, b = 1, 1
    for i in range(2, n + 1): a, b = b, b + (i - 1) * a
    return b
I100 = telephone(100)
def ln_dfact_odd(n):  # ln (n)!! for odd n
    return math.lgamma(n + 2) - ((n + 1) // 2) * math.log(2) - math.lgamma((n + 1) // 2 + 1)
def ln_u(N, y, k):
    a = N - y; b = y - 2 * k
    return (math.lgamma(a + 1) - math.lgamma(a - b + 1)) + ln_dfact_odd(N - 2 * y + 2 * k - 1) - ln_dfact_odd(N - 1)
# exactness of the log formula at a small N
check(abs(ln_u(400, 100, 50) - math.log(u_rec(400, 100, 50))) < 1e-9 and abs(ln_u(400, 100, 7) - math.log(u_rec(400, 100, 7))) < 1e-9,
      "log record formula matches exact big-int value at N=400")
kap = 17 / 16
print("      log10 N | log10 q_min (empirical necessary) | log10 q* upper-only | log10 q* two-sided | gap factor q*/q_min | log_52 log2 N")
rows = []
for lgN in (3, 4, 6, 9, 76900):  # 76900 ~ log10 of 2^255462 (first AED order)
    N = 10 ** lgN if lgN < 20 else None
    if N is not None:
        lnus = min(ln_u(N, 100, k) for k in range(51))
        lnM = (math.lgamma(N + 1) - math.lgamma(101) - math.lgamma(N - 99)) + math.log(I100)
    else:  # asymptotic: u_* ~ N^-50, M ~ N^100 I100/100!
        lnN = lgN * math.log(10)
        lnus = -50 * lnN
        lnM = 100 * lnN - math.lgamma(101) + math.log(I100)
    qmin = -lnus - math.log(kap)
    qup = math.log((2 + eps) / eps ** 2) + math.log(lnM + math.log(2)) - lnus
    qtwo = math.log(3 / eps ** 2) + math.log(lnM + math.log(4)) - lnus
    depth = math.log(lgN * math.log2(10)) / math.log(52)
    print(f"      {lgN:>7} | {qmin/math.log(10):>12.2f} | {qup/math.log(10):>12.2f} | {qtwo/math.log(10):>12.2f} | {math.exp(qtwo-qmin):>12.3e} | {depth:.2f}")
    rows.append((lgN, qmin, qtwo))
check(all(r[2] - r[1] < math.log(10) * 7 for r in rows[:4]), "sufficient/necessary gap is a polylog factor (< 1e7) for N <= 1e9")

# ---------------------------------------------------------------- [6]
print("[6] upper-only weak never yields a lower bound")
N = 10; Ms10 = list(matchings(tuple(range(N))))
e0 = (0, 1)
avoid = [mm for mm in Ms10 if e0 not in mm]
worst = F(0)
for d in (1, 2):
    for pin in itertools.combinations([(a, b) for a in range(N) for b in range(a + 1, N)], d):
        labs = [x for e in pin for x in e]
        if len(set(labs)) < 2 * d: continue
        pu = F(sum(all(e in mm for e in pin) for mm in Ms10), len(Ms10))
        pa = F(sum(all(e in mm for e in pin) for mm in avoid), len(avoid))
        worst = max(worst, pa / pu)
check(worst == F(len(Ms10), len(avoid)) and worst <= F(9, 8),
      f"N=10: uniform-avoiding-edge law has upper ratio {worst} on <=2-edge pins but probability 0 on the pin {{01}}")

print("ALL CHECKS PASS" if ok_all else "SOME CHECK FAILED")
