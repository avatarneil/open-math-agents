"""Checker for HelfgottWeakFiniteRounding.html   (python3 HelfgottWeakFiniteRounding.py, needs numpy, ~6 s)

Toy model: N labels, strength t (records on t-sets, "perfect" records = t/2 internal edges,
u = u_{t/2}).  The real case is t = 100; the identities checked here are stated for general t.

[1] Counting identity  E_theta 1[R_theta in A] = C(N/2,t/2)/M'_t = u_{t/2}  for EVERY matching A
    (exact big integers, incl. t = 100 at N = 200, 400, 1000).
[2] Test family at N = 10, t = 4: every prescription on <= t inputs (as its exact conditional
    image set S_T) and every record on a t-set.  Checks
      - E_theta a_T(theta) = u exactly, a_T = P_unif(R_theta | T);
      - a_T(theta) in {1} (at most one theta) or <= beta = 1/(N-2t+1)   (prescriptions);
      - the mixture  mu_theta ∝ U * (1 - c 1[R_theta])  has exactly uniform one-copy marginal.
[3] Depletion mixture O2 (c in {1/16, 1/8, 1/2, 0.79}): all k-copy product tests satisfy
      ((1-c)^u/(1-cu))^k <= ratio <= (1-cu)^-k      (k = 1, 2 exhaustive; k = 3..8 sampled
      + all repeated/near-repeated tuples), i.e. two-sided per-copy slack eps_in = cu/(1-cu).
[4] Absence mixture O1 (c = 1): upper <= (1-u)^-k, lower >= the Z/beta bound; every atom of
    every component has an absent perfect record.
[5] Sharp threshold algebra: at c_crit = eps/(1-(1-eps)u) the O2 slack cu/(1-cu) equals the
    Theorem W threshold eps*u/(1-u) exactly, and p_c = 1 - p_Z (O2 is extremal for the Z-mgf).
    Exact binomial tails: below threshold the W bound holds; above, P(good) decays.
[6] Calibration at t = 100: matching vs permutation record caps, q_W, O1 validity range M'/N.
"""
import itertools, math, random
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
np.seterr(all="ignore")   # spurious BLAS matmul warnings on some macOS builds; NaNs would fail the checks

ok_all = True
def check(cond, msg):
    global ok_all
    ok_all &= bool(cond)
    print(("  ok  " if cond else "  FAIL") + " " + msg)

def dfact(n):
    r = 1
    while n > 1: r *= n; n -= 2
    return r
def u_perfect(N, t):            # P(fixed perfect matching of a t-set is contained in uniform A)
    return F(1, math.prod(N - 1 - 2 * j for j in range(t // 2)))

# ---------------------------------------------------------------- [1]
print("[1] counting identity E_theta 1[R_theta subset A] = u_{t/2}")
for N, t in ((8, 4), (10, 4), (12, 6), (200, 100), (400, 100), (1000, 100)):
    Mp = math.comb(N, t) * dfact(t - 1)          # number of perfect t-records
    per_A = math.comb(N // 2, t // 2)            # perfect t-records inside any fixed matching
    check(F(per_A, Mp) == u_perfect(N, t), f"N={N} t={t}: C(N/2,t/2)/M' = 1/prod(N-1-2j) (M' = {Mp:.3e})")

# ---------------------------------------------------------------- [2]
print("[2] test family at N=10, t=4")
N, t = 10, 4
def matchings(s):
    if not s:
        yield (); return
    a = s[0]
    for i in range(1, len(s)):
        rest = s[1:i] + s[i + 1:]
        for mm in matchings(rest):
            yield ((a, s[i]),) + mm
Ms = [frozenset(frozenset(e) for e in mm) for mm in matchings(tuple(range(N)))]
nA = len(Ms)
partner = [dict() for _ in Ms]
for i, A in enumerate(Ms):
    for e in A:
        a, b = tuple(e); partner[i][a] = b; partner[i][b] = a
u = u_perfect(N, t)
# thetas: perfect records (Y, R) with R a perfect matching of a t-set
thetas = []
for Y in itertools.combinations(range(N), t):
    for mm in matchings(Y):
        thetas.append(frozenset(frozenset(e) for e in mm))
Th = np.array([[1 if R <= A else 0 for A in Ms] for R in thetas], dtype=np.int64)   # |theta| x |A|
# tests: prescription types (forced pairs F, half-pinned singles H; pinned label set P = F u H)
tests, names = [], []
labels = range(N)
for j in range(0, t + 1):
    for P in itertools.combinations(labels, j):
        P = list(P)
        # partial matchings of P: choose forced pairs, rest half-pinned
        def pms(lst):
            if not lst:
                yield []; return
            a, rest = lst[0], lst[1:]
            for m in pms(rest):          # a half-pinned
                yield [(a,)] + m
            for i in range(len(rest)):   # a forced with rest[i]
                for m in pms(rest[:i] + rest[i + 1:]):
                    yield [(a, rest[i])] + m
        for pm in pms(P):
            Fp = [p for p in pm if len(p) == 2]; H = [p[0] for p in pm if len(p) == 1]
            Pset = set(P)
            vec = [1 if all(partner[i][a] == b for a, b in Fp) and all(partner[i][h] not in Pset for h in H) else 0
                   for i in range(nA)]
            if sum(vec): tests.append(vec); names.append(("pres", tuple(Fp), tuple(H)))
npres = len(tests)
for Y in itertools.combinations(range(N), t):
    Ys = set(Y); recs = defaultdict(list)
    for i, A in enumerate(Ms):
        recs[frozenset(e for e in A if e <= Ys)].append(i)
    for r, idx in recs.items():
        vec = [0] * nA
        for i in idx: vec[i] = 1
        tests.append(vec); names.append(("rec", Y, r))
S = np.array(tests, dtype=np.int64)              # |tests| x |A|
sz = S.sum(axis=1)                               # |S_T|  (u(T) = sz/nA up to the lift constant)
NT = Th @ S.T                                    # |theta| x |tests| : |S_T ∩ {A ⊇ R_theta}|
print(f"      {len(thetas)} thetas, {npres} prescription types + {len(tests)-npres} records = {len(tests)} tests, {nA} matchings")
check(all(F(int(NT[:, s].sum()), len(thetas) * int(sz[s])) == u for s in range(len(tests))),
      "E_theta a_T(theta) = u = 1/63 exactly for every test T")
beta = F(1, N - 2 * t + 1)
good = True; forced_ok = True
for s in range(npres):
    col = NT[:, s]; nf = int((col == sz[s]).sum())
    forced_ok &= nf <= 1
    unf = col[col != sz[s]]
    if len(unf): good &= F(int(unf.max()), int(sz[s])) <= beta
check(forced_ok and good, f"prescriptions: a_T = 1 for at most one theta, otherwise a_T <= 1/(N-2t+1) = {beta}")
mx_rec = max(F(int(NT[th, s]), int(sz[s])) for s in range(npres, len(tests)) for th in range(len(thetas)) if NT[th, s] != sz[s])
print(f"      (records as conditioning events: max unforced a = {mx_rec}; records are not used for the beta bound)")
nth = int(Th[0].sum())
for c in (F(1, 2), F(1)):
    marg = [sum(F(1) - c * int(Th[th, i]) for th in range(len(thetas))) / (len(thetas) * (1 - c * u)) for i in range(nA)]
    check(all(m == 1 for m in marg), f"c={c}: mixture one-copy marginal is exactly uniform on all {nA} matchings")

# ---------------------------------------------------------------- [3]
print("[3] depletion mixture O2: two-sided per-copy slack cu/(1-cu) at every k")
A = NT / sz[None, :]                              # a_T(theta) as floats
uf = float(u)
rng = random.Random(7)
def ratios(c, tup):
    prod = np.ones(len(thetas))
    for s in tup: prod *= 1 - c * A[:, s]
    return prod.mean() / (1 - c * uf) ** len(tup)
for c in (1 / 16, 1 / 8, 1 / 2, 0.79):
    lo_pc = (1 - c) ** uf / (1 - c * uf); up_pc = 1 / (1 - c * uf)
    # k = 2 exhaustive via Gram matrix
    B = 1 - c * A
    G = (B.T @ B) / len(thetas) / (1 - c * uf) ** 2
    k1 = B.mean(axis=0) / (1 - c * uf)
    okk = (k1.min() >= lo_pc - 1e-12) and (k1.max() <= up_pc + 1e-12) and (G.min() >= lo_pc ** 2 - 1e-12) and (G.max() <= up_pc ** 2 + 1e-12)
    worst = [k1.min() ** 1, G.min() ** 0.5]; best = [k1.max(), G.max() ** 0.5]
    for k in range(3, 9):
        tups = [tuple(rng.randrange(len(tests)) for _ in range(k)) for _ in range(1500)]
        tups += [(s,) * k for s in rng.sample(range(len(tests)), 400)]
        tups += [(s,) * (k - 1) + (rng.randrange(len(tests)),) for s in rng.sample(range(len(tests)), 400)]
        for tup in tups:
            r = ratios(c, tup)
            okk &= lo_pc ** k - 1e-12 <= r <= up_pc ** k + 1e-12
            worst.append(r ** (1 / k)); best.append(r ** (1 / k))
    check(okk, f"c={c}: per-copy ratio in [{min(worst):.6f}, {max(best):.6f}] within "
               f"[(1-c)^u/(1-cu), 1/(1-cu)] = [{lo_pc:.6f}, {up_pc:.6f}]  (eps_in = cu/(1-cu) = {c*uf/(1-c*uf):.5f})")
cs = [i / 1000 for i in range(1, 797)]
check(all(1 - (1 - c) ** uu / (1 - c * uu) <= c * uu / (1 - c * uu) + 1e-15 for c in cs for uu in (uf, 1e-6, 1e-12))
      and -math.log(1 - 0.797) > 2 * 0.797,
      "lower slack 1-(1-c)^u/(1-cu) <= cu/(1-cu) for c <= 0.796 (needs -ln(1-c) <= 2c)")

# ---------------------------------------------------------------- [4]
print("[4] absence mixture O1 (c=1)")
B = 1 - A
G = (B.T @ B) / len(thetas) / (1 - uf) ** 2
k1 = B.mean(axis=0) / (1 - uf)
check(abs(k1.max() - 1 / (1 - uf)) < 1e-12 or k1.max() <= 1 / (1 - uf) + 1e-12, f"k=1 upper ratio max {k1.max():.6f} <= 1/(1-u) = {1/(1-uf):.6f}")
check(G.max() <= 1 / (1 - uf) ** 2 + 1e-12, f"k=2 upper ratio max {G.max():.6f} <= (1-u)^-2 = {(1/(1-uf))**2:.6f}")
Mp = len(thetas); bf = float(beta); gam = -math.log(1 - bf) / bf
def lower_bound(k):
    z = k / Mp
    return (1 - z) * math.exp(-gam * k * uf / (1 - z)) / (1 - uf) ** k
pres_idx = range(npres)
mins = {1: min(k1[:npres]), 2: G[:npres, :npres].min()}
okb = mins[1] >= lower_bound(1) - 1e-12 and mins[2] >= lower_bound(2) - 1e-12
for k in range(3, 7):
    m = 1e9
    tups = [tuple(rng.randrange(npres) for _ in range(k)) for _ in range(2000)] + [(s,) * k for s in range(npres)]
    for tup in tups: m = min(m, ratios(1.0, tup))
    mins[k] = m; okb &= m >= lower_bound(k) - 1e-12
eps1 = uf / (1 - uf)
check(okb, "prescription tests: ratio >= (1-k/M')exp(-gamma k u/(1-k/M'))/(1-u)^k, gamma=-ln(1-beta)/beta; "
           + ", ".join(f"k={k}: {mins[k]:.4f}>={lower_bound(k):.4f}" for k in sorted(mins)))
check(all(mins[k] >= (1 - eps1) ** k for k in mins), f"so two-sided per-copy slack eps_in = u/(1-u) = {eps1:.5f} suffices here (k<=6)")
check(all(Th[th].sum() == nth for th in range(len(thetas))) and all(F(int(Th[th].sum()), nA) == u for th in range(len(thetas))),
      "each component mu_theta gives R_theta probability 0, so every atom's empirical measure misses R_theta")

# ---------------------------------------------------------------- [5]
print("[5] the sharp probabilistic threshold eps_out*u/(1-u)")
eps = F(1, 16)
for uu in (F(1, 63), F(1, 10 ** 6), F(1, 10 ** 30)):
    cc = eps / (1 - (1 - eps) * uu)
    epsin = cc * uu / (1 - cc * uu)
    pc = (1 - cc) * uu / (1 - cc * uu)
    pZ = (1 + epsin) * (1 - uu)
    check(epsin == eps * uu / (1 - uu) and pc == (1 - eps) * uu and 1 - pZ == pc,
          f"u={uu}: c_crit={float(cc):.6f}, O2 slack = eps u/(1-u), p_c = (1-eps)u = 1-p_Z")
def lbinom_cdf(q, p, k):    # P(Bin(q,p) <= k) exactly via lgamma
    return sum(math.exp(math.lgamma(q + 1) - math.lgamma(j + 1) - math.lgamma(q - j + 1) + j * math.log(p) + (q - j) * math.log1p(-p)) for j in range(0, k + 1))
def KL(a, b):
    return a * math.log(a / b) + (1 - a) * math.log((1 - a) / (1 - b))
uu = 1e-3; e = 1 / 16
for ratio_c in (0.5, 0.9, 1.1, 2.0):            # c relative to c_crit
    cc = ratio_c * e / (1 - (1 - e) * uu)
    pc = (1 - cc) * uu / (1 - cc * uu)
    rows = []
    for q in (2 * 10 ** 5, 10 ** 6, 4 * 10 ** 6):
        thr = math.floor((1 - e) * q * uu)
        low = lbinom_cdf(q, pc, thr)               # P(count of R_theta <= (1-eps) q u) under component theta
        rows.append((q, low))
    if ratio_c < 1:
        okw = all(low <= math.exp(-q * KL((1 - e) * uu, pc)) * 1.0000001 for q, low in rows)
        check(okw and rows[-1][1] < rows[0][1], f"c = {ratio_c} c_crit (eps_in below threshold): bad-atom prob "
              + ", ".join(f"q={q}: {low:.2e}" for q, low in rows) + " <= exp(-q D) and -> 0")
    else:
        check(rows[-1][1] > rows[0][1] or rows[-1][1] > 0.4, f"c = {ratio_c} c_crit (eps_in above threshold): bad-atom prob "
              + ", ".join(f"q={q}: {low:.4f}" for q, low in rows) + " -> 1 (good atoms exponentially rare)")

# ---------------------------------------------------------------- [6]
print("[6] calibration at t = 100, eps_out = 1/16: matching vs permutation record caps")
def telephone(n):
    a, b = 1, 1
    for i in range(2, n + 1): a, b = b, b + (i - 1) * a
    return b
I100 = telephone(100); e = 1 / 16
def ln_dfact_odd(n): return math.lgamma(n + 2) - ((n + 1) // 2) * math.log(2) - math.lgamma((n + 1) // 2 + 1)
def ln_u(N, y, k):
    a = N - y; b = y - 2 * k
    return (math.lgamma(a + 1) - math.lgamma(a - b + 1)) + ln_dfact_odd(N - 2 * y + 2 * k - 1) - ln_dfact_odd(N - 1)
def kl_small(a, b):  # D(a||b) for tiny a,b, stable
    return a * math.log(a / b) - a + b
L10 = math.log(10)
print("      log10N | log10 u*  | log10 cap_match | log10 q_W(match) | log10 u_perm | log10 cap_perm | log10 q_W(perm) | log10 M'/N")
okc = True
for lgN in (3, 4, 6, 9):
    N = 10 ** lgN
    lnus = [ln_u(N, 100, k) for k in range(51)]
    lnu = min(lnus)
    lnM = (math.lgamma(N + 1) - math.lgamma(101) - math.lgamma(N - 99)) + math.log(I100)
    # analytic: worst type is the smallest u; use log form
    dlo = (1 - e) * math.log((1 - e) / (1 - e / 2)) - (1 - e) + (1 - e / 2)
    dup = (1 + e) * math.log(1 + e) - e
    lq_match = (math.log(math.log(4) + lnM) - math.log(min(dlo, dup)) - lnu) / L10
    lnup = -sum(math.log(N - i) for i in range(100))                 # u_perm = 1/N^(100)
    lnMp = math.lgamma(N + 1) - math.lgamma(101) - math.lgamma(N - 99) - lnup   # C(N,100) N^(100) full prescriptions
    lq_perm = (math.log(math.log(4) + lnMp) - math.log(min(dlo, dup)) - lnup) / L10
    lnMprime = (math.lgamma(N + 1) - math.lgamma(101) - math.lgamma(N - 99)) + math.log(dfact(99))
    cap_m = (math.log(e) + lnu) / L10; cap_p = (math.log(e) + lnup) / L10
    print(f"      {lgN:>6} | {lnu/L10:9.2f} | {cap_m:15.2f} | {lq_match:16.2f} | {lnup/L10:12.2f} | {cap_p:14.2f} | {lq_perm:15.2f} | {(lnMprime/L10 - lgN):9.2f}")
    okc &= lnMprime / L10 - lgN > lq_match + 10 and abs(lnu - lnus[50]) < 1e-9
check(okc, "worst record type is k=50 and the O1 validity range M'/N exceeds q_W(match) by > 10^10")
print("      dlo/u = %.6f, dup/u = %.6f (per-u KL exponents at eps_in = cap/2)" % (dlo, dup))

print("ALL CHECKS PASS" if ok_all else "SOME CHECK FAILED")
