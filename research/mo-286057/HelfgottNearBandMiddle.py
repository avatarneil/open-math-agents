"""Near-band middle shapes (a, b, 1^c): closed-set column reduction to the two-row band.

Checker for HelfgottNearBandMiddle.html.  Run:  python3 HelfgottNearBandMiddle.py   (about 1-2 minutes; numpy)
Add --big for the B = 200 finite table.

  [1] exact   Jack e-Pieri coefficient g (vertical strips onto two-rows) vs brute-force zonal products, m <= 9
  [2] exact   omega_lam((m)) = m 2^(1-m) P(lam)/m!; the closed form of R; the closed form of T(a,b,1^c)
  [3] brute   the reduction inequality on random laws at m = 5 (all c, all kappa), and the identity for <A,P>
  [4] cert    interval (decimal, correctly rounded ln) certificate: rate r(t, beta) < 0 for t <= 1 - 2 delta
  [5] float   finite table: reduction vs lifted on near-band middle shapes at B = 100
  [6] exact   Lemma P3 (three-row Kerov path class): one-step formulas and the path lower bound vs exact DP
  [7] float   map of the three tools (reduction, dual reduction, lifted path class) over all middle shapes

Imports MatchingAssociationBounds.py, HelfgottAsymptoticProjectorRange.py, HelfgottBalancedKreinEnergy.py and
their dependencies.
"""
import itertools
import math
import random
import sys
import time
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from math import comb, factorial, lgamma, log, log2, prod

sys.path.insert(0, '.')
import numpy as np

import MatchingAssociationBounds as M
import HelfgottAsymptoticProjectorRange as APR
import HelfgottBalancedKreinEnergy as BK

BIG = '--big' in sys.argv
ALPHA = 2


def D(k):
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


def cat(n):
    return comb(2 * n, n) // (n + 1)


def dim2(lam):
    return M.hook_dim(tuple(2 * x for x in lam)) if lam else 1


_Z = {}


def zon(n):
    if n not in _Z:
        _Z[n] = ([()], {(): {(): F(1)}}) if n == 0 else M.zonal_spherical(n)
    return _Z[n]


def unif_profile(m):
    parts, _ = zon(m)
    size = {r: F(2 ** m * factorial(m), M.zee(r) * 2 ** len(r)) for r in parts}
    return {r: size[r] / D(m) for r in parts}


def conj(l):
    return [sum(1 for x in l if x > j) for j in range(l[0])] if l else []


def cJ(l):
    cj = conj(l)
    return prod(ALPHA * (l[i] - j - 1) + (cj[j] - i - 1) + 1 for i in range(len(l)) for j in range(l[i]))


def bcell(l, i, j):
    a, L = l[i] - j - 1, conj(l)[j] - i - 1
    return F(ALPHA * a + L + 1, ALPHA * a + L + ALPHA)


def pieri_g(kap, lam, c):
    """coefficient of J_lam in J_kap J_(1^c) (alpha = 2): Macdonald VI (6.24), Jack limit, C - R cells."""
    new = [(i, j) for i in range(len(lam)) for j in range(lam[i]) if not (i < len(kap) and j < kap[i])]
    R, C = {i for i, _ in new}, {j for _, j in new}
    p = F(1)
    for i in range(len(kap)):
        for j in range(kap[i]):
            if j in C and i not in R:
                p *= bcell(lam, i, j) / bcell(kap, i, j)
    return p * factorial(c) * cJ(kap) / cJ(lam)


def g_closed(a, b, c):
    return F((2 * a + 1) * 2 * b, (2 * a + 1 + c) * (2 * b + c))


# ------------------------------------------------------------------ [1]
def product_zonal(rho, c, mu, kap):
    """(J_mu J_kap)^(rho) = binom(m,c)^-1 sum over component sets S with ||S|| = c of omega_mu(S) omega_kap(S^c)."""
    m, l = sum(rho), len(rho)
    _, omc = zon(c)
    _, omk = zon(m - c)
    tot = F(0)
    for r in range(l + 1):
        for S in itertools.combinations(range(l), r):
            if sum(rho[i] for i in S) == c:
                a = tuple(sorted((rho[i] for i in S), reverse=True))
                b = tuple(sorted((rho[i] for i in range(l) if i not in S), reverse=True))
                tot += omc[mu][a] * omk[kap][b]
    return tot / comb(m, c)


def check_pieri(mmax=9):
    n = 0
    for m in range(3, mmax + 1):
        parts, om = zon(m)
        pr = unif_profile(m)
        for c in range(1, m - 1):
            for kap in [p for p in zon(m - c)[0] if len(p) <= 2]:
                P = {r: product_zonal(r, c, (1,) * c, kap) for r in parts}
                tot = F(0)
                for lam in parts:
                    g = dim2(lam) * sum(pr[r] * P[r] * om[lam][r] for r in parts)
                    tot += g
                    strip = (len(lam) >= len(kap) and all(lam[i] - (kap[i] if i < len(kap) else 0) in (0, 1)
                                                         for i in range(len(lam)))
                             and all(lam[i] >= (kap[i] if i < len(kap) else 0) for i in range(len(lam)))
                             and len(lam) <= len(kap) + c)
                    if g:
                        assert g > 0 and strip, (m, c, kap, lam)
                        assert g == pieri_g(kap, lam, c), (m, c, kap, lam)
                        n += 1
                        if len(kap) == 2 and lam == kap + (1,) * c:
                            assert g == g_closed(kap[0], kap[1], c)
                assert tot == 1
    print(f'  [1] (J_kap J_(1^c))^ = sum_lam g_lam omega_lam with g_lam > 0 only on vertical strips, sum 1, and')
    print(f'      g_lam = c! c_kap/c_lam prod_(C-R) b_lam/b_kap (Jack e-Pieri), {n} coefficients, m <= {mmax} (exact);')
    print(f'      g(a,b,1^c) = (2a+1)(2b)/((2a+1+c)(2b+c)) for lam = kap + (1^c)')


# ------------------------------------------------------------------ [2]
def Pcells(lam):
    return prod(2 * j - i for i in range(len(lam)) for j in range(lam[i]) if i or j)


def omega_ham(lam):
    m = sum(lam)
    return F(m * Pcells(lam), 2 ** (m - 1) * factorial(m))


def R_def(a, b, c):
    m = a + b + c
    lam, kap = (a, b) + (1,) * c, (a, b)
    return (F(dim2(lam)) * abs(omega_ham(lam)) * D(c) * D(m - c)
            / (D(m) * cat(c) * g_closed(a, b, c) * dim2(kap) * abs(omega_ham(kap))))


def R_closed(a, b, c):
    m = a + b + c
    return F(m, m - c) * F(c + 1, 2 ** c) * F(2 * a * (2 * b - 1), (2 * a + c) * (2 * b - 1 + c))


def Rdual_def(a, b, c):
    """F = omega_kap on the closed 2u-set (u = a+b <= B), column on the complement."""
    m, u = a + b + c, a + b
    lam, kap = (a, b) + (1,) * c, (a, b)
    return (F(dim2(lam)) * abs(omega_ham(lam)) * D(u) * D(c)
            / (D(m) * dim2(kap) * g_closed(a, b, c) * cat(c) * abs(omega_ham((1,) * c))))


def T_closed(a, b, c):
    """T(lam) = |P(lam)| pi_m(lam) for lam = (a, b, 1^c), b >= 1."""
    m = a + b + c
    return F(2 ** m * factorial(m) * (2 * a - 2 * b + 1),
             D(a) * 2 ** (b - 1) * factorial(b - 1) * factorial(c)
             * (2 * a + c + 1) * (2 * a + c) * (2 * b + c) * (2 * b + c - 1))


def check_closed_forms():
    for m in range(2, 10):
        parts, om = zon(m)
        for lam in parts:
            assert om[lam][(m,)] == omega_ham(lam)
    cnt = 0
    for m in range(4, 61):
        for c in range(1, m - 2):
            for b in range(1, (m - c) // 2 + 1):
                a = m - b - c
                if a < b:
                    continue
                assert R_def(a, b, c) == R_closed(a, b, c)
                lam = (a, b) + (1,) * c
                T = F(abs(Pcells(lam)) * dim2(lam), D(m))
                assert T == T_closed(a, b, c)
                if m <= 30:
                    assert abs(math.log(T) - APR.logT_gen(lam)) < 1e-9
                cnt += 1
    print(f'  [2] omega_lam((m)) = m 2^(1-m) prod_(cells != (0,0)) (2j-i) / m! for every lam, m <= 9 (exact vs zonals);')
    print(f'      R = d|omega(m)| D_c D_(m-c) / (D_m Cat(c) g d_kap |omega_kap(m-c)|)')
    print(f'        = (m/(m-c)) (c+1) 2^-c (2a)(2b-1)/((2a+c)(2b-1+c)) and the closed form of T(a,b,1^c),')
    print(f'      {cnt} shapes with m <= 60 (exact)')
    row = []
    for (a, b, c) in [(30, 30, 140), (50, 10, 140), (120, 120, 560), (200, 40, 560)]:
        R, u = Rdual_def(a, b, c), a + b
        p = a / u
        row.append(f'({a},{b},1^{c}): {(math.log(R.numerator) - math.log(R.denominator)) / u:+.4f} vs '
                   f'{p * log(p) + (1 - p) * log(1 - p):+.4f}')
    print('      dual prefactor: log R_dual / u vs -H(a/u) (nats): ' + '; '.join(row))


# ------------------------------------------------------------------ [3]
def all_matchings(labels):
    labels = list(labels)
    if not labels:
        yield ()
        return
    a = labels[0]
    for i in range(1, len(labels)):
        rest = labels[1:i] + labels[i + 1:]
        for mm in all_matchings(rest):
            yield ((a, labels[i]),) + mm


def overlay(x, y):
    """profile (component sizes in edges per colour) of two perfect matchings on the same label set."""
    px, py = {}, {}
    for u, v in x:
        px[u], px[v] = v, u
    for u, v in y:
        py[u], py[v] = v, u
    seen, prof = set(), []
    for s in px:
        if s in seen:
            continue
        L, cur, use_x = 0, s, True
        while True:
            seen.add(cur)
            nxt = px[cur] if use_x else py[cur]
            if use_x:
                L += 1
            use_x = not use_x
            cur = nxt
            if cur == s and use_x:
                break
        prof.append(L)
    return tuple(sorted(prof, reverse=True))


def check_brute(m=5, trials=3, seed=1):
    rnd = random.Random(seed)
    labels = list(range(2 * m))
    allm = list(all_matchings(labels))
    parts, om = zon(m)
    worst = 0.0
    for trial in range(trials):
        supp = rnd.sample(allm, 36)
        w = [rnd.random() ** 3 for _ in supp]
        tot = sum(w)
        law = {x: wi / tot for x, wi in zip(supp, w)}
        sets = [frozenset(e) for e in law]
        A = {}
        for x, px in law.items():
            for y, py in law.items():
                r = overlay(x, y)
                A[r] = A.get(r, 0.0) + px * py
        for c in range(1, m - 1):
            for kap in [p for p in zon(m - c)[0] if len(p) <= 2]:
                lam_list = [(kap[0], kap[1] if len(kap) > 1 else 0, c)]
                # <A, P> directly and through closed sets
                AP = sum(pr * float(product_zonal(r, c, (1,) * c, kap)) for r, pr in A.items())
                lhs_id, rhs = 0.0, 0.0
                _, omc = zon(c)
                _, omk = zon(m - c)
                for T in itertools.combinations(labels, 2 * c):
                    Tset = set(T)
                    cond = {}
                    for x, px in law.items():
                        if all((u in Tset) == (v in Tset) for u, v in x):
                            z = tuple(e for e in x if e[0] in Tset)
                            rest = tuple(e for e in x if e[0] not in Tset)
                            cond.setdefault(z, {})
                            cond[z][rest] = cond[z].get(rest, 0.0) + px
                    G = {}
                    for z, dz in cond.items():
                        for z2, dz2 in cond.items():
                            g = 0.0
                            for y1, q1 in dz.items():
                                for y2, q2 in dz2.items():
                                    g += q1 * q2 * float(omk[kap][overlay(y1, y2)])
                            G[(z, z2)] = g
                    for (z, z2), g in G.items():
                        lhs_id += float(omc[(1,) * c][overlay(z, z2)]) * g
                    rhs += sum(G[(z, z)] for z in cond)
                lhs_id /= comb(m, c)
                rhs *= D(c) / cat(c) / comb(m, c)
                assert abs(lhs_id - AP) < 1e-12, (c, kap, lhs_id, AP)
                assert AP <= rhs + 1e-12
                for lam in parts:
                    if len(kap) == 2 and lam == kap + (1,) * c:
                        Alam = sum(pr * float(om[lam][r]) for r, pr in A.items())
                        g = float(g_closed(kap[0], kap[1], c))
                        assert Alam >= -1e-12 and g * Alam <= AP + 1e-12
                        if rhs > 1e-12:
                            worst = max(worst, g * Alam / rhs)
    print(f'  [3] brute force, m = {m}, {trials} random laws on 36 matchings, every c and two-row kappa:')
    print(f'      <A,P> = binom(m,c)^-1 sum_T sum_(z,z\') Pr(z)Pr(z\') omega_col(z,z\') E[omega_kap(Y_z,Y\'_z\')] '
          f'(tolerance 1e-12),')
    print(f'      g <A,omega_lam> <= <A,P> <= (D_c/Cat(c)) binom(m,c)^-1 sum_T sum_z Pr(z)^2 E[omega_kap(Y_z,Y\'_z)];'
          f' largest ratio {worst:.3f}')


# ------------------------------------------------------------------ [4]
getcontext().prec = 50
D1, D2, D3 = Decimal(1), Decimal(2), Decimal(3)
LN2 = D2.ln()
EPS = Decimal('1e-40')


def dlog2_up(x):
    return x.ln() / LN2 + EPS


def dlog2_dn(x):
    return x.ln() / LN2 - EPS


def F4_up(s):
    """upper bound for F(s) = 1 - H2(1-s, s/3, s/3, s/3) = 1 + (1-s)log2(1-s) + s log2(s/3), 0 < s <= 3/4."""
    if s <= 0:
        return D1
    return D1 + (D1 - s) * dlog2_up(D1 - s) + s * dlog2_up(s / D3) + EPS


def sigma_dn(t, be):
    num = (be * (D1 - t)).quantize(Decimal('1e-45'), rounding=ROUND_FLOOR)
    den = (D2 * (D1 - t * be)).quantize(Decimal('1e-45'), rounding=ROUND_CEILING)
    return (num / den) - EPS


def cell_bound(t0, t1, be):
    """upper bound of r(t) = -t be + (1 - t be) F(sigma(t)) on [t0, t1]; sigma is decreasing in t, F decreasing."""
    Fv = F4_up(sigma_dn(t1, be))
    return -t0 * be + max((D1 - t0 * be) * Fv, (D1 - t1 * be) * Fv) + EPS


def certify_box(d_lo, d_hi, t_hi, tol=Decimal('-1e-6'), maxw=None):
    """certify r < 0 for delta in [d_lo, d_hi], beta >= 1/(2+d_hi), 0 <= t <= t_hi (bisection on t)."""
    be = D1 / (D2 + d_hi)
    stack, worst, cells = [(Decimal(0), t_hi)], Decimal(-10), 0
    while stack:
        t0, t1 = stack.pop()
        v = cell_bound(t0, t1, be)
        if v < tol and (maxw is None or t1 - t0 <= maxw):
            worst = max(worst, v)
            cells += 1
        else:
            if t1 - t0 < Decimal('1e-7'):
                return None, cells
            mid = (t0 + t1) / 2
            stack += [(t0, mid), (mid, t1)]
    return worst, cells


def check_certificate():
    t0 = time.time()
    # (a) the clean region t <= 1 - 2 delta, delta in [0.001, 1/2], strips in delta
    edges = [Decimal('0.001')]
    while edges[-1] < Decimal('0.5'):
        nxt = edges[-1] * Decimal('1.05') + Decimal('0.0005')
        edges.append(min(nxt, Decimal('0.5')))
    worst_all, tot_cells = Decimal(-10), 0
    for d_lo, d_hi in zip(edges, edges[1:]):
        w, cells = certify_box(d_lo, d_hi, D1 - D2 * d_lo)
        assert w is not None, (d_lo, d_hi)
        worst_all, tot_cells = max(worst_all, w), tot_cells + cells
    print(f'  [4] interval certificate (decimal, 50 digits, correctly rounded ln, outward margins 1e-40):')
    print(f'      r(t, beta) = -t beta + (1 - t beta) F(beta(1-t)/(2(1-t beta))) < 0 for all t <= 1 - 2 delta_lo,')
    print(f'      beta >= 1/(2 + delta_hi), over {len(edges) - 1} delta-strips covering [0.001, 0.5]; {tot_cells} t-cells;'
          f' max cell bound {float(worst_all):+.2e} bits/m')
    # (b) per-delta: largest certified theta and the decay gamma on t <= theta
    print('      per-delta table (theta = largest t on a 1e-3 grid certified with margin; gamma = -max cell bound):')
    print('        delta    m/B<=     theta(cert)  gamma on t<=1-2delta (bits/m)   rate at t=0')
    for d in ('0.002', '0.005', '0.01', '0.02', '0.04338', '0.1', '0.2', '0.3', '0.4', '0.5', '0.6'):
        dd = Decimal(d)
        th = Decimal('0.000')
        lo, hi = 0, 1000
        while hi - lo > 1:
            mid = (lo + hi) // 2
            w, _ = certify_box(dd, dd, Decimal(mid) / 1000, tol=Decimal('-1e-9'))
            if w is not None:
                lo = mid
            else:
                hi = mid
        th = Decimal(lo) / 1000
        tcl = max(Decimal(0), D1 - D2 * dd)
        w, _ = certify_box(dd, dd, tcl if tcl > 0 else Decimal('0.0001'), tol=Decimal('-1e-9'), maxw=Decimal('1e-4'))
        r0 = cell_bound(Decimal(0), Decimal(0), D1 / (D2 + dd))
        print(f'        {d:<8} {2 + float(dd):<9.5f} {float(th):<12.3f} {(-float(w)) if w is not None else float("nan"):<30.5f}'
              f' {float(r0):+.5f}')
    print(f'      ({time.time() - t0:.1f} s)')


# ------------------------------------------------------------------ [5]
def log2_U_two(mp, Bp, a, b):
    """log2 of the single-atom family bound |omega_kap((m'))| / max_j Q_fam for kap = (a, b), exact pins
    through B'.  -inf if b <= B' (no energy)."""
    if b <= Bp:
        return -math.inf
    s = Bp // 2
    n = a - b
    js = [j for j in range(0, s // 3 + 1) if mp - 4 * j >= n]
    return (BK.logham_f(mp, n) - max(BK.logQfam_f(mp, n, j) for j in js)) / log(2)


def lse2(xs):
    xs = [x for x in xs if x > -math.inf]
    if not xs:
        return -math.inf
    mx = max(xs)
    return mx + log2(sum(2 ** (x - mx) for x in xs))


def lifted_abc(a, b, c, B):
    """log2 (charge/h0) of the best s = B lifted kernel for (a, b, 1^c), eps = 0, exact DP over subshapes."""
    m = a + b + c

    def shp(A, bb, C):
        return (A, bb) + (1,) * C if bb > 0 else ((A,) if A > 0 else ())
    W = {(a, b, c): 0.0}
    for t in range(1, B + 1):
        n, NW = m - t, {}
        for bb in range(0, b + 1):
            for C in range(0, c + 1):
                if bb == 0 and C > 0:
                    continue
                A = n - bb - C
                if A < max(bb, 1) or A > a:
                    continue
                acc = []
                for nu, p in APR.kerov_up(shp(A, bb, C), frac=float).items():
                    if len(nu) > 2 and nu[2] > 1:
                        continue
                    key = (nu[0], nu[1] if len(nu) > 1 else 0, max(0, len(nu) - 2))
                    if key in W and p > 0:
                        acc.append(log(p) + W[key])
                if acc:
                    mx = max(acc)
                    NW[(A, bb, C)] = mx + log(sum(math.exp(x - mx) for x in acc))
        W = NW
    lam = shp(a, b, c)
    return (APR.lD(m - B) - APR.lD(m) + APR.logT_gen(lam) - max(W.values()) - APR.log_h0(m)) / log(2)


def finite_table():
    print('  [5] finite near-band middle shapes, log2 of summed charge bounds / h0 (floats):')
    print('      reduction: sum_(a,b) R(a,b,c) U_(a,b)(m-c, B-c) with the exact single-atom band bound;'
          ' lifted: exact DP')
    rows = [(100, 205), (100, 210), (100, 220)] + ([(200, 410), (200, 420)] if BIG else [])
    for B, m in rows:
        out = []
        for c in (1, 2, 4, 8):
            red, lif = [], []
            for b in range(2, (m - c) // 2 + 1):
                a = m - b - c
                if a < b or b + c <= B or a >= m - B:
                    continue
                red.append(log2(float(R_closed(a, b, c))) + log2_U_two(m - c, B - c, a, b))
                if c <= 2 and (m - c - 2 * b) <= 24:
                    lif.append(lifted_abc(a, b, c, B))
            out.append(f'c={c}: {lse2(red):+6.1f}' + (f' / {lse2(lif):+5.1f}' if lif else ''))
        tots = {'B/4': [], 'B/2': [], '(1-2d)B': []}
        lim = {'B/4': B / 4, 'B/2': B / 2, '(1-2d)B': (1 - 2 * (m / B - 2)) * B}
        for c in range(1, B + 1):
            for b in range(max(2, B - c + 1), (m - c) // 2 + 1):
                a = m - b - c
                if a < b or a >= m - B:
                    continue
                v = log2(float(R_closed(a, b, c))) + log2_U_two(m - c, B - c, a, b)
                for k in tots:
                    if c <= lim[k]:
                        tots[k].append(v)
        print(f'      (B, m) = ({B}, {m}), m/B = {m / B:.3f}:  ' + ';  '.join(out))
        print('          totals over c <= ' + ', '.join(f'{k}: {lse2(v):+6.1f}' for k, v in tots.items()))
    print('      (after the slash: lifted, summed only over the most balanced shapes a - b <= 24, c = 1, 2;'
          ' the full lifted sum is larger)')


# ------------------------------------------------------------------ [6]
def step_probs(A, Bb, C):
    """exact Kerov probabilities of the three steps from (A, Bb, 1^C), Bb >= 2, C >= 1, A >= Bb."""
    d = 2 * A - 2 * Bb
    p0 = F((d + 2) * (2 * A + C), (d + 1) * 2 * A * (2 * A + C + 2))
    p1 = F(d * (2 * Bb + C - 1), (d + 1) * (2 * Bb - 1) * (2 * Bb + C + 1))
    pc = F(2 * (2 * A + C + 1) * (2 * Bb + C), (2 * A + C + 2) * (2 * Bb + C + 1) * (C + 2))
    return p0, p1, pc


def path_lower(a, b, c, x, y, z):
    """Lemma P3 lower bound for p_up_B(nu -> lam), nu = (a-x, b-y, 1^(c-z)), B = x+y+z."""
    Lam = F(1)
    for A in range(a - x, a):
        Lam /= 2 * A
    for Bb in range(b - y, b):
        Lam /= 2 * Bb - 1
    for C in range(c - z, c):
        Lam *= F(2, C + 2)
    cnt = F(comb(x + y + z, z) * comb(x + y, x), max(x, y) + 1)
    ds, de = 2 * (a - x - b + y), 2 * (a - b)
    gap = F(1) if de >= ds else None
    Qs, Qe = 2 * (b - y) + (c - z), 2 * b + c
    Ps, Pe = 2 * (a - x) + (c - z), 2 * a + c
    corr = F(Qs * (Qs - 1), Qe * (Qe - 1)) * F(Ps * (Ps + 1), Pe * (Pe + 1))
    return cnt * Lam * corr, (ds, de)


def exact_pup(nu, lam):
    """exact upward transition probability nu -> lam by DP over the Kerov chain."""
    s = sum(lam) - sum(nu)
    cur = {tuple(nu): F(1)}
    for _ in range(s):
        nxt = {}
        for mu, p in cur.items():
            for mu2, q in APR.kerov_up(mu).items():
                if all(i < len(lam) and mu2[i] <= lam[i] for i in range(len(mu2))):
                    nxt[mu2] = nxt.get(mu2, F(0)) + p * q
        cur = nxt
    return cur.get(tuple(lam), F(0))


def check_P3():
    n = 0
    for A in range(2, 12):
        for Bb in range(2, A + 1):
            for C in range(1, 8):
                up = APR.kerov_up((A, Bb) + (1,) * C)
                p0, p1, pc = step_probs(A, Bb, C)
                assert up[(A + 1, Bb) + (1,) * C] == p0
                assert up.get((A, Bb + 1) + (1,) * C, F(0)) == p1
                assert up[(A, Bb) + (1,) * (C + 1)] == pc
                n += 1
    k, tight = 0, []
    for (a, b, c) in [(6, 4, 4), (7, 5, 3), (6, 6, 5), (8, 3, 5), (7, 7, 4), (9, 5, 6)]:
        for x in range(0, a):
            for y in range(0, b - 1):
                for z in range(0, c):
                    if a - x < b - y or x + y + z == 0 or x + y + z > 7:
                        continue
                    nu, lam = (a - x, b - y) + (1,) * (c - z), (a, b) + (1,) * c
                    ex = exact_pup(nu, lam)
                    lo, (ds, de) = path_lower(a, b, c, x, y, z)
                    if de < ds:
                        lo_sq = lo * lo * F(de + 1, ds + 1)
                        assert ex * ex >= lo_sq, (a, b, c, x, y, z)
                        tight.append(float(lo_sq / (ex * ex)) ** 0.5)
                    else:
                        assert ex >= lo, (a, b, c, x, y, z)
                        tight.append(float(lo / ex))
                    k += 1
    print(f'  [6] Lemma P3: the three step probabilities from (A, b, 1^C) agree with Kerov\'s rule'
          f' ({n} states, exact);')
    print(f'      the path-class lower bound holds against the exact DP in {k} cases (exact);'
          f' bound/exact ranges {min(tight):.3f} - {max(tight):.3f}')


# ------------------------------------------------------------------ [7]
L2 = log(2)


def xlx(x):
    x = np.asarray(x, float)
    return np.where(x > 0, x * np.log(np.maximum(x, 1e-300)), 0.0)


def Phi(al, bb, ga, be, xi, up):
    ze = be - xi - up
    return ((ga - be + xi + up - ze) * L2 + xlx(1 - be) - xlx(al - xi) - xlx(bb - up) - xlx(ga - ze)
            - xlx(be) + xlx(xi) + xlx(up) + xlx(ze))


def best_phi(al, bb, ga, be, n=150):
    xs, us = np.linspace(0, min(al, be), n), np.linspace(0, min(bb, be), n)
    X, U = np.meshgrid(xs, us)
    Z = be - X - U
    ok = (Z >= 0) & (Z <= ga) & (X - U <= al - bb)
    return float(np.where(ok, Phi(al, bb, ga, be, X, U), np.inf).min())


def F4(s):
    if s <= 0:
        return 1.0
    s = min(s, 0.75)
    return 1 + (1 - s) * log2(1 - s) + s * log2(s / 3)


def red_rate(al, bb, ga, be):
    return 9.0 if ga >= be else (-ga + (1 - ga) * F4((be - ga) / (2 * (1 - ga)))) * L2


def dual_rate(al, bb, ga, be):
    u = al + bb
    if u >= be:
        return 9.0
    p = al / u
    return -u * (-(p * log(p) + (1 - p) * log(1 - p))) + ga * F4((be - u) / (2 * ga)) * L2


def check_rate_formulas():
    """the continuum rates against exact finite values (exact logs, divided by m)."""
    out = []
    for m in (400, 1600):
        B = m // 2 - m // 50
        a, b, c = int(0.3 * m), int(0.2 * m), 0
        c = m - a - b
        x, y = int(0.05 * m), int(0.1 * m)
        z = B - x - y
        lo, _ = path_lower(a, b, c, x, y, z)
        T = T_closed(a, b, c)
        q = F(D(m - B), D(m)) * T / lo
        val = math.log(q.numerator) - math.log(q.denominator) - APR.log_h0(m)
        ph = float(Phi(a / m, b / m, c / m, B / m, x / m, y / m))
        out.append(f'm={m}: exact/m {val / m:+.5f}, Phi {ph:+.5f}')
        R = R_closed(m // 4, m // 4 - 3, m // 2 + 3)
        assert R > 0
    print('  [7a] lifted path rate Phi vs exact log of (p_B T / (h0 * path bound)) / m at one shape: ' + '; '.join(out))


def union_map(N=80):
    print('  [7] float map over all middle shapes (a, b, 1^c) = m(alpha, beta_2, gamma), N x N grid, nats per m:')
    print('      reduction (c <= B), dual (a+b <= B), lifted path class Phi; worst of the best of the three')
    for d in (0.01, 0.02, 0.04338, 0.06, 0.1, 0.2):
        be = 1 / (2 + d)
        worst, arg, cnt = -9.0, None, 0
        for i in range(1, N):
            for j in range(1, N):
                ga = i / N
                bb = j / N * (1 - ga) / 2
                al = 1 - ga - bb
                if al < bb or bb + ga <= be or al >= 1 - be:
                    continue
                cnt += 1
                r = min(red_rate(al, bb, ga, be), dual_rate(al, bb, ga, be))
                if r < 0:
                    continue
                v = best_phi(al, bb, ga, be)
                if v > worst:
                    worst, arg = v, (al, bb, ga)
        edge = max(best_phi(al, 1e-7, 1 - al - 1e-7, be, 400) for al in np.linspace(0.30, 0.45, 61))
        print(f'      delta={d:<8} shapes {cnt:5d}; worst uncovered-by-reduction lifted rate {worst:+.4f}'
              f' at (alpha, b/m, c/m) = ({arg[0]:.3f}, {arg[1]:.3f}, {arg[2]:.3f}); b/m -> 0 edge {edge:+.4f}')


def main():
    t0 = time.time()
    check_pieri()
    check_closed_forms()
    check_brute()
    check_certificate()
    check_P3()
    check_rate_formulas()
    finite_table()
    union_map()
    print(f'done in {time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
