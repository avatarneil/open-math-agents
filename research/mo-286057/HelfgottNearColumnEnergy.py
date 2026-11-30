#!/usr/bin/env python3
"""Near-column hook energies for Helfgott MO286057(b): closed form, restriction to the column, certificates.

Run:  python3 HelfgottNearColumnEnergy.py          (about 1 minute; needs numpy + scipy)
      python3 HelfgottNearColumnEnergy.py --big    (adds m = 36, 40 to [5]; a few more minutes)

Imports HelfgottLabelledCutEnergies.py (column overlay-LP certificates, two-row zonals),
HelfgottAsymptoticProjectorRange.py (lifted hook DPs, Kerov rule), Helfgott206GiantCross.py and
MatchingAssociationBounds.py (brute-force Jack zonals).

Notation: m edges per matching, rho |- m the overlay profile of x u y (component sizes in edges per colour),
l(rho) its number of parts, omega_lam the zonal spherical function of shape 2*lam, hook a = (a, 1^(m-a)),
a = 1 the column. For a set S of components, ||S|| = total size, |S| = number of components.

 [1] Theorem H (closed form), exact, all hooks, m <= 10, against brute-force Jack zonals:
       (-2)^(m-l) omega_(a,1^(m-a))(rho) = (a-1)!/(m)_a * sum_{S: ||S|| <= a-1} (-2)^(a-1-|S|) (m + ||S||).
 [2] Ingredients of the proof, exact: the row x column product zonal
       P_t(rho) = binom(m,t)^-1 sum_{S: ||S||=t} (-1/2)^(m-t-l+|S|)
     equals (2t/(m+t)) omega_hook(t) + ((m-t)/(m+t)) omega_hook(t+1) (m <= 10), and
     omega_lam((2,1^(m-2))) = (2 n(lam') - n(lam)) / (m(m-1)) for every lam (m <= 8).
 [3] Theorem R (restriction), brute force at m = 5 on extreme exact-pin laws (B = 2):
       <A, P_t> = binom(m,t)^-1 sum_T Pr(T closed)^2 * ||g_T,col||^2 / Cat(m-t),
     the conditioned law g_T on T^c has exact pins through B - t, and the hook bound holds.
 [4] The transfer constant: c_(t+1) (m+t)/(m-t) K(m,t) / c_col(m-t) = m(m-t+1)/((m-t)(m+t+1)) < 1, exact, m <= 60.
 [5] Certified near-column hook charges (exact rational, eps = 1/16), reduction vs lifted, along fixed m/B.
 [6] Diagnostics (floating point): plain overlay LP with hook rows; B = 50 family breakdown;
     which hooks bind at fixed eta for B = 200..800.
"""
import itertools
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, prod

sys.path.insert(0, '.')
import numpy as np
from scipy.optimize import linprog

import Helfgott206GiantCross as G
import HelfgottAsymptoticProjectorRange as APR
import HelfgottLabelledCutEnergies as L

BIG = '--big' in sys.argv
EPS = F(1, 16)


def D(k):
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


def ff(m, a):
    return prod(range(m - a + 1, m + 1))


# ------------------------------------------------------------------ closed forms
def hook_closed(rho, a):
    """omega_(a,1^(m-a))(rho) from Theorem H, via A_t = sum_{||S||=t} (-1/2)^|S|."""
    m = sum(rho)
    At = [F(0)] * a
    At[0] = F(1)
    for r in rho:
        for t in range(a - 1, r - 1, -1):
            At[t] += At[t - r] * F(-1, 2)
    return (F(-1, 2) ** (m - len(rho)) * F(factorial(a - 1), ff(m, a)) * F(-2) ** (a - 1)
            * sum((m + t) * At[t] for t in range(a)))


def hook_table(m, profs):
    """Rows omega_hook(a)(rho), a = 1..m, for every profile; one pass per profile."""
    out = []
    for rho in profs:
        At = [F(0)] * m
        At[0] = F(1)
        for r in rho:
            for t in range(m - 1, r - 1, -1):
                At[t] += At[t - r] * F(-1, 2)
        sg = F(-1, 2) ** (m - len(rho))
        row, S = [], F(0)
        for a in range(1, m + 1):
            S += (m + a - 1) * At[a - 1]                     # S = sum_{t<a} (m+t) A_t
            row.append(sg * F(factorial(a - 1), ff(m, a)) * F(-2) ** (a - 1) * S)
        out.append(row)
    return out


def product_zonal(rho, t):
    """P_t(rho) = binom(m,t)^-1 sum_{S: ||S|| = t} (-1/2)^((m-t) - (l - |S|))."""
    m, l = sum(rho), len(rho)
    tot = F(0)
    for c in range(l + 1):
        for S in itertools.combinations(range(l), c):
            if sum(rho[i] for i in S) == t:
                tot += F(-1, 2) ** ((m - t) - (l - c))
    return tot / comb(m, t)


def c_hook(m, a):
    """|h_hook| dim(2 hook) / h0 = D_m 2^a (a-1)! m / ((m+a-1)(m+a)(2a-2)! (m-a+1)!)."""
    return F(D(m) * 2 ** a * factorial(a - 1) * m, (m + a - 1) * (m + a) * factorial(2 * a - 2) * factorial(m - a + 1))


def transfer(m, t):
    return F(m * (m - t + 1), (m - t) * (m + t + 1))


# ------------------------------------------------------------------ [1], [2]
def check_closed_form():
    import MatchingAssociationBounds as MAB
    for m in range(2, 11):
        parts, om = MAB.zonal_spherical(m)
        T = hook_table(m, parts)
        for i, rho in enumerate(parts):
            for a in range(1, m + 1):
                lam = (a,) + (1,) * (m - a)
                assert T[i][a - 1] == om[lam][rho], (m, rho, a)
                if m <= 7:
                    assert hook_closed(rho, a) == om[lam][rho]
        for t in range(1, m):
            for rho in parts:
                lt, lt1 = (t,) + (1,) * (m - t), (t + 1,) + (1,) * (m - t - 1)
                assert product_zonal(rho, t) == F(2 * t, m + t) * om[lt][rho] + F(m - t, m + t) * om[lt1][rho]
        if m <= 8:
            rho2 = (2,) + (1,) * (m - 2)
            for lam in parts:
                nl = sum(i * v for i, v in enumerate(lam))
                nlc = sum(comb(v, 2) for v in lam)
                assert om[lam][rho2] == F(2 * nlc - nl, m * (m - 1)), (m, lam)
    print('  Theorem H holds for every hook and every profile, m = 2..10 (exact, vs brute-force Jack zonals)')
    print('  Pieri at alpha=2: P_t = 2t/(m+t) omega_t + (m-t)/(m+t) omega_(t+1), all t, m <= 10')
    print('  omega_lam(2,1^(m-2)) = (2n(lam\') - n(lam))/(m(m-1)) for all lam, m <= 8')


# ------------------------------------------------------------------ [3] brute force restriction
def matchings(lab):
    if not lab:
        yield ()
        return
    a = lab[0]
    for k in range(1, len(lab)):
        for r in matchings(lab[1:k] + lab[k + 1:]):
            yield ((a, lab[k]),) + r


def profile(x, y):
    px, py = {}, {}
    for a, b in x:
        px[a], px[b] = b, a
    for a, b in y:
        py[a], py[b] = b, a
    seen, out = set(), []
    for v in px:
        if v in seen:
            continue
        u, side, n = v, 0, 0
        while True:
            seen.add(u)
            u = px[u] if side == 0 else py[u]
            n += side == 0
            side ^= 1
            if u == v and side == 0:
                break
        out.append(n)
    return tuple(sorted(out, reverse=True))


def exact_pin_laws(m, B, trials, seed=0):
    from scipy.sparse import lil_matrix
    N = 2 * m
    M = list(matchings(list(range(N))))
    Ms = [set(x) for x in M]
    pins = [es for s in range(1, B + 1) for es in itertools.combinations(itertools.combinations(range(N), 2), s)
            if len({v for e in es for v in e}) == 2 * s]
    A = lil_matrix((len(pins), len(M)))
    for r, Q in enumerate(pins):
        for k, x in enumerate(Ms):
            if all(e in x for e in Q):
                A[r, k] = 1
    b = np.array([D(m - len(Q)) / D(m) for Q in pins])
    laws = []
    for tr in range(trials):
        c = np.random.default_rng(seed + tr).normal(size=len(M))
        r = linprog(c, A_eq=A.tocsr(), b_eq=b, bounds=[(0, None)] * len(M), method='highs')
        laws.append(r.x / r.x.sum())
    return M, laws


def check_restriction(m=5, B=2, trials=4):
    M, laws = exact_pin_laws(m, B, trials)
    N = 2 * m
    idx = {frozenset(x): k for k, x in enumerate(M)}
    prof = {}
    for law in laws:
        S = np.nonzero(law > 1e-13)[0]
        A = Counter()
        for u in S:
            for v in S:
                key = (u, v)
                if key not in prof:
                    prof[key] = profile(M[u], M[v])
                A[prof[key]] += law[u] * law[v]
        hook = {a: sum(p * float(hook_closed(rho, a)) for rho, p in A.items()) for a in range(1, m + 1)}
        assert all(v > -1e-12 for v in hook.values())
        for t in (1, 2):
            lhs = sum(p * float(product_zonal(rho, t)) for rho, p in A.items())
            assert abs(lhs - (2 * t / (m + t) * hook[t] + (m - t) / (m + t) * hook[t + 1])) < 1e-12
            rhs, maxpin = 0.0, 0.0
            for T in itertools.combinations(range(N), 2 * t):
                Ts = set(T)
                g = Counter()                      # conditioned law on matchings of T^c
                for u in S:
                    if all((a in Ts) == (b in Ts) for a, b in M[u]):
                        g[frozenset(e for e in M[u] if e[0] not in Ts)] += law[u]
                pT = sum(g.values())
                assert abs(pT - D(t) * D(m - t) / D(m)) < 1e-12        # T closed: t-pins exact
                keys = list(g)
                en = sum(g[y] * g[z] * (-0.5) ** ((m - t) - len(profile(tuple(y), tuple(z))))
                         for y in keys for z in keys) / pT ** 2
                rhs += pT ** 2 * en
                if B - t >= 1:                     # restricted pins through B - t
                    rest = [v for v in range(N) if v not in Ts]
                    for e in itertools.combinations(rest, 2):
                        pr = sum(w for y, w in g.items() if e in y) / pT
                        maxpin = max(maxpin, abs(pr * (2 * (m - t) - 1) - 1))
            rhs /= comb(m, t)
            assert abs(lhs - rhs) < 1e-12, (t, lhs, rhs)
            assert maxpin < 1e-9
            bound = (m + t) / (m - t) * rhs
            assert hook[t + 1] <= bound + 1e-12
        print(f'    law: ||f_hook(a)||^2/dim = ' + ', '.join(f'{hook[a]:.2e}' for a in range(1, m))
              + f';  <A,P_1> = sum_T Pr^2 ||g_T,col||^2/Cat / m holds; restricted pins exact')
    print(f'  m={m}, B={B}: Theorem R verified on {trials} extreme exact-pin laws')


# ------------------------------------------------------------------ [4]
def check_transfer():
    for m in range(3, 61):
        for t in range(1, m - 1):
            K = F(comb(2 * m, 2 * t)) * F(D(t) * D(m - t), D(m)) ** 2 / comb(m, t)
            val = c_hook(m, t + 1) * F(m + t, m - t) * K / c_hook(m - t, 1)
            assert val == transfer(m, t) < 1
    for m in (8, 20, 41):
        for a in range(1, m):
            lam = (a, 1, m - a - 1) if a > 1 else (1, 1, m - 2)
            assert c_hook(m, a) == G.h_abs(lam, m) * G.hook_dim(tuple([2 * a] + [2] * (m - a))) / G.h_abs((m, 0, 0), m)
    print('  transfer constant = m(m-t+1)/((m-t)(m+t+1)) = 1 - t(m-t-1)/((m-t)(m+t+1)) < 1 (exact, m <= 60)')


# ------------------------------------------------------------------ [5]
def reduction_bound(m, B, a, eps=EPS):
    """Exact certified upper bound on the charge |h| ||f_hook(a)||^2 / h0 via Theorem R + column LP."""
    t = a - 1
    ep2 = 2 * eps / (1 - eps)
    _, Uc = L.certify(m - t, B - t, ep2, band=False, column=True)
    return (1 + eps) ** 2 * transfer(m, t) * Uc


def lifted_hook(m, B, a):
    return math.exp(APR.hook_charge(a, m - a, B) - APR.log_h0(m))


def run_certificates():
    seqs = [('5/2', [(20, 8), (30, 12)] + ([(40, 16)] if BIG else [])),
            ('8/3', [(16, 6), (24, 9), (32, 12)] + ([(40, 15)] if BIG else [])),
            ('3', [(24, 8), (30, 10)] + ([(36, 12)] if BIG else [])),
            ('16/5', [(16, 5), (32, 10)])] + ([('40/13', [(40, 13)])] if BIG else [])
    print('    m/B     m   B |  a=2: reduction / lifted  |  a=3: reduction / lifted  |  a=4: reduction / lifted')
    for name, pts in seqs:
        for m, B in pts:
            cells = []
            for a in (2, 3, 4):
                U = reduction_bound(m, B, a)
                cells.append(f'{float(U):8.4g} / {lifted_hook(m, B, a):8.4g}')
            print(f'    {name:>4}  {m:4d} {B:3d} | ' + ' | '.join(cells), flush=True)


# ------------------------------------------------------------------ [6] diagnostics
def plain_lp_hook(m, B, a, eps=EPS):
    """Overlay LP with all two-row, hook and column rows (PSD + caps), objective = one hook charge.
    Floating point optimum (diagnostic)."""
    profs, Om, col, Omf, colf = L.data(m)
    H = hook_table(m, profs)
    n = len(profs)
    th = L.theta(m, B)
    rows, ub, bub = [], [], []
    for k in range(1, m // 2 + 1):
        z = Omf[:, k] / max(1e-300, np.abs(Omf[:, k]).max())
        rows.append(z)
        if k <= B:
            ub.append(z)
            bub.append(float(eps ** 2 / (th[k] * L.dim2(m, k))) / np.abs(Omf[:, k]).max())
    for b in range(1, m - 1):                       # hooks b = 1..m-2 (b = m-1 is the two-row (m-1,1))
        z = np.array([float(H[p][b - 1]) for p in range(n)])
        s = np.abs(z).max()
        rows.append(z / s)
        if m - b <= B:
            ub.append(z / s)
            bub.append(0.0)        # pinned hooks treated as exact: favours the LP
    obj = float(c_hook(m, a)) * np.array([float(H[p][a - 1]) for p in range(n)])
    r = linprog(-obj, A_ub=np.vstack([-np.array(rows), np.array(ub)]),
                b_ub=np.append(np.zeros(len(rows)), bub), A_eq=np.ones((1, n)), b_eq=[1.0],
                bounds=[(0, None)] * n, method='highs')
    return -r.fun


def diagnostics():
    print('  (a) plain overlay LP with hook rows (exact pins for every pinned hook), one hook at a time:')
    for m, B in [(24, 10), (32, 12)]:
        print(f'      m={m}, B={B}: ' + ', '.join(f'a={a}: LP {plain_lp_hook(m, B, a):.3g} vs lifted '
                                                  f'{lifted_hook(m, B, a):.3g}' for a in (2, 3, 4)))
    print('  (b) B = 50, lifted per-shape charges by family (units of h0):')
    print('       m   r   column   hooks a<=6   hooks a>6   two-rows   largest hooks')
    for r in (5, 6, 8, 12):
        m = 100 + r
        Lh = APR.log_h0(m)
        hs = {a: math.exp(APR.hook_charge(a, m - a, 50) - Lh) for a in range(1, m - 50)}
        ts = sum(math.exp(APR.tworow_charge(m - b, b, 50) - Lh) for b in range(51, m // 2 + 1))
        top = sorted(hs.items(), key=lambda x: -x[1])[:3]
        print(f'     {m:3d}  {r:2d}  {hs[1]:7.3g}  {sum(hs[a] for a in range(2, 7)):10.3g}  '
              f'{sum(hs[a] for a in range(7, m - 50)):10.3g}  {ts:9.3g}   '
              + ', '.join(f'a={a}: {v:.2g}' for a, v in top))
    print('  (c) log10 lifted hook charge at eta = r/(2B) (binding iff > 0):')
    for B, r in ((200, 8), (400, 16), (800, 32)):
        m = 2 * B + r
        Lh = APR.log_h0(m)
        v = [(APR.hook_charge(a, m - a, B) - Lh) / math.log(10) for a in range(1, 7)]
        mid = max((APR.hook_charge(a, m - a, B) - Lh) / math.log(10) for a in range(int(0.3 * m), int(0.45 * m), 4))
        print(f'      B={B:3d} r={r:2d}: a=1..6: ' + ' '.join(f'{x:+.1f}' for x in v)
              + f'   interior max (0.3m..0.45m): {mid:+.1f}   r/log2(m) = {r / math.log2(m):.1f}')


if __name__ == '__main__':
    t0 = time.time()
    print('[1-2] closed form of the hook zonals and its proof ingredients')
    check_closed_form()
    print('[3] restriction theorem, brute force')
    check_restriction()
    print('[4] transfer constant')
    check_transfer()
    print('[5] certified near-column hook charges, eps = 1/16 (exact rational upper bounds, units of h0)')
    run_certificates()
    print('[6] diagnostics (floating point)')
    diagnostics()
    print(f'all checks passed ({time.time() - t0:.0f}s)')
