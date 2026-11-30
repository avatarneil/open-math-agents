#!/usr/bin/env python3
"""Middle shapes at the hook boundary: (a, b, 1^c) with b = o(m) (Helfgott MO286057(b)).

Checker for HelfgottMiddleHookBoundary.html.   Run:  python3 HelfgottMiddleHookBoundary.py   (about 1 minute)

Imports HelfgottNearBandMiddle.py (T(a,b,1^c), Lemma P3, R_dual), HelfgottInteriorHookRange.py (U(a,x), Lemma T,
hook T) and HelfgottJointColumnEnergy.py (Pi_m), with their dependencies (numpy).

 [1] exact   Hook comparison identity: for the P3 path with y = b-2 against the hook path with the same x,
             T_mid binom(B,x) Lam_hook / (T_hook * P3_lower)  equals the closed form Rat(a,b,c,B,x), and
             Rat <= 23 (B+1) m^2 whenever 4(b-2) <= B-x (both checked in exact rationals).
 [2] exact   End-to-end on small cases: p_B T_mid / (h0 * exact p_up(nu -> lam)) <= K * U(a,x), exact Kerov DP.
 [3] exact   Dual prefactor: R_dual closed form, and R_dual <= m(c+1)/((2a+c)(2b+c-1) binom(a+b,a)).
             Lemma S lower bound E(lam*) >= 3 pi/(16 (c+1)^4) at the (c-3j, j, j, j) atoms, exact vs Pi.
 [4] cert    Interval (decimal, 50 digits, correctly rounded ln, outward margins 1e-40) certificate of the
             transferred hook rate on alpha in [alpha_lo, 1-beta0], branches A/B, with the b-constraints built in;
             and of the dual (near-column) rate on a+b <= u0 m.  delta = 0.001 and delta = 0.04338, plus a table.
 [5] float   Diagnostics: the optimal P3 rate with y = b-2 vs the hook rate (gain -b ln((beta-xi)/(2b))), and the
             explicit totals in log2 at large m.
"""
import math
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import comb, factorial, log, isqrt

sys.path.insert(0, '.')
import numpy as np

import HelfgottNearBandMiddle as NB
import HelfgottInteriorHookRange as IH
import HelfgottJointColumnEnergy as JC

D = NB.D
L2F = math.log(2)


# ------------------------------------------------------------------ [1]
def Rat_def(a, b, c, B, x):
    """T_mid binom(B,x) Lam_hook / (T_hook * P3 lower bound without the gap factor); path y = b-2, z = B-x-y."""
    y = b - 2
    z = B - x - y
    lb, _ = NB.path_lower(a, b, c, x, y, z)
    return NB.T_closed(a, b, c) / IH.T_exact(a, b + c) * comb(B, x) * IH.Lam(a, b + c, x, B - x) / lb


def Rat_closed(a, b, c, B, x):
    m, y = a + b + c, b - 2
    z = B - x - y
    Ps = 2 * (a - x) + c - z
    pr = F(1)
    for A in range(a - x, a):
        pr *= F(2 * A, 2 * A - 1)
    return ((max(x, y) + 1) * F(2 * a - 2 * b + 1, 2 * a - 1) * F((m + a - 1) * (m + a), Ps * (Ps + 1))
            * F(c + 1, 2) * F(c - z + 2, c - z + 4) * F(comb(2 * b - 2, b - 1), 2 ** (b - 1))
            / comb(z + b - 2, b - 2) * pr)


def gap_inv_sq(a, b, x):
    """1/kappa_gap^2 for the y = b-2 path (1 if x >= y)."""
    y = b - 2
    if x >= y:
        return F(1)
    return F(2 * (a - x - 2) + 1, 2 * (a - b) + 1)


def admissible(a, b, c, B, x):
    m = a + b + c
    z = B - x - (b - 2)
    return (b >= 2 and a >= b and c >= 1 and 2 <= x <= a - 2 and z >= 0 and c - z >= 1
            and 4 * (b - 2) <= B - x and 2 * B <= m)


def check_identity():
    n, worst = 0, 0.0
    for (m, B) in ((20, 9), (31, 15), (45, 21), (60, 29), (81, 40)):
        for b in range(2, m):
            for a in range(b, m - B):
                c = m - a - b
                if c < 1:
                    continue
                for x in range(0, a - 1):
                    z = B - x - (b - 2)
                    if z < 0 or c - z < 1:
                        continue
                    r = Rat_closed(a, b, c, B, x)
                    if m <= 60:
                        assert Rat_def(a, b, c, B, x) == r
                    if admissible(a, b, c, B, x):
                        # Rat / kappa_gap <= 23 (B+1) m^2   <=>   Rat^2 / kappa^2 <= (23 (B+1) m^2)^2
                        K = 23 * (B + 1) * m * m
                        lhs = r * r * gap_inv_sq(a, b, x)
                        assert lhs <= K * K
                        worst = max(worst, math.sqrt(float(lhs)) / K)
                        n += 1
    print(f'  [1] Rat closed form = T_mid binom(B,x) Lam_hook/(T_hook P3) on every path with m <= 60 (exact);')
    print(f'      Rat/kappa_gap <= 23 (B+1) m^2 on {n} admissible (a,b,c,B,x), m <= 81; largest ratio {worst:.2e}')


# ------------------------------------------------------------------ [2]
def check_end_to_end():
    n, worst = 0, 0.0
    for (m, B) in ((14, 6), (16, 7), (18, 8), (20, 9)):
        h0 = IH.h0_exact(m)
        pB = F(D(m - B), D(m))
        for b in range(2, m):
            for a in range(b, m - B):
                c = m - a - b
                if c < 1:
                    continue
                for x in range(2, a - 1):
                    if not admissible(a, b, c, B, x):
                        continue
                    y, z = b - 2, B - x - (b - 2)
                    nu, lam = (a - x, 2) + (1,) * (c - z), (a, b) + (1,) * c
                    ch = pB * NB.T_closed(a, b, c) / (h0 * NB.exact_pup(nu, lam))
                    U = IH.U_closed(m, B, a, x)
                    rhs2 = (Rat_closed(a, b, c, B, x) * U) ** 2 * gap_inv_sq(a, b, x)
                    assert ch * ch <= rhs2
                    worst = max(worst, float(ch * ch / rhs2))
                    n += 1
    print(f'  [2] end to end: lifted charge p_B T_mid/(h0 p_up exact) <= (Rat/kappa_gap) U(a,x) in {n} cases '
          f'(exact Kerov DP, m <= 20); largest (ratio)^2 {worst:.3f}')


# ------------------------------------------------------------------ [3]
def Rdual_closed(a, b, c):
    m = a + b + c
    return F(m * (c + 1) * 2 * a * (2 * b - 1) * factorial(a - 1) * D(b - 1),
             (2 * a + c) * (2 * b + c - 1) * 2 ** (b + 1) * factorial(a + b))


def check_dual():
    n = 0
    for m in range(5, 34):
        for b in range(2, m):
            for a in range(b, m):
                c = m - a - b
                if c < 1:
                    continue
                r = NB.Rdual_def(a, b, c)
                assert r == Rdual_closed(a, b, c)
                assert r <= F(m * (c + 1), (2 * a + c) * (2 * b + c - 1) * comb(a + b, a))
                n += 1
    k = 0
    for cc in range(8, 41):
        for j in range(0, cc // 4 + 1):
            lam = (cc - 3 * j, j, j, j) if j else (cc,)
            Pi = JC.Pi(lam)
            mult = F(factorial(cc), factorial(cc - 3 * j) * factorial(j) ** 3)
            E = Pi * 4 ** cc / mult
            assert E >= F(3, 16) * F(314159, 100000) / (cc + 1) ** 4
            k += 1
    print(f'  [3] R_dual = m(c+1)(2a)(2b-1)(a-1)! D_(b-1) / ((2a+c)(2b+c-1) 2^(b+1) (a+b)!) = NearBandMiddle R_dual, '
          f'and <= m(c+1)/((2a+c)(2b+c-1) binom(a+b,a)): {n} shapes, m <= 33 (exact)')
    print(f'      Lemma S at the atoms (c-3j, j^3): E >= 3pi/(16(c+1)^4) in {k} cases, c <= 40 (exact)')


# ------------------------------------------------------------------ [4]
getcontext().prec = 50
D0, D1, D2 = Decimal(0), Decimal(1), Decimal(2)
LN2 = D2.ln()
EPS = Decimal('1e-40')


def dln(x):
    return x.ln()


def Hd(p):
    if p <= 0 or p >= 1:
        return D0
    return -(p * dln(p) + (D1 - p) * dln(D1 - p))


def psi_d(al, be):
    return (D1 + al - D2 * be) * LN2 - be * Hd(al / be)


def phi_d(al, xi, be):
    return ((D1 - al - D2 * (be - xi)) * LN2 + (D1 - be) * Hd((al - xi) / (D1 - be)) - be * Hd(xi / be))


def dphi_dal(al, xi, be):
    p = (al - xi) / (D1 - be)
    return -LN2 + dln((D1 - p) / p)


def Hprime(p):
    return dln((D1 - p) / p)


def best_xi_float(al, be, lo, hi, n=2001):
    xs = np.linspace(lo, hi, n)
    p, q = (al - xs) / (1 - be), xs / be
    v = ((1 - al - 2 * (be - xs)) * L2F - (1 - be) * (p * np.log(p) + (1 - p) * np.log(1 - p))
         + be * (q * np.log(q) + (1 - q) * np.log(1 - q)))
    return float(xs[v.argmin()])


def beta_lo(delta):
    """a decimal <= 1/(2+delta): rates are decreasing in beta, so evaluating at beta_lo is conservative."""
    return (D1 / (D2 + Decimal(str(delta)))).quantize(Decimal('1e-30'), rounding='ROUND_FLOOR')


def certify_lifted(delta, bmax, al_lo, cells, m0=1000, margin=Decimal('0.003')):
    """Transferred hook rate on alpha in [al_lo, 1 - beta0]; returns (gamma, L, counts, worst cell)."""
    be = beta_lo(delta)
    bm = Decimal(str(bmax))
    top = D1 - be
    edges = [Decimal(str(al_lo)) + (top - Decimal(str(al_lo))) * i / cells for i in range(cells + 1)]
    worst, L, used, wcell = Decimal(-9), D0, {'A': 0, 'B': 0}, None
    im0 = D1 / Decimal(m0)
    half = Decimal('0.5')
    for i in range(cells):
        a0, a1 = edges[i], edges[i + 1]
        ubA = None
        # branch A: x = a-2; needs alpha + 4 bmax <= beta (z >= 0, 4(b-2) <= B-x) and a >= 4
        if a1 + 4 * bm + im0 <= be:
            ubA = max(psi_d(a0 - 2 * im0, be), psi_d(a1, be)) + EPS
        # branch B: x = floor(xi m)
        hi = min(a0 - margin, be - 4 * bm - margin)
        ubB = None
        if hi > margin:
            xi = Decimal(str(round(best_xi_float(float(a0), float(be), float(margin), float(hi)), 6)))
            xi = min(max(xi, margin), hi)
            ubB = phi_d(a0, xi, be) + max(D0, dphi_dal(a0, xi, be)) * (a1 - a0) + EPS
        if ubB is None and ubA is None:
            raise AssertionError('no branch admissible')
        if ubA is not None and (ubB is None or ubA <= ubB):
            used['A'] += 1
            if ubA > worst:
                worst, wcell = ubA, (a0, 'A')
            continue
        used['B'] += 1
        if ubB > worst:
            worst, wcell = ubB, (a0, 'B')
        # rounding constant L: |d phi / d xi| = |2 ln2 - H'(p) - H'(q)| on the box, corners (H' decreasing)
        qlo, qhi = (xi - im0) / half, xi / be
        plo = (a0 - xi) / (D1 - be)
        phi_ = min(D1 - (xi - im0) / (D1 - be), (a1 - xi + im0) / half)
        assert D0 < qlo < qhi < D1 and D0 < plo < phi_ < D1
        for p in (plo, phi_):
            for q in (qlo, qhi):
                L = max(L, abs(D2 * LN2 - Hprime(p) - Hprime(q)))
    return -worst, L, used, wcell


def H4d(t):
    return -((D1 - 3 * t) * dln(D1 - 3 * t) + 3 * t * dln(t))


def certify_dual(delta, u0, m0=1000):
    """Near-column corner a + b <= u0 m via the dual reduction: per-m rate (1-u0)(ln2 - H4(tau_min))."""
    be = beta_lo(delta)
    u = Decimal(str(u0))
    tau = (be - u) / (6 * (D1 - u)) - Decimal(5) / (6 * Decimal(m0) * (D1 - u))
    assert D0 < tau < Decimal('0.25')
    r = (D1 - u) * (LN2 - H4d(tau)) + EPS
    return -r, tau


def check_certificate():
    t0 = time.time()
    print('  [4] interval certificate (decimal, 50 digits, correctly rounded ln, outward margin 1e-40), beta >= beta0:')
    print('      lifted part: middle shapes 2 <= b <= bmax*m, alpha = a/m in [alpha_lo, 1-beta0], m >= 1000;')
    print('      dual part: a + b <= u0 m with u0 = alpha_lo + bmax.  Rates in nats per unit of m.')
    print('        delta     m/B<=    bmax   alpha_lo  cells   gamma_lifted  L      A/B cells     gamma_dual  '
          'worst cell')
    rows = []
    for delta, bmax, al_lo, cells in ((0.001, 0.005, 0.04, 2000), (0.001, 0.02, 0.04, 2000),
                                      (0.01, 0.005, 0.04, 2000), (0.02, 0.005, 0.04, 2000),
                                      (0.04, 0.005, 0.04, 4000), (0.04338, 0.005, 0.04, 20000),
                                      (0.04338, 0.02, 0.04, 20000), (0.04338, 0.0, 0.04, 20000)):
        g, L, used, wc = certify_lifted(delta, bmax, al_lo, cells)
        gd, tau = certify_dual(delta, al_lo + bmax)
        assert g > 0 and gd > 0
        rows.append((delta, bmax, g, L, gd))
        print(f'        {delta:<9} {2 + delta:<8.5f} {bmax:<6} {al_lo:<9} {cells:<7} {float(g):<13.6f} '
              f'{float(L):<6.3f} {used["A"]:>5}/{used["B"]:<7} {float(gd):<11.5f} '
              f'alpha={float(wc[0]):.4f} ({wc[1]})')
    # how far bmax can be pushed at delta = 0.001 with the same rate (constraints only)
    lo, hi = 0.02, 0.12
    for _ in range(10):
        mid = (lo + hi) / 2
        try:
            g, *_ = certify_lifted(0.001, mid, 0.04, 400)
            ok = g > 0 and certify_dual(0.001, 0.04 + mid)[0] > 0
        except AssertionError:
            ok = False
        lo, hi = (mid, hi) if ok else (lo, mid)
    print('      (bmax = 0 is the hook family itself: an interval re-certification of Theorem I for a >= 0.04m)')
    print(f'      at delta = 0.001 the same certificate (400 cells) still closes for bmax <= {lo:.4f}')
    print(f'      ({time.time() - t0:.1f} s)')
    return rows


# ------------------------------------------------------------------ [5]
def xlx(x):
    x = np.asarray(x, float)
    return np.where(x > 0, x * np.log(np.maximum(x, 1e-300)), 0.0)


def hook_rate(al, be, n=4001):
    xs = np.linspace(1e-9, min(al, be) - 1e-9, n)
    v = IH.phi(al, xs, be) if False else np.array([IH.phi(al, float(x), be) for x in xs])
    return float(v.min())


def mid_rate_y(al, bb, be, n=4001):
    """min over xi of Phi(alpha, b, gamma; xi, upsilon = b) (the y = b-2 path), via NB.Phi."""
    ga = 1 - al - bb
    xs = np.linspace(1e-9, min(al, be - bb) - 1e-9, n)
    v = NB.Phi(al, bb, ga, be, xs, np.full_like(xs, bb))
    ok = (be - xs - bb) <= ga
    return float(np.where(ok, v, np.inf).min())


def diagnostics(rows):
    print('  [5] float diagnostics.')
    be = 1 / 2.04338
    out = []
    for bb in (0.0, 0.0005, 0.001, 0.002, 0.005):
        worst = max(mid_rate_y(al, bb, be) if bb > 0 else hook_rate(al, be) for al in np.linspace(0.30, 0.45, 61))
        out.append(f'b/m={bb}: {worst:+.5f}')
    print('      delta = 0.04338: max over alpha of the y = b-2 path rate (nats/m): ' + '; '.join(out))
    print('      (identity: Phi(.; xi, b) = phi_hook(alpha, xi) + b ln2 - (beta - xi) H(b/(beta - xi)) <= phi_hook)')
    # identity check, float
    rng = np.random.default_rng(1)
    err = 0.0
    for _ in range(2000):
        al = rng.uniform(0.05, 0.5)
        bb = rng.uniform(0, min(al, 0.02))
        xi = rng.uniform(0.001, min(al, be - bb) - 0.001)
        lhs = float(NB.Phi(al, bb, 1 - al - bb, be, xi, bb))
        q = bb / (be - xi)
        rhs = IH.phi(al, xi, be) + bb * L2F - (be - xi) * IH.Hn(q)
        err = max(err, abs(lhs - rhs))
    print(f'      identity holds to {err:.1e} on 2000 random points')
    print('      explicit totals, log2 of the bound (lifted part, eps = 0):  ' + ', '.join(
        f'delta={d}, bmax={bm}: below 1 for m >= {m_cross(g, L)}' for d, bm, g, L, gd in rows if bm == 0.005))


def m_cross(g, L):
    g, L = float(g), float(L)
    m = 1000
    while True:
        B = m / 2
        lg = math.log(23) + 0.25 + L + 2 * math.log(B + 1) + 4 * math.log(m) - g * m
        if lg < 0:
            return m
        m = int(m * 1.02) + 1


def main():
    t0 = time.time()
    check_identity()
    check_end_to_end()
    check_dual()
    rows = check_certificate()
    diagnostics(rows)
    print(f'done in {time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
