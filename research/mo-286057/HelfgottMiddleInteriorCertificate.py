"""Middle shapes (a, b, 1^c) with a long third column, c > (1-2 delta)B: a certified lifted-kernel bound.

Checker for HelfgottMiddleInteriorCertificate.html.   Run:  python3 HelfgottMiddleInteriorCertificate.py
(about 1 minute; numpy).  Add --sweep for the per-delta table of sharp certified rates (a few minutes).

Route: Theorem 1 of the projector-range note (s = ceil(beta0 m) <= B pins), Lemma P3 of the near-band middle note,
termwise Robbins bounds and an explicit integer-rounding lemma give, for every middle shape and every admissible
integer path,
    ln(charge/h0) <= ln(1+eps) + m Phi(shape; path continuum point) + E(m),
    E(m) = [20(ln m + 1) + 10 ln 2] + [ln 2 + 5/12 + 2 ln(2 pi m)] + [5 ln m + (1/2) ln(2m+1) - ln 600].
The sign of Phi is then certified on cells of the shape plane, using three path families:
    G : fixed continuum (xi*, up*) with margins mu         (Phi concave in the shape  -> tangent plane)
    F1: y = b - 2, fixed xi*                               (Phi = concave(alpha) + convex(b) -> separable)
    F2: x = a - 2, y = b - 2 (start (2, 2, 1^...))          (Phi convex in the shape   -> vertices)

  [1] exact   G = Pref0 * E / kappa_gap identity, Pref0 <= m^5/600, against the closed form T and Lemma P3 (all middle
              shapes m <= 22, every admissible path with s <= 7), and against HelfgottNearBandMiddle.py if importable
  [2] decimal Stirling step: ln E <= F(x, y, s) + ln 2 + 5/12 + 2 ln(2 pi m) on random integer cases, m <= 3000
  [3] float   integer-rounding lemma |F(int) - F(continuum)| <= 20(ln m + 1) + 10 ln 2 on random cases
  [4] cert    the cell certificate (Decimal, 50 digits, correctly rounded ln; geometry in exact rationals)
  [5] float   end-to-end: exact log of the path bound at sample shapes, m = 2*10^4 and 10^5, vs m*cell + E(m);
              and the first m at which the summed bound is below 1
"""
import math
import random
import sys
import time
from decimal import Decimal as Dd, getcontext, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as Fr
from math import comb, factorial, lgamma, log, prod

import numpy as np

getcontext().prec = 50
SWEEP = '--sweep' in sys.argv
L2f = log(2)
LN2 = Dd(2).ln()
EPS = Dd('1e-30')
Z0 = Dd(0)
MU = '0.001'          # margin for families G, F1: requires m >= 5/MU = 5000


# ======================================================================= exact finite objects
def D(k):
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


def T_closed(a, b, c):
    """T(lam) = |P(lam)| pi_m(lam), lam = (a, b, 1^c) (closed form of the near-band middle note, [2] there)."""
    m = a + b + c
    return Fr(2 ** m * factorial(m) * (2 * a - 2 * b + 1),
              D(a) * 2 ** (b - 1) * factorial(b - 1) * factorial(c)
              * (2 * a + c + 1) * (2 * a + c) * (2 * b + c) * (2 * b + c - 1))


def LB0(a, b, c, x, y, z):
    """Lemma P3 lower bound for p_up_s(nu -> lam) WITHOUT the gap factor kappa_gap (kappa_gap in [(2m+1)^-1/2, 1])."""
    Lam = Fr(1)
    for A in range(a - x, a):
        Lam /= 2 * A
    for Bb in range(b - y, b):
        Lam /= 2 * Bb - 1
    for C in range(c - z, c):
        Lam *= Fr(2, C + 2)
    cnt = Fr(comb(x + y + z, z) * comb(x + y, x), max(x, y) + 1)
    Qs, Qe = 2 * (b - y) + (c - z), 2 * b + c
    Ps, Pe = 2 * (a - x) + (c - z), 2 * a + c
    return cnt * Lam * Fr(Qs * (Qs - 1), Qe * (Qe - 1)) * Fr(Ps * (Ps + 1), Pe * (Pe + 1))


def h0(m):
    return Fr(factorial(m - 1) * 2 ** (m - 1), D(m))


def Pref0(a, b, c, x, y, z):
    m = a + b + c
    Pi4 = (2 * a + c + 1) * (2 * a + c) * (2 * b + c) * (2 * b + c - 1)
    Qs, Qe = 2 * (b - y) + (c - z), 2 * b + c
    Ps, Pe = 2 * (a - x) + (c - z), 2 * a + c
    Qc, Pc = Fr(Qs * (Qs - 1), Qe * (Qe - 1)), Fr(Ps * (Ps + 1), Pe * (Pe + 1))
    return (Fr(2 * m * (2 * a - 2 * b + 1) * (max(x, y) + 1), 1) / (Pi4 * Qc * Pc)
            * Fr(2 * b * (c + 1) * (a - x) * (2 * b - 2 * y - 1), (c - z + 1) * a * (2 * b - 1)))


def Efac(a, b, c, x, y, z):
    s = x + y + z
    m = a + b + c
    return (Fr(D(m - s) * factorial(a) * D(b) * factorial(x) * factorial(y) * factorial(z),
               D(a) * factorial(b) * factorial(a - x) * D(b - y) * factorial(c - z) * factorial(s))
            * Fr(2) ** (x - z - b))


def admissible(a, b, c, x, y, z):
    return (min(x, y, z) >= 0 and a - x >= b - y >= 2 and c - z >= 1)


def check_identity(mmax=22, smax=7):
    n, worst = 0, Fr(0)
    for m in range(6, mmax + 1):
        for c in range(1, m):
            for b in range(2, m):
                a = m - b - c
                if a < b:
                    continue
                for s in range(1, min(smax, m - 1) + 1):
                    for x in range(0, s + 1):
                        for y in range(0, s - x + 1):
                            z = s - x - y
                            if not admissible(a, b, c, x, y, z):
                                continue
                            G0 = Fr(D(m - s), D(m)) * T_closed(a, b, c) / (h0(m) * LB0(a, b, c, x, y, z))
                            P0 = Pref0(a, b, c, x, y, z)
                            assert G0 == P0 * Efac(a, b, c, x, y, z), (a, b, c, x, y, z)
                            r = P0 / Fr(m ** 5, 600)
                            assert r <= 1
                            worst = max(worst, r)
                            n += 1
    cross = ''
    try:
        import HelfgottNearBandMiddle as NB
        k = 0
        for (a, b, c) in [(6, 4, 4), (9, 5, 6), (12, 3, 10)]:
            assert NB.T_closed(a, b, c) == T_closed(a, b, c)
            for (x, y, z) in [(2, 1, 3), (1, 0, 4), (3, 1, 2), (0, 1, 5)]:
                if admissible(a, b, c, x, y, z) and (a - b) >= (a - x) - (b - y):
                    assert NB.path_lower(a, b, c, x, y, z)[0] == LB0(a, b, c, x, y, z)
                    k += 1
        cross = f'; agrees with HelfgottNearBandMiddle.T_closed / path_lower ({k} cases)'
    except ImportError:
        cross = '; (HelfgottNearBandMiddle.py not importable: cross-check skipped)'
    print(f'  [1] (D_(m-s)/D_m) T / (h0 * LB0) = Pref0 * E exactly, and Pref0 <= m^5/600 (max ratio {float(worst):.3f}),')
    print(f'      {n} (shape, path) pairs, all middle shapes m <= {mmax}, every admissible path with s <= {smax}{cross}')


# ======================================================================= continuum rate
def Fcont(a, b, c, X, Y, S):
    """m * Phi written in unnormalised variables (reals): Z = S - X - Y."""
    Z = S - X - Y

    def xl(u):
        assert u >= -1e-12
        return u * log(u) if u > 0 else 0.0
    m = a + b + c
    return ((c - S + X + Y - Z) * L2f + xl(m - S) - xl(a - X) - xl(b - Y) - xl(c - Z)
            - xl(S) + xl(X) + xl(Y) + xl(Z))


def stirling_const(m):
    return log(2) + 5 / 12 + 2 * log(2 * math.pi * m)


def rounding_const(m):
    return 20 * (log(m) + 1) + 10 * log(2)


def pref_const(m):
    return 5 * log(m) + 0.5 * log(2 * m + 1) - log(600)


def E_total(m):
    return rounding_const(m) + stirling_const(m) + pref_const(m)


def dln(q):
    return (Dd(q.numerator).ln() - Dd(q.denominator).ln())


def check_stirling(trials=400, seed=3):
    rnd = random.Random(seed)
    worst = -1e9
    for _ in range(trials):
        m = rnd.choice([30, 80, 200, 600, 1500, 3000])
        c = rnd.randint(1, m - 4)
        b = rnd.randint(2, max(2, (m - c) // 2))
        a = m - b - c
        if a < b:
            continue
        s = rnd.randint(1, m // 2)
        x = rnd.randint(0, min(s, a - 2))
        y = rnd.randint(0, min(s - x, b - 2))
        z = s - x - y
        if not admissible(a, b, c, x, y, z):
            continue
        lhs = dln(Efac(a, b, c, x, y, z))
        rhs = Dd(repr(Fcont(a, b, c, x, y, s)))
        slack = float(lhs - rhs) - stirling_const(m)
        assert slack < -1e-9, (a, b, c, x, y, z, slack)
        worst = max(worst, slack)
    print(f'  [2] ln E <= F(x, y, s) + ln 2 + 5/12 + 2 ln(2 pi m): {trials} random cases m <= 3000, '
          f'largest (lhs - rhs) {worst:+.2f} nats')


def check_rounding(trials=3000, seed=5):
    rnd = random.Random(seed)
    worst = 0.0
    for _ in range(trials):
        m = rnd.choice([5000, 20000, 10 ** 5, 10 ** 6])
        be = 1 / (2 + rnd.uniform(0, 0.05))
        s = math.ceil(be * m)
        c = rnd.randint(int(0.45 * m), m - 8)
        b = rnd.randint(2, max(2, (m - c) // 2))
        a = m - b - c
        if a < b:
            continue
        fam = rnd.choice(['G', 'F1', 'F2'])
        if fam == 'F2':
            if a + b > be * m:
                continue
            Xs, Ys, x, y = a, b, a - 2, b - 2
        elif fam == 'F1':
            hi = min(a / m - 0.001, be - b / m)
            lo = max(0.0, a / m + be - 1 + 0.001)
            if hi < lo:
                continue
            xi = rnd.uniform(lo, hi)
            Xs, Ys, x, y = xi * m, b, math.floor(xi * m), b - 2
        else:
            up = rnd.uniform(0, max(0.0, b / m - 0.001))
            xi = rnd.uniform(0, max(0.0, min(a / m - b / m + up - 0.001, be - up)))
            Xs, Ys, x, y = xi * m, up * m, math.floor(xi * m), math.floor(up * m)
        z = s - x - y
        if be * m - Xs - Ys < 0 or not admissible(a, b, c, x, y, z):
            continue
        d = abs(Fcont(a, b, c, x, y, s) - Fcont(a, b, c, Xs, Ys, be * m))
        assert d <= rounding_const(m), (fam, a, b, c, d)
        worst = max(worst, d / rounding_const(m))
    print(f'  [3] |F(integer path) - F(continuum path)| <= 20(ln m + 1) + 10 ln 2 on {trials} random cases'
          f' (largest ratio {worst:.3f})')


# ======================================================================= the cell certificate
def xlx_f(x):
    x = np.asarray(x, float)
    return np.where(x > 0, x * np.log(np.maximum(x, 1e-300)), 0.0)


def Phi_f(al, bb, ga, be, xi, up):
    ze = be - xi - up
    return ((ga - be + xi + up - ze) * L2f + xlx_f(1 - be) - xlx_f(al - xi) - xlx_f(bb - up) - xlx_f(ga - ze)
            - xlx_f(be) + xlx_f(xi) + xlx_f(up) + xlx_f(ze))


def xlx(u):
    if u < 0:
        raise ValueError(u)
    return Z0 if u == 0 else u * u.ln()


def Phi_d(al, bb, ga, be, xi, up):
    ze = be - xi - up
    return ((ga - be + xi + up - ze) * LN2 + xlx(1 - be) - xlx(al - xi) - xlx(bb - up) - xlx(ga - ze)
            - xlx(be) + xlx(xi) + xlx(up) + xlx(ze))


def todec(q):
    return Dd(q.numerator) / Dd(q.denominator)


def clip(poly, f):
    out, n = [], len(poly)
    for i in range(n):
        P, Q = poly[i], poly[(i + 1) % n]
        fp, fq = f(P), f(Q)
        if fp >= 0:
            out.append(P)
        if (fp >= 0) != (fq >= 0):
            t = fp / (fp - fq)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    return out


class Region:
    """(alpha, b/m) with b/m >= b0, alpha >= max(b/m, amin), alpha <= 1 - beta0, gamma = 1-alpha-b/m >= gmin.
    beta0 = 1/(2+delta) and gmin = (1-2 delta) beta0, both rounded DOWN (supersets; s = ceil(beta0 m) <= B)."""

    def __init__(self, delta, b0, amin=None, mu=MU, bmax=None):
        self.delta = Dd(delta)
        getcontext().rounding = ROUND_FLOOR
        self.be = Dd(1) / (Dd(2) + self.delta)
        self.gmin = (1 - 2 * self.delta) * self.be
        getcontext().rounding = ROUND_HALF_EVEN
        self.beF, self.gminF = Fr(self.be), Fr(self.gmin)
        assert self.beF <= 1 / (2 + Fr(delta)) and self.gminF <= (1 - 2 * Fr(delta)) * self.beF
        self.b0, self.mu = Fr(b0), Fr(mu)
        self.amin = Fr(amin) if amin is not None else None
        self.bmax = Fr(bmax) if bmax is not None else (1 - self.gminF) / 2

    def polygon(self, a0, a1, b0, b1):
        P = [(a0, b0), (a1, b0), (a1, b1), (a0, b1)]
        cons = [lambda p: p[0] - p[1], lambda p: (1 - self.gminF) - p[0] - p[1],
                lambda p: (1 - self.beF) - p[0], lambda p: p[1] - self.b0]
        if self.amin is not None:
            cons.append(lambda p: p[0] - self.amin)
        for f in cons:
            P = clip(P, f)
            if len(P) < 3:
                return None
        return P


def choose_G(R, poly, al, bb):
    """float search for (xi*, up*) (any choice is valid once the exact feasibility test passes)."""
    be, mu = float(R.be), float(R.mu) * 1.01 + 1e-12
    gmin = min(float(1 - p[0] - p[1]) for p in poly)
    bmin = min(float(p[1]) for p in poly)
    dmin = min(float(p[0] - p[1]) for p in poly)
    ga = 1 - al - bb

    def feas(X, U):
        Zt = be - X - U
        okU = (U == 0) | (U <= bmin - mu)
        okD = np.where(U == 0, X <= dmin - 1e-12 - 1e-9 * abs(dmin), X - U <= dmin - mu)
        return (X >= 0) & (U >= 0) & (Zt >= 0) & (Zt <= gmin - mu) & okU & okD
    best = (np.inf, None)
    xr, ur = (0.0, max(0.0, min(be, dmin + bmin))), (0.0, max(0.0, min(be, bmin - mu)))
    for it, (nx, nu) in enumerate([(241, 41), (31, 31), (31, 31), (31, 31)]):
        xs = np.linspace(*xr, nx)
        us = np.concatenate([[0.0], np.linspace(*ur, nu)])
        X, U = np.meshgrid(xs, us)
        ok = feas(X, U)
        if not ok.any():
            if it == 0:
                return None
            break
        V = np.where(ok, Phi_f(al, bb, ga, be, X, U), np.inf)
        k = np.argmin(V)
        if V.flat[k] < best[0]:
            best = (V.flat[k], (X.flat[k], U.flat[k]))
        x0, u0 = best[1]
        hx, hu = (xr[1] - xr[0]) / (nx - 1) * 2, (ur[1] - ur[0]) / (nu - 1) * 2
        xr, ur = (max(0, x0 - hx), x0 + hx), (max(0, u0 - hu), u0 + hu)
    return best[1]


def bound_G(R, poly, a0F, b0F):
    path = choose_G(R, poly, float(a0F), float(b0F))
    if path is None:
        return None
    xi, up = Dd(repr(float(path[0]))), Dd(repr(float(max(path[1], 0.0))))
    xF, uF = Fr(xi), Fr(up)
    zF = R.beF - xF - uF
    if xF < 0 or zF < 0:
        return None
    for (al, bb) in poly:            # integer realisability, affine in the shape: vertices suffice
        if 1 - al - bb - zF < R.mu:
            return None
        if uF > 0 and bb - uF < R.mu:
            return None
        if al - xF < bb - uF + (R.mu if uF > 0 else 0):
            return None
    a0, b0 = todec(a0F), todec(b0F)
    be = R.be
    ze, g0 = be - xi - up, 1 - a0 - b0
    if not (a0 - xi > 0 and g0 - ze > 0 and b0 - up > 0):
        return None
    phi0 = Phi_d(a0, b0, g0, be, xi, up)
    lg = (g0 - ze).ln()
    da = -LN2 - (a0 - xi).ln() + lg
    db = -LN2 - (b0 - up).ln() + lg
    assert abs(da) < 100 and abs(db) < 100
    return phi0 + max(da * (todec(al) - a0) + db * (todec(bb) - b0) for (al, bb) in poly) + EPS, ('G', xi, up)


def bound_F1(R, poly, a0F, b0F):
    be, mu = float(R.be), float(R.mu) * 1.01 + 1e-12
    amin_, amax_ = min(p[0] for p in poly), max(p[0] for p in poly)
    bmin_, bmax_ = min(p[1] for p in poly), max(p[1] for p in poly)
    lo, hi = max(0.0, float(amax_) + be - 1 + mu), min(float(amin_) - mu, be - float(bmax_) - 1e-12)
    if hi < lo:
        return None
    al, bb = float(a0F), float(b0F)
    xs = np.linspace(lo, hi, 801)
    k = int(np.argmin(Phi_f(al, bb, 1 - al - bb, be, xs, bb)))
    xs2 = np.linspace(xs[max(k - 2, 0)], xs[min(k + 2, 800)], 201)
    xi = Dd(repr(float(xs2[int(np.argmin(Phi_f(al, bb, 1 - al - bb, be, xs2, bb)))])))
    xF = Fr(xi)
    if xF < 0:
        return None
    for (a_, b_) in poly:
        if a_ - xF < R.mu or 1 - a_ - R.beF + xF < R.mu or R.beF - xF - b_ < 0:
            return None
    BE, a0 = R.be, todec(a0F)

    def A(a):
        return -a * LN2 - xlx(a - xi) - xlx(1 - a - BE + xi)

    def C(b):
        return b * LN2 + xlx(b) + xlx(BE - xi - b)
    bref = todec(bmin_)
    const = Phi_d(a0, bref, 1 - a0 - bref, BE, xi, bref) - A(a0) - C(bref)
    dA = -LN2 - (a0 - xi).ln() + (1 - a0 - BE + xi).ln()
    assert abs(dA) < 100
    Amax = A(a0) + max(dA * (todec(amin_) - a0), dA * (todec(amax_) - a0))
    Cmax = max(C(todec(bmin_)), C(todec(bmax_)))
    return const + Amax + Cmax + 3 * EPS, ('F1', xi)


def bound_F2(R, poly, a0F, b0F):
    for (a_, b_) in poly:
        if R.beF - a_ - b_ < 0:
            return None
    BE = R.be

    def P2(a, b):
        return (1 + a + b - 2 * BE) * LN2 + xlx(a) + xlx(b) + xlx(BE - a - b) - xlx(BE)
    return max(P2(todec(a_), todec(b_)) for (a_, b_) in poly) + EPS, ('F2',)


def cell_bound(R, poly):
    n = len(poly)
    a0F, b0F = sum(p[0] for p in poly) / n, sum(p[1] for p in poly) / n
    best = (None, None)
    for fn in (bound_F2, bound_F1, bound_G):
        r = fn(R, poly, a0F, b0F)
        if r is not None and (best[0] is None or r[0] < best[0]):
            best = r
    return best


def certify(R, na=48, nb=48, tol='-1e-5', minw='1e-6'):
    tol, minw = Dd(tol), Fr(minw)
    amax = 1 - R.beF
    a_lo = R.amin if R.amin is not None else R.b0
    da, db = (amax - a_lo) / na, (R.bmax - R.b0) / nb
    stack = [(a_lo + i * da, a_lo + (i + 1) * da, R.b0 + j * db, R.b0 + (j + 1) * db)
             for i in range(na) for j in range(nb)]
    worst, worst_at, cells, fails, fam, mincell = Dd(-10), None, 0, [], {}, Fr(1)
    while stack:
        a0, a1, b0, b1 = stack.pop()
        poly = R.polygon(a0, a1, b0, b1)
        if poly is None:
            continue
        v, path = cell_bound(R, poly)
        if v is not None and v < tol:
            cells += 1
            fam[path[0]] = fam.get(path[0], 0) + 1
            mincell = min(mincell, max(a1 - a0, b1 - b0))
            if v > worst:
                worst, worst_at = v, (a0, a1, b0, b1, path)
            continue
        if a1 - a0 < minw and b1 - b0 < minw:
            fails.append((a0, a1, b0, b1, v))
            if len(fails) > 20:
                break
            continue
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        if b1 - b0 >= minw and a1 - a0 >= minw:
            stack += [(a0, am, b0, bm), (am, a1, b0, bm), (a0, am, bm, b1), (am, a1, bm, b1)]
        elif b1 - b0 >= minw:
            stack += [(a0, a1, b0, bm), (a0, a1, bm, b1)]
        else:
            stack += [(a0, am, b0, b1), (am, a1, b0, b1)]
    return worst, worst_at, cells, fails, fam


def run(delta, b0, amin=None, bmax=None, tol='-1e-5', label=''):
    t = time.time()
    R = Region(delta, b0, amin=amin, bmax=bmax)
    w, at, cells, fails, fam = certify(R, tol=tol)
    assert not fails, (label, fails[:3])
    print(f'      {label:<34} delta={delta:<8} max cell bound {float(w):+.6f} nats/m; {cells} cells '
          f'(F2 {fam.get("F2", 0)}, F1 {fam.get("F1", 0)}, G {fam.get("G", 0)}); worst cell alpha in '
          f'[{float(at[0]):.4f}, {float(at[1]):.4f}], b/m in [{float(at[2]):.5f}, {float(at[3]):.5f}] '
          f'via {at[4][0]} ({time.time() - t:.0f} s)')
    return w


def sharp(delta, b0, amin, bmax, start):
    tol, last = Dd(start), None
    while True:
        R = Region(delta, b0, amin=amin, bmax=bmax)
        w, at, cells, fails, fam = certify(R, tol=tol)
        if fails:
            return last
        last = w
        tol = min(w * Dd('1.02'), w - Dd('1e-5'))


def check_certificate():
    print('  [4] cell certificate (Decimal 50 digits, correctly rounded ln, exact rational geometry, margin mu = 0.001):')
    w1 = run('0.04338', '0.005', tol='-0.0214', label='interior  b >= 0.005m, all a')
    w2 = run('0.04338', '0', amin='0.0028', bmax='0.005', tol='-0.00003', label='edge strip b <= 0.005m, a >= 0.0028m')
    if SWEEP:
        print('      sweep (sharp certified sup of Phi, nats/m):  delta | interior b >= 0.005m | edge strip a >= 0.0028m')
        for d in ('0.001', '0.01', '0.02', '0.04', '0.04338'):
            u, v = sharp(d, "0.005", None, None, "-1e-6"), sharp(d, "0", "0.0028", "0.005", "-1e-8")
            print(f'        {d:<8} {float(u):+.6f} (m0 ~ {first_m(-float(u)):.2g})   '
                  f'{float(v):+.6f} (m0 ~ {first_m(-float(v)):.2g})', flush=True)
    return w1, w2


# ======================================================================= end to end
def lnG_float(a, b, c, x, y, z):
    """ln of (D_(m-s)/D_m) T/(h0 LB0) / kappa_gap-lower-bound, via lgamma (diagnostic)."""
    m, s = a + b + c, x + y + z

    def lD(n):
        return lgamma(2 * n + 1) - n * L2f - lgamma(n + 1)
    lT = (m * L2f + lgamma(m + 1) + log(2 * a - 2 * b + 1) - lD(a) - (b - 1) * L2f - lgamma(b) - lgamma(c + 1)
          - log((2 * a + c + 1) * (2 * a + c)) - log((2 * b + c) * (2 * b + c - 1)))
    lLam = (-(x * L2f + lgamma(a) - lgamma(a - x)) - (lD(b - 1) - lD(b - y - 1))
            + z * L2f + lgamma(c - z + 2) - lgamma(c + 2))
    lcnt = lgamma(s + 1) - lgamma(x + 1) - lgamma(y + 1) - lgamma(z + 1) - log(max(x, y) + 1)
    Qs, Qe, Ps, Pe = 2 * (b - y) + (c - z), 2 * b + c, 2 * (a - x) + (c - z), 2 * a + c
    lcorr = log(Qs * (Qs - 1)) - log(Qe * (Qe - 1)) + log(Ps * (Ps + 1)) - log(Pe * (Pe + 1))
    gap = 0.0 if (a - b) >= (a - x) - (b - y) else 0.5 * log((2 * (a - b) + 1) / (2 * (a - x - b + y) + 1))
    lh0 = lgamma(m) + (m - 1) * L2f - lD(m)
    return lD(m - s) - lD(m) + lT - lh0 - (lLam + lcnt + lcorr + gap)


def first_m(g):
    m = 5000
    while 2 * log(m) + E_total(m) - g * m > 0:
        m = int(m * 1.01) + 1
    return m


def check_end_to_end(w1, w2):
    R = Region('0.04338', '0')
    out = []
    for m in (20000, 100000):
        s = math.ceil(float(R.be) * m)
        B = math.ceil(m / 2.04338)
        for (al, bb) in [(0.3650, 0.0052), (0.30, 0.10), (0.10, 0.05), (0.3703, 2 / m), (0.20, 0.0006)]:
            b = max(2, round(bb * m))
            a = round(al * m)
            c = m - a - b
            Fa, Fb = Fr(a, m), Fr(b, m)
            cell = R.polygon(Fa - Fr(1, 10 ** 7), Fa + Fr(1, 10 ** 7), max(Fr(0), Fb - Fr(1, 10 ** 7)), Fb + Fr(1, 10 ** 7))
            v, path = cell_bound(R, cell)
            if path[0] == 'F2':
                x, y = a - 2, b - 2
            elif path[0] == 'F1':
                x, y = math.floor(float(path[1]) * m), b - 2
            else:
                x, y = math.floor(float(path[1]) * m), math.floor(float(path[2]) * m)
            z = s - x - y
            assert admissible(a, b, c, x, y, z) and s <= B
            lg = lnG_float(a, b, c, x, y, z)
            bound = m * float(v) + E_total(m)
            assert lg <= bound
            out.append((m, a, b, c, path[0], lg, m * float(v), E_total(m)))
    print('  [5] end to end (exact ln of the lifted path bound via lgamma, vs m * cell bound + E(m)):')
    for (m, a, b, c, fam, lg, mv, E) in out:
        print(f'      m={m:<6} (a,b,c)=({a},{b},{c}) {fam:<2}: ln(bound/h0) {lg:+10.1f}  <=  m*Phi_cell {mv:+10.1f}'
              f' + E(m) {E:6.1f}')
    for name, w in (('interior b >= 0.005m', w1), ('a >= 0.0028m (whole region)', w2)):
        g = -float(w)
        m = first_m(g)
        print(f'      summed over <= m^2 shapes, {name}: (1+eps) m^2 e^(E(m) - {g:.3e} m) < 1 from m ~ {m:.3g}')


def main():
    t0 = time.time()
    check_identity()
    check_stirling()
    check_rounding()
    w1, w2 = check_certificate()
    check_end_to_end(w1, max(w1, w2))
    print(f'done in {time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
