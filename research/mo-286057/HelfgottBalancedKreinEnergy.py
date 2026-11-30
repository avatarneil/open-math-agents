#!/usr/bin/env python3
"""Balanced two-row Krein energy for Helfgott MO286057(b): the self-tilted Bessel bound for nu = (ceil(m/2), floor(m/2)).

Run:  python3 HelfgottBalancedKreinEnergy.py          (about 1 minute; needs numpy, scipy)
      python3 HelfgottBalancedKreinEnergy.py --big    (exact tails up to m = 64 in [6], larger B in [8])

Imports MatchingAssociationBounds.py (brute-force zonals), HelfgottJointColumnEnergy.py (Pi_m, column tail),
HelfgottAsymptoticProjectorRange.py (lifted two-row charges) and HelfgottNearColumnEnergy.py (extreme exact-pin laws).

Setting as in HelfgottJointColumnEnergy: N = 2m, D_k = (2k-1)!!, omega_lam the matching-scheme zonal of shape 2 lam,
d_lam = dim S^(2 lam), pi_m(lam) = d_lam / D_m, J_lam the integral alpha = 2 Jack polynomial.  For a two-row
nu = (m-b, b), n = m - 2b, the Krein law of omega_nu^2 is
    Q_nu(lam) = d_lam E_unif[omega_nu^2 omega_lam]
              = pi_m(lam) * Int Int J_lam(e^{+-i(t+p)}, e^{+-i(t-p)}) P_n(cos t) P_n(cos p) sin t sin p dt dp / Z_n^2,
    Z_n = int_{-1}^{1} (2x)^m P_n(x) dx,
and the self-tilted bound is ||f_nu||^2 <= 1 / Q_nu(lam_1 >= m - s), s = floor(B/2) (exact pins through B).

 [1] Q_nu computed exactly (4-variable Jack expansion + exact Fourier integrals) equals d_lam E[omega_nu^2 omega_lam]
     from brute-force zonals (m = 8, 9 balanced; m = 9, n = 3); Q_nu >= 0, sum 1, support <= 4 rows (m <= 12).
 [2] Cauchy lemma: Int Int [t^L] prod_i (1 - t z_i)^(-1/2) P_n P_n sin sin = (2/(2n+1))^2 J_kap(1,1)^2 / j_kap,
     kap = ((L+n)/2, (L-n)/2), j_kap = <J_kap, J_kap>;  for n = 0 this is 4/(L+1)  (exact, L <= 16).
 [3] Family formula: Q_nu((m-3j, j, j, j)) = pi_m(lam) c_lam (2^L L!/D_L) (2/(2n+1))^2 J_kap(1,1)^2/(j_kap Z_n^2),
     L = m - 4j, c_lam = prod_cells (2a + l + 1); checked against [1] for m <= 17, every two-row nu.
     Balanced, m even, a = m - 3j: Q = 2^(L+1-m) m! (a+1)! (m+1)^2 (2L+1)(2L+2)(2L+3) / ((2a+3)! (2j+2)! j! (L+1)^2).
 [4] Envelope: Q_nu(lam) <= 4^(m+1) Pi_m(lam) / Z_n^2  (= (m+1)^2 Pi_m(lam) balanced even, (m+2)^2 Pi_m(lam) odd),
     exact for every lam, m <= 12.
 [5] Stirling lemma, exact:  Pi_m(lam) = E(lam) 4^-m m!/prod lam_i!,
       E(lam) = (pi/32) prod_i Gamma(lam_i+1)/Gamma(lam_i+(5-i)/2) prod_{i<k}(2 lam_i - 2 lam_k + k - i),
     with 3 pi/(16 (m+1)^4) <= E(lam) <= (pi/8)(2m+3)^6; and the explicit lower bound for the family in [3].
 [6] Exact balanced tails vs the family bound, the column bound U_C and lifted charges.
 [7] Rates: log2 U_bal / m -> 1 - H2(1-sigma, sigma/3, sigma/3, sigma/3) (floats, large m); band shapes (floats).
 [8] Band totals: sum over B < b <= m/2 of the rigorous family bounds vs the lifted per-shape charges.
 [10] Band domination: U(nu_b) <= (4/h_bal) cv(L,bal)/cv(L,n) U_bal(j) with cv >= (m+1)^-4 (exact, m <= 80).
 [9] Brute force: extreme exact-pin laws at (m, B) = (5, 2), (6, 2): ||f_bal||^2 <= 1/Q tail.
"""
import itertools
import math
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod, lgamma, log, log2, pi

sys.path.insert(0, '.')
import numpy as np

import MatchingAssociationBounds as M
import HelfgottJointColumnEnergy as JC

BIG = '--big' in sys.argv
NV = 4


def D(k):
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


def dim2(lam):
    return M.hook_dim(tuple(2 * x for x in lam)) if lam else 1


# ------------------------------------------------------------------ Jack alpha = 2, four variables
def _rho(l):
    return sum(x * (x - 1 - i) for i, x in enumerate(l))  # alpha = 2


def _sorted(t):
    return tuple(sorted([x for x in t if x > 0], reverse=True))


def _dominated(lam, n):
    out = []

    def gen(rem, mx, k, cur):
        if rem == 0:
            out.append(tuple(cur))
            return
        if k == 0:
            return
        for x in range(min(rem, mx), 0, -1):
            gen(rem - x, x, k - 1, cur + [x])
    gen(n, n, NV, [])

    def dom(a, b):
        sa = sb = 0
        for i in range(max(len(a), len(b))):
            sa += a[i] if i < len(a) else 0
            sb += b[i] if i < len(b) else 0
            if sa > sb:
                return False
        return True
    return [mu for mu in out if dom(mu, lam)]


def jackP(lam):
    """Monomial coefficients of the alpha = 2 Jack P_lam in NV = 4 variables (Stanley / Demmel-Koev recursion)."""
    lam = tuple(lam)
    mus = sorted(_dominated(lam, sum(lam)), reverse=True)
    c, rl = {lam: F(1)}, _rho(lam)
    for mu in mus:
        if mu == lam:
            continue
        mm = list(mu) + [0] * (NV - len(mu))
        s = F(0)
        for i in range(NV):
            for k in range(i + 1, NV):
                for t in range(1, mm[k] + 1):
                    nu = mm[:]
                    nu[i] += t
                    nu[k] -= t
                    nu = _sorted(nu)
                    if nu in c:
                        s += (mm[i] - mm[k] + 2 * t) * c[nu]
        c[mu] = s / (rl - _rho(mu))
    return c


def hookc(l):
    """c_lam = prod (2a + l + 1): J_lam = c_lam P_lam."""
    if not l:
        return 1
    conj = [sum(1 for x in l if x > j) for j in range(l[0])]
    return prod(2 * (l[i] - j - 1) + (conj[j] - i - 1) + 1 for i in range(len(l)) for j in range(l[i]))


def jnorm(l):
    if not l:
        return 1
    conj = [sum(1 for x in l if x > j) for j in range(l[0])]
    return prod((2 * (l[i] - j - 1) + conj[j] - i) * (2 * (l[i] - j - 1) + conj[j] - i + 1)
                for i in range(len(l)) for j in range(l[i]))


# ------------------------------------------------------------------ exact torus integrals
# numbers a + c * i*pi (c only from r = +-1); products give a pi^2 part which must cancel
def _V(r):
    if abs(r) == 1:
        return (F(0), F(r, 2))
    return (F(2 if r % 2 == 0 else 0, 1 - r * r), F(0))


def _g(k):
    return F(comb(2 * k, k), 4 ** k)


def Wfun(n):
    """W(r) = int_0^pi e^{irt} P_n(cos t) sin t dt as (real, coefficient of i*pi)."""
    co = [(n - 2 * k, _g(k) * _g(n - k)) for k in range(n + 1)]

    @lru_cache(None)
    def W(r):
        a = c = F(0)
        for f, w in co:
            for rr in (r + f, r - f):
                x = _V(rr)
                a += w * x[0] / 2
                c += w * x[1] / 2
        return (a, c)
    return W


def _mul(x, y):
    a, c = x
    d, f = y
    return (a * d, c * f, a * f + c * d)  # (rational, coefficient of -pi^2, coefficient of i pi)


def mono_int(mu, W):
    e = list(mu) + [0] * (4 - len(mu))
    tot = [F(0)] * 3
    for perm in set(itertools.permutations(e)):
        p, q = perm[0] - perm[1], perm[2] - perm[3]
        x = _mul(W(p + q), W(p - q))
        for i in range(3):
            tot[i] += x[i]
    return tot


def Zn(m, n):
    """int_{-1}^1 (2x)^m P_n(x) dx, m - n even."""
    return F(2 ** m * 2 ** (n + 1) * factorial(m) * factorial((m + n) // 2), factorial((m - n) // 2) * factorial(m + n + 1))


def Qlaw(m, n, lams):
    W = Wfun(n)
    cache, out = {}, {}
    Z = Zn(m, n)
    for lam in lams:
        tot = [F(0)] * 3
        for mu, cm in jackP(lam).items():
            if mu not in cache:
                cache[mu] = mono_int(mu, W)
            for i in range(3):
                tot[i] += cm * cache[mu][i]
        assert tot[1] == 0 and tot[2] == 0, (lam, tot)
        out[lam] = F(dim2(lam), D(m)) * hookc(lam) * tot[0] / Z ** 2
    return out


def ham(m, n):
    """omega_nu((m)) for nu = ((m+n)/2, (m-n)/2), exact."""
    W = Wfun(n)
    return (W(m)[0] + W(-m)[0]) / Zn(m, n)


# ------------------------------------------------------------------ [1]
def check_law():
    for m, n in ((8, 0), (9, 1), (9, 3)):
        parts, om = M.zonal_spherical(m)
        size = {r: F(2 ** m * factorial(m), M.zee(r) * 2 ** len(r)) for r in parts}
        pr = {r: size[r] / D(m) for r in parts}
        nu = ((m + n) // 2, (m - n) // 2)
        Q = Qlaw(m, n, [l for l in parts if len(l) <= 4])
        for l in parts:
            q = dim2(l) * sum(pr[r] * om[nu][r] ** 2 * om[l][r] for r in parts)
            assert q == Q.get(l, 0), (m, n, l)
        assert ham(m, n) == om[nu][(m,)]
    for m in range(4, 13):
        Q = Qlaw(m, m % 2, [l for l in M.partitions(m) if len(l) <= 4])
        assert sum(Q.values()) == 1 and min(Q.values()) >= 0
    print('  [1] exact Q_nu (4-variable Jack + Fourier integrals) = d_lam E[omega_nu^2 omega_lam] from brute-force zonals'
          ' at (m,n) = (8,0), (9,1), (9,3);')
    print('      omega_nu((m)) agrees; balanced Q_nu >= 0 with total mass 1 for 4 <= m <= 12 (exact)')


# ------------------------------------------------------------------ [2], [3]
def J11(u, v):
    return 2 ** u * factorial(u) * D(v)


def cauchy_value(L, n):
    u, v = (L + n) // 2, (L - n) // 2
    kap = tuple(x for x in (u, v) if x)
    return F(4, (2 * n + 1) ** 2) * F(J11(u, v) ** 2, jnorm(kap))


def check_cauchy(Lmax=16):
    for n in range(0, 5):
        W = Wfun(n)
        for L in range(n, Lmax + 1, 2):
            # [t^L] prod (1 - t z_i)^(-1/2) = sum over e |- L of prod g_{e_i} z^e
            tot = [F(0)] * 3
            for e in itertools.product(range(L + 1), repeat=3):
                e4 = L - sum(e)
                if e4 < 0:
                    continue
                w = _g(e[0]) * _g(e[1]) * _g(e[2]) * _g(e4)
                x = _mul(W(e[0] - e[1] + e[2] - e4), W(e[0] - e[1] - e[2] + e4))
                for i in range(3):
                    tot[i] += w * x[i]
            assert tot[1] == 0 and tot[2] == 0
            assert tot[0] == cauchy_value(L, n), (L, n)
            if n == 0:
                assert tot[0] == F(4, L + 1)
    print(f'  [2] Cauchy lemma Int Int [t^L] prod(1-t z_i)^(-1/2) P_n P_n = (2/(2n+1))^2 J_kap(1,1)^2/j_kap  (exact, n <= 4,'
          f' L <= {Lmax}); = 4/(L+1) for n = 0')


def Qfam(m, n, j):
    L = m - 4 * j
    assert L >= n and (L - n) % 2 == 0
    lam = (m - 3 * j,) + ((j,) * 3 if j else ())
    return F(dim2(lam), D(m)) * hookc(lam) * F(2 ** L * factorial(L), D(L)) * cauchy_value(L, n) / Zn(m, n) ** 2


def Qbal_even(m, j):
    a, L = m - 3 * j, m - 4 * j
    return F(2 ** (L + 1) * factorial(m) * factorial(a + 1) * (m + 1) ** 2 * (2 * L + 1) * (2 * L + 2) * (2 * L + 3),
             2 ** m * factorial(2 * a + 3) * factorial(2 * j + 2) * factorial(j) * (L + 1) ** 2)


def check_family():
    for m in range(8, 18):
        for n in range(m % 2, m, 2):
            js = [j for j in range(0, m // 4 + 1) if m - 4 * j >= n]
            lams = [(m - 3 * j,) + ((j,) * 3 if j else ()) for j in js]
            Q = Qlaw(m, n, lams)
            for j, l in zip(js, lams):
                assert Q[l] == Qfam(m, n, j), (m, n, j)
                if n == 0:
                    assert Q[l] == Qbal_even(m, j)
    print('  [3] family Q_nu((m-3j, j^3)) closed form = exact law for every two-row nu, 8 <= m <= 17;'
          ' balanced even-m product formula agrees')


# ------------------------------------------------------------------ [4]
def check_envelope():
    for m in range(4, 13):
        for n in range(m % 2, m, 2):
            lams = [l for l in M.partitions(m) if len(l) <= 4]
            Q = Qlaw(m, n, lams)
            Z = Zn(m, n)
            for l in lams:
                assert Q[l] <= 4 ** (m + 1) * JC.Pi(l) / Z ** 2
            if n <= 1:
                assert 4 ** (m + 1) / Z ** 2 == (m + 1 + n) ** 2
    print('  [4] envelope Q_nu(lam) <= 4^(m+1) Pi_m(lam)/Z_n^2 for every lam and two-row nu, m <= 12 (exact);'
          ' balanced: factor (m+1)^2 (even), (m+2)^2 (odd)')


# ------------------------------------------------------------------ [5]
def logE_formula(lam):
    lam = list(lam) + [0] * (4 - len(lam))
    s = log(pi / 32)
    for i, x in enumerate(lam):
        s += lgamma(x + 1) - lgamma(x + (5 - i) / 2)
    for i in range(4):
        for k in range(i + 1, 4):
            s += log(2 * lam[i] - 2 * lam[k] + k - i)
    return s


def check_stirling():
    worst = 0.0
    for m in range(1, 41):
        lo, hi = log(3 * pi / 16) - 4 * log(m + 1), log(pi / 8) + 6 * log(2 * m + 3)
        for lam in JC.parts_rows(m, 4):
            lf = logE_formula(lam)
            assert lo <= lf <= hi
            if m <= 16:
                E = JC.Pi(lam) * 4 ** m * prod(factorial(x) for x in lam) / F(factorial(m))
                worst = max(worst, abs(math.log(E) - lf))
    assert worst < 1e-12
    # family explicit lower bound Q_bal >= (3/10) 2^(-2m) multinomial / ((j+1)^2), even m
    for m in range(8, 200, 2):
        for j in range(0, m // 6 + 1):
            mult = F(factorial(m), factorial(m - 3 * j) * factorial(j) ** 3)
            assert Qbal_even(m, j) >= F(3, 10) * mult / (4 ** m * (j + 1) ** 2)
            mo = m + 1
            multo = F(factorial(mo), factorial(mo - 3 * j) * factorial(j) ** 3)
            assert Qfam(mo, 1, j) >= F(3, 40) * multo / (4 ** mo * (j + 1) ** 2)
    print(f'  [5] E(lam) = (pi/32) prod Gamma(lam_i+1)/Gamma(lam_i+(5-i)/2) prod(2lam_i-2lam_k+k-i): max log error'
          f' {worst:.1e} (m <= 16, exact Pi);')
    print('      3pi/(16(m+1)^4) <= E <= (pi/8)(2m+3)^6 for all 4-row lam, m <= 40;'
          ' Q_bal(m-3j,j^3) >= (3/10) 4^-m multinomial(m; m-3j,j,j,j)/(j+1)^2 (exact, even m < 200;'
          ' odd m <= 199 with 3/40)')


# ------------------------------------------------------------------ [6]
def parts3(k, mx):
    return JC.parts_rows(k, 3, mx)


def exact_tail(m, s):
    n = m % 2
    lams = [(m - k,) + mu for k in range(s + 1) for mu in parts3(k, m - k)]
    Q = Qlaw(m, n, lams)
    return sum(Q.values()), Q


def certificates():
    import HelfgottAsymptoticProjectorRange as APR
    print('  [6] balanced two-row, exact pins, log2 of charge bounds in units of h0:')
    print('        (m, B)   m/B   exact self-tilt   family (rigorous)   column U_C   lifted eps=0   lifted eps=1/16')
    rows = [(24, 10), (24, 8), (32, 14), (32, 12), (36, 16), (40, 17), (40, 15)]
    if BIG:
        rows += [(48, 20), (48, 18), (64, 28), (64, 24)]
    for m, B in rows:
        s = B // 2
        n = m % 2
        h = abs(ham(m, n))
        tail, _ = exact_tail(m, s)
        js = [j for j in range(0, s // 3 + 1)]
        fam = max(Qfam(m, n, j) for j in js)
        assert fam <= tail
        uc = 1 / (2 ** (m - 1) * JC.pi_tail_exact(m, s))
        lif = [(APR.tworow_charge((m + 1) // 2, m // 2, B, eps=e) - APR.log_h0(m)) / log(2) for e in (0, 1 / 16)]
        print(f'        ({m},{B})  {m / B:.2f}   {math.log2(h / tail):+10.2f}      {math.log2(h / fam):+10.2f}'
              f'        {math.log2(uc):+8.2f}     {lif[0]:+8.2f}       {lif[1]:+8.2f}')


# ------------------------------------------------------------------ [7]
def logZn(m, n):
    return (m + n + 1) * log(2) + lgamma(m + 1) + lgamma((m + n) // 2 + 1) - lgamma((m - n) // 2 + 1) - lgamma(m + n + 2)


def lD(k):
    return lgamma(2 * k + 1) - k * log(2) - lgamma(k + 1)


def logH4(rows):
    rows = list(rows) + [0] * (4 - len(rows))
    l = [rows[i] + 3 - i for i in range(4)]
    s = sum(lgamma(x + 1) for x in l)
    for i in range(4):
        for k in range(i + 1, 4):
            s -= log(l[i] - l[k])
    return s


def logc_fam(m, j):
    a, L = m - 3 * j, m - 4 * j
    # c_lam = 2^j (a+1)! D_L (2j+1)! D_j / (L+1)!
    return j * log(2) + lgamma(a + 2) + lD(L) + lgamma(2 * j + 2) + lD(j) - lgamma(L + 2)


def logQfam_f(m, n, j):
    L = m - 4 * j
    u, v = (L + n) // 2, (L - n) // 2
    lj = sum(log(2 * (u - 1 - c) + (1 if c < v else 0) + 1) + log(2 * (u - 1 - c) + (1 if c < v else 0) + 2)
             for c in range(u))
    lj += sum(log(2 * (v - 1 - c) + 1) + log(2 * (v - 1 - c) + 2) for c in range(v))
    I = log(4 / (2 * n + 1) ** 2) + 2 * (u * log(2) + lgamma(u + 1) + lD(v)) - lj
    lam = (m - 3 * j, j, j, j)
    ld = lgamma(2 * m + 1) - logH4(tuple(2 * x for x in lam))
    return ld - lD(m) + logc_fam(m, j) + L * log(2) + lgamma(L + 1) - lD(L) + I - 2 * logZn(m, n)


def lg(k):
    return lgamma(2 * k + 1) - 2 * lgamma(k + 1) - 2 * k * log(2)


def logham_f(m, n):
    tot = 0.0
    for a in range(n + 1):
        f = n - 2 * a
        tot += math.exp(lg(a) + lg(n - a)) * (2 / ((m + f) ** 2 - 1) + 2 / ((m - f) ** 2 - 1))
    return log(tot) - logZn(m, n)


def H2(sig):
    return -(1 - sig) * log2(1 - sig) - sig * log2(sig / 3)


def rates():
    for m in (24, 40, 64):
        for j in range(0, m // 6 + 1):
            assert abs(logQfam_f(m, m % 2, j) - math.log(Qfam(m, m % 2, j))) < 1e-9
        assert abs(logham_f(m, m % 2) - math.log(abs(ham(m, m % 2)))) < 1e-9
    print('  [7] per-m rate of log2 U (balanced, family bound) vs the column limit 1 - H2(1-s, s/3, s/3, s/3) (floats):')
    ms = (240, 960, 3840) if not BIG else (240, 960, 3840, 15360)
    for sig in (0.15, 0.19, 0.2, 0.22, 0.25):
        row = []
        for m in ms:
            j = int(sig * m) // 3
            row.append(f'm={m}: {(logham_f(m, 0) - logQfam_f(m, 0, j)) / log(2) / m:+.4f}')
        print(f'      sigma={sig}: ' + ', '.join(row) + f';  limit {1 - H2(sig):+.4f}')
    print('      band shapes nu = (m-b, b), m = 2400 (family bound, per-m rate):')
    m = 2400
    for sig in (0.2, 0.22):
        j = int(sig * m) // 3
        row = []
        for beta in (0.42, 0.45, 0.48, 0.49, 0.495, 0.5):
            b = int(beta * m)
            n = m - 2 * b
            if b <= 2 * int(sig * m):
                continue
            row.append(f'b/m={beta}: {(logham_f(m, n) - logQfam_f(m, n, j)) / log(2) / m:+.4f}')
        print(f'        sigma={sig}: ' + ', '.join(row))


# ------------------------------------------------------------------ [8]
def band_totals():
    import HelfgottAsymptoticProjectorRange as APR
    print('  [8] whole band B < b <= m/2, exact pins: log2 sum of family bounds (exact rationals for B <= 40) vs lifted:')
    Bs = (20, 40, 60, 100) if not BIG else (20, 40, 60, 100, 200)
    for B in Bs:
        s = B // 2
        out = []
        for ratio in (2.1, 2.3, 2.5):
            m = int(ratio * B)
            tot, lif = [], []
            for b in range(B + 1, m // 2 + 1):
                n = m - 2 * b
                js = [j for j in range(0, s // 3 + 1) if m - 4 * j >= n]
                if B <= 40:
                    v = abs(ham(m, n)) / max(Qfam(m, n, j) for j in js)
                    tot.append(math.log(v.numerator) - math.log(v.denominator))
                else:
                    tot.append(logham_f(m, n) - max(logQfam_f(m, n, j) for j in js))
                lif.append(APR.tworow_charge(m - b, b, B, eps=1 / 16) - APR.log_h0(m))
            f = lambda xs: (max(xs) + log(sum(math.exp(x - max(xs)) for x in xs))) / log(2)
            out.append(f'm={m}: {f(tot):+6.1f} / {f(lif):+6.1f}')
        print(f'      B={B}: self-tilt / lifted(1/16):  ' + ';  '.join(out))


# ------------------------------------------------------------------ [10]
def band_domination():
    """Every band shape is within a polynomial factor of the balanced family bound:
    U(n, j) <= U_par(j) * (4 / h_par) * cv(L, par) / cv(L, n) * Z_n / Z_par,  Z_n <= Z_0 (|P_n| <= 1),
    and cv(L, n) >= (m+1)^-4."""
    worst = 0.0
    for m in list(range(20, 81)) + [120, 200, 301]:
        par = m % 2
        for B in range(4, m // 2):
            s = B // 2
            for b in range(B + 1, m // 2 + 1):
                n = m - 2 * b
                for j in range(0, s // 3 + 1):
                    L = m - 4 * j
                    cvn = cauchy_value(L, n)
                    assert cvn * (m + 1) ** 4 >= 1
                    if m > 80:
                        continue
                    ratio = (abs(ham(m, n)) / Qfam(m, n, j)) / (abs(ham(m, par)) / Qfam(m, par, j))
                    poly = 4 / (abs(ham(m, par)) * Zn(m, par)) * cauchy_value(L, par) / cvn * Zn(m, n) / Zn(m, par)
                    assert ratio <= poly
                    assert Zn(m, n) <= Zn(m, par) * F(m + 2, m + 1)
                    worst = max(worst, math.log2(ratio.numerator) - math.log2(ratio.denominator))
    print(f'  [10] band domination: U(nu_b) <= poly(m) U_bal for every B < b <= m/2, j <= s/3 (exact, 20 <= m <= 80);'
          f' cv(L,n) >= (m+1)^-4 (m <= 301); max log2 U(nu_b)/U_bal seen = {worst:+.2f}')


# ------------------------------------------------------------------ [9]
def brute_laws():
    import HelfgottNearColumnEnergy as NC
    from collections import Counter
    for (m, B, trials) in ((5, 2, 4), (6, 2, 3)):
        s = B // 2
        parts, om = JC.zonal_data(m)[:2]
        nu = ((m + 1) // 2, m // 2)
        tail, _ = exact_tail(m, s)
        K = {r: float(sum(dim2(l) * om[l][r] for l in parts if m - l[0] <= s)) for r in parts}
        Mt, laws = NC.exact_pin_laws(m, B, trials)
        worst, worst_b = 0.0, 0.0
        for law in laws:
            S = np.nonzero(law > 1e-13)[0]
            A = Counter()
            for u in S:
                for v in S:
                    A[NC.profile(Mt[u], Mt[v])] += law[u] * law[v]
            a = sum(p * float(om[nu][r]) for r, p in A.items())
            bes = sum(p * K[r] * float(om[nu][r]) for r, p in A.items())
            f2 = dim2(nu) * a
            assert bes <= 1 + 1e-9 and f2 <= 1 / float(tail) + 1e-9
            worst, worst_b = max(worst, f2 * float(tail)), max(worst_b, bes)
        print(f'  [9] m={m}, B={B}: {trials} extreme exact-pin laws: max E[K_s omega_nu] = {worst_b:.4f} <= 1,'
              f' max ||f_nu||^2 = {worst:.4f} x bound 1/Q = {1 / float(tail):.2f} (trivial d_nu = {dim2(nu)})')


if __name__ == '__main__':
    t0 = time.time()
    check_law()
    check_cauchy()
    check_family()
    check_envelope()
    check_stirling()
    certificates()
    rates()
    band_totals()
    brute_laws()
    band_domination()
    print(f'  done in {time.time() - t0:.0f} s')
