#!/usr/bin/env python3
"""Joint column / near-column hook energies for Helfgott MO286057(b) via a column-tilted Bessel inequality.

Run:  python3 HelfgottJointColumnEnergy.py          (about 1-2 minutes; needs numpy + scipy)
      python3 HelfgottJointColumnEnergy.py --big    (larger B in [5], [6])

Imports MatchingAssociationBounds.py (brute-force Jack zonals) and HelfgottNearColumnEnergy.py (Theorem R
transfer constant, exact-pin extreme laws, overlay profiles).

Setting. N = 2m labels, D_k = (2k-1)!!, omega_lam the matching-scheme zonal of shape 2*lam, d_lam = dim S^(2 lam),
rho |- m the overlay profile, l(rho) its number of parts, column zonal omega_col = (-1/2)^(m-l).
For a law mu with density f, a_lam = E_{mu x mu} omega_lam = ||f_lam||^2 / d_lam >= 0.

 [1] Content evaluation (exact, m <= 8):  sum_lam d_lam theta_lam(z) omega_lam(rho) = z^l(rho),
       theta_lam(z) = prod_{(i,k) in lam} (z + 2k - i) / D_m   (zero-based row i, column k),
     checked as E_unif[z^l omega_lam] = theta_lam(z) for z = 4, 3, -2.
 [2] Krein / column-tilt identity (exact, m <= 8, every s):  K_s omega_col = sum_nu kappa_nu omega_nu with every
     kappa_nu >= 0, supported on l(nu) >= m - s, and kappa_col = Cat(m) * Pi_m(m - lam_1 <= s), where
       Pi_m(lam) = d_lam prod(4 + 2k - i) / (4^m D_m)
     is a probability measure on partitions with at most four rows.
 [3] Brute force on extreme exact-pin laws (m = 5, B = 2, 4; m = 6, B = 2): E[K_s omega_col] <= 1 and
     ||f_col||^2 <= 1 / Pi_m(lam_1 >= m - s), s = floor(B/2).
 [4] Exact rational column charge bounds 1/(2^(m-1) Pi_m(lam_1 >= m - floor(B/2))) at the labelled-cut rows.
 [5] Asymptotics: -log2 Pi_m(lam_1 >= m - sigma m)/m -> 2 - H2(1-sigma, sigma/3, sigma/3, sigma/3); threshold
     sigma* = 0.18929 (m/B < 2.6415).  Float evaluation of the full sum against the entropy rate.
 [6] Column + all hooks a <= a1 (a1 linear in m) at fixed delta via Theorem R of the near-column note and
     a single exact term of Pi (rigorous exact-integer lower bounds; logs printed in floating point).
 [2b] omega_col * P_t is a nonnegative zonal combination supported on four-row shapes plus a vertical t-strip.
 [7] Diagnostics: joint Bessel coefficients kappa_hook at m <= 9 against the Theorem R chain.
 [8] Diagnostics: self-tilted Bessel bound for column, hooks 2, 3 and the balanced two-row at m <= 12 vs lifted.
"""
import itertools
import math
import sys
import time
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, prod, lgamma, log

sys.path.insert(0, '.')
import numpy as np

import MatchingAssociationBounds as M

BIG = '--big' in sys.argv


def D(k):
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


def cat(n):
    return comb(2 * n, n) // (n + 1)


def dim2(lam):
    return M.hook_dim(tuple(2 * x for x in lam))


def content(lam, z):
    return prod(z + 2 * k - i for i, r in enumerate(lam) for k in range(r))


def Pi(lam):
    """Four-variable alpha = 2 Schur-Weyl measure, exact."""
    m = sum(lam)
    return F(dim2(lam) * content(lam, 4), 4 ** m * D(m))


def transfer(m, t):
    return F(m * (m - t + 1), (m - t) * (m + t + 1))


def parts_rows(n, rows, mx=None):
    """Partitions of n with at most `rows` parts, parts <= mx."""
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    if rows == 0:
        return
    for k in range(min(n, mx), 0, -1):
        for r in parts_rows(n - k, rows - 1, k):
            yield (k,) + r


def pi_tail_exact(m, s):
    """Pi_m(m - lam_1 <= s), exact (sum over lam = (m-k, mu), mu with <= 3 rows)."""
    tot = F(0)
    for k in range(s + 1):
        for mu in parts_rows(k, 3, m - k):
            tot += Pi((m - k,) + mu)
    return tot


# ------------------------------------------------------------------ [1], [2]
def zonal_data(m):
    parts, om = M.zonal_spherical(m)
    size = {r: F(2 ** m * factorial(m), M.zee(r) * 2 ** len(r)) for r in parts}
    assert sum(size.values()) == D(m)
    pr = {r: size[r] / D(m) for r in parts}
    return parts, om, pr


def check_content_and_krein(mmax=8):
    for m in range(2, mmax + 1):
        parts, om, pr = zonal_data(m)
        col = (1,) * m
        for z in (4, 3, -2):
            for lam in parts:
                assert sum(pr[r] * z ** len(r) * om[lam][r] for r in parts) == F(content(lam, z), D(m))
        assert sum(Pi(l) for l in parts) == 1
        assert all(Pi(l) == 0 for l in parts if len(l) > 4) and all(Pi(l) > 0 for l in parts if len(l) <= 4)
        for s in range(m):
            K = {r: sum(dim2(l) * om[l][r] for l in parts if m - l[0] <= s) for r in parts}
            for nu in parts:
                kap = dim2(nu) * sum(pr[r] * K[r] * om[col][r] * om[nu][r] for r in parts)
                assert kap >= 0
                if len(nu) < m - s:
                    assert kap == 0
                if nu == col:
                    assert kap == cat(m) * sum(Pi(l) for l in parts if m - l[0] <= s)
    print(f'  [1] E_unif[z^l omega_lam] = prod(z+2k-i)/D_m for z = 4, 3, -2, every lam, m <= {mmax} (exact)')
    print(f'  [2] K_s omega_col has nonnegative zonal coefficients, supported on l(nu) >= m-s, and')
    print(f'      kappa_col = Cat(m) Pi_m(m-lam_1 <= s); Pi_m is a probability on <= 4 rows (exact, m <= {mmax}, all s)')


def check_vertical_strip(mmax=7):
    """omega_col * P_t has nonnegative zonal coefficients, supported on lam with lam_5 <= 1 and l(lam) <= 4 + t
    (lam = four-row shape + vertical t-strip: the virtual alphabet 4 - 2u)."""
    import HelfgottNearColumnEnergy as NC
    for m in range(3, mmax + 1):
        parts, om, pr = zonal_data(m)
        col = (1,) * m
        for tt in range(0, m + 1):
            P = {r: NC.product_zonal(r, tt) for r in parts}
            for lam in parts:
                c = dim2(lam) * sum(pr[r] * om[col][r] * P[r] * om[lam][r] for r in parts)
                assert c >= 0
                if (len(lam) > 4 and lam[4] > 1) or len(lam) > 4 + tt:
                    assert c == 0, (m, tt, lam)
    print(f'  [2b] omega_col P_t >= 0 in the zonal basis, supported on (<= 4 rows) + vertical t-strip (exact, m <= {mmax})')


def selftilt_diagnostic():
    print('  [8] self-tilted Bessel, charge(nu) <= |omega_nu((m))| / Q_nu(m - lam_1 <= s), Q_nu = Krein law of omega_nu^2'
          ' (exact pins; floats) vs lifted:')
    import HelfgottAsymptoticProjectorRange as APR
    for m, B in ((10, 4), (11, 4), (12, 4), (12, 6)):
        parts, om, pr = zonal_data(m)
        s = B // 2
        row = []
        for nu in ((1,) * m, (2,) + (1,) * (m - 2), (3,) + (1,) * (m - 3), ((m + 1) // 2, m // 2)):
            Q = sum(dim2(l) * sum(pr[r] * om[nu][r] ** 2 * om[l][r] for r in parts) for l in parts if m - l[0] <= s)
            ch = abs(float(om[nu][(m,)])) / float(Q)
            if len(nu) == 2:
                lif, name = math.exp(APR.tworow_charge(nu[0], nu[1], B, eps=0) - APR.log_h0(m)), f'({nu[0]},{nu[1]})'
            elif nu[0] == 1:
                lif, name = APR.catalan(m - B) / 2 ** (m - 1), 'col'
            else:
                lif, name = math.exp(APR.hook_charge(nu[0], m - nu[0], B, eps=0) - APR.log_h0(m)), f'hook{nu[0]}'
            row.append(f'{name} {ch:.3g}/{lif:.3g}')
        print(f'      m={m}, B={B}: ' + ', '.join(row))


# ------------------------------------------------------------------ [3]
def check_laws():
    import HelfgottNearColumnEnergy as NC
    for (m, B, trials) in ((5, 2, 4), (5, 4, 3), (6, 2, 2)):
        s = B // 2
        parts, om, pr = zonal_data(m)
        K = {r: float(sum(dim2(l) * om[l][r] for l in parts if m - l[0] <= s)) for r in parts}
        bound = 1 / float(pi_tail_exact(m, s))
        Mt, laws = NC.exact_pin_laws(m, B, trials)
        worst_ratio, worst_bessel = 0.0, 0.0
        for law in laws:
            S = np.nonzero(law > 1e-13)[0]
            A = Counter()
            for u in S:
                for v in S:
                    A[NC.profile(Mt[u], Mt[v])] += law[u] * law[v]
            acol = sum(p * (-0.5) ** (m - len(r)) for r, p in A.items())
            bes = sum(p * K[r] * (-0.5) ** (m - len(r)) for r, p in A.items())
            assert acol > -1e-12 and bes <= 1 + 1e-9
            fcol2 = cat(m) * acol
            assert fcol2 <= bound + 1e-9
            worst_ratio = max(worst_ratio, fcol2 / bound)
            worst_bessel = max(worst_bessel, bes)
        print(f'  [3] m={m}, B={B}, s={s}: {trials} extreme exact-pin laws: max E[K_s omega_col] = {worst_bessel:.4f} <= 1,'
              f' max ||f_col||^2 = {worst_ratio:.4f} x bound 1/Pi = {bound:.3f}  (lifted cap Cat(m-B) = {cat(m - B)})')


# ------------------------------------------------------------------ [4]
LP_COL = {(24, 11): 0.1049, (24, 9): 0.145, (24, 8): 0.1733, (28, 12): 0.1081, (28, 10): 0.1369, (28, 9): 0.1782,
          (32, 14): 0.0936, (32, 12): 0.114, (32, 10): 0.1834, (32, 8): 0.7231, (36, 16): 0.08234, (36, 14): 0.1022,
          (36, 12): 0.1441, (36, 10): 0.4249, (40, 19): 0.06187, (40, 17): 0.08174, (40, 15): 0.1001, (40, 13): 0.1636,
          (40, 10): 1.298}


def certificates():
    print('  [4] exact column charge bounds |h_col| ||f_col||^2 / h0 <= U_C = 1/(2^(m-1) Pi_m(lam_1 >= m - floor(B/2))),'
          ' exact pins')
    print('        (m, B)   m/B    U_C (Bessel)   overlay-LP (eps=1/16)   lifted (1+eps)Cat(m-B)/2^(m-1)')
    for (m, B), lp in LP_COL.items():
        U = 1 / (2 ** (m - 1) * pi_tail_exact(m, B // 2))
        lifted = F(17, 16) * cat(m - B) / 2 ** (m - 1)
        print(f'        ({m},{B})  {m / B:.2f}   {float(U):11.4g}    {lp:11.4g}             {float(lifted):11.4g}')


# ------------------------------------------------------------------ [5]
def H2(sig):
    return -(1 - sig) * math.log2(1 - sig) - sig * math.log2(sig / 3)


def sigma_star():
    lo, hi = 0.05, 0.5
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if H2(mid) < 1 else (lo, mid)
    return lo


def log_pi_float(lam):
    """log Pi(lam) via lgamma (floating point)."""
    m = sum(lam)
    mu = [2 * x for x in lam]
    conj = [sum(1 for x in mu if x > j) for j in range(mu[0])]
    s = lgamma(2 * m + 1)
    for i, r in enumerate(mu):
        # hook lengths of row i: r - j + conj[j] - i - 1
        for j in range(r):
            s -= log(r - j + conj[j] - i - 1)
    for i, r in enumerate(lam):
        # prod_{k<r} (4 + 2k - i) = 2^r Gamma(r + 2 - i/2) / Gamma(2 - i/2)
        s += r * log(2) + lgamma(r + 2 - i / 2) - lgamma(2 - i / 2)
    s -= m * log(4) + lgamma(2 * m + 1) - m * log(2) - lgamma(m + 1)
    return s


def log_pi_tail_float(m, s):
    vals = [log_pi_float((m - k,) + mu) for k in range(s + 1) for mu in parts_rows(k, 3, m - k)]
    mx = max(vals)
    return mx + log(sum(math.exp(v - mx) for v in vals))


def asymptotics():
    ss = sigma_star()
    print(f'  [5] sigma* = {ss:.5f} solves H2(1-s, s/3, s/3, s/3) = 1;  column charge decays iff floor(B/2)/m > sigma*,'
          f' i.e. m/B < {1 / (2 * ss):.4f} (delta* = {1 / (2 * ss) - 2:.4f})')
    print('      per-m rate of log2(column charge bound) vs entropy prediction H2-1 ... (float)')
    for sig in (0.15, 0.2, 0.25):
        row = []
        for m in ((60, 120, 240) if not BIG else (60, 120, 240, 360)):
            s = int(sig * m)
            lt = log_pi_tail_float(m, s)
            # sanity: float agrees with exact at moderate size
            if m == 60:
                ex = math.log(pi_tail_exact(m, s))
                assert abs(ex - lt) < 1e-8 * abs(ex), (ex, lt)
            rate = (-(m - 1) - lt / log(2)) / m
            row.append(f'm={m}: {rate:+.4f}')
        print(f'      sigma={sig}: ' + ', '.join(row) + f';  limit 1 - H2 = {1 - H2(sig):+.4f}')
    stirling_check()


# ------------------------------------------------------------------ [6]
def best_single_term(n, s):
    """Exact lower bound on Pi_n(lam_1 >= n - s): one balanced term lam = (n-s, mu), mu 3 rows (exact ints)."""
    q, r = divmod(s, 3)
    mu = tuple(x for x in (q + (r > 0), q + (r > 1), q) if x > 0)
    return Pi((n - s,) + mu)


def hooks_and_column(delta, B):
    """Column + hooks a = t+1 for t < a1, where a1 is the first t with floor((B-t)/2)/(m-t) below the midpoint of
    sigma_0 = floor(B/2)/m and sigma*.  a1 is linear in m for fixed delta < delta*."""
    m = int((2 + delta) * B)
    cut = ((B // 2) / m + sigma_star()) / 2
    logs = []
    t = 0
    while True:
        n, s = m - t, (B - t) // 2
        if s < 1 or s / n < cut:
            break
        lb = best_single_term(n, s)
        lg = math.log2(transfer(m, t)) if t else 0.0
        lg += -(n - 1) - math.log2(lb.numerator) + math.log2(lb.denominator)
        logs.append(lg)
        t += 1
    mx = max(logs)
    total = mx + math.log2(sum(2 ** (v - mx) for v in logs))
    return m, t, logs[0], mx, total


def stirling_check():
    """E(lam) = Pi(lam) 4^n prod(lam_i!)/n! for balanced 4-row lam: log2 E / log2 n stays bounded."""
    out = []
    for n in ((100, 400, 1600) if not BIG else (100, 400, 1600, 4000)):
        for sig in (0.15, 0.25):
            s = int(sig * n)
            q, r = divmod(s, 3)
            lam = (n - s,) + tuple(x for x in (q + (r > 0), q + (r > 1), q) if x > 0)
            E = Pi(lam) * 4 ** n * prod(factorial(x) for x in lam) / factorial(n)
            out.append(f'n={n},sig={sig}: {math.log2(E.numerator) - math.log2(E.denominator):+.2f}')
    print('      Stirling factor log2 E(lam*), Pi(lam*) = E 4^-n multinomial(n; lam*): ' + '; '.join(out))


def hook_table():
    print('  [6] exact pins: column + every hook a <= a1 via Theorem R and one exact term of Pi (log2 of rigorous bounds)')
    print('        delta     B      m     a1   log2 col   log2 max term   log2 (col + hooks a<=a1)')
    Bs = (100, 200, 400) if not BIG else (100, 200, 400, 800, 1600)
    for delta in (0.1, 0.3, 0.5):
        for B in Bs:
            m, a1, lc, mx, lt = hooks_and_column(delta, B)
            print(f'        {delta:4}  {B:5}  {m:5}  {a1:4}   {lc:8.1f}   {mx:8.1f}        {lt:8.1f}')


# ------------------------------------------------------------------ [7]
def diagnostics(mmax=9):
    print('  [7] diagnostics: joint Bessel bound max_a c_a/kappa_a over hooks a <= s+1 vs sum of Theorem R chain'
          ' (exact pins, floats)')
    import HelfgottNearColumnEnergy as NC
    for m in range(7, mmax + 1):
        parts, om, pr = zonal_data(m)
        col = (1,) * m
        for B in range(2, m - 1, 2):
            s = B // 2
            K = {r: sum(dim2(l) * om[l][r] for l in parts if m - l[0] <= s) for r in parts}
            joint, chain = [], []
            for a in range(1, s + 2):
                nu = (a,) + (1,) * (m - a)
                kap = dim2(nu) * sum(pr[r] * K[r] * om[col][r] * om[nu][r] for r in parts)
                joint.append(float(NC.c_hook(m, a) / kap))
                t = a - 1
                if (B - t) // 2 >= 1 or t == 0:
                    sc = max((B - t) // 2, 0)
                    U = 1 / (2 ** (m - t - 1) * pi_tail_exact(m - t, sc))
                    chain.append(float((transfer(m, t) if t else 1) * U))
            print(f'      m={m}, B={B}: joint max {max(joint):.4g} (col {joint[0]:.4g});'
                  f' chain sum {sum(chain):.4g}; per-hook joint/chain ratios ' +
                  ', '.join(f'{j / c:.2g}' for j, c in zip(joint, chain)))


if __name__ == '__main__':
    t0 = time.time()
    check_content_and_krein()
    check_vertical_strip()
    check_laws()
    certificates()
    asymptotics()
    hook_table()
    diagnostics()
    selftilt_diagnostic()
    print(f'  done in {time.time() - t0:.0f} s')
