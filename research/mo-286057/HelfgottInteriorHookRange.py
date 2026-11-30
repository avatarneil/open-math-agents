#!/usr/bin/env python3
"""Interior hooks at m = (2+delta)B: a certified lifted rate, and the full hook family (Helfgott MO286057(b)).

Run:  python3 HelfgottInteriorHookRange.py          (about 1 minute; needs numpy)
      python3 HelfgottInteriorHookRange.py --big    (adds cross-tilt diagnostics at m = 16, 18 and finite
                                                    totals at B = 200; several more minutes)

Checks, in order:
 [1] Kerov's alpha = 2 up-rule restricted to hooks: from (A, 1^K), A >= 2, K >= 1,
        arm = (2A+K-1)/((2A-1)(2A+K+1)),  leg = 2(2A+K)/((2A+K+1)(K+2))       (exact, m <= 14).
 [2] Lemma P (path bound), exact rationals: for nu = (a-x, 1^(k-y)), x + y = B, a-x >= 2, k-y >= 1,
        binom(B,x) Lam * (1 - 2/(m-B+3))^B  <=  p_up_B(nu -> (a,1^k))  <=  binom(B,x) Lam,
     Lam = prod_{A=a-x}^{a-1} 1/(2A-1) * prod_{K=k-y}^{k-1} 2/(K+2).
 [3] Closed form, exact rationals: p_B T(lam) / (h0 binom(B,x) Lam) equals
        U(a,x) = 2m D_{m-B} / [(m+a-1)(m+a) binom(B,x) D_{a-x-1} 2^(B-x) (m-a-B+x+1)!],
     and the near-column branch U(a,a-2) <= 2^(m-2B+a) / (2 binom(B,a-2)).
 [4] Lemma T (Stirling), floating point sanity: log U(a,x) <= m phi(a/m, x/m; B/m) + log(B+1) + 0.25.
 [5] Certificate: phi(alpha, xi; beta0) concave in alpha, psi convex; cell grid over alpha in [0.1, 1-beta0].
     Certified gamma > 0 up to eta_c = 0.02171 (m/B <= 2.0434).  Upper bracket of the exact lifted threshold.
 [6] Overlap with Corollary N (exact pins) at alpha = 0.1, and the near-column zero of the rate.
 [7] The single-class bound is within log(B+1) + 2 of the exact lifted DP (two-sidedness), floats.
 [8] Cross-tilted Bessel bounds for hooks, exact zonals (m <= 14; 16, 18 with --big), against lifted.
 [9] Finite totals: column (Thm C) + band (Cor W) + all hooks (min of lifted and Cor N), exact pins, floats.
"""
import math
import sys
import time
from fractions import Fraction as F
from math import comb, factorial, lgamma, log

sys.path.insert(0, '.')
import numpy as np

import HelfgottAsymptoticProjectorRange as APR

BIG = '--big' in sys.argv
L2 = math.log(2)


def D(k):
    out = 1
    for i in range(1, 2 * k, 2):
        out *= i
    return out


# ------------------------------------------------------------------ [1]
def arm_leg(A, K):
    return (F(2 * A + K - 1, (2 * A - 1) * (2 * A + K + 1)), F(2 * (2 * A + K), (2 * A + K + 1) * (K + 2)))


def check_kerov(mmax=14):
    n = 0
    for m in range(3, mmax + 1):
        for A in range(2, m):
            K = m - A
            up = APR.kerov_up((A,) + (1,) * K)
            arm, leg = arm_leg(A, K)
            assert up[(A + 1,) + (1,) * K] == arm and up[(A,) + (1,) * (K + 1)] == leg
            n += 1
    print(f'  [1] hook arm/leg up-probabilities match Kerov\'s rule exactly ({n} hooks, m <= {mmax})')


# ------------------------------------------------------------------ [2], [3]
def p_up_exact(a, k, x, y):
    """Exact s-step up-probability from (a-x, 1^(k-y)) to (a, 1^k), summing all hook paths."""
    W = {(a - x, k - y): F(1)}
    for _ in range(x + y):
        nxt = {}
        for (A, K), w in W.items():
            arm, leg = arm_leg(A, K)
            if A < a:
                nxt[(A + 1, K)] = nxt.get((A + 1, K), 0) + w * arm
            if K < k:
                nxt[(A, K + 1)] = nxt.get((A, K + 1), 0) + w * leg
        W = nxt
    return W[(a, k)]


def Lam(a, k, x, y):
    out = F(1)
    for A in range(a - x, a):
        out /= 2 * A - 1
    for K in range(k - y, k):
        out *= F(2, K + 2)
    return out


def T_exact(a, k):  # |h| dim(2 lam) = |P(lam)| pi_m(lam) for the hook (a,1^k)
    m = a + k
    return F(2 ** (a - 1) * factorial(a - 1) * 2 ** m * factorial(m),
             (2 * a + k - 1) * (2 * a + k) * factorial(2 * a - 2) * factorial(k + 1))


def h0_exact(m):
    return F(2 ** (m - 1) * factorial(m - 1), D(m))


def U_closed(m, B, a, x):
    return F(2 * m * D(m - B), (m + a - 1) * (m + a) * comb(B, x) * D(a - x - 1) * 2 ** (B - x)
             * factorial(m - a - B + x + 1))


def check_paths_and_closed_form():
    cnt = 0
    for (m, B) in ((9, 4), (11, 5), (13, 6), (16, 7), (20, 9)):
        for a in range(3, m - B):
            k = m - a
            for x in range(0, min(a - 2, B) + 1):
                y = B - x
                if y > k - 1:
                    continue
                pu = p_up_exact(a, k, x, y)
                lead = comb(B, x) * Lam(a, k, x, y)
                assert lead * (1 - F(2, m - B + 3)) ** B <= pu <= lead
                pB = F(D(m - B), D(m))
                assert pB * T_exact(a, k) / (h0_exact(m) * lead) == U_closed(m, B, a, x)
                cnt += 1
            if a - 2 <= B:
                assert U_closed(m, B, a, a - 2) <= F(2 ** (m - 2 * B + a), 2 * comb(B, a - 2))
    print(f'  [2] Lemma P path bounds hold exactly in {cnt} cases; [3] closed form U(a,x) and branch-A bound exact')


# ------------------------------------------------------------------ [4]
def Hn(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -(p * log(p) + (1 - p) * log(1 - p))


def phi(al, xi, be):
    return (1 - al - 2 * (be - xi)) * L2 + (1 - be) * Hn((al - xi) / (1 - be)) - be * Hn(xi / be)


def lD(k):
    return lgamma(2 * k + 1) - k * L2 - lgamma(k + 1)


def logU(m, B, a, x):
    return (log(2 * m) + lD(m - B) - log((m + a - 1) * (m + a)) - math.log(comb(B, x)) - lD(a - x - 1)
            - (B - x) * L2 - lgamma(m - a - B + x + 2))


def check_stirling():
    worst = -1e9
    for (m, B) in ((60, 29), (205, 100), (410, 200), (1000, 489), (3000, 1400)):
        for a in range(3, m - B, max(1, m // 150)):
            for x in range(0, min(a - 2, B) + 1, max(1, B // 60)):
                if B - x > m - a - 1:
                    continue
                gap = logU(m, B, a, x) - m * phi(a / m, x / m, B / m) - log(B + 1)
                worst = max(worst, gap)
    assert worst <= 0.25
    print(f'  [4] log U - m phi - log(B+1) <= {worst:.3f} on sampled (m,B,a,x) (Lemma T claims <= 0.25)')


# ------------------------------------------------------------------ [5]
def Hd(p):
    return log((1 - p) / p)


def best_xi(al, be, margin, n=4001):
    xs = np.linspace(margin, min(al - margin, be - margin), n)
    p, q = (al - xs) / (1 - be), xs / be
    v = ((1 - al - 2 * (be - xs)) * L2 - (1 - be) * (p * np.log(p) + (1 - p) * np.log(1 - p))
         + be * (q * np.log(q) + (1 - q) * np.log(1 - q)))
    return float(xs[v.argmin()])


def psi(al, be):
    return (1 + al - 2 * be) * L2 - be * Hn(al / be)


def certify(be0, al_lo=0.1, cells=4000, m0=1000, margin=0.003):
    """gamma, L, branch counts.  On each alpha-cell: branch A (x = a-2) bound max of convex psi at the
    endpoints; branch B (x = floor(xi m)) bound by concavity of phi in alpha.  L bounds |d phi/d xi| on the
    rounding boxes for beta in [beta0, 1/2] and m >= m0."""
    edges = np.linspace(al_lo, 1 - be0, cells + 1)
    worst, L, used = -1e9, 0.0, {'A': 0, 'B': 0}
    for i in range(cells):
        a0, a1 = float(edges[i]), float(edges[i + 1])
        ubA = max(psi(a0 - 2 / m0, be0), psi(a1, be0)) if a1 < be0 - 1e-9 else 1e9
        xi = best_xi(a0, be0, margin)
        assert xi >= margin and xi <= a0 - margin and xi <= be0 and margin * m0 >= 2
        p0 = (a0 - xi) / (1 - be0)
        ubB = phi(a0, xi, be0) + max(0.0, -L2 + Hd(p0)) * (a1 - a0)
        if ubA <= ubB:
            used['A'] += 1
            worst = max(worst, ubA)
            continue
        used['B'] += 1
        worst = max(worst, ubB)
        qlo, qhi = (xi - 1 / m0) / 0.5, xi / be0
        plo = (a0 - xi) / (1 - be0)
        phi_ = min(1 - (xi - 1 / m0) / (1 - be0), (a1 - xi + 1 / m0) / 0.5)
        assert 0 < qlo < qhi < 1 and 0 < plo < phi_ < 1
        for p in (plo, phi_):
            for q in (qlo, qhi):
                L = max(L, abs(2 * L2 - Hd(p) - Hd(q)))
    return -worst, L, used


def rate_point(al, be, n=200001):
    xs = np.linspace(max(0.0, be - (1 - al)) + 1e-12, min(al, be) - 1e-12, n)
    p, q = (al - xs) / (1 - be), xs / be
    v = ((1 - al - 2 * (be - xs)) * L2 - (1 - be) * (p * np.log(p) + (1 - p) * np.log(1 - p))
         + be * (q * np.log(q) + (1 - q) * np.log(1 - q)))
    return float(v.min())


def check_certificate():
    print('  [5] certified interior-hook rate (nats per m) for every alpha in [0.1, 1-beta0], beta = B/m >= beta0:')
    for eta, cells in ((0.0, 4000), (0.01, 4000), (0.02, 4000), (0.0215, 4000), (0.0217, 20000)):
        g, L, used = certify(1 / (2 * (1 + eta)), cells=cells)
        assert g > 0
        print(f'      eta = {eta:<6} (m/B <= {2 * (1 + eta):.4f}): gamma = {g:.5f}, L = {L:.3f}, '
              f'cells A/B = {used["A"]}/{used["B"]}')
    print(f'      constant: sum over hooks a >= 0.1m <= (1+eps) e^(2.25+L) (B+1) m exp(-gamma m) for m >= 1000')
    lo, hi = 0.0, 0.03
    for _ in range(26):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if certify(1 / (2 * (1 + mid)))[0] > 0 else (lo, mid)
    print(f'      bisection (4000 cells): the grid certifies every eta <= {lo:.5f}  (m/B <= {2 * (1 + lo):.4f})')
    # upper bracket: at alpha = 0.370 the exact continuum min over xi is already >= 0 for eta = 0.0220
    for eta in (0.0220, 0.0221):
        v, al = max((rate_point(al, 1 / (2 * (1 + eta))), al) for al in np.linspace(0.365, 0.375, 101))
        print(f'      upper bracket (float): max_alpha min_xi phi at eta = {eta} is {v:+.6f} (alpha = {al:.4f})')
    print(f'      so the exact lifted interior-hook threshold eta_L lies in [{lo:.5f}, 0.0221] (m/B in [2.0434, 2.0442])')


# ------------------------------------------------------------------ [6]
def check_overlap():
    import HelfgottJointColumnEnergy as JC
    ss = JC.sigma_star()
    for eta in (0.01, 0.0217):
        be = 1 / (2 * (1 + eta))
        al = 0.1
        sig_t = (be - al) / (2 * (1 - al))
        rate = (1 - al) * (1 - JC.H2(sig_t))
        xs = np.linspace(1e-4, 0.1, 2000)
        zero = max((a for a in xs if psi(a, be) > 0), default=0.0)
        print(f'  [6] eta = {eta}: at a = 0.1m Cor N has sigma_t = {sig_t:.4f} > sigma* = {ss:.4f}, '
              f'term exponent {rate:+.4f} bits per m;  branch-A rate psi > 0 only for a/m < {zero:.4f}')
        assert sig_t > ss


# ------------------------------------------------------------------ [7]
def check_two_sided():
    worst = 0.0
    for (B, m) in ((50, 103), (100, 204)):
        lh0 = APR.log_h0(m)
        for a in range(3, m - B):
            dp = APR.hook_charge(a, m - a, B, eps=0.0) - lh0
            xs = [x for x in range(0, min(a - 2, B) + 1) if B - x <= m - a - 1]
            best = min(logU(m, B, a, x) for x in xs)
            assert best + 2 * B / (m - B) >= dp - 1e-9         # Lemma P upper bound is valid
            worst = max(worst, best - dp)
    assert worst <= 2 * log(B + 1)
    print(f'  [7] single-class bound exceeds the exact lifted DP by at most {worst:.2f} nats (O(log B); B <= 100)')


# ------------------------------------------------------------------ [8]
def check_cross_tilt(ms):
    import HelfgottJointColumnEnergy as JC
    print('  [8] cross-tilted Bessel |omega_nu((m))| / max_mu Q_{mu,nu}(deg <= s) for hooks nu, exact pins (floats);'
          ' "lift" = exact lifted charge:')
    for m in ms:
        parts, om, prd = JC.zonal_data(m)
        Om = np.array([[float(om[l][r]) for r in parts] for l in parts])
        pr = np.array([float(prd[r]) for r in parts])
        dims = np.array([float(JC.dim2(l)) for l in parts])
        idx = {p: i for i, p in enumerate(parts)}
        top = idx[(m,)]
        for B in range(4, m // 2, 2):
            s = B // 2
            if m - B - 1 <= s + 1:
                continue
            low = np.array([m - l[0] <= s for l in parts])
            K = (dims[low, None] * Om[low]).sum(0)
            row = []
            for a in range(s + 2, m - B):
                i = idx[(a,) + (1,) * (m - a)]
                Q = (Om * (pr * Om[i] * K)[None, :]).sum(1)
                j = int(np.argmax(Q))
                tilt = abs(Om[i, top]) / Q[j]
                lif = math.exp(APR.hook_charge(a, m - a, B, eps=0) - APR.log_h0(m))
                tag = 'col' if parts[j] == (1,) * m else f'hook{parts[j][0]}' if parts[j][1:] == (1,) * (m - parts[j][0]) \
                    else str(parts[j])
                row.append(f'a={a}: {tilt:.3g}[{tag}] vs lift {lif:.3g}')
            print(f'      m={m}, B={B} (interior a > s+1 = {s + 1}): ' + '; '.join(row))


# ------------------------------------------------------------------ [9]
def lse(v):
    v = [x for x in v if x > -1e300]
    mx = max(v)
    return mx + log(sum(math.exp(x - mx) for x in v))


def corN(m, B, t):
    import HelfgottJointColumnEnergy as JC
    n, s = m - t, (B - t) // 2
    lt = JC.log_pi_tail_float(n, s)
    lg = math.log(float(JC.transfer(m, t))) if t else 0.0
    return lg - (n - 1) * L2 - lt


def band(m, B):
    import HelfgottBalancedKreinEnergy as BK
    s, out = B // 2, []
    for b in range(B + 1, m // 2 + 1):
        n = m - 2 * b
        js = [j for j in range(0, s // 3 + 1) if m - 4 * j >= n]
        out.append(BK.logham_f(m, n) - max(BK.logQfam_f(m, n, j) for j in js))
    return lse(out) if out else -1e301


def totals(m, B):
    lh0 = APR.log_h0(m)
    hk = []
    for a in range(2, m - B):
        lif = APR.hook_charge(a, m - a, B, eps=0.0) - lh0
        cn = corN(m, B, a - 1) if a <= min(B // 2 + 1, 12) else float('inf')
        hk.append(min(lif, cn))
    return lse(hk) / L2, corN(m, B, 0) / L2, band(m, B) / L2


def check_finite(Bs):
    print('  [9] log2 charge / h0, exact pins (floats): hooks (min of lifted and Cor N) / column (Thm C) / band (Cor W)')
    for B in Bs:
        for m in range(2 * B + 1, 2 * B + 12, 2):
            h, c, b = totals(m, B)
            tot = lse([h * L2, c * L2, b * L2]) / L2
            bs = f'{b:+7.2f}' if b > -1e6 else '   none'
            print(f'      B={B}, m={m} (offset {m - 2 * B}): hooks {h:+7.2f}  column {c:+7.2f}  band {bs}'
                  f'  total {tot:+7.2f}')


if __name__ == '__main__':
    t0 = time.time()
    check_kerov()
    check_paths_and_closed_form()
    check_stirling()
    check_certificate()
    check_overlap()
    check_two_sided()
    check_cross_tilt((10, 12, 14) + ((16, 18) if BIG else ()))
    check_finite((50, 100) + ((200,) if BIG else ()))
    print(f'  done in {time.time() - t0:.0f} s')
