#!/usr/bin/env python3
"""Asymptotic range of the lifted-projector Hamiltonian certificate (Helfgott MO286057(b)).

Run:  python3 HelfgottAsymptoticProjectorRange.py          (about 1-2 minutes)
      python3 HelfgottAsymptoticProjectorRange.py --big    (adds B = 400, 800; several minutes)

Checks, in order:
 [1] Kerov's alpha=2 transition rule equals pi(lam) c_{lam,nu} / (m pi(nu)), exactly, m <= 7.
     Hence the lifted-projector charge |h| A_s m!/(m-s)! dim(2nu)/c equals
     A_s p_s |h_lam| dim(2 lam) / p_up_s(nu -> lam)   (p_s = D_{m-s}/D_m).
 [2] Column: exact rational minimum over all kernels equals (1+eps) h0 Cat(m-B)/2^(m-1),
     at m = 103, 104, 105 (B = 50) and a few small cases; s > B never helps.
 [3] Column ceiling: first offset r = m - 2B at which (1+eps) Cat(m-B) >= 2^(m-1), exact integers.
 [4] Fast hook / two-row dynamic programmes agree with the generic DP; offset r_max(B) for the
     dominant families (column, hooks, two-rows), floating point (diagnostic, not a certificate).
 [5] Continuum rate function of interior hooks versus eta = m/(2B) - 1.
 [6] Shared-edge ratios X_s: two-row >= one-row for s <= 3 at m = 16 (mixed targets cannot help).
"""
import math
import sys
import time
from fractions import Fraction as F
from math import comb, factorial, lgamma, log, prod

sys.path.insert(0, '.')
import Helfgott206GiantCross as G  # generic_coef, exact_coef, partitions, D, hook_dim, h_abs

import numpy as np

EPS = F(1, 16)


def D(k):
    return prod(range(1, 2 * k, 2))


def catalan(n):
    return comb(2 * n, n) // (n + 1)


# ------------------------------------------------------------------ [1] Kerov transition rule

def plancherel(lam):
    m, cj = sum(lam), G.conj(list(lam)) if lam else []
    H = 1
    for i in range(len(lam)):
        for j in range(lam[i]):
            a, l = lam[i] - j - 1, cj[j] - i - 1
            H *= (2 * a + l + 1) * (2 * a + l + 2)
    return F(2**m * factorial(m), H)


def kerov_up(nu, frac=F):
    nu = list(nu)
    r = len(nu)
    add, rem = [], []
    for i in range(r + 1):
        row = nu[i] if i < r else 0
        if i == 0 or nu[i - 1] > row:
            add.append((i, row))
    for i in range(r):
        if i == r - 1 or nu[i] > nu[i + 1]:
            rem.append((i, nu[i] - 1))
    xs = [2 * j - i for (i, j) in add]          # alpha-contents of addable cells
    ys = [2 * (j + 1) - (i + 1) for (i, j) in rem]  # outer corners of removable cells
    out = {}
    for k, (i, j) in enumerate(add):
        p = frac(1)
        for y in ys:
            p *= xs[k] - y
        for t, x in enumerate(xs):
            if t != k:
                p /= frac(xs[k] - x)
        new = nu[:]
        if i < r:
            new[i] += 1
        else:
            new.append(1)
        out[tuple(new)] = p
    return out


def check_kerov():
    n = 0
    for m in range(2, 8):
        for nu in G.partitions(m - 1):
            ku = kerov_up(nu)
            assert sum(ku.values()) == 1
            for lam, p in ku.items():
                assert p == plancherel(lam) * G.generic_coef(lam, nu) / m / plancherel(nu), (nu, lam)
                n += 1
    # dim(2 lam) = pi(lam) D_m  (spherical Plancherel = alpha=2 Jack-Plancherel)
    for m in range(1, 8):
        for lam in G.partitions(m):
            assert plancherel(lam) * D(m) == G.hook_dim(tuple(2 * v for v in lam))
    print(f'[1] Kerov alpha=2 up-rule = pi(lam)c/(m pi(nu)) in {n} cases (m<=7); dim(2lam)=pi(lam)D_m. OK')


# ------------------------------------------------------------------ [2] column, exact

def column_min_charge(m, B, eps=EPS):
    """Exact min over s (0..m-1) of the 206-checker column charge; returns (min, argmin s)."""
    h = G.h_abs((1, 1, m - 2), m)
    best = None
    for s in range(0, m - 1):
        nu = (1, 1, m - s - 2) if m - s >= 2 else (1, 0, 0)
        c = G.exact_coef((1, 1, m - 2), nu) if s else F(1)
        A = (1 + eps) * (1 if s <= B else F(D(m - B), D(m - s)))
        dim = G.hook_dim(tuple([2] * (m - s)))
        ch = h * A * F(factorial(m), factorial(m - s)) * dim / c
        if best is None or ch < best[0]:
            best = (ch, s)
    return best


def check_column():
    for (m, B) in [(8, 3), (10, 4), (12, 5), (103, 50), (104, 50), (105, 50)]:
        ch, s = column_min_charge(m, B)
        h0 = G.h_abs((m, 0, 0), m)
        closed = (1 + EPS) * h0 * catalan(m - B) / F(2**(m - 1))
        assert s == B and ch == closed, (m, B, s)
        print(f'[2] column m={m} B={B}: min charge at s=B equals (1+eps)h0 Cat(m-B)/2^(m-1) '
              f'= {float(ch):.4e}  (ratio to h0 {float(ch / h0):.4f})')


# ------------------------------------------------------------------ [3] column ceiling

def check_ceiling():
    print('[3] column ceiling: certificate (Hamiltonian target, any grouping) fails once '
          '(1+eps)Cat(m-B) >= 2^(m-1):')
    for B in [50, 100, 200, 400, 800, 1600, 10**4, 10**5]:
        r = 0
        while (1 + EPS) * catalan(B + r) < 2**(2 * B + r - 1):
            r += 1
        pred = math.log2(math.sqrt(math.pi) * (B + r)**1.5 / (1 + float(EPS))) - 1
        print(f'      B={B:>6}: first failing offset r = {r:3d}   '
              f'[log2(sqrt(pi)(m-B)^1.5/(1+eps)) - 1 = {pred:.2f}]')


# ------------------------------------------------------------------ [4] fast DPs

def lD(k):
    return sum(math.log(i) for i in range(1, 2 * k, 2))


def logT_hook(a, k):  # log |h_lam| dim(2 lam) for the hook (a, 1^k)
    m = a + k
    return ((a - 1) * log(2) + lgamma(a) + m * log(2) + lgamma(m + 1) - log(2 * a + k - 1)
            - log(2 * a + k) - lgamma(2 * a - 1) - lgamma(k + 2))


def logT_gen(lam):
    lam = list(lam)
    m, cj = sum(lam), G.conj(lam)
    s = m * log(2) + lgamma(m + 1)
    for i in range(len(lam)):
        for j in range(lam[i]):
            if i or j:
                s += log(abs(2 * j - i))
            a, l = lam[i] - j - 1, cj[j] - i - 1
            s -= log((2 * a + l + 1) * (2 * a + l + 2))
    return s


def mu_hook(A, K):
    A, K = np.asarray(A, float), np.asarray(K, float)
    arm = (2 * A + K - 1) / ((2 * A - 1) * (2 * A + K + 1))
    leg = 2 * (2 * A + K) / ((2 * A + K + 1) * (K + 2))
    one = K == 0
    arm = np.where(one, 1 / (2 * A + 1), arm)
    leg = np.where(one, 2 * A / (2 * A + 1), leg)
    col, L = A == 1, K + 1
    arm = np.where(col, L / (L + 2), arm)
    leg = np.where(col, 2 / (L + 2), leg)
    return arm, leg


def hook_charge(a, k, B, eps=1 / 16):
    """log of min over s<=B, nu of the lifted-projector charge for the hook (a,1^k)."""
    m = a + k
    lt, LDm = logT_hook(a, k), lD(m)
    W, Alo, best = np.array([0.0]), a, log(1 + eps) + lt
    for t in range(1, B + 1):
        n = m - t
        lo, hi = max(1, a - t, n - k), min(a, n)
        if lo > hi:
            break
        As = np.arange(lo, hi + 1)
        arm, leg = mu_hook(As, n - As)

        def get(Aa):
            idx = Aa - Alo
            ok = (idx >= 0) & (idx < len(W))
            out = np.full(len(Aa), -np.inf)
            out[ok] = W[idx[ok]]
            return out
        with np.errstate(divide='ignore'):
            W = np.logaddexp(np.log(arm) + get(As + 1), np.log(leg) + get(As))
        Alo = lo
        best = min(best, log(1 + eps) + lD(m - t) - LDm + lt - W.max())
    return best


def mu_two(A, b):
    A, b = np.asarray(A, float), np.asarray(b, float)
    d = 2 * A - 2 * b
    m0 = (d + 2) / ((d + 1) * (2 * A + 2))
    m1 = d / ((d + 1) * (2 * b + 1))
    one = b == 0
    return np.where(one, 1 / (2 * A + 1), m0), np.where(one, 2 * A / (2 * A + 1), m1)


def tworow_charge(a, b, B, eps=1 / 16):
    m = a + b
    lt, LDm = logT_gen((a, b)), lD(m)
    W, blo, best = np.array([0.0]), b, log(1 + eps) + lt
    for t in range(1, B + 1):
        n = m - t
        lo, hi = max(0, b - t, n - a), min(b, n // 2)
        if lo > hi:
            break
        bs = np.arange(lo, hi + 1)
        m0, m1 = mu_two(n - bs, bs)

        def get(ba):
            idx = ba - blo
            ok = (idx >= 0) & (idx < len(W))
            out = np.full(len(ba), -np.inf)
            out[ok] = W[idx[ok]]
            return out
        with np.errstate(divide='ignore'):
            W = np.logaddexp(np.log(m0) + get(bs),
                             np.where(m1 > 0, np.log(np.maximum(m1, 1e-300)) + get(bs + 1), -np.inf))
        blo = lo
        best = min(best, log(1 + eps) + lD(m - t) - LDm + lt - W.max())
    return best


def generic_best(lam_xyz, B, eps=1 / 16):
    """Reference: the 206 checker's float search restricted to s <= B (s > B is dominated)."""
    m = sum(lam_xyz)
    lh = math.log(float(G.h_abs(lam_xyz, m)))
    LCl, LPl = G.lcn(lam_xyz)
    best = None
    for nu, w in G.chain_weights(lam_xyz, lambda st: True).items():
        s = m - sum(nu)
        if w <= 0 or s > B:
            continue
        LCn, LPn = G.lcn(nu)
        lco = math.log(w) + LCl - LCn + LPl - LPn - s * math.log(2)
        v = lh + math.log(1 + eps) + lgamma(m + 1) - lgamma(m - s + 1) + G.ldim(nu) - lco
        best = v if best is None else min(best, v)
    return best


def log_h0(m):
    return lgamma(m) + (m - 1) * log(2) - lD(m)


def family_ratio(B, r):
    m = 2 * B + r
    hs = [hook_charge(a, m - a, B) for a in range(1, m - B)]  # a = 1 is the column
    ts = [tworow_charge(m - b, b, B) for b in range(B + 1, m // 2 + 1)]
    return sum(math.exp(v - log_h0(m)) for v in hs + ts)


def check_families(Bs):
    for (a, k, B) in [(39, 64, 50), (1, 102, 50), (40, 64, 50)]:
        x = hook_charge(a, k, B)
        y = generic_best((a, 1, k - 1) if a > 1 else (1, 1, k - 1), B)
        assert abs(x - y) < 1e-8, (a, k, x, y)
    for (a, b, B) in [(52, 51, 50), (53, 51, 50)]:
        assert abs(tworow_charge(a, b, B) - generic_best((a, b, 0), B)) < 1e-8
    print('[4] fast hook / two-row DPs agree with the generic chain search (1e-8). Offsets:')
    for B in Bs:
        r = 0
        while family_ratio(B, r) < 1:
            r += 1
        print(f'      B={B:>4}: column+hooks+two-rows (per-shape sum) < h0 for m-2B <= {r - 1}')


# ------------------------------------------------------------------ [5] continuum hook rate

def check_continuum():
    def H(p):
        p = np.clip(p, 1e-300, 1 - 1e-16)
        return -(p * np.log(p) + (1 - p) * np.log(1 - p))

    def rate(be):
        best = -9.0
        for al in np.linspace(0.02, 1 - be - 1e-3, 500):
            xs = np.linspace(max(0, be - (1 - al)), min(al, be), 3000)
            y = be - xs
            v = ((1 - al - 2 * y) * np.log(2) + (1 - be) * H((al - xs) / (1 - be))
                 - be * H(xs / be)).min()
            if v > best:
                best, arg = v, al
        return best, arg
    print('[5] interior-hook exponent per m (alpha bounded away from 0; alpha -> 0 is the column, rate eta ln2/(1+eta)):')
    for eta in (0.0, 0.01, 0.02, 0.022, 0.03, 0.05):
        v, a = rate(1 / (2 * (1 + eta)))
        print(f'      eta={eta:5.3f}: {v:+.4f} at a/m={a:.3f}')


# ------------------------------------------------------------------ [6] shared-edge ratios

def Pcont(l):
    return prod(2 * j - i for i, row in enumerate(l) for j in range(row) if i or j)


def Xs(l, s):
    m, tot = sum(l), F(0)
    for nu in G.partitions(m - s):
        if Pcont(nu):
            c = G.generic_coef(l, nu)
            if c:
                tot += c * Pcont(nu)
    return tot / Pcont(l)


def check_mixed():
    m = 16
    for s in (1, 2, 3):
        row = Xs((m,), s)
        for l in [(8, 8), (9, 7), (10, 6)]:
            assert Xs(l, s) >= row > 0
        assert (Xs((1,) * m, s) > 0) == (s % 2 == 0)
    print('[6] X_s(two-row) >= X_s(row) > 0 for s<=3 at m=16; column alternates sign. OK')


if __name__ == '__main__':
    t = time.time()
    check_kerov()
    check_column()
    check_ceiling()
    check_families([50, 100, 200] + ([400, 800] if '--big' in sys.argv else []))
    check_continuum()
    check_mixed()
    print(f'done in {time.time() - t:.0f}s')
