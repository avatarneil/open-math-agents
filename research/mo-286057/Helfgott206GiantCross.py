#!/usr/bin/env python3
"""Lifted-projector certificate for independent matching images at N = 206 (and 208, 210).

Run:  python3 Helfgott206GiantCross.py            (N=206, eps=1/16 and eps=0; about 11 min)
      python3 Helfgott206GiantCross.py --m 104    (N=208)
      python3 Helfgott206GiantCross.py --quick    (small-order validations only, ~20 s)

Claim checked.  Let f, g be the matching-image densities (relative to uniform on perfect
matchings of [2m]) of two independent laws whose s-pin probabilities, s <= B = 50, lie in
[(1-eps) p_s, (1+eps) p_s].  Then
    Pr(Hamiltonian overlay) >= h_0 - (low-degree charge) - (high-degree charge) > 0,
so a component of width m >= 93 (> 0.9 N) occurs with positive probability.

Kernel family.  For s common pins and a residual constituent nu |- m-s,
    K_{s,nu}(x,y) = sum_{Q: s-pin, Q in x and y} P_nu(x-Q, y-Q)
(P_nu = residual isotypic projector).  K is PSD, its raw eigenvalue on lambda is
D_{m-s} c_{lambda,nu}/s!, where c is the coefficient of J_nu in d^s/dp_1^s J_lambda (Jack,
alpha=2), and E_{f x f} K <= A_s binom(m,s) p_s dim(2nu), A_s = (1+eps) for s <= B and
(1+eps) D_{m-B}/D_{m-s} for s > B.  Hence ||f_lambda||^2 <= A_s m!/(m-s)! dim(2nu)/c.
Per kernel, Cauchy-Schwarz charges max over its group of |h_lambda| * bound.
Low degree (1 <= m - lambda_1 <= B): common-s-pin kernel F_s with variance eps^2.

Every inequality used for the final verdict is checked in exact rational arithmetic; floating
point is used only to choose kernels.
"""
import math
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod

# ---------------------------------------------------------------- generic Jack (alpha=2) tools

def conj(l):
    return [sum(1 for v in l if v > j) for j in range(l[0])] if l else []


def b_cell(l, cj, i, j):
    a = l[i] - j - 1
    g = cj[j] - i - 1
    return F(2 * a + g + 1, 2 * a + g + 2)


def c_and_norm(l):
    """c_l = prod(2a+l+1) and <P_l,P_l> = prod (2a+l+2)/(2a+l+1)."""
    cj = conj(l)
    c, n = 1, F(1)
    for i in range(len(l)):
        for j in range(l[i]):
            a, g = l[i] - j - 1, cj[j] - i - 1
            c *= 2 * a + g + 1
            n *= F(2 * a + g + 2, 2 * a + g + 1)
    return c, n


def generic_coef(lam, nu):
    """Exact coefficient of J_nu in d^s/dp1^s J_lam (column Pieri rule), any shapes."""
    lam, nu = tuple(lam), tuple(nu)
    if len(nu) > len(lam) or any(nu[i] > lam[i] for i in range(len(nu))):
        return F(0)

    def ok(mu):
        return len(nu) <= len(mu) and all(nu[i] <= mu[i] for i in range(len(nu)))

    @lru_cache(None)
    def psi_sum(mu):
        if mu == nu:
            return F(1)
        tot, cjm = F(0), conj(mu)
        for i in range(len(mu)):
            if i == len(mu) - 1 or mu[i] > mu[i + 1]:
                sm = list(mu)
                sm[i] -= 1
                sm = tuple(v for v in sm if v)
                if not ok(sm):
                    continue
                col, cjs = mu[i] - 1, conj(sm)
                w = F(1)
                for r in range(i):
                    w *= b_cell(mu, cjm, r, col) / b_cell(sm, cjs, r, col)
                tot += psi_sum(sm) * w
        return tot

    s = sum(lam) - sum(nu)
    cl, nl = c_and_norm(lam)
    cn, nn = c_and_norm(nu)
    return F(cl, cn) * psi_sum(lam) * nl / nn / 2**s


def hook_dim(sh):
    if not sh:
        return 1
    n, cj = sum(sh), conj(sh)
    return factorial(n) // prod(sh[i] - j + cj[j] - i - 1 for i in range(len(sh)) for j in range(sh[i]))


def D(k):
    return prod(range(1, 2 * k, 2))


def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r

# ---------------------------------------------------------------- shapes (x, y, 1^z)

def shape(x, y, z):
    if x == 0:
        return ()
    t = [x] + ([y] if y > 0 else [])
    return tuple(t + [1] * z)


def removals(x, y, z, one, frac):
    """Remove one box; return (smaller state, Pieri weight for adding it back)."""
    bb = (lambda a, l: frac(2 * a + l + 1, 2 * a + l + 2))
    L = 2 + z if y > 0 else 1
    if (x > y and x > 1) or (x == 1 and y == 0 and z == 0):
        yield ((x - 1, y, z) if x > 1 else (0, 0, 0)), one
    if y > 0 and (y > 1 or z == 0):
        c = y - 1
        hmu, hsm = (2, 1) if c > 0 else (L, L - 1)
        yield (x, y - 1, z), bb(x - 1 - c, hmu - 1) / bb(x - 1 - c, hsm - 1)
    if z > 0:
        w = bb(x - 1, L - 1) / bb(x - 1, L - 2) * bb(y - 1, L - 2) / bb(y - 1, L - 3)
        if L - 2 >= 2:
            w *= bb(0, L - 3) / bb(0, 0)
        yield (x, y, z - 1), w


def chain_weights(lam, keep, exact=False):
    one = F(1) if exact else 1.0
    frac = F if exact else (lambda a, b: a / b)
    W, frontier = {lam: one}, {lam: one}
    while frontier:
        nxt = {}
        for st, w in frontier.items():
            for sm, p in removals(*st, one, frac):
                if keep(sm):
                    nxt[sm] = nxt.get(sm, 0) + w * p
        for k, v in nxt.items():
            W[k] = W.get(k, 0) + v
        frontier = nxt
    return W


def contains(big, small):
    return small == (0, 0, 0) or (big[0] >= small[0] and big[1] >= small[1] and big[2] >= small[2])


def exact_coef(lam, nu):
    W = chain_weights(lam, lambda st: contains(st, nu), exact=True)
    L, N = shape(*lam), shape(*nu)
    cl, nl = c_and_norm(L)
    cn, nn = c_and_norm(N)
    s = sum(L) - sum(N)
    return F(cl, cn) * W.get(nu, F(0)) * nl / nn / 2**s


def h_abs(lam, m):
    return F(abs(prod(2 * j - i for i, row in enumerate(shape(*lam)) for j in range(row) if i or j)), D(m))

# ---------------------------------------------------------------- float helpers for the search

def log_c_norm(sh):
    cj = conj(sh) if sh else []
    lc = ln = 0.0
    for i in range(len(sh)):
        for j in range(sh[i]):
            a, g = sh[i] - j - 1, cj[j] - i - 1
            lc += math.log(2 * a + g + 1)
            ln += math.log((2 * a + g + 2) / (2 * a + g + 1))
    return lc, ln


def log_hook_dim(sh):
    if not sh:
        return 0.0
    n, cj = sum(sh), conj(sh)
    return math.lgamma(n + 1) - sum(math.log(sh[i] - j + cj[j] - i - 1)
                                    for i in range(len(sh)) for j in range(sh[i]))


@lru_cache(None)
def lcn(st):
    return log_c_norm(shape(*st))


@lru_cache(None)
def ldim(st):
    return log_hook_dim(tuple(2 * v for v in shape(*st)))


def lD(k):
    return sum(math.log(i) for i in range(1, 2 * k, 2))

# ---------------------------------------------------------------- small-order validation

def validate_small():
    sys.path.insert(0, '.')
    from MatchingAssociationBounds import zonal_spherical, zee
    t = time.time()
    M = 6
    Z = {k: zonal_spherical(k) for k in range(1, M + 1)}
    parts, om = Z[M]
    size = {r: F(factorial(M) * 2**M, zee(r) * 2**len(r)) for r in parts}
    n_checked = 0
    for s in range(0, M):
        pp, oo = Z[M - s]
        for nu in pp:
            dim = hook_dim(tuple(2 * v for v in nu))
            for lam in parts:
                ex = F(0)
                for r in parts:
                    if r.count(1) < s:
                        continue
                    rr = list(r)
                    for _ in range(s):
                        rr.remove(1)
                    ex += size[r] * comb(r.count(1), s) * dim * oo[nu][tuple(rr)] * om[lam][r]
                pred = D(M - s) * generic_coef(lam, nu) / factorial(s)
                assert ex == pred, (s, nu, lam)
                assert ex >= 0
                n_checked += 1
    # fast (x,y,1^z) recursion against the generic one
    for lam in [(5, 3, 4), (4, 1, 6), (6, 2, 0), (3, 3, 2), (2, 2, 5), (1, 1, 7), (7, 1, 0)]:
        W = chain_weights(lam, lambda st: True, exact=True)
        for nu in W:
            assert exact_coef(lam, nu) == generic_coef(shape(*lam), shape(*nu)), (lam, nu)
    print(f'[small] lifted-projector eigenvalue D_(m-s) c/s! = brute-force zonal sum: '
          f'{n_checked} cases at m=6, all >= 0; fast recursion = generic Pieri. ({time.time()-t:.0f}s)')

# ---------------------------------------------------------------- the certificate

def certificate(m, B=50, eps=F(1, 16)):
    t0 = time.time()
    cap = 1 + eps
    high, low = [], []
    for a in range(1, m + 1):
        for b in range(0, min(a, m - a) + 1):
            k = m - a - b
            if b == 0 and (k > 0 or a < m):
                continue
            if (a, b, k) == (m, 0, 0):
                continue
            (low if m - a <= B else high).append((a, b, k))
    # 1. float search for kernels
    choice = {}
    for lam in high:
        lh = math.log(float(h_abs(lam, m)))
        LCl, LPl = lcn(lam)
        W = chain_weights(lam, lambda st: True)
        best = None
        for nu, w in W.items():
            if w <= 0:
                continue
            s = m - sum(nu)
            LCn, LPn = lcn(nu)
            lco = math.log(w) + LCl - LCn + LPl - LPn - s * math.log(2)
            lA = math.log(float(cap)) + (0.0 if s <= B else lD(m - B) - lD(m - s))
            v = lh + lA + math.lgamma(m + 1) - math.lgamma(m - s + 1) + ldim(nu) - lco
            if best is None or v < best[0]:
                best = (v, nu)
        choice[lam] = best[1]
    t1 = time.time()
    # 2. exact verification of every chosen high-degree certificate
    groups = {}
    for lam, nu in choice.items():
        s = m - sum(nu)
        A = cap * (1 if s <= B else F(D(m - B), D(m - s)))
        c = exact_coef(lam, nu)
        assert c > 0
        charge = h_abs(lam, m) * A * F(factorial(m), factorial(m - s)) * hook_dim(tuple(2 * v for v in shape(*nu))) / c
        groups[(s, nu)] = max(groups.get((s, nu), F(0)), charge)
    high_charge = sum(groups.values())
    # 3. low degree: F_s with variance eps^2, theta_s = c_{lam,(m-s)} (m-s)!/m!
    low_charge = F(0)
    if eps:
        lowgroups = {}
        for lam in low:
            best = None
            for s in range(m - lam[0], B + 1):
                c = exact_coef(lam, (m - s, 0, 0))
                if c == 0:
                    continue
                theta = c * F(factorial(m - s), factorial(m))
                ch = h_abs(lam, m) * eps * eps / theta
                if best is None or ch < best[0]:
                    best = (ch, s)
            lowgroups[best[1]] = max(lowgroups.get(best[1], F(0)), best[0])
        low_charge = sum(lowgroups.values())
    h0 = h_abs((m, 0, 0), m)
    lower = h0 - high_charge - low_charge
    worst = sorted(((groups[(m - sum(nu), nu)], lam) for lam, nu in choice.items()), reverse=True)[:3]
    print(f'N={2*m} eps={eps}: h0={float(h0):.6f}  high charge={float(high_charge):.6g} '
          f'({len(groups)} kernels, {len(high)} shapes)  low charge={float(low_charge):.3g}  '
          f'=> Pr(Hamiltonian) >= {float(lower):.6f}   [search {t1-t0:.0f}s, exact {time.time()-t1:.0f}s]')
    print('   largest kernel charges:', [(f'{float(v):.2e}', l) for v, l in worst])
    assert lower > 0
    return lower


if __name__ == '__main__':
    args = sys.argv[1:]
    validate_small()
    if '--quick' in args:
        sys.exit(0)
    m = int(args[args.index('--m') + 1]) if '--m' in args else 103
    certificate(m, eps=F(1, 16))
    if '--m' not in args:
        certificate(m, eps=F(0))
