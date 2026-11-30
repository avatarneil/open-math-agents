#!/usr/bin/env python3
"""Labelled-cut energies of the two-row band and the column (Helfgott MO286057(b)).

Run:  python3 HelfgottLabelledCutEnergies.py           (about 2 minutes; needs numpy + scipy)
      python3 HelfgottLabelledCutEnergies.py --big     (adds m = 36, 40; ~10 more minutes)
      python3 HelfgottLabelledCutEnergies.py --vertex  (adds the m = 6 extreme-law test, ~70 s)

Checks, in order:
 [1] Cut transform, brute force (m = 4, 5; cuts of 2 and 4 labels), exact rationals:
       Pr(X u Y Hamiltonian) = sum_i h_i a_i(T0) b_i(T0) / n_i  for an H_T0-invariant law X, any law Y;
       <f_i, g_i> = dim_i E_T[a_i(T) b_i(T)] / n_i               (polarised labelled-cut transform),
     where a_i(T) = E_f P_i(Z_T), P_i = monic orthogonal polynomials of the crossing count Z_T.
 [2] Zonal functions: the two-row zonals omega_i(rho) obtained from the integer counts
     N_j(rho) = [t^j] prod_k (1 + t^{rho_k}) through N_j = sum_{i<=j} beta_ji omega_i equal the
     brute-force Jack zonal functions of MatchingAssociationBounds.py (m = 4, 6, 8), and the column
     zonal is (-1/2)^{m - len(rho)} (m = 5, 6, 7).
 [3] Single-cut and barycentric moment LPs versus the lifted ratio (floating diagnostic, m = 16, B = 4).
 [4] Overlap-profile LP certificates (two-row PSD constraints + column PSD, eps = 1/16):
     exact rational upper bounds U on  sum_{i>B} |h_i| ||f_i||^2 / h0  (band),  |h_col| ||f_col||^2 / h0
     (column) and their joint group, for every B with 2m/9 <= B <= m/2 - 1. Each U is the maximum over
     ALL overlap profiles of an explicit rational combination of exact zonals; floating point only
     proposes the multipliers. Lifted-projector values are printed for comparison.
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

BIG = '--big' in sys.argv
VERTEX = '--vertex' in sys.argv
EPS = F(1, 16)


# ------------------------------------------------------------------ core
def D(k):
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


def pi_law(m, j):
    """Law of the crossing count z of a uniform matching across a labelled cut |T| = 2j."""
    out = {}
    for z in range(0, min(2 * j, 2 * m - 2 * j) + 1):
        if (2 * j - z) % 2:
            continue
        cnt = comb(2 * j, z) * comb(2 * m - 2 * j, z) * factorial(z) * D((2 * j - z) // 2) * D((2 * m - 2 * j - z) // 2)
        out[z] = F(cnt, D(m))
    assert sum(out.values()) == 1
    return out


def ortho(m, j):
    """Monic orthogonal polynomials P_0..P_top in z for pi_law(m, j); returns zs, weights, P, norms."""
    pi = pi_law(m, j)
    zs = sorted(pi)
    w = [pi[z] for z in zs]
    P, n = [], []
    for i in range(len(zs)):
        v = [F(z) ** i for z in zs]
        for k in range(i):
            c = sum(wi * a * b for wi, a, b in zip(w, v, P[k])) / n[k]
            v = [a - c * b for a, b in zip(v, P[k])]
        P.append(v)
        n.append(sum(wi * a * a for wi, a in zip(w, v)))
    return zs, w, P, n


def dim2(m, i):
    return comb(2 * m, 2 * i) - (comb(2 * m, 2 * i - 1) if i else 0)


def h_two(m, i):
    """Hamiltonian eigenvalue on 2(m-i, i): prod over cells != (0,0) of (2c - r), over D_m."""
    p = 1
    for c in range(1, m - i):
        p *= 2 * c
    for c in range(i):
        p *= 2 * c - 1
    return F(p, D(m))


def partitions(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


def Nvec(rho, m):
    c = [0] * (m + 1)
    c[0] = 1
    for r in rho:
        for t in range(m, r - 1, -1):
            c[t] += c[t - r]
    return c[: m // 2 + 1]


def beta(m):
    """beta[j][i] >= 0 with N_j = sum_{i <= min(j, m-j)} beta[j][i] omega_i."""
    h = m // 2
    out = []
    for j in range(h + 1):
        zs, w, P, n = ortho(m, j)
        row = [comb(2 * m, 2 * j) * w[0] ** 2 * P[i][0] ** 2 / n[i] for i in range(len(zs))]
        out.append(row + [F(0)] * (h + 1 - len(row)))
    return out


def classsize(rho, m):
    z = 1
    for k, c in Counter(rho).items():
        z *= k ** c * factorial(c)
    return F(factorial(m) * 2 ** m, z * 2 ** len(rho))


_DATA = {}


def data(m):
    """Exact two-row zonals omega_i(rho) (i = 0..m/2), column zonal, for every overlap profile rho."""
    if m in _DATA:
        return _DATA[m]
    bt = beta(m)
    h = m // 2
    profs = list(partitions(m))
    Om = []
    for rho in profs:
        N = Nvec(rho, m)
        om = []
        for j in range(h + 1):
            om.append((F(N[j]) - sum(bt[j][i] * om[i] for i in range(j))) / bt[j][j])
        Om.append(om)
    col = [F(-1, 2) ** (m - len(r)) for r in profs]
    Omf = np.array([[float(x) for x in row] for row in Om])
    colf = np.array([float(x) for x in col])
    _DATA[m] = (profs, Om, col, Omf, colf)
    return _DATA[m]


# ------------------------------------------------------------------ [1] brute force
def matchings(lab):
    if not lab:
        yield ()
        return
    a = lab[0]
    for k in range(1, len(lab)):
        rest = lab[1:k] + lab[k + 1:]
        for r in matchings(rest):
            yield ((a, lab[k]),) + r


def is_ham(x, y, N):
    px, py = {}, {}
    for a, b in x:
        px[a], px[b] = b, a
    for a, b in y:
        py[a], py[b] = b, a
    seen, v, side = {0}, 0, 0
    while True:
        v = px[v] if side == 0 else py[v]
        side ^= 1
        if v == 0 and side == 0:
            break
        seen.add(v)
    return len(seen) == N


def zcount(x, T):
    return sum((a in T) != (b in T) for a, b in x)


def check_brute():
    random.seed(1)
    for m, j in [(4, 2), (5, 2), (4, 1), (5, 1)]:
        N = 2 * m
        M = list(matchings(list(range(N))))
        Dm = len(M)
        zs, w, P, n = ortho(m, j)
        zi = {z: k for k, z in enumerate(zs)}
        T0 = set(range(2 * j))
        p = [F(random.randint(1, 9)) for _ in zs]
        s = sum(p)
        p = [q / s for q in p]
        g = [F(random.randint(0, 9)) for _ in M]
        s = sum(g)
        g = [q * Dm / s for q in g]
        fx = [p[zi[zcount(x, T0)]] / w[zi[zcount(x, T0)]] for x in M]
        pr = sum(fx[a] * g[b] for a in range(Dm) for b in range(Dm) if is_ham(M[a], M[b], N)) / Dm ** 2
        a = [sum(p[k] * P[i][k] for k in range(len(zs))) for i in range(len(zs))]
        zT = {}

        def Z(t, T, key):
            if (t, key) not in zT:
                zT[(t, key)] = zi[zcount(M[t], T)]
            return zT[(t, key)]

        b0 = [sum(g[t] * P[i][Z(t, T0, -1)] for t in range(Dm)) / Dm for i in range(len(zs))]
        pred = sum(h_two(m, i) * a[i] * b0[i] / n[i] for i in range(len(zs)))
        assert pr == pred, (m, j)
        Ts = list(itertools.combinations(range(N), 2 * j))
        for i in range(len(zs)):
            tot = F(0)
            for key, T in enumerate(Ts):
                T = set(T)
                aT = sum(fx[t] * P[i][Z(t, T, key)] for t in range(Dm)) / Dm
                bT = sum(g[t] * P[i][Z(t, T, key)] for t in range(Dm)) / Dm
                tot += aT * bT
            assert a[i] * b0[i] / n[i] == dim2(m, i) * tot / len(Ts) / n[i], (m, j, i)
        print(f'  m={m}, |T|={2*j}: Hamiltonian identity and polarised cut transform hold exactly '
              f'(Pr = {float(pr):.6f})')


# ------------------------------------------------------------------ [2] zonal checks
def check_zonals():
    import MatchingAssociationBounds as MAB
    for m in (4, 6, 8):
        parts, om = MAB.zonal_spherical(m)
        profs, Om, col, _, _ = data(m)
        for k, rho in enumerate(profs):
            for i in range(m // 2 + 1):
                lam = (m - i, i) if i else (m,)
                assert om[lam][rho] == Om[k][i], (m, rho, i)
            assert om[(1,) * m][rho] == col[k]
        print(f'  m={m}: N-basis two-row zonals and column zonal equal Jack zonals on all {len(profs)} profiles')
    for m in (5, 7):
        parts, om = MAB.zonal_spherical(m)
        assert all(om[(1,) * m][rho] == F(-1, 2) ** (m - len(rho)) for rho in parts)
        print(f'  m={m}: column zonal = (-1/2)^(m - #cycles)')
    for m in (8, 12):
        bt = beta(m)
        assert all(x >= 0 for row in bt for x in row)
    print('  beta_ji >= 0 (m = 8, 12): excess common closed 2j-sets dominate beta_jj ||f_j||^2/dim_j')
    # near-column hooks: (-2)^(m - #cycles) * omega_(a,1^(m-a)) lies in span{N_{j,c}: j <= m/2, c <= a}
    for m in (9, 10):
        parts, om = MAB.zonal_spherical(m)
        for a in (2, 3):
            lam = (a,) + (1,) * (m - a)
            rows = []
            for rho in parts:
                N = [[0] * (a + 1) for _ in range(m + 1)]
                N[0][0] = 1
                for r in rho:
                    for j in range(m, r - 1, -1):
                        for c in range(a, 0, -1):
                            N[j][c] += N[j - r][c - 1]
                rows.append([F(N[j][c]) for j in range(m // 2 + 1) for c in range(a + 1)]
                            + [om[lam][rho] * (-2) ** (m - len(rho))])
            assert exact_rank([r[:-1] for r in rows]) == exact_rank(rows), (m, a)
            print(f'  m={m}: (-2)^(m-#cyc) omega_({a},1^{m-a}) is an exact combination of the counts N_(j,c), c <= {a}')


def exact_rank(rows):
    M = [r[:] for r in rows]
    rk, ncol = 0, len(M[0])
    for c in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


# ------------------------------------------------------------------ lifted comparison
def lifted_ratio(m, B, i):
    from HelfgottAsymptoticProjectorRange import kerov_up
    lam = (m - i, i) if i else (m,)
    pB = F(D(m - B), D(m))
    best = None
    for b in range(0, (m - B) // 2 + 1):
        nu = (m - B - b, b) if b else (m - B,)
        if nu[0] > lam[0] or (len(nu) > 1 and nu[1] > i):
            continue
        dist = {nu: F(1)}
        for _ in range(B):
            nd = {}
            for sh, pr in dist.items():
                for nsh, q in kerov_up(sh).items():
                    if len(nsh) <= 2 and nsh[0] <= lam[0] and (len(nsh) < 2 or nsh[1] <= i):
                        nd[nsh] = nd.get(nsh, 0) + pr * q
            dist = nd
        pu = dist.get(lam, 0)
        if pu > 0:
            r = pB / pu
            best = r if best is None or r < best else best
    return best


# ------------------------------------------------------------------ [3] single-cut diagnostics
def check_single_cut(m=16, B=4):
    zs, w, P, n = ortho(m, m // 2)
    Pf = np.array([[float(v) for v in row] for row in P])
    sc = np.abs(Pf).max(axis=1, keepdims=True)
    Pn = Pf / sc
    nf = np.array([float(x) for x in n])
    rhs = np.zeros(B + 1)
    rhs[0] = 1
    V = []
    for S in itertools.combinations(range(len(zs)), B + 1):
        try:
            p = np.linalg.solve(Pn[: B + 1][:, S], rhs)
        except np.linalg.LinAlgError:
            continue
        if (p >= -1e-12).all():
            v = np.zeros(len(zs))
            v[list(S)] = np.clip(p, 0, None)
            V.append(v)
    V = np.array(V)
    profs, Om, col, Omf, colf = data(m)
    print(f'  m={m}, B={B}: log2 of ||f_i||^2/dim_i bounds (two-row shape (m-i,i))')
    print('     i   single cut   barycentric   lifted   overlap LP')
    for i in range(B + 1, len(zs)):
        Aeq = Pn[: B + 1]
        r1 = max(-linprog(-s * Pf[i] / np.abs(Pf[i]).max(), A_eq=Aeq, b_eq=rhs / sc[0, 0] * sc[0, 0],
                          bounds=[(0, None)] * len(zs), method='highs').fun * np.abs(Pf[i]).max() for s in (1, -1))
        single = r1 ** 2 / nf[i]
        coef = (V @ Pf[i]) ** 2 / nf[i]
        rb = linprog(-coef, A_eq=V.T, b_eq=np.array([float(x) for x in w]), bounds=[(0, None)] * len(V), method='highs')
        bary = -rb.fun
        lif = float(lifted_ratio(m, B, i))
        rows = Omf[:, 1:].T
        rd = linprog(-Omf[:, i], A_ub=-rows[B:], b_ub=np.zeros(rows.shape[0] - B),
                     A_eq=np.vstack([np.ones(len(profs)), rows[:B]]), b_eq=[1] + [0] * B,
                     bounds=[(0, None)] * len(profs), method='highs')
        print(f'    {i:2d}   {math.log2(single):9.2f}   {math.log2(bary):11.2f}   {math.log2(lif):6.2f}   {math.log2(-rd.fun):9.2f}')


# ------------------------------------------------------------------ [4] certificates
_TH = {}


def theta(m, B):
    """theta[k] = eigenvalue of the normalised B-pin kernel on (m-k, k) (removal chain reaches (m-B))."""
    if (m, B) in _TH:
        return _TH[(m, B)]
    from HelfgottAsymptoticProjectorRange import kerov_up, plancherel
    nu = (m - B,)
    dist = {nu: F(1)}
    for _ in range(B):
        nd = {}
        for sh, p in dist.items():
            for s2, q in kerov_up(sh).items():
                if len(s2) <= 2:
                    nd[s2] = nd.get(s2, 0) + p * q
        dist = nd
    out = {}
    for k in range(B + 1):
        lam = (m - k, k) if k else (m,)
        out[k] = plancherel(nu) * dist.get(lam, F(0)) / plancherel(lam)
    assert out[0] == 1
    _TH[(m, B)] = out
    return out


def certify(m, B, eps, band=True, column=False):
    """Exact U >= sum_{i>B} c_i ||f_i||^2/dim_i + c_col ||f_col||^2/Cat(m) for every law f whose pins
    through B have relative error <= eps, where c_i = |h_i| dim_i / h0, c_col = |h_col| Cat(m) / h0.
    Returns (float LP value, exact Fraction U)."""
    profs, Om, col, Omf, colf = data(m)
    h = m // 2
    h0 = h_two(m, 0)
    th = theta(m, B)
    c = {i: (abs(h_two(m, i)) * dim2(m, i) / h0 if band else F(0)) for i in range(B + 1, h + 1)}
    ccol = F(comb(2 * m, m), (m + 1) * 2 ** (m - 1)) if column else F(0)
    n = len(profs)
    sc = {k: (float(c[k]) if k > B and c[k] > 0 else float(dim2(m, k)) ** 0.5) for k in range(1, h + 1)}
    scol = float(ccol) if ccol > 0 else 1.0
    rows = [Omf[:, k] * sc[k] for k in range(1, h + 1)] + [colf * scol]
    kinds = list(range(1, h + 1)) + ['col']
    # pin error: ||f_k||^2/dim_k <= eps^2/(theta_k dim_k) for 1 <= k <= B (implied by the B-pin kernel
    # inequality sum_k theta_k ||f_k||^2 <= eps^2); rows scaled by sqrt(dim_k) for conditioning
    cap = {k: eps ** 2 / (th[k] * dim2(m, k)) for k in range(1, B + 1)}
    up = [Omf[:, k] * sc[k] for k in range(1, B + 1)]
    Aub = np.vstack([-np.array(rows), np.array(up)])
    bub = np.append(np.zeros(len(rows)), [float(cap[k]) * sc[k] for k in range(1, B + 1)])
    obj = sum(float(c[k]) * Omf[:, k] for k in range(B + 1, h + 1)) + float(ccol) * colf
    r = linprog(-obj, A_ub=Aub, b_ub=bub, A_eq=np.ones((1, n)), b_eq=[1.0], bounds=[(0, None)] * n, method='highs')
    assert r.status == 0, r.message
    mu = -r.ineqlin.marginals
    coef = {k: F(0) for k in range(1, h + 1)}
    cc = ccol
    for k in range(B + 1, h + 1):
        coef[k] += c[k]
    for t, k in enumerate(kinds):          # z_k >= 0 times <A, omega_k> >= 0
        z = F(max(0.0, mu[t])).limit_denominator(10 ** 12)
        if k == 'col':
            cc += z * F(scol)
        else:
            coef[k] += z * F(sc[k])
    extra = F(0)
    for k in range(1, B + 1):       # t_k >= 0 times (cap_k - <A, omega_k>) >= 0
        tk = F(max(0.0, mu[len(rows) + k - 1])).limit_denominator(10 ** 12) * F(sc[k])
        coef[k] -= tk
        extra += tk * cap[k]
    U = extra + max(sum(coef[k] * Om[p][k] for k in range(1, h + 1)) + cc * col[p] for p in range(n))
    assert float(U) >= -r.fun - 1e-9 * max(1, -r.fun)
    return -r.fun, U


def run_certificates(ms):
    print('     m   B   m/B    r | band U    lifted band | column U  lifted column | joint U')
    for m in ms:
        t = time.time()
        data(m)
        h0 = h_two(m, 0)
        for B in range(max(2, (2 * m) // 9), (m - 2) // 2 + 1):
            _, Ub = certify(m, B, EPS)
            _, Uc = certify(m, B, EPS, band=False, column=True)
            _, Uj = certify(m, B, EPS, band=True, column=True)
            lb = sum(float(abs(h_two(m, i)) * dim2(m, i) / h0) * float(lifted_ratio(m, B, i))
                     for i in range(B + 1, m // 2 + 1)) * float(1 + EPS)
            lc = float((1 + EPS) * F(comb(2 * (m - B), m - B), m - B + 1) / 2 ** (m - 1))
            print(f'    {m:2d}  {B:2d}  {m/B:4.2f}  {m-2*B:3d} | {float(Ub):8.4g}  {lb:10.4g} | '
                  f'{float(Uc):8.4g}  {lc:12.4g} | {float(Uj):7.4g}', flush=True)
        print(f'    (m={m}: {len(data(m)[0])} profiles, {time.time()-t:.0f}s)', flush=True)


# ------------------------------------------------------------------ [5] extreme laws at m = 6
def check_vertices():
    from scipy.sparse import lil_matrix
    m, B, N = 6, 2, 12
    M = list(matchings(list(range(N))))
    Ms = [set(x) for x in M]
    pins = []
    for s in (1, 2):
        for es in itertools.combinations(itertools.combinations(range(N), 2), s):
            if len({v for e in es for v in e}) == 2 * s:
                pins.append(es)
    A = lil_matrix((len(pins), len(M)))
    for r, Q in enumerate(pins):
        for k, x in enumerate(Ms):
            if all(e in x for e in Q):
                A[r, k] = 1
    b = np.array([D(m - len(Q)) for Q in pins], float) / D(m)
    A = A.tocsr()
    Ts = [set(c) for c in itertools.combinations(range(N), m)]
    zs, w, P, n = ortho(m, m // 2)
    zi = {z: t for t, z in enumerate(zs)}
    Zm = np.array([[zi[zcount(x, T)] for T in Ts] for x in M])
    Pf = np.array([[float(v) for v in row] for row in P])
    nf = np.array([float(v) for v in n])

    def ncyc(x, y):
        px, py = {}, {}
        for a, c in x:
            px[a], px[c] = c, a
        for a, c in y:
            py[a], py[c] = c, a
        seen, cnt = set(), 0
        for v in range(N):
            if v in seen:
                continue
            cnt += 1
            u, side = v, 0
            while True:
                seen.add(u)
                u = px[u] if side == 0 else py[u]
                side ^= 1
                if u == v and side == 0:
                    break
        return cnt

    best, bestc = 0, 0
    for trial in range(12):
        cvec = np.random.default_rng(trial).normal(size=len(M))
        r = linprog(cvec, A_eq=A, b_eq=b, bounds=[(0, None)] * len(M), method='highs')
        p = r.x / r.x.sum()
        a = (p[:, None] * Pf[3][Zm]).sum(0)
        best = max(best, (a ** 2).mean() / nf[3])
        S = np.nonzero(p > 1e-12)[0]
        bestc = max(bestc, sum(p[u] * p[v] * (-0.5) ** (m - ncyc(M[u], M[v])) for u in S for v in S))
    print(f'  m=6, B=2, 12 extreme exact-pin laws: max ||f_(3,3)||^2/dim = {best:.4f}, '
          f'max ||f_col||^2/Cat = {bestc:.4f}  (overlap-LP bounds 0.1515, 0.0909)')
    assert best <= 0.1516 and bestc <= 0.0910


if __name__ == '__main__':
    t0 = time.time()
    print('[1] labelled-cut transform, brute force')
    check_brute()
    print('[2] zonal functions')
    check_zonals()
    print('[3] single-cut and barycentric moment LPs (floating diagnostics)')
    check_single_cut()
    print('[4] overlap-profile LP certificates, eps = 1/16 (charges in units of h0; exact upper bounds)')
    run_certificates([16, 20, 24, 28, 32] + ([36, 40] if BIG else []))
    if VERTEX:
        print('[5] extreme exact-pin laws')
        check_vertices()
    print(f'all checks passed ({time.time()-t0:.0f}s)')
