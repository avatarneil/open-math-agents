"""Weak (relative-error) pins and the Gram multiplier on V_s.  Checker for HelfgottWeakPinGramGrowth.html.

Run:  python3 HelfgottWeakPinGramGrowth.py          (about 2-3 minutes; numpy + scipy)
      python3 HelfgottWeakPinGramGrowth.py --big    (adds the all-laws LP at m = 6; did not finish in 10 min here)

Sections
 [1] exact type reduction for c-laws (law depends on c = |X cap x0|): pin probabilities depend on (q, a, p); brute force m <= 5
 [2] column on c-shells: sum_{c(X)=c} omega_col = (-1)^(m+c) C(m,c) (c+1-m); brute force m <= 5
 [3] c-laws, eps = 1/16: worst Gram multiplier on functions of c of degree <= s' and worst column charge (LP, exact pin check)
 [4] ell-laws (law depends on ell = #cycles of X u x0): pins depend on (q, kappa) only; every shape coefficient is
     f^(nu) = sum_j g_j [z^j] theta_nu(z).  Column charge under exact vs eps pins against U_C.
 [5] ell-laws: t = f_{<=B}(x0) - 1 (the sup-norm/repair quantity) is exponentially large while the radial Gram
     multiplier of the same laws (and the worst ell-law) stays ~ 2 eps.
 [6] all laws, small m: worst Gram multiplier on V_1 by alternating LP over the full pin polytope.
 [7] hypercube Kneser model: no-positivity bound eps*binom(n-s,s) vs the PSD cap (n-s)/s.
"""
import itertools, math, sys, time, warnings
from fractions import Fraction as Fr
from math import comb, prod
from functools import lru_cache
sys.path.insert(0, '.')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
import HelfgottJointColumnEnergy as JC

warnings.filterwarnings('ignore', category=RuntimeWarning)   # spurious Accelerate matmul FP flags on macOS
BIG = '--big' in sys.argv
EPS = 1 / 16


def D(k):
    if k < 0:
        return 0
    return prod(range(1, 2 * k, 2)) if k > 0 else 1


# ------------------------------------------------------------------ generic LP over a 1-parameter law family
def family_lp(n, eps, obj, rows, valid):
    """maximize sum_j obj_j mu_j over prob. vectors mu (support valid) with |sum_j mu_j r_j - 1| <= eps for all rows r.
    rows hold likelihood ratios U(j|Q)/U(j); variables are rescaled by their single-row caps for conditioning."""
    cap = np.array([min(1.0, (1 + eps) / max(float(r[j]) for r in rows)) if valid[j] else 1.0 for j in range(n)])
    A = np.array([[float(r[j]) * cap[j] for j in range(n)] for r in rows])
    c = -np.array([float(o) for o in obj]) * cap
    bnd = [(0, 1) if valid[j] else (0, 0) for j in range(n)]
    if eps == 0:
        res = linprog(c, A_eq=np.vstack([A, cap[None, :]]), b_eq=np.ones(len(rows) + 1), bounds=bnd, method='highs')
    else:
        res = linprog(c, A_ub=np.vstack([A, -A]), b_ub=np.r_[np.full(len(rows), 1 + eps), np.full(len(rows), eps - 1)],
                      A_eq=cap[None, :], b_eq=[1.0], bounds=bnd, method='highs')
    return None if res.status else res.x * cap


def rationalize(mu, rows):
    mF = [Fr(x).limit_denominator(10 ** 30) if x > 1e-300 else Fr(0) for x in mu]
    s = sum(mF)
    mF = [x / s for x in mF]
    err = max(abs(sum(a * b for a, b in zip(mF, r)) - 1) for r in rows)
    return mF, err


# ------------------------------------------------------------------ [1] [2] c-laws
@lru_cache(None)
def Fcnt(M, u0, r):
    """# perfect matchings on 2M points (base pairs M, u0 of them plain) fixing exactly r plain base pairs."""
    if r < 0 or r > u0 or u0 > M:
        return 0
    return comb(u0, r) * sum((-1) ** i * comb(u0 - r, i) * D(M - r - i) for i in range(u0 - r + 1))


def ctypes(m, B):
    return [(q, a, p) for q in range(B + 1) for a in range(q + 1) for p in range(min(q - a, m - q) + 1)
            if not (p == 0 and q - a == 1)]


def matchings(pts):
    if not pts:
        yield []
        return
    a = pts[0]
    for i in range(1, len(pts)):
        for mm in matchings(pts[1:i] + pts[i + 1:]):
            yield [(a, pts[i])] + mm


def ncycles(X, m):
    part = {}
    for u, v in X:
        part[u], part[v] = v, u
    seen, l = set(), 0
    for s in range(2 * m):
        if s in seen:
            continue
        l += 1
        v = s
        while v not in seen:
            seen.add(v); w = v ^ 1; seen.add(w); v = part[w]
    return l


def check_types(mmax=5):
    for m in range(3, mmax + 1):
        allX = [frozenset(tuple(sorted(e)) for e in X) for X in matchings(list(range(2 * m)))]
        x0 = frozenset((2 * i, 2 * i + 1) for i in range(m))
        cof = {X: len(X & x0) for X in allX}
        edges = [(i, j) for i in range(2 * m) for j in range(i + 1, 2 * m)]
        bad, seen = 0, set()
        for q in range(m + 1):
            for Q in itertools.combinations(edges, q):
                if len({v for e in Q for v in e}) < 2 * q:
                    continue
                a = sum(1 for e in Q if e in x0)
                p = len({min(v, v ^ 1) for e in Q for v in e}) - q
                seen.add((q, a, p))
                Qs = frozenset(Q)
                for c in range(m + 1):
                    if sum(1 for X in allX if cof[X] == c and Qs <= X) != Fcnt(m - q, m - q - p, c - a):
                        bad += 1
        for c in range(m + 1):
            tot = sum(Fr(-1, 2) ** (m - ncycles(X, m)) for X in allX if cof[X] == c)
            assert tot == (-1) ** (m + c) * comb(m, c) * (c + 1 - m)
        assert bad == 0 and seen == set(ctypes(m, m))
        print(f'  [1,2] m={m}: all pins of every size match N(c|q,a,p) = F(m-q, m-q-p, c-a) ({len(seen)} types); '
              f'column shell identity exact')


def c_setup(m, B):
    Uc = [Fr(Fcnt(m, m, c), D(m)) for c in range(m + 1)]
    rows = [[Fr(Fcnt(m - q, m - q - p, c - a), D(m - q)) / Uc[c] if Uc[c] else Fr(0) for c in range(m + 1)]
            for (q, a, p) in ctypes(m, B) if q]
    return Uc, rows


def orthopolys(m, sp, U):
    ip = lambda f, g: sum(U[c] * f[c] * g[c] for c in range(m + 1))
    orth, norms = [], []
    for r in range(sp + 1):
        b = [Fr(comb(c, r)) for c in range(m + 1)]
        v = b[:]
        for o, nn in zip(orth, norms):
            t = ip(b, o) / nn
            v = [x - t * y for x, y in zip(v, o)]
        orth.append(v); norms.append(ip(v, v))
    return np.array([[float(x) / math.sqrt(float(nn)) for x in v] for v, nn in zip(orth, norms)])


def alt_gram(P, n, eps, rows, valid, starts, iters=20):
    """max over laws of lambda_max(sum_j mu_j P_j P_j^T); P columns orthonormal under U. Alternating LP."""
    best = (1.0, None)
    for v in starts:
        v = v / np.linalg.norm(v)
        last, mu = None, None
        for _ in range(iters):
            mu = family_lp(n, eps, [Fr(float(x * x)) for x in v @ P], rows, valid)
            if mu is None:
                break
            w, V = np.linalg.eigh(np.einsum('kj,j,lj->kl', P, mu, P))
            v = V[:, -1]
            if last is not None and abs(w[-1] - last) < 1e-11:
                break
            last = w[-1]
        if mu is not None and w[-1] > best[0]:
            best = (w[-1], mu)
    return best


def c_laws():
    print(f'  [3] c-laws (density a function of c = |X cap x0|), eps = 1/16, all pin types q <= B checked in exact rationals')
    for (m, B) in [(12, 5), (16, 7), (20, 9), (24, 10), (32, 14), (40, 17)]:
        Uc, rows = c_setup(m, B)
        valid = [u > 0 for u in Uc]
        out = []
        for sp in sorted({1, B // 4, B // 2} - {0}):
            P = orthopolys(m, sp, Uc)
            lam, mu = alt_gram(P, m + 1, EPS, rows, valid, [P[:, c] for c in range(m + 1) if valid[c]], iters=12)
            _, err = rationalize(mu, rows)
            out.append(f"s'={sp}: eta={lam - 1:.4f} (={(lam - 1) / EPS:.2f} eps, pin err {float(err):.5f})")
        w = [Fr((-1) ** (m + c) * comb(m, c) * (c + 1 - m), Fcnt(m, m, c)) if valid[c] else Fr(0) for c in range(m + 1)]
        col = 0
        for sg in (1, -1):
            mu = family_lp(m + 1, EPS, [sg * x for x in w], rows, valid)
            mF, _ = rationalize(mu, rows)
            col = max(col, float(Fr(JC.cat(m), 2 ** (m - 1)) * sum(a * b for a, b in zip(mF, w)) ** 2))
        print(f'      m={m} B={B}: ' + '; '.join(out) + f';  max column charge {col:.2g}')


# ------------------------------------------------------------------ [4] [5] ell-laws
@lru_cache(None)
def rising(n):
    c = [1]
    for i in range(n):
        new = [0] * (len(c) + 1)
        for k, v in enumerate(c):
            new[k + 1] += v; new[k] += 2 * i * v
        c = new
    return tuple(c)


def theta(nu):
    m = sum(nu)
    c = [1]
    for i, r in enumerate(nu):
        for k in range(r):
            new = [0] * (len(c) + 1)
            for t, v in enumerate(c):
                new[t + 1] += v; new[t] += (2 * k - i) * v
            c = new
    return [Fr(x, D(m)) for x in c]


def ell_setup(m, B):
    U = [Fr(x, D(m)) for x in rising(m)]
    rows = []
    for q in range(1, B + 1):
        Rq = rising(m - q)
        for kap in range(q + 1):
            rows.append([Fr(Rq[j - kap], D(m - q)) / U[j] if U[j] and 0 <= j - kap < len(Rq) else Fr(0)
                         for j in range(m + 1)])
    return U, rows


def check_ell(mmax=5):
    """pins of ell-laws depend only on (q, kappa): brute force."""
    for m in range(3, mmax + 1):
        allX = [frozenset(tuple(sorted(e)) for e in X) for X in matchings(list(range(2 * m)))]
        ell = {X: ncycles(X, m) for X in allX}
        edges = [(i, j) for i in range(2 * m) for j in range(i + 1, 2 * m)]
        for q in range(1, m):
            for Q in itertools.combinations(edges, q):
                if len({v for e in Q for v in e}) < 2 * q:
                    continue
                Qs = frozenset(Q)
                # kappa = closed components of Q u x0
                part = dict()
                for u, v in Q:
                    part[u], part[v] = v, u
                kap, seen = 0, set()
                for s in part:
                    if s in seen:
                        continue
                    v, closed = s, True
                    while True:
                        seen.add(v); w = v ^ 1; seen.add(w)
                        if w not in part:
                            closed = False; break
                        v = part[w]
                        if v == s:
                            break
                    kap += closed and v == s
                gen = [0] * (m + 1)
                for X in allX:
                    if Qs <= X:
                        gen[ell[X]] += 1
                R = rising(m - q)
                assert gen == [R[j - kap] if 0 <= j - kap < len(R) else 0 for j in range(m + 1)], (m, Q)
    print(f'  [4] brute force m <= {mmax}: sum_(X contains Q) z^ell = z^kappa prod_(i<m-q)(z+2i) for every pin Q')


def charge(nu, mF, U):
    m = sum(nu)
    th = theta(nu)
    fh = sum(mF[j] / U[j] * th[j] for j in range(len(th)) if mF[j])
    Pn = prod(2 * k - i for i, r in enumerate(nu) for k in range(r) if (i, k) != (0, 0))
    return Fr(abs(Pn), 2 ** (m - 1) * math.factorial(m - 1)) * JC.dim2(nu) * fh ** 2


def ell_column():
    print('  [4] ell-laws: max column charge (units h0) under exact pins and eps = 1/16 pins, against U_C')
    for (m, B) in [(12, 5), (16, 7), (20, 9), (24, 10), (24, 9), (32, 14), (32, 12)]:
        U, rows = ell_setup(m, B)
        valid = [u > 0 for u in U]
        col = tuple([1] * m)
        thc = theta(col)
        w = [thc[j] / U[j] if U[j] else Fr(0) for j in range(m + 1)]
        res = []
        for eps in (0.0, EPS):
            best = (0.0, 0.0)
            for sg in (1, -1):
                mu = family_lp(m + 1, eps, [sg * x for x in w], rows, valid)
                if mu is None:
                    continue
                mF, err = rationalize(mu, rows)
                best = max(best, (float(charge(col, mF, U)), float(err)))
            res.append(best)
        UC = float(1 / (2 ** (m - 1) * JC.pi_tail_exact(m, B // 2)))
        print(f'      m={m} B={B}: exact {res[0][0]:.3g} (pin err {res[0][1]:.0e}), eps {res[1][0]:.3g} '
              f'(pin err {res[1][1]:.5f}), log2(eps)/m={math.log2(res[1][0]) / m:+.3f}; U_C={UC:.3g}')


def kvec(m, deg_max, U):
    k = [Fr(0)] * (m + 1)
    for d in range(1, deg_max + 1):
        for mu in JC.parts_rows(d, d, m - d):
            lam = (m - d,) + mu
            th, dl = theta(lam), JC.dim2(lam)
            for j in range(len(th)):
                if U[j]:
                    k[j] += dl * th[j] / U[j]
    return k


def ell_t_vs_gram():
    print('  [5] ell-laws, eps = 1/16: t = max f_{<=B}(x0) - 1 versus the radial Gram multiplier eta on V_s')
    for (m, B, s) in [(8, 4, 2), (10, 4, 2), (12, 5, 2), (12, 6, 3), (14, 6, 3)]:
        parts, om, pr = JC.zonal_data(m)
        U, rows = ell_setup(m, B)
        valid = [u > 0 for u in U]
        shapes = [l for l in parts if m - l[0] <= s]
        Psi = np.array([[math.sqrt(JC.dim2(l)) * float(om[l][r]) for r in parts] for l in shapes])
        prv = np.array([float(pr[r]) for r in parts])
        ellr = np.array([len(r) for r in parts])
        Uf = np.array([float(u) for u in U])
        assert np.allclose(np.einsum('kr,r,lr->kl', Psi, prv, Psi), np.eye(len(shapes)), atol=1e-8)

        def gram(mu):
            gr = np.array([mu[len(r)] / Uf[len(r)] for r in parts])
            return np.linalg.eigvalsh(np.einsum('kr,r,lr->kl', Psi, prv * gr, Psi))[-1] - 1

        kv = kvec(m, B, U)
        mu = family_lp(m + 1, EPS, kv, rows, valid)
        mF, err = rationalize(mu, rows)
        t = float(sum(a * b for a, b in zip(mF, kv))) - 1
        # worst radial Gram over ell-laws (alternating LP)
        best = 0
        for st in range(len(shapes)):
            v = np.full(len(shapes), 0.01); v[st] = 1
            last = None
            for _ in range(40):
                phi2 = (v @ Psi) ** 2
                cond = [Fr(float((prv[ellr == j] * phi2[ellr == j]).sum() / Uf[j])) if valid[j] else Fr(0)
                        for j in range(m + 1)]
                mu2 = family_lp(m + 1, EPS, cond, rows, valid)
                gr = np.array([mu2[len(r)] / Uf[len(r)] for r in parts])
                w, V = np.linalg.eigh(np.einsum('kr,r,lr->kl', Psi, prv * gr, Psi))
                v = V[:, -1]
                if last is not None and abs(w[-1] - last) < 1e-12:
                    break
                last = w[-1]
            best = max(best, w[-1] - 1)
        print(f'      m={m} B={B} s={s}: t = {t:.4g} (pin err {float(err):.5f}); Gram eta of that law {gram(mu):.4f}; '
              f'worst ell-law radial eta {best:.4f} = {best / EPS:.2f} eps')
    for (m, B) in [(16, 7), (20, 9), (24, 10)]:
        U, rows = ell_setup(m, B)
        kv = kvec(m, B, U)
        mu = family_lp(m + 1, EPS, kv, rows, [u > 0 for u in U])
        mF, err = rationalize(mu, rows)
        t = float(sum(a * b for a, b in zip(mF, kv))) - 1
        print(f'      m={m} B={B}: t = {t:.4g}  (log2 t / m = {math.log2(t) / m:.3f}; pin err {float(err):.5f})')


# ------------------------------------------------------------------ [6] all laws, small m
def all_laws(m, B, s, eps, restarts=6, iters=25, seed=0):
    X = [frozenset(tuple(sorted(e)) for e in x) for x in matchings(list(range(2 * m)))]
    N = len(X)
    pins = {}
    for xi, x in enumerate(X):
        for q in range(1, B + 1):
            for Q in itertools.combinations(sorted(x), q):
                pins.setdefault(Q, []).append(xi)
    keys = list(pins)
    r = [k for k, Q in enumerate(keys) for _ in pins[Q]]
    c = [xi for Q in keys for xi in pins[Q]]
    A = csr_matrix((np.ones(len(r)), (r, c)), shape=(len(keys), N))
    Uq = np.array([D(m - len(Q)) / D(m) for Q in keys])
    As = csr_matrix(A.multiply(1 / Uq[:, None]))
    A_ub = vstack([As, -As])
    b_ub = np.r_[np.full(len(keys), 1 + eps), np.full(len(keys), eps - 1)]
    Phi = np.array([np.ones(N)] + [A[k].toarray().ravel() for k, Q in enumerate(keys) if len(Q) <= s])
    _, S, Vt = np.linalg.svd(Phi / math.sqrt(N), full_matrices=False)
    O = Vt[:(S > 1e-9 * S[0]).sum()] * math.sqrt(N)
    rng = np.random.default_rng(seed)
    best = 0
    for _ in range(restarts):
        v = rng.standard_normal(len(O))
        last = None
        for _ in range(iters):
            res = linprog(-(v @ O) ** 2, A_ub=A_ub, b_ub=b_ub, A_eq=np.ones((1, N)), b_eq=[1], bounds=(0, None),
                          method='highs')
            w, V = np.linalg.eigh(np.einsum('kx,x,lx->kl', O, res.x, O))
            v = V[:, -1]
            if last is not None and abs(w[-1] - last) < 1e-10:
                break
            last = w[-1]
        best = max(best, w[-1] - 1)
    return best, len(O)


def small_all():
    print('  [6] all laws (full pin polytope), worst Gram multiplier on V_1, eps = 1/16 (alternating LP: lower bounds)')
    cases = [(4, 2, 1), (5, 2, 1)] + ([(6, 2, 1)] if BIG else [])
    for m, B, s in cases:
        eta, dim = all_laws(m, B, s, EPS)
        print(f'      m={m} B={B}: eta = {eta:.5f} = {eta / EPS:.3f} eps  (dim V_1 = {dim})')


# ------------------------------------------------------------------ [7] hypercube Kneser model
def kneser(n=8, s=2):
    pts = list(itertools.product([1, -1], repeat=n))
    sets = [T for d in range(s + 1) for T in itertools.combinations(range(n), d)]
    chi = np.array([[prod(x[i] for i in T) for x in pts] for T in sets], dtype=float)
    h = np.array([sum(prod(x[i] for i in T) for T in itertools.combinations(range(n), 2 * s)) for x in pts], dtype=float)
    M = (chi * h) @ chi.T / len(pts)
    w = np.linalg.eigvalsh(M)
    assert abs(w[-1] - comb(n - s, s)) < 1e-9 and abs(w[0] + comb(n - s - 1, s - 1)) < 1e-9
    print(f'  [7] hypercube n={n}, s={s}: P_s M_h P_s for h = e_(2s) has spectrum [{w[0]:.0f}, {w[-1]:.0f}] = '
          f'[-C(n-s-1,s-1), C(n-s,s)] (Kneser); every 2s-marginal of 1 + eps*h is 1 + eps*chi_S.')
    print(f'      PSD forces eps <= 1/C(n-s-1,s-1), so eta <= (n-s)/s = {(n - s) / s:g}; the no-positivity bound '
          f'eps*C(n-s,s) is exponential at fixed eps.')


if __name__ == '__main__':
    t0 = time.time()
    check_types()
    check_ell()
    kneser()
    c_laws()
    ell_column()
    ell_t_vs_gram()
    small_all()
    print(f'  done in {time.time() - t0:.0f} s')
