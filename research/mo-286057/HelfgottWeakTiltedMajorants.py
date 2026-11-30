"""HelfgottWeakTiltedMajorants.py -- checker for HelfgottWeakTiltedMajorants.html.

The tilted Bessel functional  A_T(mu) = E_{mu x mu}[K_s T] = sum_nu kappa^T_nu f_hat(nu)^2 * d_nu ... (radial form below)
for T = omega_col and T = omega_bal, under relative pin error eps through B, on radial law families
(c-laws, ell-laws) around an anchor x0.  Computes, for each law:
  A      the tilted functional itself (what Theorems C/J/B actually need: A <= 1 under exact pins)
  t      the sup-norm repair constant  max_x f_{<=2s}(x) - 1   (exponential: WeakPinGramGrowth [5])
  t*     the optimal corrector: min t s.t. 1 + t + q + r >= 0, q = f - f_{<=2s}, r supported on
         shapes of degree > 2s OUTSIDE the Krein support of K_s T.  Then A <= (1+t*)^2 (Lemma 1).
         The LP is Stab(x0)-invariant and convex, so the radial optimum is the global optimum.
and maximizes A and t* over the family by alternating LPs (both are convex in the law).
Run: python3 HelfgottWeakTiltedMajorants.py      (a few minutes; numpy, scipy)
Imports MatchingAssociationBounds.py, HelfgottJointColumnEnergy.py, HelfgottWeakPinGramGrowth.py (read only).
"""
import itertools, math, sys, time, warnings
from fractions import Fraction as Fr
from math import comb, factorial

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, '.')
import MatchingAssociationBounds as M
import HelfgottJointColumnEnergy as JC
import HelfgottWeakPinGramGrowth as WG

warnings.filterwarnings('ignore', category=RuntimeWarning)
EPS = 1 / 16
BIG = '--big' in sys.argv
RESTARTS = 60
_Z = {}


def zon(m):
    if m not in _Z:
        parts, om, pr = JC.zonal_data(m)
        W = np.array([[float(om[nu][r]) for r in parts] for nu in parts])   # W[nu, rho]
        p = np.array([float(pr[r]) for r in parts])
        d = np.array([float(JC.dim2(nu)) for nu in parts])
        _Z[m] = (parts, W, p, d)
    return _Z[m]


def deg(nu):
    return sum(nu) - nu[0]


def krein(m, s, T):
    """kappa[nu] = d_nu E_U[K_s T omega_nu], T a row index (shape)."""
    parts, W, p, d = zon(m)
    low = np.array([deg(l) <= s for l in parts])
    Ks = (d[low, None] * W[low]).sum(0)
    kap = d * (W * (p * Ks * W[T])[None, :]).sum(1)
    return kap


def setup(m, B, s, family, Tshape):
    parts, W, p, d = zon(m)
    T = parts.index(Tshape)
    kap = krein(m, s, T)
    assert kap.min() > -1e-9 * max(1, kap.max()), 'Krein positivity'
    S = kap > 1e-12 * kap.max()
    degs = np.array([deg(l) for l in parts])
    hi = degs > 2 * s
    keepT = np.zeros(len(parts), bool); keepT[T] = True
    # corrector supports: joint (keep the whole Krein support) or single target shape (keep T only)
    R = {'joint': hi & ~S, 'single': hi & ~keepT}
    if family == 'ell':
        U, rows = WG.ell_setup(m, B)
        cls = np.array([len(r) for r in parts])
    else:
        U, rows = WG.c_setup(m, B)
        cls = np.array([sum(1 for x in r if x == 1) for r in parts])
    n = m + 1
    Uf = np.array([float(u) for u in U])
    # a[nu, j] = E_U[omega_nu | class j]
    a = np.zeros((len(parts), n))
    for j in range(n):
        if Uf[j] > 0:
            sel = cls == j
            a[:, j] = (W[:, sel] * p[sel]).sum(1) / Uf[j]
    valid = [u > 0 for u in U]
    return dict(m=m, B=B, s=s, parts=parts, W=W, p=p, d=d, kap=kap, S=S, R=R, degs=degs, U=U, Uf=Uf, rows=rows,
                cls=cls, a=a, valid=valid, n=n, T=T)


def fhat(st, mu):
    return st['a'] @ mu                       # f_hat(nu) = E_mu omega_nu(x, x0)


def A_of(st, mu):
    fh = fhat(st, mu)
    return float((st['kap'] * fh ** 2).sum())   # E_{mu x mu}[K_s T] = sum kappa_nu E[omega_nu] = sum kappa f_hat^2


def q_of(st, mu):
    """q(rho) = f - f_{<=2s} on overlay types, via f = sum d_nu f_hat(nu) omega_nu."""
    fh = fhat(st, mu)
    hi = st['degs'] > 2 * st['s']
    return (st['d'][hi] * fh[hi]) @ st['W'][hi]


def t_naive(st, mu):
    fh = fhat(st, mu)
    lo = (st['degs'] >= 1) & (st['degs'] <= 2 * st['s'])
    h = (st['d'][lo] * fh[lo]) @ st['W'][lo]
    return max(0.0, float(h.max()))


def t_star(st, mu, mode='single'):
    """min t: 1 + t + q + sum_{nu in R} r_nu omega_nu >= 0 on every overlay type. Returns (t*, dual y on types)."""
    W, R = st['W'], st['R'][mode]
    q = q_of(st, mu)
    nR = int(R.sum())
    # variables: t, r (free).  constraint: -t - W_R^T r <= 1 + q
    Wr = W[R]
    sc = np.abs(Wr).max(1, keepdims=True); sc[sc == 0] = 1
    Aub = np.hstack([-np.ones((len(q), 1)), -(Wr / sc).T])
    res = linprog(np.r_[1.0, np.zeros(nR)], A_ub=Aub, b_ub=1 + q, bounds=[(None, None)] * (1 + nR), method='highs')
    assert res.status == 0, res.message
    y = -res.ineqlin.marginals
    return max(0.0, res.x[0]), y


def gram_radial(st, mu):
    """lambda_max - 1 of the Gram of the radial part of V_s under mu (a lower bound for eta)."""
    parts, W, p, d = st['parts'], st['W'], st['p'], st['d']
    shapes = [i for i, l in enumerate(parts) if deg(l) <= st['s']]
    Psi = np.sqrt(d[shapes])[:, None] * W[shapes]
    gr = np.array([mu[c] / st['Uf'][c] if st['Uf'][c] > 0 else 0 for c in st['cls']])
    return float(np.linalg.eigvalsh(np.einsum('kr,r,lr->kl', Psi, p * gr, Psi))[-1] - 1)


def lp(st, obj, eps):
    return WG.family_lp(st['n'], eps, [Fr(float(x)) for x in obj], st['rows'], st['valid'])


def maximize(st, eps, what, iters=30, mode='single'):
    """Alternating LP (monotone for convex objectives) from all single-coordinate starts."""
    best = (-1, None)
    a, kap = st['a'], st['kap']
    starts = []
    for i in np.argsort(-kap)[:6]:
        for sg in (1, -1):
            starts.append(sg * a[i])
    if what == 'tstar':     # also start from laws maximizing h at each overlay type
        lo = (st['degs'] >= 1) & (st['degs'] <= 2 * st['s'])
        starts = [(st['d'][lo] * st['W'][lo, i]) @ a[lo] for i in range(len(st['p']))] + starts
        rng = np.random.default_rng(7)
        hi = st['degs'] > 2 * st['s']
        starts += [-(st['d'][hi] * (st['W'][hi] @ rng.dirichlet(np.full(len(st['p']), 0.3)))) @ a[hi] for _ in range(RESTARTS)]
    for obj in starts:
        mu = lp(st, obj, eps)
        if mu is None:
            continue
        last = None
        for _ in range(iters):
            if what == 'A':
                val = A_of(st, mu)
                obj = 2 * (kap * fhat(st, mu)) @ a
            else:
                val, y = t_star(st, mu, mode)
                hi = st['degs'] > 2 * st['s']
                # -E_y q = -sum_rho y_rho sum_hi d f_hat omega  -> linear in mu
                obj = -((st['d'][hi] * (st['W'][hi] @ y)) @ a[hi])
            if last is not None and val <= last + 1e-12 * max(1, abs(val)):
                break
            last = val
            mu2 = lp(st, obj, eps)
            if mu2 is None:
                break
            mu = mu2
        val = A_of(st, mu) if what == 'A' else t_star(st, mu, mode)[0]
        if val > best[0]:
            best = (val, mu)
    return best


def pin_err(st, mu):
    mF, err = WG.rationalize(mu, st['rows'])
    return float(err)


def table(cases, fams=('ell', 'c')):
    """Maximize A (col: joint functional; bal: self-tilted functional) and the corrector t* over each family."""
    for fam in fams:
        print(f'  {fam}-laws, eps = 1/16')
        for (m, B) in cases:
            s = B // 2
            t0 = time.time()
            sc = setup(m, B, s, fam, (1,) * m)
            sb = setup(m, B, s, fam, ((m + 1) // 2, m // 2))
            out = []
            for name, st, mode in (('col', sc, 'joint'), ('col', sc, 'single'), ('bal', sb, 'single')):
                ts1, muT = maximize(st, EPS, 'tstar', mode=mode)
                out.append(f'max t*_{name}/{mode}={ts1:.4g} (t={t_naive(st, muT):.3g}, err {pin_err(st, muT):.4f})')
            A0c, _ = maximize(sc, 0.0, 'A'); A1c, muc = maximize(sc, EPS, 'A')
            A0b, _ = maximize(sb, 0.0, 'A'); A1b, mub = maximize(sb, EPS, 'A')
            print(f'    m={m:2d} B={B} s={s} |S_col|={int(sc["S"].sum())}: A_col exact {A0c:.4f} / eps {A1c:.4f} '
                  f'[t*_J {t_star(sc, muc, "joint")[0]:.3g}, eta_rad {gram_radial(sc, muc):.4f}]; '
                  f'A_bal exact {A0b:.4f} / eps {A1b:.4f} [eta_rad {gram_radial(sb, mub):.4f}]', flush=True)
            print('       ' + '; '.join(out), flush=True)
        print(f'       ({time.time() - t0:.0f}s)', flush=True)


def worst_t_family(cases):
    """Worst naive t versus t* of the SAME law (the law maximizing h at some overlay type)."""
    print('  t-maximizing laws (the exponential-t laws of WeakPinGramGrowth [5]); corrector of the same law:')
    for fam in ('ell', 'c'):
        for (m, B) in cases:
            s = B // 2
            st = setup(m, B, s, fam, (1,) * m)
            stb = setup(m, B, s, fam, ((m + 1) // 2, m // 2))
            lo = (st['degs'] >= 1) & (st['degs'] <= 2 * s)
            best = (-1, None)
            for i in range(len(st['p'])):
                obj = (st['d'][lo] * st['W'][lo, i]) @ st['a'][lo]       # h(rho_i), linear in mu
                mu = lp(st, obj, EPS)
                if mu is None:
                    continue
                tv = t_naive(st, mu)
                if tv > best[0]:
                    best = (tv, mu)
            t, mu = best
            print(f'    {fam} m={m:2d} B={B}: t={t:.4g}  t*_J={t_star(st, mu, "joint")[0]:.4g}  '
                  f't*_col={t_star(st, mu, "single")[0]:.4g}  t*_bal={t_star(stb, mu, "single")[0]:.4g}  '
                  f'A_col={A_of(st, mu):.4f}  A_bal={A_of(stb, mu):.4f}  pin err {pin_err(st, mu):.5f}', flush=True)


def check_A_identity(m=5, s=1):
    """Brute force: E_{mu x mu}[K_s omega_col] equals sum kappa f_hat^2 for a random radial law; Krein support."""
    parts, W, p, d = zon(m)
    T = parts.index((1,) * m)
    kap = krein(m, s, T)
    X = [frozenset(tuple(sorted(e)) for e in x) for x in WG.matchings(list(range(2 * m)))]

    def otype(x, y):
        adj = {}
        for u, v in x:
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        for u, v in y:
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        seen, cyc = set(), []
        for v0 in range(2 * m):
            if v0 in seen:
                continue
            st, L = [v0], 0
            seen.add(v0)
            while st:
                v = st.pop(); L += 1
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w); st.append(w)
            cyc.append(L // 2)
        return tuple(sorted(cyc, reverse=True))
    x0 = X[0]
    rng = np.random.default_rng(1)
    gvals = rng.random(len(parts))
    f = np.array([gvals[parts.index(otype(x, x0))] for x in X]); f /= f.mean()
    low = [i for i, l in enumerate(parts) if deg(l) <= s]
    Ks = (d[low, None] * W[low]).sum(0)
    F = (Ks * W[T])
    tot = 0.0
    for i, x in enumerate(X):
        for j, y in enumerate(X):
            tot += f[i] * f[j] * F[parts.index(otype(x, y))]
    tot /= len(X) ** 2
    fh = np.array([np.mean([f[i] * W[k, parts.index(otype(x, x0))] for i, x in enumerate(X)]) for k in range(len(parts))])
    print(f'  [1] brute force m={m}, s={s}: E[K_s w_col] = {tot:.12f}, sum kappa f_hat^2 = {(kap * fh ** 2).sum():.12f}')
    assert abs(tot - (kap * fh ** 2).sum()) < 1e-9


def check_cut_identity(m=4):
    """omega_col(x,y) = (-1/2)^(m-l) = 2^m E_z[ cut(x) cut(y) sgn ]: orientation/labelled-cut Gram form."""
    X = [tuple(sorted(tuple(sorted(e)) for e in x)) for x in WG.matchings(list(range(2 * m)))]
    zs = list(itertools.product((1, -1), repeat=2 * m))

    def vec(x):
        return np.array([np.prod([(z[a] - z[b]) / 2 for a, b in x]) for z in zs])
    V = np.array([vec(x) for x in X]) * 2 ** (m / 2) / math.sqrt(len(zs))
    G = V @ V.T
    # compare |G| with 2^(l-m) using overlay cycle counts
    def ncyc(x, y):
        adj = {}
        for u, v in list(x) + list(y):
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        seen, c = set(), 0
        for v0 in range(2 * m):
            if v0 in seen:
                continue
            c += 1; st = [v0]; seen.add(v0)
            while st:
                v = st.pop()
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w); st.append(w)
        return c
    err = max(abs(abs(G[i, j]) - 2.0 ** (ncyc(x, y) - m)) for i, x in enumerate(X) for j, y in enumerate(X))
    print(f'  [2] m={m}: |<v(x),v(y)>| = 2^(l-m) for all pairs, v(x)(z) = 2^(m/2) prod_(ab in x) (z_a-z_b)/2: max err {err:.1e}')
    assert err < 1e-12


# ------------------------------------------------------------------ rho-laws: density any function of the overlay type rho(x, x0)
from functools import lru_cache
from collections import Counter


def nrho(r):
    m = sum(r)
    c = Counter(r)
    v = Fr(factorial(m))
    for k, e in c.items():
        v *= Fr(2 ** (k - 1), k) ** e / factorial(e)
    return v


@lru_cache(None)
def block_parts(cnt):
    """cnt: tuple (n_1, n_2, ...) of labelled super-edges by weight w = index+1.  Returns {sorted block-sum tuple: count}
    over perfect matchings of their endpoints; a block of r super-edges closes into one cycle in 2^(r-1)(r-1)! ways."""
    if sum(cnt) == 0:
        return {(): 1}
    w0 = max(i for i, c in enumerate(cnt) if c)
    rest = list(cnt); rest[w0] -= 1
    out = Counter()
    for pick in itertools.product(*[range(c + 1) for c in rest]):
        r = 1 + sum(pick)
        ways = prod_(comb(c, k) for c, k in zip(rest, pick)) * 2 ** (r - 1) * factorial(r - 1)
        bsum = (w0 + 1) + sum((i + 1) * k for i, k in enumerate(pick))
        rem = tuple(c - k for c, k in zip(rest, pick))
        for tup, n in block_parts(rem).items():
            out[tuple(sorted(tup + (bsum,), reverse=True))] += ways * n
    return dict(out)


def prod_(it):
    v = 1
    for x in it:
        v *= x
    return v


def pin_types(m, B):
    """Stab(x0)-orbits of partial matchings Q, |Q| = q <= B: (cycle k's, path j's (j>=1)), with room left."""
    out = []
    for q in range(1, B + 1):
        for split in range(q + 1):            # split = Q-edges in closed cycles
            for cyc in M.partitions(split):
                for pth in M.partitions(q - split):
                    used = split + sum(j + 1 for j in pth)
                    if used <= m:
                        out.append((q, tuple(cyc), tuple(pth), m - used))
    return out


def rho_setup_rows(m, B):
    parts = sorted(M.partitions(m))
    N = {r: nrho(r) for r in parts}
    assert sum(N.values()) == JC.D(m)
    U = [N[r] / JC.D(m) for r in parts]
    rows = []
    for (q, cyc, pth, iso) in pin_types(m, B):
        W = max([j + 1 for j in pth] + [1])
        cnt = [0] * W
        cnt[0] += iso
        for j in pth:
            cnt[j] += 1
        dist = block_parts(tuple(cnt))
        tot = sum(dist.values())
        assert tot == JC.D(m - q)
        row = [Fr(0)] * len(parts)
        for tup, n in dist.items():
            r = tuple(sorted(cyc + tup, reverse=True))
            row[parts.index(r)] += Fr(n, tot)
        rows.append([row[i] / U[i] for i in range(len(parts))])
    return parts, U, rows


def check_rho_rows(m=5, B=3):
    parts, U, rows = rho_setup_rows(m, B)
    X = [frozenset(tuple(sorted(e)) for e in x) for x in WG.matchings(list(range(2 * m)))]
    x0 = frozenset((2 * i, 2 * i + 1) for i in range(m))
    assert x0 in X

    def otype(y):
        adj = {}
        for u, v in list(x0) + list(y):
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        seen, cyc = set(), []
        for v0 in range(2 * m):
            if v0 in seen:
                continue
            stck, L = [v0], 0; seen.add(v0)
            while stck:
                v = stck.pop(); L += 1
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w); stck.append(w)
            cyc.append(L // 2)
        return tuple(sorted(cyc, reverse=True))
    ty = [otype(y) for y in X]
    edges = [(i, j) for i in range(2 * m) for j in range(i + 1, 2 * m)]
    seen_rows = set()
    for q in range(1, B + 1):
        for Q in itertools.combinations(edges, q):
            if len({v for e in Q for v in e}) < 2 * q:
                continue
            cntr = Counter(ty[i] for i, y in enumerate(X) if set(Q) <= y)
            tot = sum(cntr.values())
            row = tuple(Fr(cntr.get(r, 0), tot) / U[i] for i, r in enumerate(parts))
            seen_rows.add(row)
    got = {tuple(r) for r in rows}
    assert seen_rows == got, (len(seen_rows), len(got))
    print(f'  [3] brute force m={m}, B={B}: the {len(got)} pin-orbit rows of rho-laws match enumeration of every pin')


def rho_setup(m, B, s, Tshape):
    st = setup(m, B, s, 'ell', Tshape)      # zonal/Krein data; then replace the family by rho-laws
    parts, U, rows = rho_setup_rows(m, B)
    assert parts == st['parts']
    n = len(parts)
    st.update(U=U, Uf=np.array([float(u) for u in U]), rows=rows, cls=np.arange(n), n=n,
              a=st['W'].copy(), valid=[True] * n)
    return st



def worst_gram(st, eps, iters=25):
    """Alternating LP lower bound for the worst radial Gram multiplier over the family (comparison only)."""
    parts, W, p, d = st['parts'], st['W'], st['p'], st['d']
    shapes = [i for i, l in enumerate(parts) if deg(l) <= st['s']]
    Psi = np.sqrt(d[shapes])[:, None] * W[shapes]
    best = 0.0
    for k in range(len(shapes)):
        v = np.full(len(shapes), 0.01); v[k] = 1
        last = None
        for _ in range(iters):
            phi2 = (v @ Psi) ** 2
            obj = np.array([(p[st['cls'] == j] * phi2[st['cls'] == j]).sum() / st['Uf'][j] if st['Uf'][j] > 0 else 0
                            for j in range(st['n'])])
            mu = lp(st, obj, eps)
            if mu is None:
                break
            gr = np.array([mu[c] / st['Uf'][c] if st['Uf'][c] > 0 else 0 for c in st['cls']])
            w, V = np.linalg.eigh(np.einsum('kr,r,lr->kl', Psi, p * gr, Psi))
            v = V[:, -1]
            if last is not None and abs(w[-1] - last) < 1e-12:
                break
            last = w[-1]
        best = max(best, w[-1] - 1)
    return best


def certificate(st, mu, mode):
    """Dual certificate of t*: a probability y on overlay types orthogonal to the corrector shapes."""
    ts, y = t_star(st, mu, mode)
    top = np.argsort(-y)[:4]
    return ts, ', '.join(f'{st["parts"][i]}:{y[i]:.3f}' for i in top if y[i] > 1e-6)


def dir_lp(rows, obj, eps, mode):
    """max sum_rho obj_rho mu_rho over probability vectors mu with pin rows: mode 'exact' (=1), 'two' (|.-1|<=eps),
    'caps' (<= 1+eps).  Variables rescaled by single-row caps."""
    n = len(obj)
    cap = np.array([min(1.0, (1 + eps) / max(float(r[j]) for r in rows)) for j in range(n)])
    A = np.array([[float(r[j]) * cap[j] for j in range(n)] for r in rows])
    c = -np.asarray(obj, float) * cap
    kw = dict(bounds=[(0, None)] * n, method='highs', A_eq=cap[None, :], b_eq=[1.0])
    if mode == 'exact':
        kw.update(A_eq=np.vstack([A, cap[None, :]]), b_eq=np.ones(len(rows) + 1))
    if mode == 'band':       # fallback when equality rows are numerically fragile (uniform is feasible)
        mode = 'two'
    if mode == 'two':
        kw.update(A_ub=np.vstack([A, -A]), b_ub=np.r_[np.full(len(rows), 1 + eps), np.full(len(rows), eps - 1)])
    if mode == 'caps':
        kw.update(A_ub=A, b_ub=np.full(len(rows), 1 + eps))
    res = linprog(c, **kw)
    if res.status and mode == 'exact':
        return dir_lp(rows, obj, 1e-7, 'band')
    if res.status:
        return None, None
    mu = res.x * cap
    return float(np.dot(obj, mu)), mu


def radial_direction(cases):
    """Support function of the column (and balanced) shadow in the radial direction v(x0), over ALL laws:
    for radial F, symmetrizing around x0 is free, so rho-laws give the global sup of E_mu F (LP duality = pin majorants).
    Ratios weak/exact are the radial gauge; 'caps' keeps only upper caps (nonnegative pin-cylinder majorants)."""
    print('  radial support functions: sup E_mu omega_T(x0, .) over all laws (exact pins through 2s vs eps = 1/16 through B)')
    for (m, B) in cases:
        s = B // 2
        t0 = time.time()
        parts, U, rows = rho_setup_rows(m, B)
        qs = [q for (q, _, _, _) in pin_types(m, B)]
        rows2s = [r for r, q in zip(rows, qs) if q <= 2 * s]
        Fcol = np.array([(-0.5) ** (m - len(r)) for r in parts])
        dirs = [('col', Fcol)]
        if m <= 14:
            Wz = zon(m)[1]
            dirs.append(('bal', Wz[parts.index(((m + 1) // 2, m // 2))]))
        out = []
        for name, F in dirs:
            for sg in (1, -1):
                ex, _ = dir_lp(rows2s, sg * F, 0.0, 'exact')
                exB = dir_lp(rows, sg * F, 0.0, 'exact')[0] if len(rows2s) < len(rows) else ex
                tw, muw = dir_lp(rows, sg * F, EPS, 'two')
                cp, _ = dir_lp(rows, sg * F, EPS, 'caps')
                err = pin_err({'rows': rows}, muw)
                out.append(f'{"+" if sg > 0 else "-"}{name}: exact {ex:.4g} (thru B {exB / ex:.3f}), two-sided {tw:.4g} (x{tw / ex:.3f}, err {err:.4f}), '
                           f'caps {cp:.4g} (x{cp / ex:.3f})')
        print(f'    m={m:2d} B={B} s={s} orbits={len(rows)}: ' + ' | '.join(out) + f'  ({time.time() - t0:.0f}s)', flush=True)


def all_law_directions(m, B, ndir=12, seed=3):
    """All laws (no symmetry), small m: support functions of the column shadow in random directions
    F_u(x) = sum_k c_k omega_col(x, y_k), exact pins through 2s versus eps = 1/16 (two-sided, caps) through B.
    max_u (weak/exact) is a lower bound for the column gauge; radial directions are the k = 1 case."""
    from scipy.sparse import csr_matrix, vstack
    s = B // 2
    X = [tuple(sorted(tuple(sorted(e)) for e in x)) for x in WG.matchings(list(range(2 * m)))]
    N = len(X)
    pins = {}
    for xi, x in enumerate(X):
        for q in range(1, B + 1):
            for Q in itertools.combinations(x, q):
                pins.setdefault(Q, []).append(xi)
    keys = list(pins)
    r = [k for k, Q in enumerate(keys) for _ in pins[Q]]
    c = [xi for Q in keys for xi in pins[Q]]
    A = csr_matrix((np.ones(len(r)), (r, c)), shape=(len(keys), N))
    Uq = np.array([JC.D(m - len(Q)) / JC.D(m) for Q in keys])
    As = csr_matrix(A.multiply(1 / Uq[:, None]))
    sel2s = np.array([len(Q) <= 2 * s for Q in keys])
    A2s = As[sel2s]

    def lpv(F, mode, eps=EPS):
        kw = dict(bounds=(0, None), method='highs')
        if mode == 'exact':
            kw.update(A_eq=vstack([A2s, csr_matrix(np.ones((1, N)))]), b_eq=np.r_[np.ones(A2s.shape[0]), 1.0])
        else:
            kw.update(A_eq=np.ones((1, N)), b_eq=[1.0])
            if mode == 'two':
                kw.update(A_ub=vstack([As, -As]), b_ub=np.r_[np.full(As.shape[0], 1 + eps), np.full(As.shape[0], eps - 1)])
            else:
                kw.update(A_ub=As, b_ub=np.full(As.shape[0], 1 + eps))
        res = linprog(-F, **kw)
        assert res.status == 0, res.message
        return -res.fun

    def ell(x, y):
        adj = {}
        for u, v in x + y:
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        seen, cnt = set(), 0
        for v0 in range(2 * m):
            if v0 in seen:
                continue
            cnt += 1; st = [v0]; seen.add(v0)
            while st:
                v = st.pop()
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w); st.append(w)
        return cnt
    rng = np.random.default_rng(seed)
    out = []
    for k in range(ndir):
        K = 1 if k < 2 else int(rng.integers(2, 9))
        ys = rng.choice(N, K, replace=False)
        cs = np.array([1.0]) * (1 if k == 0 else -1) if K == 1 else rng.standard_normal(K)
        F = sum(cc * np.array([(-0.5) ** (m - ell(x, X[y])) for x in X]) for cc, y in zip(cs, ys))
        ex, tw, cp = lpv(F, 'exact'), lpv(F, 'two'), lpv(F, 'caps')
        out.append((K, tw / ex, cp / ex))
    print(f'  all laws m={m} B={B} s={s} ({N} matchings, {len(keys)} pins): weak/exact column support ratio by direction')
    for K, a, b in out:
        print(f'      {K} anchor(s): two-sided x{a:.4f}, caps x{b:.4f}')
    print(f'      max over these directions: two-sided x{max(o[1] for o in out):.4f}, caps x{max(o[2] for o in out):.4f}')


def rho_table(cases):
    print('  rho-laws (density an arbitrary function of the overlay type with x0; all pin orbits through B), eps = 1/16')
    for (m, B) in cases:
        s = B // 2
        t0 = time.time()
        sc = rho_setup(m, B, s, (1,) * m)
        sb = rho_setup(m, B, s, ((m + 1) // 2, m // 2))
        out = []
        for name, st, mode in (('col', sc, 'joint'), ('col', sc, 'single'), ('bal', sb, 'single')):
            ts1, muT = maximize(st, EPS, 'tstar', mode=mode)
            out.append(f't*_{name}/{mode} max {ts1:.4g} (its t={t_naive(st, muT):.3g}, err {pin_err(st, muT):.4f})')
        A0c, _ = maximize(sc, 0.0, 'A'); A1c, muc = maximize(sc, EPS, 'A')
        A0b, _ = maximize(sb, 0.0, 'A'); A1b, mub = maximize(sb, EPS, 'A')
        print(f'    m={m:2d} B={B} s={s} #pin orbits={len(sc["rows"])}: A_col exact {A0c:.4f} / eps {A1c:.4f} '
              f'[t*_J {t_star(sc, muc, "joint")[0]:.3g}, eta_rad {gram_radial(sc, muc):.4f}, err {pin_err(sc, muc):.4f}]; '
              f'A_bal exact {A0b:.4f} / eps {A1b:.4f} [eta_rad {gram_radial(sb, mub):.4f}]', flush=True)
        print('       ' + '; '.join(out), flush=True)
        ts, mu = maximize(sc, EPS, 'tstar', mode='joint')
        if ts > 0:
            print(f'       worst-joint-t* certificate y (top types): {certificate(sc, mu, "joint")[1]}', flush=True)
        print(f'       worst radial Gram eta over rho-laws (alternating LP, lower bound): {worst_gram(sc, EPS):.4f}'
              f'  ({time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    t0 = time.time()
    check_A_identity()
    check_cut_identity()
    cases = [(10, 4), (12, 5), (13, 6), (14, 6)] + ([(16, 7)] if BIG else [])
    worst_t_family(cases)
    table(cases)
    check_rho_rows()
    rho_table([(8, 3), (10, 4), (12, 5)] + ([(14, 6)] if BIG else []))
    radial_direction([(10, 4), (12, 5), (14, 6), (16, 7), (18, 8)] + ([(20, 9), (22, 10), (24, 10)] if BIG else []))
    if BIG:
        all_law_directions(6, 2)
    print(f'done in {time.time() - t0:.0f}s')
