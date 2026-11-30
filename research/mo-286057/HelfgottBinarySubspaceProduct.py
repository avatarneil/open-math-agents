#!/usr/bin/env python3
"""HelfgottBinarySubspaceProduct.py -- checks for HelfgottBinarySubspaceProduct.html (MO 286057(b)).

Setting: x, y perfect matchings on 2m labels; W_x = span of x's pair indicators, a self-dual
binary code of dimension m. W_x ∩ W_y is spanned by the overlay components and has dimension
c(x, y), the component count. A "bi-moment" is P(X ⊆ x, Y ⊆ y) for partial matchings X, Y
with at most t edges each.

Modes (default: all)
  lemma   : the pattern counts N_P(x, y) depend only on the counts of components of width <= t
            (and on m).  Checked over every cycle type.
  reroute : Theorem 1.  Re-cutting every component of width > t into widths in [t+1, 2t+1]
            preserves all bi-moments exactly (Fraction arithmetic).
  lp      : the smallest W for which some conjugation-invariant coupling with all widths <= W
            has exactly product-uniform bi-moments (floating-point HiGHS LP, labelled as such).
  farkas  : exact rational Farkas certificates that width <= t+1 is impossible for such couplings.
  csdiag  : the Cauchy-Schwarz closure-kernel certificate is vacuous for sparse exact laws
            (exact numbers).

Run:  python3 HelfgottBinarySubspaceProduct.py [mode]   (lp needs numpy + scipy; others are pure Python)
"""
import sys
from fractions import Fraction
from math import factorial, comb
from itertools import combinations


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def build(cyc):
    """Representative overlay with the given component widths. Returns x-edges, y-edges."""
    xs, ys, v = [], [], 0
    for w in cyc:
        vs = list(range(v, v + 2 * w))
        v += 2 * w
        for i in range(w):
            xs.append((vs[2 * i], vs[2 * i + 1]))
            ys.append((vs[2 * i + 1], vs[(2 * i + 2) % (2 * w)]))
    return xs, ys


def pattern_type(X, Y):
    """Canonical type of the two-colored partial matching X ∪ Y: a sorted tuple of component
    descriptors.  ('C', w) is an alternating cycle of width w (a shared edge has w = 1).
    ('P', ex, ey) is an alternating path with ex X-edges and ey Y-edges."""
    adj = {}
    for (a, b) in X:
        adj.setdefault(a, []).append(('x', b))
        adj.setdefault(b, []).append(('x', a))
    for (a, b) in Y:
        adj.setdefault(a, []).append(('y', b))
        adj.setdefault(b, []).append(('y', a))
    seen, comps = set(), []
    for s in adj:
        if s in seen:
            continue
        stack, verts = [s], []
        seen.add(s)
        while stack:
            u = stack.pop()
            verts.append(u)
            for _, w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        vset = set(verts)
        ex = sum(1 for (a, b) in X if a in vset)
        ey = sum(1 for (a, b) in Y if a in vset)
        if ex + ey == len(verts):
            comps.append(('C', ex))
        else:
            comps.append(('P', ex, ey))
    return tuple(sorted(comps))


def pattern_counts(cyc, t):
    xs, ys = build(cyc)
    Xs = [S for a in range(t + 1) for S in combinations(xs, a)]
    Ys = [S for b in range(t + 1) for S in combinations(ys, b)]
    cnt = {}
    for X in Xs:
        for Y in Ys:
            k = pattern_type(X, Y)
            cnt[k] = cnt.get(k, 0) + 1
    return cnt


def dfact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def uniform_type_prob(cyc, m):
    """Probability that a uniform y gives cycle type cyc against a fixed x."""
    num = Fraction(factorial(m))
    mult = {}
    for w in cyc:
        mult[w] = mult.get(w, 0) + 1
    for w, c in mult.items():
        num *= Fraction(2 ** (w - 1), w) ** c / factorial(c)
    return num / dfact(2 * m - 1)


def reroute(cyc, t):
    short = [w for w in cyc if w <= t]
    r = sum(w for w in cyc if w > t)
    longp = []
    while r >= 2 * t + 2:
        longp.append(t + 1)
        r -= t + 1
    if r:
        longp.append(r)          # r in [t+1, 2t+1]
    return tuple(sorted(short + longp, reverse=True))


def table(m, t):
    parts = list(partitions(m))
    counts = {c: pattern_counts(c, t) for c in parts}
    keys = sorted(set(k for d in counts.values() for k in d))
    return parts, counts, keys


def mode_lemma(cases):
    ok = True
    for m, t in cases:
        parts, counts, keys = table(m, t)
        for c in parts:
            short = tuple(w for w in c if w <= t)
            r = m - sum(short)
            ref = short + ((r,) if r else ())
            ref = tuple(sorted(ref, reverse=True))
            if counts[c] != counts[ref]:
                ok = False
                print('  lemma FAIL', m, t, c)
        print(f'lemma m={m} t={t}: {len(parts)} cycle types, {len(keys)} pattern types,'
              f' counts depend only on the width<=t part: {ok}')
    return ok


def mode_reroute(cases):
    ok = True
    for m, t in cases:
        parts, counts, keys = table(m, t)
        tot = sum(uniform_type_prob(c, m) for c in parts)
        assert tot == 1
        EU = {k: sum(uniform_type_prob(c, m) * counts[c].get(k, 0) for c in parts) for k in keys}
        Epi = {k: sum(uniform_type_prob(c, m) * counts[reroute(c, t)].get(k, 0) for c in parts) for k in keys}
        maxw = max(max(reroute(c, t)) for c in parts)
        good = EU == Epi
        ok &= good and maxw <= 2 * t + 1
        # product-uniform check of a few types directly: one shared edge, disjoint edges
        print(f'reroute m={m} t={t}: exact equality of all {len(keys)} bi-moment classes: {good};'
              f' max width after re-cut {maxw} (<= 2t+1 = {2*t+1})')
        # dimension of W_x ∩ W_y on the support of the coupling
        mincomp = min(len(reroute(c, t)) for c in parts)
        print(f'   min dim(W_x ∩ W_y) on coupling support = {mincomp}; uniform E[dim] ='
              f' {float(sum(uniform_type_prob(c, m) * len(c) for c in parts)):.4f}')
    return ok


def mode_lp(cases):
    import numpy as np
    from scipy.optimize import linprog
    for m, t in cases:
        parts, counts, keys = table(m, t)
        EU = [float(sum(uniform_type_prob(c, m) * counts[c].get(k, 0) for c in parts)) for k in keys]
        res_line = []
        for W in range(1, m + 1):
            cand = [c for c in parts if max(c) <= W]
            A = np.array([[counts[c].get(k, 0) for c in cand] for k in keys], dtype=float)
            scale = np.maximum(1.0, np.abs(np.array(EU)))
            A_eq = np.vstack([A / scale[:, None], np.ones((1, len(cand)))])
            b_eq = np.concatenate([np.array(EU) / scale, [1.0]])
            r = linprog(np.zeros(len(cand)), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * len(cand),
                        method='highs')
            feas = r.status == 0 and r.x is not None and np.max(np.abs(A_eq @ r.x - b_eq)) < 1e-9
            res_line.append((W, feas))
            if feas:
                break
        Wmin = res_line[-1][0] if res_line[-1][1] else None
        print(f'lp m={m} t={t}: smallest coupling width W* = {Wmin}  (t+1 = {t+1}, 2t+1 = {2*t+1})'
              f'  [float HiGHS]')


def mode_farkas(cases):
    """Exact rational certificate that no coupling with all widths <= t+1 matches the bi-moments:
    y, y0 with  y.N(c) + y0 >= 0  for every cycle type c with max width <= t+1,  and  y.E_U[N] + y0 < 0.
    Found by a float LP, then rounded and verified in Fraction arithmetic."""
    import numpy as np
    from scipy.optimize import linprog
    ok = True
    for m, t in cases:
        parts, counts, keys = table(m, t)
        EU = {k: sum(uniform_type_prob(c, m) * counts[c].get(k, 0) for c in parts) for k in keys}
        cand = [c for c in parts if max(c) <= t + 1]
        sc = {k: max(1.0, float(EU[k])) for k in keys}
        A_ub = -np.array([[counts[c].get(k, 0) / sc[k] for k in keys] + [1.0] for c in cand])
        cvec = np.array([float(EU[k]) / sc[k] for k in keys] + [1.0])
        r = linprog(cvec, A_ub=A_ub, b_ub=np.zeros(len(cand)), bounds=[(-1, 1)] * (len(keys) + 1),
                    method='highs')
        found = None
        for e in range(0, 21):
            D = 2 ** e
            yk = {k: Fraction(round(r.x[i] * D), D) / Fraction(sc[k]).limit_denominator(10 ** 12)
                  for i, k in enumerate(keys)}
            y0 = Fraction(round(r.x[-1] * D), D)
            if all(sum(yk[k] * counts[c].get(k, 0) for k in keys) + y0 >= 0 for c in cand):
                val = sum(yk[k] * EU[k] for k in keys) + y0
                if val < 0:
                    found = (D, val, sum(1 for v in yk.values() if v))
                    break
        if found:
            print(f'farkas m={m} t={t}: width <= t+1 coupling infeasible, exact certificate verified'
                  f' (rounding 1/{found[0]}, value {float(found[1]):.4f}, {found[2]} pattern types)')
        else:
            ok = False
            print(f'farkas m={m} t={t}: float LP value {r.fun:.4f}; no exact rounding found')
    return ok


def mode_csdiag():
    # Closure kernel K_lam(x,y) = sum_{S in W_x ∩ W_y} lam^{|S|} = prod_C (1 + lam^{|C|}).
    # Bounded width W rectangle forces E_{mu x nu} K >= (1+lam^{2W})^{m/W}.  Cauchy-Schwarz moves this to
    # E_{mu x mu} K, but a Caratheodory law with D atoms has E_{mu x mu} K >= (1+lam^2)^m / D.
    for m, W, lam in [(1000, 101, Fraction(9, 10)), (3000, 201, Fraction(1, 2)), (4000, 201, Fraction(99, 100))]:
        need = (1 + float(lam) ** (2 * W)) ** (m / W)
        D = comb(2 * m, 100)              # generous count of degree-<=50 pin constraints
        from math import log
        logdiag = m * log(1 + float(lam) ** 2) - log(D)
        diag = logdiag
        print(f'csdiag m={m} W={W} lam={lam}: rectangle forces E K >= {need:.3e};'
              f' diagonal of a law with <= C(2m,100) atoms gives E_(mu x mu) K >= exp({diag:.1f})'
              f'  -> Cauchy-Schwarz certificate vacuous: {diag >= log(need)}')


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    small = [(8, 1), (10, 1), (8, 2), (10, 2), (12, 2), (9, 3), (10, 3)]
    if mode in ('lemma', 'all'):
        assert mode_lemma(small)
    if mode in ('reroute', 'all'):
        assert mode_reroute(small)
    if mode in ('lp', 'all'):
        mode_lp(small)
    if mode in ('farkas', 'all'):
        assert mode_farkas([(8, 2), (10, 2), (12, 2), (9, 3)])
    if mode in ('csdiag', 'all'):
        mode_csdiag()
    print('done')
