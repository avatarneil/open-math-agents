#!/usr/bin/env python3
"""Delsarte LP for MathOverflow 286057(b): two IID matchings from a design.

Setting. Fix the red matching R on 2m points and let pi be t-wise uniform.
Then M = pi(R) is uniform on every event about at most s = floor(t/2) edges,
because an edge {a,b} lies in M iff pi^{-1}(a), pi^{-1}(b) form a red pair,
and t-wise uniformity of pi is equivalent to that of pi^{-1}. Conversely any
such matching law mu comes from a t-wise uniform permutation, by choosing a
uniform transporter of R onto M (the argument in MatchingCycleSurgery.lean).
So part (b), for X = pi_1(R) and Y = pi_2(R), asks about the cycle type of
X u Y for X, Y IID from an s-design mu in the perfect-matching association
scheme (Gelfand pair (S_2m, B_m)). Classes are partitions rho of m, where a
component of X u Y with 2j vertices is a part j and a common edge is the part 1.

Delsarte constraints on the inner distribution a_rho = P(type(X,Y) = rho):
  a >= 0, sum a = 1, and for every nu |- m
      sum_rho a_rho omega^nu(rho) = (|Omega| / d_nu) ||E_nu mu||^2 >= 0,
  with equality when 1 <= m - nu_1 <= s. This is because the span of the
  products of at most s edge indicators is the sum of the V_{2nu} with
  nu_1 >= m - s. Here omega^nu is the zonal spherical function, which comes
  from the zonal polynomial Z_nu = J_nu^{(2)} by
      Z_nu = |B_m| sum_rho z_{2rho}^{-1} omega^nu(rho) p_rho.

Every omega below is exact. It comes from Gram-Schmidt in the monomial basis
under the alpha = 2 Hall inner product <p_l, p_k> = delta z_l 2^{l(l)}, and
orthogonality and class sizes are re-checked exactly. The LP itself is solved
in floating point. Lower bounds are certified by exact rational dual
solutions, and the reported zero-giant points are exact rational primal
solutions.

Results (m <= 16, i.e. N <= 32; run with --cap). The least cap L on the
number of red edges per component that the LP still allows, with an exact
feasible point (cap L-1 exactly refuted by a dual certificate):
  s=1: 2 (m even) / 3 (m odd);  s=2: 4 for 7 <= m <= 16;
  s=3: 6-7 for 12 <= m <= 16;   s=4: 11 -> 10, still falling at m = 16.
So for every s <= 3 the Delsarte LP is inconclusive about giant components.
It admits inner distributions with all components of size O(s), matching the
part (a) bound, and cannot by itself force a giant for t >= 2.

Usage: python3 MatchingAssociationBounds.py [--mmax 12] [--smax 3] [--cap]
"""

import argparse
from fractions import Fraction
from functools import lru_cache
from math import factorial, prod
from collections import Counter

import numpy as np
from scipy.optimize import linprog


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def zee(lam):
    c = Counter(lam)
    return prod(k ** v * factorial(v) for k, v in c.items())


def maps_count(mu, lam):
    """# maps f: parts of mu -> rows of lam with row sums lam (coef of m_lam in p_mu)."""
    lam = tuple(lam)

    @lru_cache(maxsize=None)
    def go(i, rem):
        if i == len(mu):
            return 1 if all(r == 0 for r in rem) else 0
        tot = 0
        for j, r in enumerate(rem):
            if r >= mu[i]:
                tot += go(i + 1, rem[:j] + (r - mu[i],) + rem[j + 1:])
        return tot

    return go(0, lam)


def zonal_spherical(m):
    """Return (parts, omega) with omega[nu][rho] exact Fractions."""
    parts = sorted(partitions(m))  # lex ascending: (1^m) ... (m); extends dominance
    idx = {p: i for i, p in enumerate(parts)}
    n = len(parts)
    # m_lambda in p basis, from top (m) downward.
    mono = [None] * n
    for i in range(n - 1, -1, -1):
        mu = parts[i]
        vec = [Fraction(0)] * n
        vec[i] = Fraction(1)
        for j in range(i + 1, n):
            r = maps_count(mu, parts[j])
            if r:
                vec = [a - r * b for a, b in zip(vec, mono[j])]
        d = prod(factorial(v) for v in Counter(mu).values())
        mono[i] = [a / d for a in vec]
    w = [Fraction(zee(p) * 2 ** len(p)) for p in parts]

    def ip(u, v):
        return sum(a * b * c for a, b, c in zip(u, v, w) if a and b)

    jack, norms = [], []
    for i in range(n):
        v = list(mono[i])
        for q, nq in zip(jack, norms):
            c = ip(mono[i], q) / nq
            if c:
                v = [a - c * b for a, b in zip(v, q)]
        jack.append(v)
        norms.append(ip(v, v))
    hyper = factorial(m) * 2 ** m
    one = idx[(1,) * m]
    omega = {}
    for i, nu in enumerate(parts):
        base = jack[i][one] * hyper
        omega[nu] = {rho: jack[i][idx[rho]] * zee(rho) * 2 ** len(rho) / base for rho in parts}
    return parts, omega


def hook_dim(lam):
    n = sum(lam)
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])]
    h = prod(lam[i] - j + conj[j] - i - 1 for i in range(len(lam)) for j in range(lam[i]))
    return factorial(n) // h


def verify(m, parts, omega):
    hyper = factorial(m) * 2 ** m
    size = {rho: Fraction(hyper, zee(rho) * 2 ** len(rho)) for rho in parts}
    total = prod(range(1, 2 * m, 2))
    assert sum(size.values()) == total
    for nu in parts:
        assert omega[nu][(1,) * m] == 1
    assert all(v == 1 for v in omega[(m,)].values())
    for a in parts:
        for b in parts:
            s = sum(size[r] * omega[a][r] * omega[b][r] for r in parts)
            d = hook_dim(tuple(2 * x for x in a))
            assert s == (Fraction(total, d) if a == b else 0), (a, b)
    return size


def solve_lp(m, s, parts, omega, cost):
    nontriv = [nu for nu in parts if nu != (m,)]
    eq = [nu for nu in nontriv if m - nu[0] <= s]
    ineq = [nu for nu in nontriv if m - nu[0] > s]
    W = lambda nu: [float(omega[nu][r]) for r in parts]
    A_eq = np.array([[1.0] * len(parts)] + [W(nu) for nu in eq])
    b_eq = np.array([1.0] + [0.0] * len(eq))
    A_ub = np.array([[-x for x in W(nu)] for nu in ineq]) if ineq else None
    b_ub = np.zeros(len(ineq)) if ineq else None
    c = np.array([float(cost[r]) for r in parts])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                  bounds=[(0, None)] * len(parts), method="highs")
    assert res.status == 0, res.message
    # Exact dual certificate: y0 + sum_eq y_nu w_nu + sum_ineq z_nu w_nu <= cost, z >= 0.
    yeq = res.eqlin.marginals
    z = -res.ineqlin.marginals if ineq else []
    rat = lambda x: Fraction(x).limit_denominator(10 ** 9)
    ye = {nu: rat(v) for nu, v in zip(eq, yeq[1:])}
    zi = {nu: max(Fraction(0), rat(v)) for nu, v in zip(ineq, z)}
    slack = {r: cost[r] - sum(ye[nu] * omega[nu][r] for nu in eq)
             - sum(zi[nu] * omega[nu][r] for nu in ineq if zi[nu]) for r in parts}
    lower = min(slack.values())  # exact valid lower bound on sum a*cost
    return res.fun, lower, res.x, eq, ineq


def exact_primal(parts, omega, eq, ineq, x, cost, tol=1e-9):
    """Try to round the LP optimum to an exact feasible point; return it or None."""
    supp = [r for r, v in zip(parts, x) if v > tol]
    rows = [[Fraction(1)] * len(supp)] + [[omega[nu][r] for r in supp] for nu in eq]
    rhs = [Fraction(1)] + [Fraction(0)] * len(eq)
    xs = {r: v for r, v in zip(parts, x)}
    for nu in ineq:
        if abs(sum(float(omega[nu][r]) * xs[r] for r in supp)) < 1e-9:
            rows.append([omega[nu][r] for r in supp]); rhs.append(Fraction(0))
    # Gaussian elimination; free variables fixed at rounded float values.
    k = len(supp)
    M = [row + [b] for row, b in zip(rows, rhs)]
    piv, rI = [], 0
    for col in range(k):
        p = next((i for i in range(rI, len(M)) if M[i][col] != 0), None)
        if p is None:
            continue
        M[rI], M[p] = M[p], M[rI]
        inv = 1 / M[rI][col]
        M[rI] = [v * inv for v in M[rI]]
        for i in range(len(M)):
            if i != rI and M[i][col] != 0:
                f = M[i][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[rI])]
        piv.append(col); rI += 1
    if any(all(v == 0 for v in row[:-1]) and row[-1] != 0 for row in M):
        return None
    sol = {}
    free = [c for c in range(k) if c not in piv]
    for c in free:
        sol[c] = Fraction(xs[supp[c]]).limit_denominator(10 ** 6)
    for i, col in enumerate(piv):
        sol[col] = M[i][-1] - sum(M[i][c] * sol[c] for c in free)
    a = {r: Fraction(0) for r in parts}
    for c in range(k):
        a[supp[c]] = sol[c]
    ok = all(v >= 0 for v in a.values()) and sum(a.values()) == 1
    ok = ok and all(sum(a[r] * omega[nu][r] for r in parts) == 0 for nu in eq)
    ok = ok and all(sum(a[r] * omega[nu][r] for r in parts) >= 0 for nu in ineq)
    return a if ok else None


def uniform_giant(size, parts, theta_m):
    tot = sum(size.values())
    return sum(size[r] for r in parts if r[0] >= theta_m) / tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mmin", type=int, default=2)
    ap.add_argument("--mmax", type=int, default=12)
    ap.add_argument("--smax", type=int, default=3)
    ap.add_argument("--cap", action="store_true",
                    help="report the least L with an exact LP-feasible point having all components <= L red edges")
    ap.add_argument("--theta", type=str, default="1/2",
                    help="giant = largest component has > theta * 2m vertices")
    args = ap.parse_args()
    theta = Fraction(args.theta)
    for m in range(args.mmin, args.mmax + 1):
        parts, omega = zonal_spherical(m)
        size = verify(m, parts, omega)
        giant = {r: Fraction(int(r[0] > theta * m)) for r in parts}
        frac = {r: Fraction(r[0], m) for r in parts}
        ug = uniform_giant(size, parts, theta * m + Fraction(1, 10 ** 9))
        print(f"m={m} (N={2*m}), {len(parts)} classes; omega verified exactly; "
              f"uniform P(giant>{theta})={float(ug):.4f}")
        if args.cap:
            caps = []
            for s in range(1, args.smax + 1):
                if s >= m:
                    break
                for L in range(1, m + 1):
                    cost = {r: Fraction(int(r[0] > L)) for r in parts}
                    v, lo, x, eq, ineq = solve_lp(m, s, parts, omega, cost)
                    if lo > 0:
                        continue  # exact dual certificate: some component > L is forced
                    a = exact_primal(parts, omega, eq, ineq, x, cost) if v < 1e-9 else None
                    if a is not None and all(a[r] == 0 for r in parts if r[0] > L):
                        pmax = sum(a[r] for r in parts if r[0] == L)
                        caps.append(f"s={s}: L={L} (cap L-1 refuted exactly; P(comp=L)={float(pmax):.3f})")
                        break
                    caps.append(f"s={s}: L={L} undecided (rounding)")
                    break
            print("   " + " | ".join(caps))
            continue
        for s in range(1, args.smax + 1):
            if s >= m:
                break
            v, lo, x, eq, ineq = solve_lp(m, s, parts, omega, giant)
            v2, lo2, x2, _, _ = solve_lp(m, s, parts, omega, frac)
            line = (f"  s={s} (t={2*s},{2*s+1}): min P(giant)={v:.6f} [exact cert >= {float(lo):.6f}]"
                    f"   min E[largest]/m={v2:.6f} [cert >= {float(lo2):.6f}]")
            if v < 1e-9:
                a = exact_primal(parts, omega, eq, ineq, x, giant)
                if a is not None:
                    sup = {r: a[r] for r in parts if a[r]}
                    line += f"\n     exact zero-giant inner distribution: {dict((str(r), str(q)) for r, q in sup.items())}"
                else:
                    line += "\n     (exact rounding of zero-giant point failed)"
            print(line)


if __name__ == "__main__":
    main()
