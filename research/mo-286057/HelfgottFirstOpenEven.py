"""First open even orders for two independent weak matching images (MO 286057(b)).

Setting as in HelfgottTwoImageGiant.py: N=2m, a fixed red matching, and a
random blue matching. The relative law of two independent permutation laws
with 100-tuple errors 1/16 has relative tuple error delta <= 1/256. A giant
is a component with more than 0.9N vertices, i.e. a cycle with at least
g(m) red pairs, g(m) = least j with 2j > 1.8m. The archived sieve gives a
giant for every even N <= 204 and exact giant-free relative laws for
N = 220, 222, 224 and N >= 226. This file proves:

  (1) Exact giant-free relative witnesses at N = 212, 214, 216, 218.
      Every one is a law on cycle profiles. Its binomial moments
      E prod_j binom(C_j, a_j) of weight sum j a_j <= 50 equal the uniform
      ones exactly, and no profile in its support has a part >= g(m).
      MatchingSharpLaw.lean lifts such profile laws to exact 100-tuple
      relative permutation laws, so the relative-marginal method cannot
      decide these orders. The relative-marginal gap shrinks from 206..218
      to 206..210.

  (2) Floating-point evidence only. The same family reaches an exact,
      giant-free optimum at N = 210 (t = 15). At N = 206 and 208 it stays
      positive for every t that was tried. See --scan.

Notation. b(L) = prod_j (2j)^(-c_j)/c_j! for a multiset L with c_j parts j.
The uniform profile law is K_m b(profile), with K_m = 4^m/binom(2m,m). The
uniform moment of a test multiset T is R_|T| b(T), with
R_w = prod_{i<w} 2(m-i)/(2(m-i)-1).

Family A (tiny-uniform). Fix t < 50. Split a profile into its tiny part A
(parts <= t, weight s), its medium part M (parts in (t,50]), and the rest
r = m-s-|M|. The rest is 0, a single part in (50, g), or two parts > 50.
A single part >= 102 can always be split into two parts > 50 without
changing any test. The law is mu(A,M,rest) = b(A) phi(s,M,r). Write a_s for
the coefficient of z^s in exp(sum_{j<=t} z^j/(2j)). The factorial-moment
identity sum_{|A|=s} b(A) prod binom(c_j(A), t_j) = b(T') a_{s-|T'|}
holds for tiny T'. It turns the test T = T' + T_med into
    sum phi(s,M,r) a_{s-w} F_{T_med}(M) = R_{w+|T_med|} b(T_med),
with w=|T'| and F_T(M) = prod binom(c_j(M), t_j). This is one linear
equation per (w, T_med). Tests never see parts > 50. The uniform law is
phi = K_m b(M) rho(r), so the family contains it. Here phi is solved over
Q on the support of a floating-point vertex. All equalities and phi >= 0
are then checked exactly.

Family B (bidirectional surgery). This extends the move set of
HelfgottTwoImageGiant.surgery_system. Start from the uniform law. For small
profiles A of weight s < f, with all parts < f automatically, move signed
mass x*b(A) between (A, r) and (A, j, r-j), where f <= j <= r-j and j <= 50.
At forced s, where r is a giant that cannot be split, (A,r) is emptied.
At other s, (A,r) may give or receive mass, its total must stay >= 0, and
each two-part cell may lose at most its own uniform mass. Only tests
T' + {j0} with a medium j0 change, since |T'| <= 50-j0 < f. Their change is
proportional to sum x * mult_{j0} * a_{s-|T'|}, with a_s = binom(2s,s)/4^s.
Every such sum is set to zero.

Remark on tolerance. Tolerance witnesses (delta > 0) must also meet every
induced cylinder test P(B restricted to y = P) for |y| <= 100. For
approximate moments these are signed inclusion-exclusion sums. The
inclusion-moment LP with delta > 0 is therefore only a relaxation for
lower bounds. It is not a source of certified witnesses, which must be
exact.

Run with no options to verify (1) over Q, which takes about 10 seconds.
Run --scan for the floating-point family-A table, which needs SciPy.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial


def giant_threshold(m):
    return next(j for j in range(m + 1) if 20 * j > 18 * m)


def partitions(n, lo, hi):
    out = []

    def rec(n, mn, cur):
        if n == 0:
            out.append(tuple(cur))
            return
        for k in range(mn, min(n, hi) + 1):
            cur.append(k)
            rec(n - k, k, cur)
            cur.pop()

    rec(n, lo, [])
    return out


def b_weight(T):
    r = Fr(1)
    for j, k in Counter(T).items():
        r /= (2 * j) ** k * factorial(k)
    return r


def moment_ratios(m, budget):
    R = [Fr(1)]
    for j in range(budget):
        R.append(R[-1] * Fr(2 * (m - j), 2 * (m - j) - 1))
    return R


def tiny_coefficients(m, t):
    a = [Fr(0)] * (m + 1)
    a[0] = Fr(1)
    for n in range(1, m + 1):
        a[n] = sum(a[n - j] for j in range(1, min(t, n) + 1)) / (2 * n)
    return a


def exact_basis_solve(rows, rhs, support):
    """Solve rows restricted to support exactly; require a unique solution."""
    M = [[row.get(j, Fr(0)) for j in support] + [b] for row, b in zip(rows, rhs)]
    piv, R = [], 0
    for c in range(len(support)):
        p = next((i for i in range(R, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[R], M[p] = M[p], M[R]
        pv = M[R][c]
        M[R] = [e / pv for e in M[R]]
        for i in range(len(M)):
            if i != R and M[i][c] != 0:
                f = M[i][c]
                M[i] = [e - f * q for e, q in zip(M[i], M[R])]
        piv.append(c)
        R += 1
    if any(M[i][-1] != 0 for i in range(R, len(M))):
        raise ArithmeticError("inconsistent basis")
    if len(piv) != len(support):
        raise ArithmeticError("basis not unique")
    return {support[c]: M[r][-1] for r, c in enumerate(piv)}


# ---------- family A ----------

def family_a(m, t, budget=50):
    g = giant_threshold(m)
    a = tiny_coefficients(m, t)
    R = moment_ratios(m, budget)
    K = Fr(4 ** m, comb(2 * m, m))

    def rest_ok(r):  # uniform mass of giant-free completions of the rest
        if r == 0:
            return Fr(1)
        v = Fr(1, 2 * r) if (budget < r < g or r >= 2 * budget + 2) else Fr(0)
        for j in range(budget + 1, r // 2 + 1):
            if r - j > budget:
                v += Fr(1, 4 * j * (r - j) * (1 + (2 * j == r)))
        return v

    V = []
    for s in range(m + 1):
        for W in range(m - s + 1):
            r = m - s - W
            if (r != 0 and r <= budget) or rest_ok(r) == 0:
                continue
            for M in partitions(W, t + 1, budget):
                V.append((s, M, r))
    tests = [(w, T) for W in range(budget + 1) for T in partitions(W, t + 1, budget)
             for w in range(budget - W + 1)]
    rows, rhs = [], []
    for w, T in tests:
        cT = Counter(T)
        row = {}
        for i, (s, M, r) in enumerate(V):
            if s < w:
                continue
            cM = Counter(M)
            f = 1
            for j, k in cT.items():
                f *= comb(cM[j], k)
            if f:
                row[i] = a[s - w] * f
        rows.append(row)
        rhs.append(R[w + sum(T)] * b_weight(T) / K)  # variables are phi/K
    return V, rows, rhs, rest_ok, K


def verify_family_a(m, t):
    import numpy as np
    from scipy.optimize import linprog
    V, rows, rhs, rest_ok, K = family_a(m, t)
    A = np.zeros((len(rows), len(V)))
    for i, row in enumerate(rows):
        for j, v in row.items():
            A[i, j] = float(v / rhs[i])
    res = linprog(np.zeros(len(V)), A_eq=A, b_eq=np.ones(len(rows)),
                  bounds=(0, None), method="highs-ds")
    if res.status != 0:
        raise ArithmeticError(res.message)
    top = max(res.x)
    support = [i for i, x in enumerate(res.x) if x > 1e-14 * top]
    x = exact_basis_solve(rows, rhs, support)
    if any(v < 0 for v in x.values()):
        raise ArithmeticError("negative mass")
    for row, b in zip(rows, rhs):
        if sum(row.get(j, 0) * v for j, v in x.items()) != b:
            raise ArithmeticError("moment equality failed")
    g = giant_threshold(m)
    for i in x:
        s, M, r = V[i]
        assert all(p < g for p in M) and rest_ok(r) > 0
    return {V[i]: v for i, v in x.items() if v}


# ---------- family B ----------

def family_b(m, first, budget=50):
    a = [Fr(comb(2 * s, s), 4 ** s) for s in range(m + 1)]
    g = giant_threshold(m)
    cells, lower = [], []
    for s in range(first):
        r = m - s
        for j in range(first, min(budget, r // 2) + 1):
            k = r - j
            cells.append((s, j, k))
            lower.append(-Fr(1, 4 * j * k * (1 + (j == k))))
    eq, ub = [], []
    for s in range(first):
        r = m - s
        row = {i: Fr(1) for i, c in enumerate(cells) if c[0] == s}
        (eq if g <= r < 2 * (budget + 1) else ub).append((row, Fr(1, 2 * r)))
    for j0 in range(first, budget + 1):
        for w in range(budget - j0 + 1):
            row = {}
            for i, (s, j, k) in enumerate(cells):
                mult = (j == j0) + (k == j0)
                if mult and s >= w:
                    row[i] = mult * a[s - w]
            eq.append((row, Fr(0)))
    return cells, lower, eq, ub


def verify_family_b(m, first):
    import numpy as np
    from scipy.optimize import linprog
    cells, lower, eq, ub = family_b(m, first)
    n = len(cells)

    def dense(rs):
        A = np.zeros((len(rs), n))
        for i, (row, _) in enumerate(rs):
            for j, v in row.items():
                A[i, j] = float(v)
        return A
    res = linprog(np.zeros(n), A_ub=dense(ub), b_ub=[float(b) for _, b in ub],
                  A_eq=dense(eq) * 1000, b_eq=[1000 * float(b) for _, b in eq],
                  bounds=[(float(l), None) for l in lower], method="highs-ds")
    if res.status != 0:
        raise ArithmeticError(res.message)
    x = res.x
    fixed = {i: lower[i] for i in range(n) if abs(x[i] - float(lower[i])) < 1e-12}
    active = [(r, b) for r, b in ub
              if abs(sum(float(v) * x[j] for j, v in r.items()) - float(b)) < 1e-12]
    free = [i for i in range(n) if i not in fixed]
    rows = [{j: v for j, v in r.items() if j not in fixed} for r, _ in eq + active]
    rhs = [b - sum(v * fixed[j] for j, v in r.items() if j in fixed) for r, b in eq + active]
    # free variables at zero are allowed: solve on all free and accept any exact solution
    sol = dict(fixed)
    free_support = [i for i in free if abs(x[i]) > 1e-15]
    sol.update(exact_basis_solve(rows, rhs, free_support))
    X = [sol.get(i, Fr(0)) for i in range(n)]
    for r, b in eq:
        assert sum(v * X[j] for j, v in r.items()) == b
    for r, b in ub:
        assert sum(v * X[j] for j, v in r.items()) <= b
    assert all(v >= l for v, l in zip(X, lower))
    return {cells[i]: X[i] for i in range(n) if X[i]}


# ---------- floating-point scan (family A, minimise giant mass) ----------

def scan(m, t, delta, budget=50):
    import numpy as np
    from math import exp, lgamma, log
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix, vstack
    g = giant_threshold(m)
    a = [float(v) for v in tiny_coefficients(m, t)]
    lR = [0.0]
    for j in range(budget):
        lR.append(lR[-1] + log(2 * (m - j) / (2 * (m - j) - 1)))
    lK = m * log(4) - log(comb(2 * m, m))

    def lb(T):
        return sum(-k * log(2 * j) - lgamma(k + 1) for j, k in Counter(T).items())

    def rest(r):
        if r == 0:
            return 1.0, 0.0
        ok = 1 / (2 * r) if (budget < r < g or r >= 2 * budget + 2) else 0.0
        gi = 1 / (2 * r) if g <= r <= 2 * budget + 1 else 0.0
        for j in range(budget + 1, r // 2 + 1):
            if r - j > budget:
                ok += 1 / (4 * j * (r - j) * (1 + (2 * j == r)))
        return ok, gi

    def subs(M):
        items = sorted(Counter(M).items())
        out = []

        def rec(i, cur, wt, mult):
            if i == len(items):
                out.append((tuple(cur), mult))
                return
            j, c = items[i]
            for k in range(c + 1):
                if wt + k * j > budget:
                    break
                rec(i + 1, cur + [j] * k, wt + k * j, mult * comb(c, k))
        rec(0, [], 0, 1)
        return out
    tests = {}
    for W in range(budget + 1):
        for T in partitions(W, t + 1, budget):
            for w in range(budget - W + 1):
                if w or T:
                    tests[(w, T)] = len(tests)
    rows, cols, vals, mass, giant = [], [], [], [], []
    for s in range(m + 1):
        for W in range(m - s + 1):
            r = m - s - W
            if r and r <= budget:
                continue
            ok, gi = rest(r)
            for M in partitions(W, t + 1, budget):
                base0 = exp(lK + lb(M))
                for flag, part in ((0, ok), (1, gi)):
                    if part <= 0:
                        continue
                    vi = len(mass)
                    base = base0 * part
                    mass.append(base * a[s])
                    giant.append(flag)
                    for T, mult in subs(M):
                        WT, lbt = sum(T), lb(T)
                        for w in range(min(s, budget - WT) + 1):
                            if w or T:
                                rows.append(tests[(w, T)])
                                cols.append(vi)
                                vals.append(base * mult * a[s - w] * exp(-lR[w + WT] - lbt))
    A = csr_matrix((vals, (rows, cols)), shape=(len(tests), len(mass)))
    mass, giant = np.array(mass), np.array(giant, float)
    if delta == 0:
        res = linprog(mass * giant, A_eq=vstack([A, csr_matrix(mass[None, :])]),
                      b_eq=np.ones(len(tests) + 1), bounds=(0, None), method="highs")
    else:
        nt = len(tests)
        res = linprog(mass * giant, A_ub=vstack([A, -A]),
                      b_ub=np.concatenate([np.full(nt, 1 + delta), np.full(nt, delta - 1)]),
                      A_eq=csr_matrix(mass[None, :]), b_eq=[1.0], bounds=(0, None),
                      method="highs")
    return len(mass), len(tests), res.status, res.fun


def self_test():
    # factorial-moment identity for tiny parts, small sizes
    for t in (1, 2, 3):
        a = tiny_coefficients(12, t)
        for s in range(9):
            for T in [(), (1,), (1, 1), (2,), (1, 2), (3,)]:
                if any(p > t for p in T) or sum(T) > s:
                    continue
                lhs = Fr(0)
                for A in partitions(s, 1, t):
                    cA = Counter(A)
                    f = 1
                    for j, k in Counter(T).items():
                        f *= comb(cA[j], k)
                    lhs += b_weight(A) * f
                assert lhs == b_weight(T) * a[s - sum(T)]


def main():
    ap = ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--scan", action="store_true")
    args = ap.parse_args()
    self_test()
    if args.scan:
        # t = 13 rows of the HTML table take about 150 s each and are omitted here.
        cases = [(m, t, 0) for m in (103, 104) for t in (25, 20, 17, 15)]
        cases += [(103, t, 1 / 256) for t in (25, 20, 17, 15)]
        cases += [(105, t, 0) for t in (25, 20, 17, 16, 15)] + [(106, 20, 0)]
        for m, t, d in cases:
            nv, nt, st, val = scan(m, t, d)
            print(f"N={2*m} t={t} delta={d:.5f}: {nv} vars, {nt} tests, "
                  f"status {st}, min giant mass {val:.6f}", flush=True)
        return
    for m, t in [(106, 30), (107, 40)]:
        x = verify_family_a(m, t)
        print(f"N={2*m}: family A (t={t}) exact giant-free law, {len(x)} support cells")
    for m, f in [(108, 27), (109, 26)]:
        x = verify_family_b(m, f)
        print(f"N={2*m}: family B (first={f}) exact giant-free law, {len(x)} transfers")


if __name__ == "__main__":
    main()
