"""Audit of HelfgottUpperCellBridge: backtracking, R -> 1, and repaired upper-only bounds.

Run:  python3 -I HelfgottUpperWalkAudit.py      (exact rationals for every asserted bound)

Sections
  [1] Exact uniform lazy-walk divergence: in the one-shore setting (partner cells of
      size 2), the lazy walk A = JKJ has R >= c * N / b^2 (off-diagonal) and
      >= 2^-50 * (#cells) (diagonal).  So R does not tend to 1 at b ~ N^(1/26).
      Brute-force check on small random instances of the exact one-jump identity.
  [2] Repaired delta for relative-only caps:
        one shore (pair switches, k=25, Y^50):  delta1 = 1 - (1-k50)^50 / U
        two shores (lazy weight <= 1/b, trimmed, Y^100): delta2 = 1 - (1-k100)^100 / U
  [3] Chains (UpperCellBridge one-core / two-core) with the repaired deltas.
  [4] AssignedCellLoad terminal floor with the upper-only averaged delta in place of
      the two-sided 47/272.
  [5] Scale/width trade-off: shorter walks at larger b.
"""
from fractions import Fraction as Q
from math import comb
import random

U = Q(17, 16)
L_IND = Q(255, 256)


# ------------------------------------------------------------------ [1]
def _mat(n):
    return [[Q(0)] * n for _ in range(n)]


def _mul(X, Y):
    n = len(X)
    return [[sum(X[i][l] * Y[l][j] for l in range(n)) for j in range(n)] for i in range(n)]


def one_jump_identity(trials=60, seed=7):
    """Pair-cell partner shore, lazy K = D + K' with D = I/2 and K'(x,x') = 1/2 for
    marked co-stubs.  For W = A^k with A = J K J, the exactly-one-jump part
    sum_t (JDJ)^t (JK'J) (JDJ)^(k-1-t) is computed by exact matrix products and
    checked against k 2^-k e_AB / |S| for every pair of distinct cells, and
    against W_AB >= that part.  Then
        sum_{A!=B} W_AB^2 / c_AB >= (k 2^-k)^2 sum e_AB^2/(d_A d_B),
    which under uniform is of order (k 2^-k)^2 rho N / b^2."""
    rng = random.Random(seed)
    for _ in range(trials):
        ncells = rng.randint(2, 4)
        sizes = [rng.randint(2, 4) for _ in range(ncells)]
        stubs = [(c, i) for c in range(ncells) for i in range(sizes[c])]
        idx = {x: n for n, x in enumerate(stubs)}
        extra = rng.randint(0, 5)
        labels = stubs + [("u", j) for j in range(extra)]
        if len(labels) % 2:
            labels.append(("u", extra))
        rng.shuffle(labels)
        co = {}
        for a, b in zip(labels[0::2], labels[1::2]):
            co[a], co[b] = b, a
        n = len(stubs)
        J, D, Kp = _mat(n), _mat(n), _mat(n)
        for x in stubs:
            for y in stubs:
                if x[0] == y[0]:
                    J[idx[x]][idx[y]] = Q(1, sizes[x[0]])
            D[idx[x]][idx[x]] = Q(1, 2)
            if co[x][0] != "u":
                Kp[idx[x]][idx[co[x]]] = Q(1, 2)
        Kfull = [[D[i][j] + Kp[i][j] for j in range(n)] for i in range(n)]
        Al = _mul(_mul(J, D), J)
        Aj = _mul(_mul(J, Kp), J)
        A = _mul(_mul(J, Kfull), J)
        k = rng.randint(2, 5)
        pw = [None] * (k + 1)
        I = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
        pw[0] = I
        for t in range(1, k + 1):
            pw[t] = _mul(pw[t - 1], Al)
        one = _mat(n)
        for t in range(k):
            term = _mul(_mul(pw[t], Aj), pw[k - 1 - t])
            one = [[one[i][j] + term[i][j] for j in range(n)] for i in range(n)]
        full = I
        for _t in range(k):
            full = _mul(full, A)
        for a in range(ncells):
            for b in range(ncells):
                if a == b:
                    continue
                ia = [idx[x] for x in stubs if x[0] == a]
                ib = [idx[x] for x in stubs if x[0] == b]
                m1 = sum(one[i][j] for i in ia for j in ib) / n
                mw = sum(full[i][j] for i in ia for j in ib) / n
                e = sum(1 for x in stubs if x[0] == a and co[x][0] == b)
                assert m1 == k * Q(1, 2) ** k * e / n, (m1, e)
                assert mw >= m1
    return True


def lazy_R_lower(gamma_num, gamma_den, k=25, rho=Q(1, 4)):
    """Exponent of N in the uniform lower bound for R from the one-jump class:
    (k 2^-k)^2 * rho N/(4 b^2) / (E_u sum W)^2, with E_u sum W <= 1 and b = N^gamma.
    Returns (constant, exponent of N)."""
    const = (k * Q(1, 2) ** k) ** 2 * rho / 4
    expo = 1 - 2 * Q(gamma_num, gamma_den)
    return const, expo


# ------------------------------------------------------------------ [2]
_ROOT = {}
def root_excess(m):
    """Rational x >= U^(1/m) - 1 certified by (1+x)^m >= U."""
    if m not in _ROOT:
        x = Q(round((float(U) ** (1 / m) - 1) * 10**10) + 1, 10**10)
        assert (1 + x) ** m >= U
        _ROOT[m] = x
    return _ROOT[m]


def kappa(survival, m):
    """Complement loss: survival = uniform one-step survival, Y^m within the budget."""
    survival = Q(survival)
    return root_excess(m) * (1 - survival) / survival


def delta_one_shore(rho, theta=Q(1), k=25):
    """Pair-switch walk, k steps (2k labels each), Y has <= 2-label terms -> m = 50.
    survival = theta*rho (theta = partner allowed mass, rho = left marked mass)."""
    kap = kappa(Q(theta) * Q(rho), 50)
    return 1 - (1 - kap) ** (2 * k) / U


def delta_two_shore(rho, k=25):
    """Lazy weight <= 1/b, trimmed to simple walks; T^(2k) bound, Y 1-label -> m = 100."""
    kap = kappa(rho, 100)
    return 1 - (1 - kap) ** (4 * k) / U


def delta_pair_individual():
    return 1 - L_IND ** 2 / U


# ------------------------------------------------------------------ [3]
def best_exterior(rho, visits, delta):
    best = None
    for t in range(1, visits + 1):
        loss = sum(Q(t - i, t) * comb(visits, i) * rho**i * (1 - rho)**(visits - i)
                   for i in range(t))
        val = min(Q(1), U * loss) + delta * visits * rho / t
        best = val if best is None else min(best, val)
    return best


def joined_core_split(q, v):
    lo, hi = q, Q(1)
    if (hi - q) ** 2 < hi * v:
        return Q(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        if (mid - q) ** 2 >= mid * v:
            hi = mid
        else:
            lo = mid
    return hi


def chain(rho, d, cores, v=None):
    if cores == 1:
        return 1 - 10 * best_exterior(rho, 51, d)
    return 1 - joined_core_split(2 * d, v) - 10 * best_exterior(rho, 101, d)


def threshold(f, lo=Q(1, 100), hi=Q(99, 100), steps=14):
    if f(hi) <= 0:
        return None
    for _ in range(steps):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi


# ------------------------------------------------------------------ [4]
def assigned_terminal(p, delta):
    """AssignedCellLoad terminal floor 1 - c(10A) delta - 10 E0, upper factor only in E0."""
    q = 1 - p
    cutoff = Q(103, 100)
    depth = 12
    A = p * sum((q * cutoff) ** j for j in range(depth + 1))
    E0 = U * q ** (depth + 1)
    for j in range(1, depth + 1):
        r = 50 // j
        E0 += U * p * q**j * Q(r - 1, r) ** (r - 1) / (r * cutoff ** (j * (r - 1)))
    w = 10 * A
    assert w >= 2
    return 1 - w**2 * delta / (2 * (w - 1)) - 10 * E0


def main():
    one_jump_identity()
    c, e = lazy_R_lower(1, 26)
    print(f"[1] one-jump identity verified exactly on random instances.")
    print(f"    one-shore lazy walk at b=N^(1/26): R >= {float(c):.3e} * N^{e}  -> infinity")
    print(f"    diagonal class: sum_A W_AA^2/c_AA >= 2^-50 * #cells = 2^-50 * Theta(N/b) -> infinity")
    print(f"    two-shore: every class contributes O(N/b^51) -> 0 (lazy weight 1/d_R <= 1/b)")
    print()
    print(f"[2] U^(1/50)-1 <= {float(root_excess(50)):.10f},  U^(1/100)-1 <= {float(root_excess(100)):.10f}")
    print(f"    per-pair individual delta = {float(delta_pair_individual()):.6f};  floor 1-1/U = {float(1-1/U):.6f}")
    for r in (Q(1), Q(7, 10), Q(1, 2), Q(35, 100), Q(1, 4)):
        print(f"    rho={float(r):4.2f}: one-shore delta1={float(delta_one_shore(r)):.5f}"
              f"  (UpperCellBridge claimed {float(1-1/U):.5f} for rho'=1),"
              f"  two-shore delta2={float(delta_two_shore(r)):.5f}")
    print()
    rows = []
    # relative-only one shore, partner without isolates: repaired
    f = lambda r: chain(r, delta_one_shore(r), 1)
    rows.append(("relative, one shore, partner isolate-free (repaired)", threshold(f)))
    f = lambda r: chain(r, delta_one_shore(r, Q(1, 2)), 1)
    rows.append(("relative, one shore, partner allowed mass 1/2 (repaired)", threshold(f)))
    # individual one shore: per-pair beats repaired averaged
    f = lambda r: chain(r, min(delta_pair_individual(), delta_one_shore(r)), 1)
    rows.append(("individual, one shore (per-pair layered/simple path)", threshold(f)))
    # two shores relative, unchanged with trimming
    f = lambda r: chain(r, delta_two_shore(r), 1)
    rows.append(("relative, two shores, one core (trimmed, unchanged)", threshold(f)))
    for name, t in rows:
        print(f"[3] {name:58s} rho >= {float(t):.4f}" if t else f"[3] {name:58s} none")
    certs = [(Q(70, 100), lambda r: delta_one_shore(r), "relative one shore"),
             (Q(35, 100), lambda r: min(delta_pair_individual(), delta_one_shore(r)), "individual one shore"),
             (Q(70, 100), lambda r: delta_two_shore(r), "relative two shores")]
    for rho, dfun, name in certs:
        val = chain(rho, dfun(rho), 1)
        assert val > 0, (name, float(val))
        print(f"    exact: {name}, rho={rho}: delta={float(dfun(rho)):.5f}, liminf P > {float(val):.5f}")
    # the old one-shore relative certificate is no longer valid
    old = chain(Q(26, 100), delta_one_shore(Q(26, 100)), 1)
    assert old <= 0
    print(f"    old certificate rho=0.26 with repaired delta: bound {float(old):.4f} (<= 0, withdrawn)")
    print()
    for p in (Q(60, 100), Q(70, 100), Q(80, 100), Q(90, 100)):
        two = assigned_terminal(p, 1 - Q(15, 16) ** 2 / U)
        up = assigned_terminal(p, delta_one_shore(p))
        print(f"[4] AssignedCellLoad p={float(p):.2f}: two-sided floor {float(two):.5f};"
              f"  upper-only averaged delta={float(delta_one_shore(p)):.5f} floor {float(up):.5f}")
    t = threshold(lambda p: assigned_terminal(p, delta_one_shore(p)), lo=Q(30, 100))
    print(f"    upper-only AssignedCellLoad positive for p >= {float(t):.4f}")
    p = Q(60, 100)
    val = assigned_terminal(p, delta_one_shore(p))
    assert val > Q(43, 100)
    p = Q(42, 100)
    val42 = assigned_terminal(p, delta_one_shore(p))
    assert val42 > 0
    print(f"    exact: p=0.60 floor > 0.43 ({float(val):.5f});  p=0.42 floor {float(val42):.5f} > 0")
    p = Q(36, 100)
    val36 = assigned_terminal(p, delta_one_shore(p))
    assert val36 > 0
    assert assigned_terminal(Q(35, 100), delta_one_shore(Q(35, 100))) <= 0
    print(f"    exact: p=0.36 floor {float(val36):.5f} > 0;  p=0.35 not certified")
    # individual caps: per-pair delta 1 - L^2/U is smaller than the averaged one
    ind = lambda p: assigned_terminal(p, min(delta_pair_individual(), delta_one_shore(p)))
    t2 = threshold(ind, lo=Q(20, 100))
    print(f"    individual caps (per-pair delta {float(delta_pair_individual()):.5f}): positive for p >= {float(t2):.4f};"
          f" floor at p=0.6 {float(ind(Q(60, 100))):.5f}")
    assert ind(Q(60, 100)) > Q(60, 100)
    print()
    print("[5] scale trade-off (relative-only, rho = 0.5):")
    for k in (25, 20, 13, 6, 1):
        d1 = delta_one_shore(Q(1, 2), k=k)
        d2 = delta_two_shore(Q(1, 2), k=k)
        print(f"    k={k:2d}: one shore b>>N^(1/{k+1}): delta1={float(d1):.5f};"
              f"  two shores b>>N^(1/{2*k+1}): delta2={float(d2):.5f}")
    print("All assertions passed.")


if __name__ == "__main__":
    main()
