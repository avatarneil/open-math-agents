"""Zero-residue boundary of the matching cap (MO 286057(a)), all r >= 1.

Setting.  M is a perfect matching on 2m vertices, pi is an exactly k-wise
uniform random permutation, r = floor(k/2), d = r+1, and C_j is the number
of components of M u pi(M) with j red edges (2j vertices).  For every
exponent vector x with weight t = sum j x_j <= r the factorial moments are
those of a uniform permutation:
    E prod_j binom(C_j, x_j) = R_t(m) prod_j (1/(2j))^{x_j} / x_j!,
    R_t(m) = prod_{i<t} (m-i)/(m-i-1/2),  R_0 = 1.
(Checked here by brute force over S_8 for m=4.)

Question: can the law put every component at <= 2d vertices (cap 2d)
when d | m?  Then S_r := sum_{j<=r} j C_j = m - d C_d == 0 (mod d).

THEOREM A (r >= 2, every m with d | m).  Cap 2d is possible iff m = d.
  m = d: trivial (2m = 2d vertices).
  m >= 2d: impossible.  Certificate
      P_r = r C_r + C_1 (S_{r-1} - d),    S_{r-1} = sum_{j<r} j C_j.
  (1) P_r >= 0 whenever C >= 0 and d | S_r.  If C_1 = 0 clear.  Else
      s := S_{r-1} >= C_1 >= 1.  If s >= d clear.  Else 1 <= s <= r and
      S_r = s + r C_r == s - C_r (mod d), so C_r == s (mod d) and C_r >= s;
      then r C_r >= r s >= s (d-s) >= C_1 (d-s).
  (2) P_r has weighted degree <= r (C_1 C_j has weight j+1 <= r), and
      E P_r = R_r/2 + (1/4) sum_{j=2}^r R_j - r R_1/2.
      Telescoping: sum_{j=1}^t R_j = 2m - 2(m-t) R_t  (since
      R_{j-1} = R_j (2m-2j+1)/(2m-2j+2)).  Hence the closed form
            E P_r = (m - d)(R_1 - R_r)/2,
      and R_r > R_1 for 2 <= r < m.  So E P_r < 0 for every m > d,
      contradicting (1).  At m = d, E P_r = 0 exactly (no contradiction,
      matching the trivial realization).
  Together with the nonzero-residue argument (MatchingResidueCap.py) this
  settles cap 2d as impossible for every r >= 2 and m >= r(r+2); for
  c = 0 it needs no largeness at all.  r = 2 instance: 2P_2/2 is
  C_2 + binom(C_1,2) - C_1 >= 0, E = (m-3)(R_1-R_2)/2 < 0 for m >= 6.

THEOREM B (r = 1, k in {2,3}, m even >= 2).  Cap 4 = 2d IS achievable.
  Let B = Aut(M) (hyperoctahedral, order 2^m m!).  pi1 maps each red edge
  pair {4a,4a+1},{4a+2,4a+3} to {4a,4a+2},{4a+1,4a+3}, so M u pi1(M) is
  m/2 four-cycles.  Law: pi = alpha o pi0 o beta, alpha,beta uniform in B,
  pi0 = id w.p. 1/(2m-1) (all double edges), else pi1.  Components have
  <= 4 vertices.  Since B-orbits of distinct k-tuples are their M-pair
  patterns, P(pi x = y) = #{x' in O(x): pi0 x' in O(y)}/(|O(x)||O(y)|),
  and for k <= 3 uniformity reduces to E C_1 = m/(2m-1), which holds:
  (1/(2m-1)) m + 0.  Verified exactly below for m = 2,4,6,8 (k = 3).
  For odd m (c=1) cap 4 is impossible (C_1 >= 1 a.s. but E C_1 < 1).
  So for r = 1 the optimum is 4 for even m and 6 = 2(d+1) for odd m >= 3.

Also: the Cauchy route (t = min(6, r//2), single check at m0 = d^2 with
R_i monotone decreasing) independently covers 6 <= r <= 19; it fails for
r = 3,4,5, which Theorem A covers.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod, comb, factorial


def R(m, t):
    return prod(F(2 * (m - i), 2 * (m - i) - 1) for i in range(t))


def EP(m, r):
    return R(m, r) / 2 + sum(R(m, j) for j in range(2, r + 1)) / 4 - r * R(m, 1) / 2


def parts(r, n):
    if r == 0:
        if n == 0:
            yield ()
        return
    for x in range(n // r + 1):
        for a in parts(r - 1, n - r * x):
            yield a + (x,)


def components(p, m):
    n = 2 * m
    blue = [0] * n
    for i in range(n):
        blue[p[i]] = p[i ^ 1]
    seen = [False] * n
    C = [0] * (m + 1)
    for v in range(n):
        if seen[v]:
            continue
        w, L = v, 0
        while True:
            seen[w] = seen[w ^ 1] = True
            L += 1
            w = blue[w ^ 1]
            if w == v:
                break
        C[L] += 1
    return C


def check_moment_formula(m=4):
    """Uniform S_{2m}: every factorial moment of weight <= m matches."""
    perms = list(permutations(range(2 * m)))
    profiles = [components(p, m) for p in perms]
    for t in range(1, m + 1):
        for x in parts(m, t):
            emp = F(sum(prod(comb(C[j + 1], x[j]) for j in range(m)) for C in profiles), len(perms))
            th = R(m, t) * prod(F(1, (2 * (j + 1)) ** x[j] * factorial(x[j])) for j in range(m))
            assert emp == th, (x, emp, th)


def check_lattice(r, box):
    d = r + 1
    for C in product(*[range(b + 1) for b in box]):
        S = sum((j + 1) * c for j, c in enumerate(C))
        if S % d == 0:
            s = S - r * C[r - 1]
            assert r * C[r - 1] + C[0] * (s - d) >= 0, (r, C)


def check_closed_form(r, mmax):
    for m in range(r, mmax):
        assert sum(R(m, j) for j in range(1, r + 1)) == 2 * m - 2 * (m - r) * R(m, r)
        assert EP(m, r) == F(m - r - 1, 2) * (R(m, 1) - R(m, r))
        if m > r + 1:
            assert EP(m, r) < 0


def pattern(x):
    return tuple(tuple(j for j in range(len(x)) if x[j] ^ 1 == x[i]) for i in range(len(x)))


def check_r1_construction(m, k=3):
    n = 2 * m
    pi1 = list(range(n))
    for a in range(0, n, 4):
        pi1[a + 1], pi1[a + 2] = a + 2, a + 1
    assert all(L in (2,) for L, c in enumerate(components(pi1, m)) if c) and components(pi1, m)[2] == m // 2
    tuples = [x for x in product(range(n), repeat=k) if len(set(x)) == k]
    orbit = {}
    for x in tuples:
        orbit.setdefault(pattern(x), []).append(x)
    falling = prod(range(n - k + 1, n + 1))
    for pa, Ox in orbit.items():
        for pb, Oy in orbit.items():
            tot = F(0)
            for pi0, w in ((list(range(n)), F(1, 2 * m - 1)), (pi1, 1 - F(1, 2 * m - 1))):
                cnt = sum(1 for x in Ox if pattern(tuple(pi0[v] for v in x)) == pb)
                tot += w * F(cnt, len(Ox) * len(Oy))
            assert tot == F(1, falling), (m, pa, pb, tot)


def check_cauchy():
    for r in range(6, 20):
        d, t = r + 1, min(6, r // 2)
        m = d * d
        mu = sum(F(1, 2 * j) for j in range(1, t + 1))
        EZ2 = sum(R(m, j) / (2 * j) for j in range(1, t + 1)) + sum(
            R(m, i + j) / (4 * i * j) for i in range(1, t + 1) for j in range(1, t + 1))
        assert mu * mu / EZ2 > sum(R(m, j) / 2 for j in range(1, r + 1)) / d, r


def main():
    check_moment_formula(4)
    print("factorial-moment formula: exact match over S_8 (all weights <= 4)")
    for r in range(2, 8):
        check_lattice(r, [3 * (r + 1)] + [r + 2] * (r - 2) + [3 * (r + 1)] if r > 2 else [9, 9])
    print("lattice lemma P_r >= 0: brute-force boxes r=2..7 (proof is analytic)")
    for r in range(2, 41):
        check_closed_form(r, r + 60)
    print("closed form E P_r = (m-d)(R_1-R_r)/2 and E P_r<0 for d<m<d+59, r=2..40")
    for m in (2, 4, 6, 8):
        check_r1_construction(m, 3)
        check_r1_construction(m, 2)
    print("r=1 cap-4 law exactly 3-wise (and 2-wise) uniform for m=2,4,6,8")
    check_cauchy()
    print("Cauchy route certified at m0=d^2 for r=6..19")


if __name__ == "__main__":
    main()
