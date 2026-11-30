"""Agreement of a weakly uniform matching with Boolean polynomial maps.

Let B be the partner map of a perfect matching on V=F_2^m, N=2^m,
obtained by relabeling a fixed matching. Suppose each ordered tuple
cylinder through strength k has probability at most (1+eps) times its
uniform value. Let S_d(B) be the maximum number of points of agreement
with any V-valued map whose coordinates have Boolean degree at most d.
The coordinate system is fixed. The map may be chosen after observing B.

Fix d>=1, w=2^d, h>=2 with 2wh<=k<=N. Write q=ceil(s/2) and Q_0=q.
Put Q_(i+1)=max(0,Q_i*(Q_i-2^i)/(N-2^i)). With binomial coefficients
zero below their lower index, the following finite bound holds:

  P(S_d(B)>=s) binom(floor(Q_d/w),h)
    <= (1+eps) binom(N/w,h) N^(wh-h+1) / product_(0<=i<wh)(N-2i-1).

For each d-dimensional subspace D, count the unordered h-tuples of
distinct cosets on which (i) no output under B is a source in the
chosen cosets and (ii) the XOR of the w outputs is the same for all
cosets. Average these counts over D to obtain a nonnegative variable Z.
Order cosets and their points deterministically for counting. For a
fixed coset selection there are at most N^(wh-h+1) output assignments:
choose the first w freely, then all but the last point in each remaining
coset. Under (i) and injectivity a choice specifies wh disjoint edges.
Prescribing them has at most (1+eps) times its uniform probability:
sum the disjoint inverse-permutation cylinders on their 2wh endpoints.
Under a uniform matching that probability is the reciprocal odd product
in the display. This proves the upper bound for E Z.

If B agrees with a polynomial map at s points, retain q agreeing points,
at most one from each matching edge. Call these points T. Then B(T)
is disjoint from T. The XOR of a degree-d map on a coset of D equals
its d-fold additive derivative in a basis of D, independent of the
coset: in a multilinear monomial translating and subtracting cancels
the top-degree term and lowers degree by at least one. Thus any h
D-cosets contained in T contribute. No multiplicity involving the
number of competing polynomial maps enters this lower bound.

For uniformly chosen i-dimensional D put A_D=|{x:x+D is in T}|. Its
anchor set is D-invariant. Extending D by a uniform u outside D gives
conditional mean A_D*(A_D-2^i)/(N-2^i) for the new number of anchors:
among the ordered pairs of anchors, exactly 2^i*A_D have difference
in D. The extension is uniform on (i+1)-spaces by symmetry. On the
possible counts (zero or at least 2^i), this conditional mean equals
its positive part, a convex nondecreasing function on [0,infinity).
Jensen and induction give E A_D>=Q_i. The function j -> binom(j,h)
on nonnegative integers is nondecreasing and discretely convex by
Pascal's identity. Applying its piecewise-linear interpolation to
the integer number A_D/w of whole cosets at dimension d proves the
lower bound for Z on the event S_d(B)>=s. Taking expectations gives
the displayed inequality.

For fixed d,h,eps the upper bound for E Z is O(N). Set
s=ceil(K*N^(1-(h-1)/(wh))). For i<=d the scale N*(s/N)^(2^i)
diverges (at i=d it is at least K^w*N^(1/h)). Hence each step in
the recurrence eventually gives Q_(i+1)>=Q_i^2/(2N). This gives
Q_d >= c_d*N*(s/N)^w, where c_d>0 is independent of K. The binomial
lower bound is then at least c_(d,h)*K^(wh)*N. Choosing K large makes
the event probability less than one. At strength 100 there is therefore
a supported matching agreeing with every degree-d map on at most
O_eps(N^a) labels, for the following exponents:

   degree d       1       2       3       4
   exponent a    13/25   37/48   43/48   23/24

The same supported matching can satisfy all four bounds: choose each
constant so that its exceptional event has probability <1/4. Consequently
a construction in which every supported matching has a fixed positive
fraction of its labels in one polynomial piece of degree at most four
cannot meet the original 100-tuple upper bound for arbitrarily large N.
This concerns the partner map, not degrees of polynomials that are
constant along matching edges.
"""

from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import comb, prod
from operator import xor


def anchor_bound(n, size, dimension):
    anchors = Fraction(size)
    for i in range(dimension):
        width = 2**i
        anchors = max(Fraction(0), anchors * (anchors - width) / (n - width))
    return anchors


def configuration_bounds(n, dimension, h, agreement, eps):
    width = 2**dimension
    edges = h * width
    assert n > 0 and (n & (n - 1)) == 0 and 2 * edges <= n and 0 <= agreement <= n
    anchors = anchor_bound(n, (agreement + 1) // 2, dimension)
    lower = comb(anchors // width, h)
    upper = (1 + eps) * Fraction(comb(n // width, h) * n**(edges-h+1),
                                 prod(n-2*i-1 for i in range(edges)))
    return lower, upper


def subspaces(n, dimension):
    spaces = {frozenset({0})}
    for _ in range(dimension):
        spaces = {space.union(x ^ u for x in space)
                  for space in spaces for u in range(1, n) if u not in space}
    return spaces


def cosets(n, space):
    return {frozenset(x ^ u for u in space) for x in range(n)}


def check_anchor_bound():
    n = 8
    for d in range(1, 4):
        flats = [cosets(n, space) for space in subspaces(n, d)]
        for mask in range(2**n):
            points = {x for x in range(n) if mask & (1 << x)}
            count = sum(2**d for family in flats for flat in family if flat <= points)
            assert Fraction(count, len(flats)) >= anchor_bound(n, len(points), d)


def check_quadratic_configurations():
    # Nonlinear involution without fixed points; its two control bits
    # are unchanged. The even inputs form a transversal.
    n = 16
    partner = [x ^ 1 ^ (2 if x & 12 == 12 else 0) for x in range(n)]
    transversal = set(range(0, n, 2))
    assert all(partner[partner[x]] == x and partner[x] != x for x in range(n))
    eligible = counted = 0
    for space in subspaces(n, 2):
        flats = cosets(n, space)
        sums = {flat: reduce(xor, (partner[x] for x in flat)) for flat in flats}
        assert len(set(sums.values())) == 1
        for left, right in combinations(flats, 2):
            sources = left | right
            witnessed = sources.isdisjoint(partner[x] for x in sources) and sums[left] == sums[right]
            if sources <= transversal:
                assert witnessed
                eligible += 1
            counted += witnessed
    assert counted >= eligible > 0


if __name__ == "__main__":
    check_anchor_bound()
    check_quadratic_configurations()
    for degree, exponent in enumerate([Fraction(13,25), Fraction(37,48),
                                       Fraction(43,48), Fraction(23,24)], start=1):
        width = 2**degree
        h = 50 // width
        assert 1 - Fraction(h-1, width*h) == exponent
        n = 2**120
        lower, upper = configuration_bounds(n, degree, h, n//2, Fraction(1,16))
        assert lower > 4 * upper
    print("Passed exhaustive anchor checks on eight labels, a nonlinear matching test, and four exact strength-100 bounds.")
