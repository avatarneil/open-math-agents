"""How much affine structure can a weakly uniform matching image retain?

Fix V=F_2^d and N=2^d. Let B be the partner map of a perfect matching
relabeled by a permutation law satisfying the upper relative tuple
bound 1+eps through strength 4h, with 2 <= h and 4h <= N. Let S(B)
be the largest number of labels on which B agrees with a single
affine map V->V, selected after observing B, with any linear part.
For s<=N, put q=ceil(s/2), u=floor(binom(q,2)/(N-1)). Then

  Pr(S(B)>=s) * (N-1)*binom(u,h)
    <= (1+eps)*(N-1)^2*binom(N/2,h)*(N/2)_h*2^h
         / ((N-1)(N-3)...(N-4h+1)).

In particular, at fixed h and eps the probability is O_h,eps(N^(h+1)
/s^(2h)) when s/sqrt(N) tends to infinity. Thus every such law has
a supported matching agreeing with every affine map on at most
O_h,eps(N^(1/2+1/(2h))) labels. At strength 100 the exponent is 13/25.
A law supported entirely on piecewise-affine matchings needs a member
with Omega_eps(N^(12/25)) pieces, even if the affine maps and their
domains can be chosen separately for each sampled matching. All maps
here refer to a common binary vector space structure on the labels.

Count the following configurations Z(B). Choose a nonzero direction a,
and an unordered collection of h distinct pairs {x,x+a}. Require that
the images of all these pairs under B have a common nonzero direction v
and that the 2h sources and 2h images are pairwise distinct.

Upper bound. For each a there are binom(N/2,h) source choices. For each
v assign h distinct target pairs, in (N/2)_h ways, then orient each in
two ways. Discard collisions between sources and targets. Each remaining
configuration is prescribed by 2h disjoint matching edges. Its probability
is at most (1+eps) times the uniform value, the reciprocal of the odd
product displayed above. Indeed the inclusion of those matching edges
is a disjoint union of inverse-tuple prescriptions on 4h endpoints.
Summing gives the upper bound for E Z.

Lower bound. Suppose B agrees with x->Lx+b on at least s labels.
From their matching edges take a set T of q agreeing labels, at most one
per edge, so T and B(T) are disjoint. For each nonzero a let t_a count
the a-pairs in T. If t_a>0, their images have the same direction La,
which is nonzero by injectivity of B. All binom(t_a,h) collections are
valid configurations. Since sum_a t_a=binom(q,2), discrete convexity
of t->binom(t,h) gives Z(B) >= (N-1)*binom(u,h): moving one unit
from a larger count to a smaller one cannot increase the sum when the
counts differ by at least two. This bound holds for the best affine map
without a union bound over maps. Taking expectations proves the claim.

For fixed h the upper bound is O(N^2), while the lower bound for
s/sqrt(N)->infinity is Omega(s^(2h)/N^(h-1)). Taking a sufficiently
large constant multiple of N^(1/2+1/(2h)) makes the probability <1.
The estimate also applies to both layers of HelfgottFiveWiseThreshold's
construction: their affine pieces have size N/2. No reweighting supported
on these pieces and their affine conjugates can meet the eight-point
upper-relative condition at bounded error for all large N.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, perm, prod


def expectation_bound(n, h, eps):
    assert 4*h <= n
    return (1 + eps)*Fraction((n-1)**2*comb(n//2, h)*perm(n//2, h)*2**h,
                              prod(n-2*j-1 for j in range(2*h)))


def count_configs(partner, h):
    n = len(partner)
    count = 0
    for a in range(1, n):
        pairs = [(x, x^a) for x in range(n) if x < (x^a)]
        for group in combinations(pairs, h):
            sources = {x for pair in group for x in pair}
            if any(partner[x] in sources for x in sources):
                continue
            if len({partner[x]^partner[y] for x, y in group}) == 1:
                count += 1
    return count


def matchings(vertices):
    if not vertices:
        yield {}
        return
    x = min(vertices)
    for y in vertices-{x}:
        for rest in matchings(vertices-{x,y}):
            yield {**rest, x:y, y:x}


if __name__ == "__main__":
    counts = [count_configs(b, 2) for b in matchings(set(range(8)))]
    assert len(counts) == 105
    assert 0 < Fraction(sum(counts),len(counts)) <= expectation_bound(8, 2, 0)
    # An affine translation agrees everywhere. Check the combinatorial
    # lower bound with an explicit transversal large enough to be nonzero.
    n = 32
    partner = [x^1 for x in range(n)]
    for h in [2, 3]:
        u = comb(n//2, 2)//(n-1)
        assert 0 < (n-1)*comb(u, h) <= count_configs(partner, h)
    # A numerical instance where 100-point control excludes every
    # relabeling with an affine piece as large as a layer of the seed.
    for n in [2**12, 2**16]:
        u = comb(n//4,2)//(n-1)
        assert expectation_bound(n,25,Fraction(1,16)) < (n-1)*comb(u,25)
    print("Verified the counting bounds and finite affine-piece obstructions.")
