"""Strict exponential improvement for the three-support rectangle problem.

Let G be any graph on n vertices without isolates. For i=1,2,3 let A_i
be a nonempty support of labelled images of G, of uniform orbit density
a_i. Suppose at least two coordinates admit permutation laws supported
on their image supports with ordered two-point probabilities at least
(1-eps)/(n(n-1)), for fixed 0 <= eps < 1. If every triple in the product
has largest component at most 0.9n, then, uniformly in G and the laws,

    a_1 a_2 a_3 <= exp(-3 * (c + delta log(2)) n + O(n/log n)),

where c = H(0.1)/2, delta = 0.09(1-eps), and logs are natural.
In particular this rules out attaining the arbitrary-support rate 3c
with relative 100-wise marginals. The laws may assign arbitrary weights
within their supports. The proof uses only the lower two-point bounds.

Proof
-----
1. Two simultaneous cuts. For cuts C,D, let p be the vector of four
   cell proportions of their common refinement, and H(p) its entropy.
   If a uniform image closes both cuts, its component blocks lie inside
   the four cells. For original component sizes s >= 2, count assignments
   of components to cells with the prescribed cell sizes. Their generating
   polynomial is the product of sum_j z_j**s over components. For z_j >= 0,
   each factor is at most (sum_j z_j**2)**(s/2), by monotonicity of norms.
   Taking z_j = sqrt(p_j) bounds the desired coefficient by exp(n H(p)/2).
   Zero-size cells may be omitted. Divide by the multinomial coefficient,
   which is at least exp(n H(p))/(n+1)**3. For the latter inequality,
   factor it into at most three binomial coefficients and use the fact
   that the observed count is a mode at the observed proportion in each
   factor. The binomial entropy exponents sum to n H(p).
   The uniform mass closing both is thus <= (n+1)**3 exp(-n H(p)/2).

2. Relative marginals force disagreement with a specified cut.
   Call a cut eligible if its size is in [0.1n, 0.5n]. Fix an eligible C.
   In each original component cyclically permute its vertices and let
   sigma be the resulting permutation of the vertices. It has no fixed
   points. For a relabeling pi count the directed pairs
   (pi(v), pi(sigma(v))) crossing C, counting both directions in a
   two-cycle. These pairs lie inside image components. The expected
   count in a coordinate with the lower tuple bound is at least
   (1-eps) * 2|C|(n-|C|)/(n-1) >= 2 delta n. Choose a supported
   image achieving that count, keeping its witnessing relabeling.
   Any cut D closed by this image disagrees with C on at least delta n
   vertices, since every directed crossing must have an endpoint in
   C symmetric difference D, and each vertex occurs in two directed
   pairs. The same holds for C complement, which has the same crossings.

   If D is eligible as well, every predictor of D membership based
   solely on C membership has error at least delta on a uniform vertex.
   The four predictors output C, its complement, the empty set or the
   whole set. For the constants this follows from eligibility. The
   optimal error is the average over C membership of min(q,1-q), where
   q is the conditional probability of D membership. Binary entropy
   satisfies H(q) >= 2 log(2) min(q,1-q) by concavity on each half.
   Hence the joint entropy of membership in C and D is
   >= H(0.1) + 2 delta log(2).

3. Find a large slice, then cover it again. Fix 1 <= r <= n/2 and put
   b = 48**n/r!, T = 2**(2r). For any fixed first image, an independent
   uniform second image yields a pair with at least 2r components with
   probability <= b. This is the component-count estimate from
   HelfgottDenseSupports.py, which holds pointwise in the first image.
   In detail, put L = floor(n/r). At least r components then have size
   <= L. For any ordered list of r such sizes, totaling m, each image
   has at most 2**n r**(m/2) ordered disjoint tuples of closed sets
   with those sizes, by choosing original components and assigning
   them to slots. The inverse of a fixed tuple is uniform among
   (n)_m / product_j s_j! ordered tuples. Since product_j s_j! <= L**m,
   (n)_m >= n**m exp(-n), and rL <= n, the expected common tuple count
   per size list is <= (4e)**n. There are <= 2**n size lists, and the
   high-component event gives at least r! ordered tuples across the
   lists. This gives the stated bound.

   If a coordinate density is <= b, the density product is <= b.
   Otherwise fix any target coordinate i, choose a different coordinate
   j carrying the tuple lower bound, and denote the remaining index
   by h. For any fixed image in j, density a_h > b supplies an image
   in h whose union with it has fewer than 2r components. This fixed
   pair has at most T eligible closed cuts. Every image in A_i must
   close one of them, as a bad triple always has an eligible closed
   cut. To see the latter, take a component of eligible size, take
   the complement of a component larger than half if present, or
   accumulate components of size below 0.1n until reaching 0.1n.
   Some cut C therefore has an A_i slice of density >= a_i/T.

   Now replace image j by the image from step 2 for this C. Again
   choose an image h giving fewer than 2r components with image j.
   Every member of the original slice must close one of its at most
   T eligible cuts D, in addition to C. All these D are closed by
   image j. Steps 1 and 2 bound the uniform mass for each C,D by
   (n+1)**3 exp(-(c + delta log(2)) n). Consequently

       a_i <= T**2 (n+1)**3 exp(-(c + delta log(2)) n).

   Repeat for each target coordinate. With r = ceil(10 n/log n),
   valid for sufficiently large n, Stirling gives
   log b = (log(48) - 10 + o(1)) n, below -3(c + delta log(2)) n.
   Also log T is O(n/log n). Combining the two cases proves the claim.

Why one-cut law mass alone does not suffice
------------------------------------------
Even relative k-wise probabilities permit constant mass on one fixed
cut. For a perfect matching and an even eligible C, mix the uniform
permutation U with weight w on U conditioned on closing C. For n >= 20k,
the conditioned law is invariant under relabeling inside each target
side. For a prescribed tuple with a entries on C and s-a outside,
its probability is at most 1/((|C|)_a (n-|C|)_(s-a)), for s <= k,
because the entire target-side pattern has probability at most one.
The ratio to the uniform tuple probability is <= 20**k. Taking
w = eps/20**k yields relative eps bounds and closed-cut probability
at least w, independent of n. The theorem uses simultaneous cuts
under uniform orbit counting and a supported image selected via the
tuple bounds.
"""

from fractions import Fraction
from itertools import permutations, product
from math import factorial


def checks():
    """Small exact checks for the two-cut count and the distance certificate."""
    n = 6
    components = ((0, 1), (2, 3), (4, 5))
    cut_c = {0, 1}
    cut_d = {0, 1, 2, 3}
    membership = [(v in cut_c, v in cut_d) for v in range(n)]
    joint_sizes = {cell: membership.count(cell) for cell in set(membership)}
    assignments = sum(
        all(2 * slots.count(cell) == size for cell, size in joint_sizes.items())
        for slots in product(joint_sizes, repeat=len(components))
    )
    assert sorted(joint_sizes.values()) == [2, 2, 2]
    assert assignments == factorial(3)
    assert assignments <= 3**3  # exp(n H(1/3, 1/3, 1/3)/2)

    closed_both = sum(
        all(membership[pi[u]] == membership[pi[v]] for u, v in components)
        for pi in permutations(range(n))
    )
    assert Fraction(closed_both, factorial(n)) == Fraction(1, 15)

    for pi in permutations(range(n)):
        directed_crossings = 2 * sum(
            (pi[u] in cut_c) != (pi[v] in cut_c) for u, v in components
        )
        for include in product((False, True), repeat=len(components)):
            cut = {pi[v] for pair, keep in zip(components, include) if keep for v in pair}
            distance = len(cut ^ cut_c)
            assert directed_crossings <= 2 * min(distance, n - distance)


if __name__ == "__main__":
    checks()
    print("Two-cut counting and crossing-distance checks passed.")
