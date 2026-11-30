"""Iterated cuts give a superexponential all-bad rectangle bound.

Let G have n vertices and no isolates, and let A_1,A_2,A_3 be nonempty
sets of labelled images of G, of uniform orbit densities a_1,a_2,a_3.
Suppose one coordinate admits a relabeling law supported on its images
whose ordered four-tuple probabilities are at most (1+eps)/(n)_4,
where 0 <= eps <= 1/16. If every triple has largest union component
at most 0.9n, then uniformly in G and the supports,

    log(a_1 a_2 a_3) <= -(n log n)/125 + O(n).

In particular, for every fixed A the density product is < exp(-A*n)
for all sufficiently large n. Independent laws with total entropy
deficit O(n) therefore have a good triple with positive probability.
The entropy deficit can be measured either for the permutation laws
or for their pushforwards to the uniform image orbit. Indeed a law on
a set of density a has deficit at least log(1/a), and the uniform
permutation pushforward gives the uniform image measure. The same
density conclusion holds for permutation supports by enlarging each
to the inverse image of its graph-image support.

Proof
-----

1. Compression under upper tuple bounds. Fix a cycle on the vertices
   of each component of G and let sigma be their product. Every arc of
   sigma lies in a component of G, even when its endpoints are not an
   edge of G. The length-two cycles contribute both ordered arcs.
   Under a relabeling pi these arcs map to a derangement on the labels.

   Partition the labels into q nonempty atoms of sizes a_i (local to
   this step). Let X_ij count arcs from atom i to atom j, put
   M_ij = X_ij/sqrt(a_i*a_j), and set u_i = sqrt(a_i/n).
   Each row and column count sums to its atom size, so M u = M^T u = u
   and ||M-u u^T||_F^2 = sum_ij X_ij^2/(a_i*a_j) - 1 identically.

   Upper four-tuple bounds imply the same relative upper bounds for
   all shorter tuple lengths by summing injective extensions. Thus
   every nonnegative term in the expansion of the sum of squares
   has expectation at most 1+eps times its uniform expectation.
   The latter sum is bounded by splitting ordered pairs of arcs.

   * Four vertices. There are at most n^2 ordered arc pairs. For each
     pair, the probability both land in i -> j is at most
     a_i^2*a_j^2/(n)_4, including when i=j. After weighting and
     summing over i,j, the contribution is at most n^4/(n)_4.
   * Three vertices. For a fixed arc there are at most two other arcs
     sharing exactly one vertex. The shared vertex is a head of one
     and a tail of the other, so i=j is necessary. The probability is
     at most a_i^3/(n)_3. After dividing by a_i^2 and summing over i,
     the contribution is at most 2*n^2/(n)_3.
   * Two vertices. Each arc has at most two partners, itself and its
     reverse. For both to land in i -> j the probability is at most
     a_i*a_j/(n)_2, also on the diagonal. The contribution is at most
     2*n*q^2/(n)_2.

   Consequently a supported pi satisfies

     ||M-u u^T||_F^2 <= (1+eps) *
         [n^4/(n)_4 + 2*n^2/(n)_3 + 2*n*q^2/(n)_2] - 1
       = eps + O((1+q^2)/n).

   This is uniform in the atom sizes, including singleton atoms. For
   q <= n^(2/5) and all sufficiently large n the norm is at most 2/7.

2. Every eligible cut closed by this image increases entropy. A cut
   is eligible if its size is between n/10 and n/2. Let S be any
   atom-union predictor for a closed eligible cut D. Write
   d = |S symmetric difference D|/n and s = |S|/n. The vector x with
   x_i = u_i * 1_{atom i lies in S} has x^T M x equal to the fraction
   of arcs internal to S. Write x = s*u + y, so y is orthogonal to u
   and ||y||^2 = s(1-s). The fraction of directed arcs crossing S is

     2(s - x^T M x) >= 2(1 - 2/7)*s*(1-s).

   The leading factor 2 counts both crossing directions, which have
   equal sizes because the arcs form a permutation. Each crossing arc
   has an endpoint in S symmetric difference D, as D is closed.
   Each such vertex belongs to at most two arcs, giving an upper bound
   of 2d. If d < 4/100, then s belongs to [0.06,0.54], so
   d >= (5/7)*s*(1-s) >= (5/7)*0.06*0.94 > 4/100, a contradiction.

   Thus even the predictor taking a majority on each atom has error
   at least 4/100 on a uniform vertex. The conditional entropy of the
   new cut bit is at least (8/100)*log(2), since the binary entropy
   h(t) is at least 2*log(2)*min(t,1-t) by concavity. The chain rule
   gives this increase for each new cut, starting at the one-atom
   partition of entropy zero. All logarithms in entropy are natural.

3. Closing a partition P of q atoms of frequencies p has uniform
   probability at most (n+1)^(q-1)*exp(-n*H(p)/2). Indeed, every
   original component must lie within one atom. The number of
   assignments of components to atoms of the prescribed sizes is a
   coefficient of product_s (sum_i z_i^s), with one factor per
   component of size s. At z_i=sqrt(p_i) the factors are <=1 since
   s>=2 and sum_i p_i=1. This bounds the coefficient by exp(n*H/2).
   The inverse partition under a uniform relabeling ranges uniformly
   over the multinomial number of allocations of labels to atoms.
   Factor that multinomial into q-1 binomial coefficients. Each
   binomial coefficient is at least its entropy exponential divided
   by n+1, since the specified count is a mode at its own proportion.
   The entropy exponents telescope to n*H.

4. Pointwise partner estimate (from HelfgottDenseSupports.py).
   Fix any graph image and choose the other uniformly. The probability
   that their union has at least 2r components is at most 48^n/r!,
   for 1 <= r <= n/2. Such a union supplies at least r components
   of size <= L = floor(n/r). Count ordered disjoint common closed
   sets with each size at most L. For a prescribed size list of total
   m, each image has at most 2^n * r^(m/2) candidate tuples, by first
   choosing the original components involved and then assigning their
   slots. Indeed every component has size at least two. The inverse
   image of a fixed tuple is uniform on (n)_m/product_i s_i! choices.
   Now product_i s_i! <= L^m, (n)_m >= n^m*exp(-n), and r*L <= n.
   The expected common tuple count per size list is thus <= (4e)^n.
   There are at most 2^n lists, using compositions of totals <= n,
   and the event produces at least r! ordered tuples. Markov's
   inequality gives (8e)^n/r! <= 48^n/r!.

5. Iterate on one target support. Take r = floor(n/125) and
   k = floor(log_2(n)/3). Call the tuple-controlled coordinate
   the mixer. Of the other two, choose one as target and one as
   partner. If the partner density is <= b = 48^n/r!, the whole
   density product is <= b. Otherwise every fixed mixer image has a
   partner image with fewer than 2r union components, by step 4.

   Start with the entire target support and the one-atom partition.
   In round t (starting at t=0), apply step 1 to the partition built
   so far, which has at most 2^t <= n^(2/5) atoms. Choose the mixer
   image from that step, then choose the partner as above. This pair
   has at most 2^(2r) closed cuts. For every image still in the target
   slice, the bad triple has an eligible closed cut. To see this,
   take the complement of a component larger than half if present,
   take a component of eligible size if present, or group components
   of size below n/10 until reaching n/10. The resulting cut is
   closed by the chosen pair, so one of its eligible cuts closes
   at least a 2^(-2r) fraction of the slice. Keep that fraction and
   refine the partition by the cut. It has the entropy increase
   from step 2. The mixer and partner are chosen anew each round.
   Only the target is sliced. The tuple hypothesis applies to the
   original mixer law in every round.

   After k rounds, the resulting partition has entropy at least
   (8/100)*k*log(2), at most 2^k atoms, and is closed by a target slice
   of density at least a_target * 2^(-2rk). Step 3 now gives

     log a_target <= (2^k-1)*log(n+1)
                       - ((4/100)*n - 2r)*k*log(2)
                  <= -(n log n)/125 + O(n).

   In the sparse-partner branch, log b = -(n log n)/125 + O(n)
   by Stirling. Either branch proves the theorem.

A parameter variant uses q <= n^theta for any fixed 0 < theta < 1/2.
With r = floor(c*n) and k = floor(theta*log_2(n)), the exponent
coefficient is min(c, theta*(4/100 - 2c)). Choosing
c = (4/100)*theta/(1+2*theta) permits any coefficient below 1/100.

Sparse-support limitation. Four-tuple control alone does not supply
the partner density used in the iteration. Even exact four-tuple
uniformity is realizable on at most (n)_4^2+1 permutations: represent
the four-tuple expectations of the uniform law as a convex combination
of permutation indicator vectors and apply Caratheodory's theorem in
dimension (n)_4^2. For perfect matchings such a law has orbit density
at most ((n)_4^2+1)/(n-1)!!, which is far below the partner threshold.
The proof leaves open whether there is an all-bad rectangle whose
three supports are sparse and satisfy the tuple hypothesis.
"""

from fractions import Fraction
from itertools import permutations
from math import factorial, lcm


def uniform_compression_bound(n, atom_count):
    """Upper bound on the uniform expected squared Frobenius error."""
    return (
        Fraction(n**3, (n - 1) * (n - 2) * (n - 3))
        + Fraction(2 * n, (n - 1) * (n - 2))
        + Fraction(2 * atom_count**2, n - 1)
        - 1
    )


def check_compression(cycle_sizes, atom_sizes):
    """Enumerate uniform relabelings and check the exact trace identity."""
    n = sum(cycle_sizes)
    assert n == sum(atom_sizes)
    atom_of = [i for i, size in enumerate(atom_sizes) for _ in range(size)]
    arcs = []
    offset = 0
    for size in cycle_sizes:
        arcs.extend((offset + v, offset + (v + 1) % size) for v in range(size))
        offset += size

    scale = n**2 * lcm(*atom_sizes)**2
    trace_total = 0
    q = len(atom_sizes)
    for pi in permutations(range(n)):
        counts = [[0] * q for _ in range(q)]
        for source, dest in arcs:
            counts[atom_of[pi[source]]][atom_of[pi[dest]]] += 1
        trace = 0
        error = 0
        for i, a in enumerate(atom_sizes):
            for j, b in enumerate(atom_sizes):
                value = counts[i][j]
                weight = scale // (n**2 * a * b)
                trace += weight * (n * value)**2
                error += weight * (n * value - a * b)**2
        assert error == trace - scale
        trace_total += trace
    assert Fraction(trace_total, scale * factorial(n)) - 1 <= uniform_compression_bound(n, q)


if __name__ == "__main__":
    cases = [
        ((2, 2), (1, 3)),
        ((3, 3), (1, 2, 3)),
        ((2, 3, 3), (1, 1, 2, 4)),
        ((8,), (1,) * 8),
    ]
    for cycle_sizes, atom_sizes in cases:
        check_compression(cycle_sizes, atom_sizes)
    n, q = 10**15, 10**6
    assert q**5 == n**2
    assert Fraction(17, 16) * (1 + uniform_compression_bound(n, q)) - 1 < Fraction(4, 49)
    assert Fraction(5, 7) * Fraction(6, 100) * Fraction(94, 100) > Fraction(4, 100)
    total = sum(factorial(sum(cycles)) for cycles, _ in cases)
    print(f"Exact compression checks passed for all {total:,} relabelings.")
