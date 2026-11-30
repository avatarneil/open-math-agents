"""A two-image connectivity criterion for MathOverflow 286057(b).

Let s_i be the sizes of the original components, N their sum, and r a
positive integer with 2r <= N. Let two independent permutation laws each
have relative error at most epsilon < 1 on ordered 2r-tuples. For fixed
r and epsilon, the union is connected with positive probability whenever
N is sufficiently large and sum_i s_i**(-r) is sufficiently small.
In particular, min s_i >= N**alpha works for alpha > 1/(r+1), and only
two images are used. The thresholds for 2, 4 and 100 tuples are 1/2,
1/3 and 1/51 respectively. The finite sufficient condition below also
applies to two different starting graphs after replacing the size
distribution by a common bound as in the proof.

Proof. Relabel the two images by the inverse of the first permutation.
For any source tuple x and target tuple y of length e <= 2r, independence
gives the relative map probability as a dot product of the two tuple
distributions. Each can be written as (1+u)/F, where F=(N)_e, the
deviations have zero sum, and |u| <= epsilon by marginalization. The
relative map probability is therefore at most (1+epsilon**2)/F.
The trace argument only needs this upper bound for the relative map.

Make a bipartite multigraph with the components of each partition as
nodes. Each vertex of the original ground set gives an edge between
its two blocks, and each node has degree equal to its block size.
Connectivity here is equivalent to connectivity of the graph union.
Let M_ij be the intersection size divided by sqrt(s_i s_j). The
two-step random walk on left nodes is similar to M M^T, which is
positive semidefinite. Every connected component supplies a linearly
independent eigenvector of eigenvalue one (use the square roots of
the left degrees supported on that component). Thus
T = tr((M M^T)**r) is at least the number of components. In particular
P(connected) >= 2 - E T.

Expand T as a sum of ordered closed walks of length L=2r starting
on the left, using physical edge labels and allowing repeated edges.
A walk has weight product_v s(v)**(-m_v), where m_v counts its
departures from node v. Group the walk terms by the set partition
of their L positions recording equality of physical edges. Within a
pattern, identify endpoints forced equal by repeated edges, respecting
the two sides. The resulting connected multigraph has e edges and v
nodes. Its nodes represent forced equalities only, so different nodes
on the same side may be assigned the same actual block. Write d_j for
the degree and m_j for the departure count of node j in the pattern.

For fixed block assignments, there are at most product_j s(j)**d_j
choices of actual left and right labels for the e distinct edges.
This drops distinctness when counting choices, an upper bound. For
each valid choice of distinct labels on both sides the e-tuple bound
applies. Every actual walk determines its pattern and assignments
uniquely. Consequently the contribution of a pattern to E T is at most

    (1+epsilon**2)/(N)_e * product_j sum_i s_i**(d_j-m_j).

The all-distinct pattern contributes at most
(1+epsilon**2) N**L/(N)_L. For each of the other patterns put
delta_j=d_j-m_j, and factor out N from each sum by writing it as
N * E[S**(delta_j-1)], with S the size of the block of a uniform
vertex. Also N**e/(N)_e <= N**L/(N)_L.

If the pattern is a tree then v=e+1, every edge is a bridge, and the
walk traverses every bridge at least once in each direction. Thus
m_j >= d_j and e <= r. The product of the expectations of
S**(-(1-delta_j)) is at most the expectation of their product by
Hölder, with exponents proportional to 1/(1-delta_j). Their exponents
sum to v+L-2e=L-e+1 >= r+1. Since S >= 1, the remaining pattern bound
after extracting (1+epsilon**2) N**L/(N)_L is at most

    N E[S**(-(r+1))] = sum_i s_i**(-r).

Otherwise e >= v. Set P=sum_j max(delta_j-1,0) and
Q=sum_j max(1-delta_j,0), so Q=L-2e+v+P. Prune leaves to the
nonempty 2-core, counting parallel edges when computing degrees.
All edges outside the core are bridges. Outside the core m_j >= d_j.
At a core node, twice the departure count equals the number of
incident traversals. Each pruned incident edge contributes at least
two traversals and each core edge at least one. Hence
delta_j <= d_core(j)/2, and P <= sum_core (d_core(j)/2 - 1)=e-v.
Using S <= N and S >= min_i s_i, the remaining bound for the pattern
is N**(v-e+P) * (min_i s_i)**(-Q). If P < e-v this is at most 1/N.
If P=e-v, then Q=L-e >= 1 because the pattern repeats an edge.
In either case the bound is at most 1/min_i s_i.

There are Bell(L) patterns total. This proves the finite bound
implemented below. In particular E T <= 1+epsilon**2+o(1) if
sum_i s_i**(-r)=o(1) as N grows. For strictly positive alpha,
min s_i >= N**alpha implies sum_i s_i**(-r) <= N**(1-alpha*(r+1)).
For unequal starting graphs on the same ground set, use the larger
of the two sums of inverse powers and the smaller of the two minima.
For the tree Hölder step use the same exponents on the two sides
and bound each resulting moment by the larger of the two moments.

For a giant, one can discard small blocks of total mass delta*N,
with delta <= 1/40, on each side. Keep only edges between retained
blocks but still normalize by the full block sizes. The upper bound
on E T holds with the inverse power sum and minimum taken over retained
blocks: use the ground-set denominator N throughout, and set each
moment to an expectation times the indicator of retention in the walk
argument. The all-distinct bound still holds since retained mass <= N.

If the original union has no component exceeding 0.9N, the restricted
multigraph has no component with more than 0.9N edges. It has at least
(1-2delta)N edges, so its components can be grouped into two piles
each with at least N/20 edges. If one component has at least N/20 edges,
take it as the first pile. Otherwise accumulate components just until
the first pile reaches N/20. In a pile with h edges, the total full
block degree on either side is at most h+delta*N: all edges missing
from the left side of the pile go to discarded right blocks, and
vice versa. Take unit vectors on each side of each pile proportional
to square roots of the full degrees. Compressing M to the spans of
these two pairs of vectors gives a diagonal matrix with entries at
least h/(h+delta*N) >= 1/(1+20delta). Thus at least two singular
values of M are at least 1/(1+20delta) by the min-max principle.
On the no-giant event T is at least 2/(1+20delta)**(2r).
Markov's inequality now gives the giant probability bound below.
In particular, discarding a vanishing fraction and having a vanishing
retained inverse power sum suffices asymptotically.

The existing matching iterations already give a constant depending on
alpha and epsilon when started at a polynomial scale. The improvement
here is the two-image conclusion, including full connectivity under the
untrimmed criterion for arbitrary fixed epsilon < 1. The exponent
thresholds are sufficient conditions.
"""

from fractions import Fraction
from math import comb, prod


def connectivity_probability_lower_bound(
    sizes: list[int], r: int, epsilon: Fraction
) -> Fraction:
    """Return an exact lower bound for two-image full connectivity."""
    n = sum(sizes)
    if not sizes or min(sizes) < 1 or r < 1 or 2 * r > n:
        raise ValueError("need positive block sizes and 1 <= 2r <= N")
    if not 0 <= epsilon < 1:
        raise ValueError("epsilon must lie in [0, 1)")
    if len(sizes) == 1:
        return Fraction(1)

    return max(Fraction(0), 2 - _trace_upper_bound(n, sizes, r, epsilon))


def giant_probability_lower_bound(
    sizes: list[int], r: int, epsilon: Fraction, minimum_retained_size: int
) -> Fraction:
    """Return an exact lower bound for a component strictly larger than 0.9N."""
    n = sum(sizes)
    if not sizes or min(sizes) < 1 or r < 1 or 2 * r > n:
        raise ValueError("need positive block sizes and 1 <= 2r <= N")
    if not 0 <= epsilon < 1:
        raise ValueError("epsilon must lie in [0, 1)")
    if minimum_retained_size < 1:
        raise ValueError("minimum retained size must be positive")
    if 10 * max(sizes) > 9 * n:
        return Fraction(1)

    retained = [size for size in sizes if size >= minimum_retained_size]
    delta = Fraction(n - sum(retained), n)
    if delta > Fraction(1, 40):
        return Fraction(0)
    bad_event_trace = 2 / (1 + 20 * delta)**(2 * r)
    trace_bound = _trace_upper_bound(n, retained, r, epsilon)
    return max(Fraction(0), 1 - trace_bound / bad_event_trace)


def _trace_upper_bound(
    n: int, sizes: list[int], r: int, epsilon: Fraction
) -> Fraction:
    length = 2 * r
    bell = [1]
    for k in range(length):
        bell.append(sum(comb(k, j) * bell[j] for j in range(k + 1)))
    tree_bound = sum(Fraction(1, size**r) for size in sizes)
    cyclic_bound = Fraction(1, min(sizes))
    falling = prod(range(n - length + 1, n + 1))
    return (
        (1 + epsilon**2)
        * Fraction(n**length, falling)
        * (1 + (bell[length] - 1) * max(tree_bound, cyclic_bound))
    )
