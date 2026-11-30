"""Four-image giant from two independent seeded pairs (Helfgott MO 286057(b)).

Source: https://mathoverflow.net/questions/286057/

Let G have component sizes s_i and N vertices. Fix a source component
of size m >= 1. Take four independent relabelings, each with relative
error at most eps on ordered tuples through min(100,N). Define

    p = (1-eps)^3/(1+eps) * sum_i (s_i/N) * (m*s_i)/(N+m*s_i)
    d = (1+eps) * t^t/(t+1)^(t+1),   t = min(100,m).

The expected largest component fraction of the four-image union is
at least 1-(1-p)^2-d. In particular, if eps <= 1/16, m >= 100 and at
least 95% of vertices belong to blocks of size s with m*s >= 40*N,
the expectation exceeds 0.917. This implies positive probability of
a component strictly larger than 0.9*N. No density or symmetry of the
supports is required. The criterion allows arbitrarily many size-two
components, subpolynomial sizes for nearly all other components, and
maximum component size o(N): for example take one block of size
floor(N/log N), put approximately 96% of vertices into blocks of
size ceil(80*log N), and put the rest in pairs or triples.

Proof
-----
Split the samples into pairs (1,2) and (3,4). In each pair the seed S
is the copy of the designated m-block in the first image. Let F be S
together with all components of the second image that meet S. F is
connected in the pair and contained in its seed's pair component.

Condition on the full second permutation within one pair. For one of
its component blocks B of size s let X=|B intersect S| and lambda=ms/N.
Each term of X and of X(X-1), written using ordered distinct vertices
of the source seed, is a nonnegative short-tuple test. Thus
E X >= (1-eps)*lambda, and
E X^2 <= (1+eps)*(lambda+lambda^2), using
m(m-1)s(s-1)/(N(N-1)) <= (ms/N)^2 for N >= 2. Cauchy-Schwarz
gives P(X>0) >= (1-eps)^2/(1+eps) * lambda/(1+lambda).
For each fixed label v, its preimage under the second permutation
lies in source block i with probability at least (1-eps)*s_i/N.
Averaging the hit bound gives P(v in F) >= p.

Write F_A,F_B for the two connected sets. They are independent as
functions of disjoint image pairs, so
E |F_A union F_B|/N >= 1-(1-p)^2. If they intersect, this union is
connected. In the pair-component incidence multigraph, with one edge
per label between its two pair components, their seed nodes are then
joined directly. If disjoint, the loss from counting only the larger
connected set is at most |F_A|. Conditional on F_A, with a=|F_A|/N,
disjointness implies that the images of t fixed distinct source seed
vertices in the third permutation all avoid F_A. That permutation is
independent of F_A. The upper tuple bound, summed over distinct target
tuples, bounds the avoidance probability by
(1+eps)*(N-|F_A|)_t/(N)_t <= (1+eps)*(1-a)^t.
The expected loss fraction is at most
(1+eps)*max_{0<=a<=1} a*(1-a)^t = d.

Scope
-----
Independence of the two output partitions allows conditioning on either
entire first pair. There is no tuple guarantee for an output partition
conditional on its block sizes, or for a chosen relabeling of it.
For example, even for uniform perfect-matching images, after fixing the
first image and conditioning on pair components all having size two,
the second image is forced to equal the first one. For a fixed cut D,
the four closure probabilities multiply. For a cut chosen from the
first pair, only the two unrevealed closure probabilities can be
multiplied conditional on that pair. Searching among all its closed
cuts after observing the second pair requires a separate argument.
The proof uses the original tuple estimates for fresh permutations
only. Merely knowing that both output partitions have few atoms, or
having a per-cut closure bound, does not give the vertex coverage
bound used here. For a matching p in this certificate is O(1/N),
and the argument gives no fixed-image theorem in the general case.
"""

from fractions import Fraction


def giant_lower_bound(component_sizes, seed_size, error=Fraction(1, 16)):
    """Return the exact lower bound on the expected largest fraction."""
    n = sum(component_sizes)
    t = min(100, seed_size)
    coverage = (1 - error)**3 / (1 + error) * sum(
        Fraction(size, n) * Fraction(seed_size * size, n + seed_size * size)
        for size in component_sizes
    )
    loss = (1 + error) * Fraction(t**t, (t + 1)**(t + 1))
    return 1 - (1 - coverage)**2 - loss


if __name__ == "__main__":
    error = Fraction(1, 16)
    coverage = (1 - error)**3 / (1 + error) * Fraction(19, 20) * Fraction(40, 41)
    loss = (1 + error) * Fraction(100**100, 101**101)
    assert 1 - (1 - coverage)**2 - loss > Fraction(917, 1000)
    for n in range(2, 30):
        for m in range(1, n + 1):
            for s in range(1, n + 1):
                factorial_moment = Fraction(m * (m - 1) * s * (s - 1), n * (n - 1))
                assert factorial_moment <= Fraction(m * s, n)**2

    # In this finite example 5% of the vertices belong to pairs.
    assert giant_lower_bound([40_000] + [1_000] * 910 + [2] * 25_000, 40_000) > Fraction(9, 10)
    print("Checked the exact numerical bound, moment inequality and mixed-size example.")
