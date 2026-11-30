"""Two-image >90% giant for all no-isolate graphs on 2..205 vertices.

Let P be the partition refining each connected component into pairs and,
for each odd component, one triple. Membership in a block implies
connectivity within the original graph, so it suffices to find a giant in
the join of the two relabeled partitions. Pull back by one of the two
images to use P and a relative relabeling of P. By independence, the
probability of any given ordered t-tuple map in the relative law is the
dot product of the two individual output distributions. Their centered
relative errors each sum to zero; the remaining product correction has
absolute value <= (1/16)^2. Lower tuple orders follow by summation. This
also works for two different original graphs with the same number q of
odd components, since both refinements have p pairs and q triples.

The incidence multigraph has a vertex for each block on each side and
one edge for each common label. Its components correspond to the
components of the partition join, with the number of incidence edges
giving the number of labels. In the uniform model, a relabeling is a
uniform bijection of labeled stubs, with two or three stubs per block.

For specified block collections with s stubs on each side, stipulating
that the bijection restricts to a connected bijection between them uses s
tuple entries: sum the disjoint cylinders for each connected bijection.
Thus all the nonnegative component means below, including joint moments
involving several disjoint components of total size <=100, inherit one
factor of 1 +/- 1/256. In the uniform model the connected count is
computed by subtracting all bijections whose component containing a
fixed left block is proper. Each such bijection is counted once by that
component, with the remaining stubs matched in (size-s)! ways. For
ordered disjoint witnesses, successively remove each specified witness;
under uniformity the remaining bijection is uniform. Divide by r! for
an unordered selection of r witnesses.

If a giant is absent, components of sizes <= floor(n/2) have total size
at least n/10. Indeed at most one component exceeds n/2, and its size is
at most 0.9*n. Therefore the sum of their sizes truncated at n/10,
and divided by n/10, is at least one. The same upper bound on failure
works if counts of components are replaced by counts of closed sets.
For that cheaper test count pairs of equally sized left and right block
collections. At s>100 expose a fixed 100 of the s left stubs and require
all images in the right collection. The probability under uniformity
is (s)_100/(n)_100, equal to binom(n-100,s-100)/binom(n,s). This tests
a necessary condition for closure and costs only 100 tuple entries.

At n=202..205, if a pair or four-vertex cycle witness is present and
its size w is > n-202, at most one component can exceed 100. Let M
count the witness components. On witness presence and giant failure,
components of sizes <=100 other than one removed witness have total
size at least n/10-w. Thus success probability is bounded below by
P(M>=1) minus the expected truncated mass of those remaining small
components multiplied by 1_{M>=1}. All components of size w are of
the witness type for w=2 or 4. Their contribution uses (M-1)_+, with
mean E[M]-P(M>=1). For any size s!=w use an odd Bonferroni truncation
for 1_{M>=1}, multiplied by C_s, or bound by C_s alone. For P(M>=1)
use an even Bonferroni truncation. All nonzero terms have total size
at most 100 and their signs determine which relative error to apply.

Run directly for the full certificate. The q=0 cases call the matching
certificate in HelfgottTwoImageGiant.py. All tests of positivity use
exact rational arithmetic or its downward-rounded integer minorants.
For 4<=n<=205 two is optimal in the worst case. For even n use disjoint
pairs; for odd n>=5 use one triangle and otherwise disjoint pairs.
Every single relabeling has the same component sizes. For n=2,3 every
no-isolate simple graph is already connected and one image suffices.
The window gives a finite theorem and does not settle the asymptotic
MathOverflow question (https://mathoverflow.net/questions/286057/).
"""

from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, factorial

from HelfgottTwoImageGiant import giant_bound


@cache
def block_selections(pairs, triples, size):
    return tuple(
        ((size - 3 * b) // 2, b, comb(pairs, (size - 3 * b) // 2) * comb(triples, b))
        for b in range(min(triples, size // 3) + 1)
        if 0 <= size - 3 * b <= 2 * pairs and (size - 3 * b) % 2 == 0
    )


@cache
def connected(a, b, c, d):
    """Connected labeled stub bijections, with block counts (a,b) and (c,d)."""
    size = 2 * a + 3 * b
    assert size == 2 * c + 3 * d and size > 0
    root_pair = a > 0
    answer = factorial(size)
    for s in range(2 if root_pair else 3, size - 1):
        for i, j, ways in block_selections(a - root_pair, b - (not root_pair),
                                          s - (2 if root_pair else 3)):
            for k, ell, other_ways in block_selections(c, d, s):
                answer -= (ways * other_ways * factorial(size - s) *
                           connected(i + root_pair, j + (not root_pair), k, ell))
    return answer


def component_mean(n, q, size):
    """Uniform expected number of components of the given vertex size."""
    p = (n - 3 * q) // 2
    selections = block_selections(p, q, size)
    numerator = sum(
        ways * other_ways * connected(a, b, c, d)
        for a, b, ways in selections
        for c, d, other_ways in selections
    )
    return Fraction(numerator, comb(n, size) * factorial(size))


def component_failure(n, q, delta=Fraction(1, 256)):
    """Bound failure via the truncated total size of smaller components."""
    return (1 + delta) * sum(
        (min(Fraction(1), Fraction(10 * s, n)) * component_mean(n, q, s)
         for s in range(2, n // 2 + 1)),
        Fraction(0),
    )


def marked_sieve(n, q, w, delta=Fraction(1, 256)):
    """Bonferroni certificate using a common pair or a four-vertex cycle."""
    assert w in (2, 4) and w > n - 202
    p = (n - 3*q) // 2
    j = w // 2

    def moments(r):
        if r*j > p:
            return Fraction(0)
        numerator = connected(j, 0, j, 0) ** r
        denominator = factorial(r)
        for i in range(r):
            numerator *= comb(p - i*j, j)**2
            denominator *= comb(n - i*w, w) * factorial(w)
        return Fraction(numerator, denominator)

    def term(r, val, upper):
        sign = (-1) ** (r + 1)
        return sign * val * (1 + delta * sign * (1 if upper else -1))

    lower = sum(term(r, moments(r), False) for r in range(1, 9))
    failure = Fraction(0)
    for s in range(2, 101):
        wt = min(Fraction(1), Fraction(10*s, n - 10*w))
        if s == w:
            failure += wt * ((1 + delta) * moments(1) - lower)
            continue
        upper = (1 + delta) * component_mean(n, q, s)
        for cap in range(1, min(7, (100-s)//w)+1, 2):
            val = sum(term(r, moments(r) * component_mean(n-r*w, q, s), True)
                      for r in range(1, cap+1) if r*j <= p)
            upper = min(upper, val)
        failure += wt * upper
    return lower - failure


def cut_failure(n, q, delta=Fraction(1, 256)):
    p = (n - 3*q) // 2
    failure = Fraction(0)
    for s in range(2, n//2 + 1):
        count = sum(ways for _, _, ways in block_selections(p, q, s))
        inflation = comb(n-100, s-100) if s > 100 else 1
        failure += min(Fraction(1), Fraction(10*s, n)) * Fraction(
            count**2 * inflation, comb(n,s))
    return (1 + delta) * failure



def odd_bound(n, q):
    """Return a success lower bound and the certificate used."""
    assert 2 <= n <= 205 and 0 < 3*q <= n and (n-q) % 2 == 0
    lower = 1 - cut_failure(n, q)
    if lower > 0:
        return lower, "closed sets"
    if n <= 201:
        return 1 - component_failure(n, q), "connected components"
    return marked_sieve(n, q, 4 if n >= 204 else 2), "marked components"


def check_connected_counts():
    """Independently enumerate small labeled bijections to check the recurrence."""
    for size in range(2, 8):
        selections = block_selections(size // 2, size // 3, size)
        for a, b, _ in selections:
            for c, d, _ in selections:
                left = [tuple(range(i, i + 2)) for i in range(0, 2*a, 2)]
                left += [tuple(range(i, i + 3)) for i in range(2*a, size, 3)]
                right = [tuple(range(i, i + 2)) for i in range(0, 2*c, 2)]
                right += [tuple(range(i, i + 3)) for i in range(2*c, size, 3)]
                total = 0
                for image in permutations(range(size)):
                    blocks = left + [tuple(image[i] for i in block) for block in right]
                    reached = {0}
                    while True:
                        expanded = reached.union(*(block for block in blocks
                                                   if reached.intersection(block)))
                        if expanded == reached:
                            break
                        reached = expanded
                    total += len(reached) == size
                assert total == connected(a, b, c, d), (a, b, c, d)


def main():
    check_connected_counts()
    counts = {}
    worst_odd = (Fraction(2), (0, 0))
    for n in range(2, 206):
        for q in range(n % 2, n // 3 + 1, 2):
            lower, method = odd_bound(n, q) if q else (giant_bound(n // 2), "matchings")
            if lower <= 0:
                raise ArithmeticError((n, q, lower, method))
            counts[method] = counts.get(method, 0) + 1
            if q:
                worst_odd = min(worst_odd, (lower, (n, q)))
    print(f"Every (n,q) for 2 <= n <= 205 certified: {counts}")
    lower, (n, q) = worst_odd
    print(f"Smallest displayed odd-case lower bound: {float(lower):.10g} at n={n}, q={q}")
    for n in (203, 205):
        lower, method = odd_bound(n, 1)
        print(f"n={n}, q=1: lower bound {float(lower):.10g} via {method}")


if __name__ == "__main__":
    main()
