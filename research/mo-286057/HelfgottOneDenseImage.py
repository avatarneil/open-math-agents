"""A three-image case of Helfgott 286057(b) requiring no group symmetry.

Fix k >= 2 and 0 <= eps < 1. On N >= k vertices take any graph G without
isolates. Draw its first two images independently under eps-relative ordered
tuple uniformity through k. Let the third permutation be independent with
arbitrary law, and let d_N be the cardinality of its support divided by N!.
Equivalently one can take d_N to be the fraction of distinct labelled graph
images in its image support. The latter may give a larger fraction.

Write H(x) = -x log x - (1-x) log(1-x), with natural logarithms, and
    c_k = (1/2 - 1/(k+1)) H(1/10),
    D_k = (1+eps^2) sum_{s=1}^k (16 sqrt(s)+4)/3.
If d_N > N(N+1) 2^D_k exp(-c_k N), the three images have a component larger
than 0.9N with positive probability. For fixed k,eps it suffices that
limsup log(1/d_N)/N < c_k. For k=100, c_k is about 0.15932.

Proof. For a partition P into component blocks, let U_s(P) be the number
of s-subsets that are unions of blocks. Since every block of G has size
t >= 2, its generating polynomial satisfies
  sum_s U_s(G) z^s = product_t (1+z^t) <= (1+z^2)^(N/2).
Indeed (1+z^t)^(1/t) is the t-norm of (1,z), decreasing with t.
Optimizing the coefficient bound gives U_s(G) <= exp(N H(s/N)/2),
including s=N by a limit.

For s<=k and fixed s-subsets A,B, the probability their images under the
first and second laws coincide is <= (1+eps^2)/binom(N,s). In fact each
subset-image distribution lies between (1+-eps)/binom(N,s) by summing
ordered tuple tests. The dot product of the two distributions cancels
both linear deviations from uniform and bounds the quadratic term by
eps^2/binom(N,s). Thus the expected number of common unions of size s
is at most (1+eps^2) U_s(G)^2/binom(N,s).

For X binomial(N,s/N), s is a mode, its variance is <=s, and at least
3/4 of its mass lies within distance 2 sqrt(s) of s by Chebyshev. There
are at most 4 sqrt(s)+1 integers there. Hence
    exp(N H(s/N))/binom(N,s) = 1/P(X=s) <= (16 sqrt(s)+4)/3.
Every component in the union of the first two graphs is a union of blocks
in each. The expectation bound therefore supplies a supported pair whose
union F has at most D_k components of size <= k.

Fix that pair. At 0<z<=1 the at most D_k small components contribute at
most 2^D_k to the generating polynomial of F. Every other component has
size >=k+1. The same norm bound and coefficient optimization, now for
t<=N/2 so the optimizer z<=1, give
    U_t(F) <= 2^D_k exp(N H(t/N)/(k+1)).
Under a UNIFORM third permutation, any specified t-set is preserved as a
union of image components with probability U_t(G)/binom(N,t). If the
triple union has no component exceeding 0.9N, some common union of F and
the third image has size in [0.1N,0.5N]. Indeed a component in [0.1N,0.9N]
works up to complementation; otherwise accumulate components of size <0.1N
until first reaching 0.1N. Union bound over integer t in the smaller
interval and use binom(N,t)>=exp(N H(t/N))/(N+1), since t is a binomial
mode. The resulting bad fraction is <= N(N+1) 2^D_k exp(-c_k N).
If the third support is larger, it contains a good image. Independence
puts all three selected images together with positive probability.

Relative tuple uniformity by itself need not force the third support to
meet this density criterion. This theorem leaves that case open.
"""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial, log, log1p


def unions(blocks):
    subsets = {0}
    for block in blocks:
        subsets.update([old | block for old in subsets])
    return subsets


def blocks_for(sizes, permutation):
    blocks = []
    offset = 0
    for size in sizes:
        blocks.append(sum(1 << v for v in permutation[offset : offset + size]))
        offset += size
    return blocks


def check(sizes):
    n = sum(sizes)
    original = unions(blocks_for(sizes, tuple(range(n))))
    cardinalities = [bin(mask).count("1") for mask in range(1 << n)]
    histogram = [sum(cardinalities[mask] == t for mask in original) for t in range(n+1)]
    counts = [0] * (n+1)
    for perm in permutations(range(n)):
        image = unions(blocks_for(sizes, perm))
        for mask in original & image:
            counts[cardinalities[mask]] += 1
    for t, count in enumerate(counts):
        assert Fraction(count, factorial(n)) == Fraction(histogram[t]**2, comb(n,t))


if __name__ == "__main__":
    for sizes in [(2,2,2), (3,3), (2,2,2,2), (2,3,3)]:
        check(sizes)
    entropy = -0.1*log(0.1) - 0.9*log1p(-0.1)
    print(f"Uniform common-set counts verified; k=100 exponent {(0.5-1/101)*entropy:.8f}")
