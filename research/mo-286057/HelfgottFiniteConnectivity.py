"""A finite-range theorem for Helfgott MO 286057(b), with no support symmetry.

Fix any no-isolate graph A on N vertices. Add independent relabelings of
two further no-isolate graphs B,C. Assume both permutation laws give each
ordered t-tuple map mass <= (17/16)/(N)_t for t<=min(100,N).
The calculations below certify positive probability of FULL connectivity
at each tested N for which the upper bound is below one. The graphs may
be different, and A may also be an independent random image by conditioning.

Component count. For a graph partition into b blocks let U_s be the number
of s-subsets that are unions of blocks. These unions form an antichain of
subsets of the blocks, of cardinalities at most floor(s/2). In a uniformly
random ordering of the b blocks, any fixed j-block subset occurs as an
initial segment with probability 1/binom(b,j); at most one antichain
member can occur. Hence U_s <= max_{j<=s/2} binom(b,j). For s<=N/2
and b<=floor(N/2), this gives U_s <= M_s=binom(floor(N/2),floor(s/2)).
For every fixed s-set and s<=100, its probability of being a union of
image blocks is <= (17/16) M_s/binom(N,s), by summing the disjoint tuple
tests specifying its preimage. Thus the expected number of s-components
in F=A union B' is <= (17/16) M_s^2/binom(N,s). Put h=min(100,floor(N/2)).
Every component larger than h can be charged to its size divided by h+1.
Therefore there exists a supported B' such that F has at most
    N/(h+1) + (17/16) sum_{s=2}^h (1-s/(h+1)) M_s^2/binom(N,s)
components. Round this bound up termwise on a dyadic grid before taking
the floor; write K for the resulting integer bound, capped at floor(N/2).

Small cuts. For s<100, the fixed F has <= binom(K,min(s//2,K//2))
closed s-sets by the same antichain bound. Multiply by (17/16) M_s/binom(N,s)
and sum over 2<=s<=min(99,floor(N/2)). Singletons cannot be components.

Large cuts. For any fixed target T of size 100<=s<=N/2, refine the source
components of C into pairs and triples by pairing off vertices in each
component, leaving a triple when necessary. Test closure by the following
partial exposure. While at most 97 vertices are exposed and no test has
failed, take the first unexposed label of T, reveal its preimage, and
reveal the images of the remaining members of its source block. Reject
if any lies outside T. On success, all exposed targets lie inside T.
The label is available at each such step; the final exposure has between
98 and 100 distinct labels. At least 49 were forward tests of previously
unknown images, since each inverse query accounts for at least one forward
test. Under uniform sampling, before each forward test, conditional on
past success, the chance of an image in T is (s-u)/(N-u)<=1/2 where u
is the number of exposed labels. The chance of surviving 49 successive
forward tests is <=2^-49, including the interleaved inverse queries.
Closure in the original graph implies success. Every successful transcript
is a cylinder specifying at most 100 input-output pairs. Their disjoint
union transfers to the weak law with one factor of 17/16.

There are at most 2^(K-1) complementary pairs of cuts of F; choose one
smaller side per pair, breaking ties by a fixed ordering. Consequently
the large-cut failure contribution is <=(17/16) 2^(K-1-49).
A disconnected graph without isolates has a closed set of some size in
[2,N/2]. If the two bounds sum to <1, this proves the theorem. All
probability upper bounds in the certificate are rounded UP, in integers.
"""

from math import comb


GRID = 1 << 30


def ceil_ratio(a, b):
    return (a + b - 1) // b


def certificate(n):
    h = min(100, n//2)
    weights = [(s, comb(n//2, s//2), comb(n, s)) for s in range(2, h+1)]
    component_bound = ceil_ratio(GRID*n, h+1)
    for s, possible, total in weights:
        component_bound += ceil_ratio(GRID*17*(h+1-s)*possible**2,
                                      16*(h+1)*total)
    k = min(n//2, component_bound//GRID)
    bad = 0
    for s, possible, total in weights:
        if s < 100:
            candidates = comb(k, min(s//2, k//2))
            bad += ceil_ratio(GRID*17*candidates*possible, 16*total)
    if n >= 200:
        bad += ceil_ratio((GRID*17) << max(0,k-50), 16 << max(0,50-k))
    return k, bad


if __name__ == "__main__":
    for n in range(2, 4501):
        k, bad = certificate(n)
        assert bad < GRID, (n, k, bad, GRID)
    k, bad = certificate(4500)
    print(f"All N from 2 to 4500 pass. At N=4500: at most {k} components after two images; "
          f"conditional failure probability at most {bad}/{GRID}.")
