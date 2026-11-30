"""Sparse partners for Helfgott's MO 286057(b).

A cut is a subset of labels, and it is closed by a graph if it is a
union of components. Call it eligible when its size is in [n/10,n/2].
A union with no component larger than 0.9n has an eligible cut: take
a component or its complement if one has size in [n/10,0.9n], or
accumulate components of size < n/10 up to the first eligible size.

Theorem. Let G have no isolates. Suppose the first two independent
permutation laws have upper relative tuple error eps <= 1/16 through
100. If all triples from these supports and an arbitrary third support
are bad, the uniform graph-orbit density a of the third support obeys

    log a <= - (1/25 - 1/101) n log(n)/2 + O(n).

The constant in O(n) is uniform in the graph and the laws. Equivalently
the coefficient of n log(n) is 38/2525. The first two supports can be
arbitrarily sparse. Permutation support density is bounded as well,
since all graph-image fibers have the same size. Independence ensures
every tuple of supported images has positive probability.

1. Pointwise sparse-partner lemma.
For any fixed first image M, put U_s = number of size-s unions of
components of G. Each size-s component of M union B is closed by both
graphs, and each fixed closed s-set of M is closed by the random
partner B with probability at most (1+eps) U_s / binom(n,s). Indeed
sum the upper ordered-tuple estimates over source closed sets and
their bijections to the prescribed target. The expected number of
small union components (size <= k=100) is at most

    C = (1+eps) sum_{s=1}^k (16 sqrt(s)+4)/3.

To see this, for z>0 the generating polynomial for U_s is bounded by
(1+z^2)^(n/2), since the component sizes are >=2 and the l^p norm of
(1,z) decreases with p. Coefficient optimization gives U_s<=exp(n h(s/n)/2)
where h is binary entropy in nats. Also s is a mode of Bin(n,s/n).
Chebyshev puts at least 3/4 of its mass within 2 sqrt(s) of s, containing
at most 4 sqrt(s)+1 integers. Thus exp(n h(s/n))/binom(n,s) is at most
(16 sqrt(s)+4)/3, including s=n by continuity. Some supported B has
at most C small components. All remaining components have size >=k+1,
so this particular union has at most n/(k+1)+C components. This choice
works for every M, including a mixer selected adaptively.

2. Mixer and entropy increment, checked independently.
Represent each component by a directed cyclic ordering, so the n arcs
form a derangement, with both directions present on each 2-cycle.
An arc stays within a graph component. For a partition into q atoms
of sizes a_i, let X_ij count arcs i->j under a random relabeling,
M_ij=X_ij/sqrt(a_i a_j), and u_i=sqrt(a_i/n). Both M and its transpose
fix u. The squared Frobenius norm of M-u u^T is sum X_ij^2/(a_i a_j)-1.

For ordered arc pairs on four vertices there are at most n^2 terms,
each with probability at most (1+eps)a_i^2 a_j^2/(n)_4. On three
vertices there are at most 2n terms and only i=j is possible, with
probability at most (1+eps)a_i^3/(n)_3. On two vertices there are at
most 2n terms, with probability at most (1+eps)a_i a_j/(n)_2.
Dividing by a_i a_j and summing gives

    E ||M-u u^T||_F^2 <= (1+eps) *
        (n^4/(n)_4 + 2n^2/(n)_3 + 2n q^2/(n)_2) - 1.

For q<=sqrt(n)/20 and sufficiently large n the bound is <= 7/100,
since its uniform limiting upper bound is (17/16)(1+1/200)-1.
By Markov, the chance the norm is <=2/7 is at least
1-(7/100)/(4/49) > 1/8. Call such an image a mixer for the partition.

If S is an atom union of fraction s, let x_i=u_i 1_{i in S}, and
decompose x=s*u+y with ||y||^2=s(1-s) and y orthogonal to u.
The fraction of arcs crossing S is 2(s-x^T M x), at least
2(5/7)s(1-s). Both directions contribute equally by the row and
column sums. If the mixer closes an eligible D and S differs from D
on a fraction d of vertices, every crossing arc of S touches a
disagreement vertex, and each such vertex touches at most two arcs.
Thus d >= (5/7)s(1-s). If d<.04, then .06<=s<=.54 and the right
side is at least (5/7)*.06*.94 > .04. The best atomwise predictor
of D therefore has error at least .04. By h(x)>=2 log(2) min(x,1-x),
the cut bit adds at least .08 log(2) entropy to the atom index of a
uniform vertex.

3. Iterate on the third support.
Start with the trivial partition. In each round choose a mixer for
the current partition, then a partner as in step 1. Every surviving
third image closes one of the at most 2^(n/101+C) eligible cuts of
this pair. Keep the images closing a most frequent such cut and
refine the partition by it. At least a 2^(-n/101-C) fraction survives
each step. Take t=floor(log2(sqrt(n)/20)) rounds. The partition then
has q<=2^t atoms and entropy H>=.08 t log(2). Every surviving image
closes this partition, meaning its components stay in individual atoms.

For atom proportions p_i, the uniform probability to close the
partition is at most (n+1)^(q-1) exp(-n H/2). In the source graph
count assignments of whole components to atoms of the prescribed
sizes. This count is a coefficient in the product of factors
sum_i z_i^s, one per component of size s. At z_i=sqrt(p_i) each
factor is <=1, bounding the coefficient by exp(n H/2). The inverse
images of the atoms under a uniform permutation are uniform over
the multinomial number of labelled allocations. Factor this number
into q-1 binomials and use the binomial mass at its mode, at least
1/(n+1) per factor, to get a denominator >=exp(n H)/(n+1)^(q-1).
Combining with the retained fraction gives

    log a <= (q-1) log(n+1) - ((1/25-1/101)n-C) t log(2).

Here t log(2)=(log n)/2+O(1) and q log(n+1)=o(n), proving the claim.

4. Fresh partners and a structural alternative for arbitrary supports.
Fix ANY supported first and third images M,T, and let F be their
union. Its eligible cut family is L(F). For a fixed eligible D, a
fresh second image B closes it with probability at most p below.
Choose 50 disjoint pairs in the components of G (pair vertices
arbitrarily inside each component, obtaining at least n/3 pairs).
If B closes D, these pairs land without crossing. There are at most
(s^2+(n-s)^2)^50 favorable assignments before enforcing distinctness
for D of size s. The relative 100-tuple bound therefore gives

    p_raw = (1+eps) (.82)^50 n^100/(n)_100.

There is a second estimate, useful at small relative error. With m
the number of disjoint pairs chosen (now keep all of them), let X
count crossing pairs and let mu=E_uniform X>=.18m>=.06n. A transposition
of two labels changes X by at most 2. Reveal a uniform permutation
one label at a time. Conditional completions for any two next-label
choices couple by that transposition, so each Doob increment has
absolute value <=2. Azuma's inequality gives
P(|X-mu|>=u)<=2 exp(-u^2/(8n)); integrating gives the uniform 50th
central moment <=2*25!*(8n)^25. For j<=50, the raw moment E X^j is
a nonnegative sum of tests on at most 2j vertices. Under two-sided
relative error eps its change is bounded by eps E_uniform X^j.
Expanding (X-mu)^50 and taking absolute values bounds the change
by eps E_uniform (X+mu)^50 <= eps (m+mu)^50. Since closure implies
X=0, we can use

    p = min(1, p_raw, 2*25!*(8n)^25/(.06n)^50 + eps*(1+1/.18)^50).

With only upper relative bounds use p=min(1,p_raw). In any all-bad
rectangle every fixed F has |L(F)|>=1/p by a union bound. More
strongly, fix ANY partition with <=sqrt(n)/20 atoms. At least 1/8
of the partner law mixes this partition by step 2. On each of these
outcomes a common eligible cut must add >=.08 log(2) entropy to the
partition. Applying the same union bound only to such cuts gives
at least 1/(8p) choices of entropy-increasing cuts in L(F).
Starting from the trivial partition, there are therefore at least
ceil(1/(8p))^t ordered entropy-increasing cut sequences in L(F)
of length t as in step 3. This requires the stated branching for
every fixed first-third pair and every small atom partition, even
for sparse supports. For exact tuple laws p=O(n^-25); the number of
sequences is at least exp((25/(2 log 2)-o(1)) (log n)^2).
For arbitrary eps<=1/16 the raw bound still gives a branching
constant exponential in tuple strength (and >2000 asymptotically
at strength 100).

For r independent fresh second images, conditional on F the expected
number of eligible cuts common to F and all r images is at most
|L(F)| p^r. The probability the enlarged union is bad is bounded by
the same quantity. In particular r>log(|L(F)|)/log(1/p) suffices
for a good enlarged union when p<1 and the family is nonempty.
For a uniform guarantee one can first choose a sparse pair M,T via
step 1 if T also has tuple control. Then |L(F)|<=2^(n/101+C).
This amplification tests the union of all sampled images. If each
three-image union is bad, each partner is guaranteed some cut in
L(F), with the choice potentially different for each draw. In
symbols, the triple obstruction is "for every B there exists D",
whereas the shrunk family concerns "there exists D for every B".
It leaves the density-free three-image question open.

Run this module to check the constants and enumerate a small exact
instance of the pointwise partner and fixed-cut tests.
"""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial, isqrt, prod


def check_constants():
    assert (Fraction(1, 25) - Fraction(1, 101)) / 2 == Fraction(38, 2525)
    assert Fraction(17, 16) * Fraction(201, 200) - 1 < Fraction(7, 100)
    assert 1 - Fraction(7, 100) / Fraction(4, 49) > Fraction(1, 8)
    assert Fraction(5, 7) * Fraction(6, 100) * Fraction(94, 100) > Fraction(4, 100)
    assert Fraction(17, 16) * Fraction(82, 100)**50 < Fraction(1, 8 * 2000)
    n = 10**6
    q = isqrt(n) // 20
    def falling(length):
        return prod(range(n - length + 1, n + 1))

    moment = Fraction(17, 16) * (
        Fraction(n**4, falling(4)) + Fraction(2 * n**2, falling(3))
        + Fraction(2 * n * q**2, falling(2))
    ) - 1
    assert moment <= Fraction(7, 100)


def union_masks(blocks):
    masks = [0]
    for block in blocks:
        encoded = sum(1 << vertex for vertex in block)
        masks += [mask | encoded for mask in masks]
    return set(masks)


def check_pointwise_partner():
    # Fix a labelled image distinct from the source partition.
    fixed = ((0, 4), (1, 3, 5), (2, 6, 7))
    fixed_unions = union_masks(fixed)
    n = 8
    sizes = {mask: bin(mask).count("1") for mask in fixed_unions}
    counts = [0] * (n + 1)
    pair_closed = 0
    for labels in permutations(range(n)):
        blocks = (labels[:2], labels[2:5], labels[5:])
        common = fixed_unions & union_masks(blocks)
        for mask in common:
            counts[sizes[mask]] += 1
        pair_closed += all((v < 2) == (w < 2) for v, w in
                           ((labels[0], labels[1]), (labels[2], labels[3])))
    for size, count in enumerate(counts):
        closed_count = sum(value == size for value in sizes.values())
        assert Fraction(count, factorial(n)) == Fraction(closed_count**2, comb(n, size))
    assert Fraction(pair_closed, factorial(n)) <= Fraction((2**2 + 6**2)**2, n * 7 * 6 * 5)


if __name__ == "__main__":
    check_constants()
    check_pointwise_partner()
    print("Exact constants and pointwise bounds checked over 40,320 relabelings.")
