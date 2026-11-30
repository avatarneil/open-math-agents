"""Three relabelings of a graph without isolated vertices.

Put c = H(1/10)/2 = 0.1625414867..., with natural logarithms.
The worst uniform failure probability is exp(-c N + O(log N)).
The largest density product of an all-failing rectangle is
exp(-3 c N + o(N)). Here a rectangle is a Cartesian product of three
possibly different permutation supports or graph-image supports.

Uniform upper bound
-------------------
A failing union has a closed cut of size N/10 <= t <= N/2. If its
largest component exceeds N/2, take its complement. Otherwise take
a component in the interval if one exists. In the remaining case
accumulate components until reaching N/10, stopping below N/5.

For original component sizes s_i >= 2, let U_t count component
unions of size t. For z > 0,
    U_t z^t <= product_i (1 + z**s_i) <= (1 + z**2)**(N/2).
The second inequality follows from (1+x)**a >= 1+x**a for
a >= 1 and x >= 0. Take z**2 = t/(N-t) to get U_t <= exp(N H(t/N)/2).
A fixed t-set is closed in a uniform image with probability
U_t / binom(N,t), since its inverse image is a uniform t-set.
Thus the failure probability is at most
    B = sum_t U_t**3 / binom(N,t)**2
      <= (N+1)**3 exp(-c N).
The binomial coefficient is at least exp(N H(t/N))/(N+1):
at parameter t/N the mass at t is maximal and hence >= 1/(N+1).

Sharpness of the uniform rate
-----------------------------
For even N take a perfect matching and let t be the smallest even
integer >= N/10 (for sufficiently large N). A fixed t-cut is closed
in one uniform matching with probability
    p = binom(N/2,t/2) / binom(N,t) = exp(-c N + O(log N)).
Given that all three matchings close the cut, the restrictions on
both sides are independent uniform matchings. On a side of size 2a,
the first two matchings have connected union with probability
    2**(a-1) (a-1)! / (2a-1)!! = 4**a / (2a binom(2a,a)) >= 1/(2a).
To count, order the a edges of the first matching, orient them and
join successive edges cyclically, dividing by a rotations and two
directions. For a=1 the count is one directly. For a=2 the formula
counts the two ways to connect the two edges.

Consequently the probability of exactly two components of sizes
t and N-t is at least binom(N,t) p**3 / (t (N-t)). The events for
different t-sets are disjoint since t < N/2 and the smaller side
is an actual component. This lower bound is exp(-c N - O(log N)).

For odd N start with a matching on N-1 vertices and enlarge one edge
to a connected triple. In the three independent images condition on
two fixed labels belonging to the triple in each image. This costs
[6/(N(N-1))]**3. Contract the two labels to one. By relabeling symmetry
the resulting three matchings are independent and uniform. Use the
even-size argument with t the smallest even integer >= N/10 and count
only cuts avoiding the contracted vertex. This replaces binom(N-1,t)
by binom(N-2,t), a constant-factor loss. Both components lift to
connected components because the original triple is connected, and
the larger side increases by one to N-t.

Arbitrary supports and laws
---------------------------
A permutation support has density |A|/N!. An image support has
density |A| divided by the size of the image orbit. Both conventions
agree under pullback to permutations because fibers have equal size.
For independent draws, success has positive probability whenever
the product of the three support densities exceeds B. This follows
by testing the rectangle under the uniform product measure.
Writing d_i for the Shannon entropy deficit of the ith law relative
to uniform, its support density is at least exp(-d_i). Thus a
sufficient entropy criterion is sum_i d_i < -log B when 0 < B < 1.
For a probability estimate, if the true uniform failure mass is b
with 0 < b < 1 and the failure mass under the three laws is q,
data processing gives binary relative entropy D(q || b) <= sum_i d_i.

Sharp rectangle rate
--------------------
Let K be the number of components in the union of two independent
uniform images. Uniformly over the original graph and 1 <= r <= N/2,
    Pr(K >= 2r) <= 48**N / r!.
Indeed fix the first image. If K >= 2r, at least r union components
have size at most L = floor(N/r), since r disjoint sets larger than
L would exceed N. Count ordered disjoint common closed sets of sizes
2 <= s_1,...,s_r <= L and total m <= N. For each size list, the count
of candidate ordered tuples closed in either original graph is at
most 2**N r**(m/2). Choose the included original components and assign
each to one of r slots, using at most m/2 components. For a fixed tuple
in the first image, the inverse tuple in the second is uniform among
(N)_m / product_i s_i! tuples. Now product_i s_i! <= L**m,
(N)_m >= N**m exp(-N) by N! >= (N/e)**N, and rL <= N. Thus the expected
number of tuples per size list is <= 4**N exp(N). There are at most
2**N size lists, by counting all positive compositions of totals up
to N. The event produces at least r! ordered tuples. This proves
even the bound (8e)**N / r!, so 48 is a convenient integer constant.

Write a_i for the support densities. If a_j a_k > 48**N/r!, those two
supports contain a pair whose union has fewer than 2r components.
Every bad third image must close one of at most 2**(2r) cuts of this
pair with size in [N/10,N/2]. Each such cut has uniform probability
at most (N+1) exp(-c N) of being closed. Therefore a bad rectangle
must satisfy a_i <= 2**(2r) (N+1) exp(-c N) for each i whose other
two densities meet the pair condition.

Take r = ceil(10 N/log N) for sufficiently large N. By Stirling,
48**N/r! = exp((log(48)-10+o(1))N), below exp(-3c N).
If the rectangle density product is <= 48**N/r!, it already obeys
the claimed exponential bound. Otherwise every pair density product
exceeds 48**N/r!, so applying the third-coordinate bound three times
gives exp(-3c N + O(N/log N)). Equivalently for any fixed eta > 0,
a density product > exp(-(3c-eta)N) guarantees success for all
sufficiently large N, as does sum_i d_i < (3c-eta)N. One can also
use the individual bounds for unbalanced support sizes.

For the matching example, give all three coordinates the support
of all matchings that close a single prescribed t-cut, with t chosen
as above. Both sides have size <= 0.9N, so every triple fails. The
product is p**3 = exp(-3c N + O(log N)). For odd N, impose in each
coordinate the additional two-label condition from the odd-size
uniform argument, then close one fixed cut in the contracted matching
avoiding the contracted vertex. This changes the log density by only
O(log N). Thus the sharp obstruction uses the smallest eligible
side asymptotically. A half-half cut gives smaller supports.

Helfgott's MathOverflow question 286057(b) assumes bounded-tuple
marginals. These results establish a global density criterion;
the argument does not derive it from bounded-tuple marginals.
"""

from fractions import Fraction
from math import comb


def cut_bound(component_sizes):
    """Compute the uniform cut bound B exactly for a component profile."""
    sizes = tuple(component_sizes)
    if not sizes or min(sizes) < 2:
        raise ValueError("Expected a nonempty graph without isolates")
    n = sum(sizes)
    counts = [1] + [0] * (n // 2)
    for size in sizes:
        for t in range(n // 2, size - 1, -1):
            counts[t] += counts[t - size]
    return sum(
        (Fraction(counts[t] ** 3, comb(n, t) ** 2)
         for t in range((n + 9) // 10, n // 2 + 1)),
        Fraction(),
    )


def matching_failure_lower_bound(n):
    """Lower bound from exactly two components of unequal even sizes."""
    t = 2 * ((n + 19) // 20)
    if n % 2 or not 0 < t < n // 2:
        raise ValueError("Expected even n with unequal nonempty cut sides")
    p = Fraction(comb(n // 2, t // 2), comb(n, t))
    return comb(n, t) * p ** 3 / (t * (n - t))


if __name__ == "__main__":
    for n in range(8, 202, 2):
        assert matching_failure_lower_bound(n) <= cut_bound([2] * (n // 2))
    assert cut_bound([3, 3]) == Fraction(1, 50)
    assert cut_bound([7]) == 0
    print("Exact cut-bound checks passed.")
