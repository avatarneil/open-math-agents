"""Two arbitrary independent weak permutation laws give a connected matching
overlay with positive probability for every even N from 2 through 174.

The bound uses only exact rational arithmetic. It applies to graphs whose
components all have even order: pair vertices within each source component,
and replace each pair edge by a path in its source component. The two source
graphs may differ, since fixed conjugations preserve the tuple hypotheses.

If the graphs have the same number q of odd components, mark one vertex
per odd component and condition the relative permutation to map the q
marked vertices of one graph to those of the other. This costs q tuple
entries and changes the relative error to at most 2 delta/(1-delta)
by taking a ratio of cylinder probabilities. On the remaining vertices
every component has even size after deleting its marked vertex from
its block. Pair those vertices within each block, using paths in the
original graph. Each marked vertex lies in an odd component of size
at least three, so it joins the connected union if the remaining
vertices are connected. The conditioning event has probability at
least (1-delta)/(N)_q.

Relative law. For ordered t-tuples x,y, the probability that the relative
permutation sends x to y is the dot product of the two output distributions
for x,y. With D=(N)_t each distribution has entries (1+u_z)/D, with sum u_z=0
and |u_z| <= eps_i for law i. Their dot product is (1+mean(u_z v_z))/D.
Thus the relative error is at most delta=eps_1 eps_2. This argument allows
arbitrary dependence within each permutation, and needs independence
between the two draws.

Moments. Fix a red matching of m pairs and let C_j count alternating
components containing j red pairs (j=1 counts a common edge). For a
multiset of selected cycles with multiplicities a_j and weight w=sum j*a_j,
the mean of prod binom(C_j,a_j) under a uniform blue matching is
    R_w * prod (1/(2j))**a_j / a_j!
where R_w=prod_{i=0}^{w-1} 2(m-i)/(2(m-i)-1). Indeed choose disjoint groups
of red pairs, with multiplicity (m)_w / prod (j!)**a_j a_j!, and choose
one alternating cycle on each group in 2**(j-1)*(j-1)! ways. The probability
of any resulting prescription of w disjoint blue edges is the reciprocal
of prod_{i=0}^{w-1}(2(m-i)-1). Each prescription is a disjoint union of
relative-permutation tuple cylinders through 2w, by specifying the
preimages of all its endpoints. The same mean therefore has two-sided
relative error <= delta whenever 2w<=k. Weight zero is exactly normalized.

Sieve. Order potential short cycles by decreasing size, with fixed
tie-breaking inside each size. On any actual overlay, the polynomial for
avoidance expands as 1 minus the sum, over present cycles, of indicators
that no later present cycle exists. Recursively expand each sub-indicator
in the same way. A signed node in the expansion is its constant signed
term plus all child subtrees of the opposite sign. For a lower bound a
positive subtree can be replaced by zero, since before expansion it was
an indicator times the witness. For an upper bound the optional subtrees
are negative. Keep all mandatory children of each retained node. An
optional subtree is dropped if some mandatory child would exceed the
budget even at its maximum possible size, or if the resulting expectation
bound has the wrong sign. The latter choice acts on the whole subtree,
and uses the same fixed rule for all cycle identities with the given
lengths. Group by those lengths. Appending another j-cycle gives the
factor 1/(2j) divided by its new multiplicity, producing the factorials
above. A separately marked j-cycle can be treated as an initial witness
distinct from the cycles in the avoidance test.

For full connectivity it suffices to avoid cycles of sizes <= floor(m/2).
When m=2j, the event of having no smaller cycles but having a cycle of
size j consists precisely of two j-cycles. Its probability is half of
E[C_j times the indicator that no smaller cycle exists]. One separately
marked j-cycle and the upper sieve bound this correction.

Matching archives. MatchingSharpMoments.lean verifies the same uniform
moments and MatchingHomPolynomial.lean proves that equality of these
moments suffices for the stabilizer-averaged tuple tests. In particular
the usable relative-law information has a hard limit: for m>=102 one can
split a uniform profile's single m-cycle, whenever present, into two
parts >=51 without changing any counts C_1,...,C_50. For m>=113, split
*every* cycle greater than 0.9m into its two integer halves, both >=51
and both <=0.9m. Realize the modified profile as a matching and average
under the red stabilizer, then choose a uniform transporter to get an
exact 100-tuple permutation law (see MatchingSharpLaw.lean for the
moment-to-transporter argument). This rules out a proof of the respective
event from the relative tuple marginals alone at those sizes. It gives
no factorization into two independent weak permutation laws. The
101-block theorem in HelfgottTupleBlockPath.lean uses support closure;
the finite three-image result in HelfgottFiniteConnectivity.py applies
to all no-isolate graphs through N=4500.
"""

import argparse
from fractions import Fraction
from functools import cache
from math import prod


def moment_ratios(m, budget):
    values = [Fraction(1)]
    for j in range(budget):
        values.append(values[-1] * Fraction(2 * (m - j), 2 * (m - j) - 1))
    return values


def avoidance_sieve(ratios, delta):
    """Return exact expectation bounds, with the witness intensity factored out."""
    budget = len(ratios) - 1

    @cache
    def visit(cap, weight, odd, repeats, upper):
        sign = -1 if odd else 1
        error = delta if weight else 0
        error_direction = 1 if (sign > 0) == upper else -1
        score = sign * ratios[weight] * (1 + error_direction * error)
        for size in range(1, min(cap, budget - weight) + 1):
            new_weight = weight + size
            new_odd = not odd
            optional = new_odd == upper
            if optional and new_weight + size > budget:
                continue
            new_repeats = repeats + 1 if size == cap else 1
            child = visit(size, new_weight, new_odd, new_repeats, upper)
            improves = child < 0 if upper else child > 0
            if not optional or improves:
                score += child / (2 * size * new_repeats)
        return score

    def bound(cap, witness_weight, *, upper):
        assert 0 <= witness_weight <= budget
        assert upper or witness_weight + cap <= budget
        return visit(cap, witness_weight, False, 0, upper)

    return bound


def matching_bound(m, k, delta):
    """Lower bound for N=2m with relative-law error delta."""
    budget = min(m, k // 2)
    ratios = moment_ratios(m, budget)

    if budget == m:
        # The full-cycle count is itself a Boolean test in the budget.
        return (1 - delta) * ratios[m] / (2 * m)

    half = m // 2
    if half > budget:
        return Fraction(0)

    bound = avoidance_sieve(ratios, delta)
    lower = bound(half, 0, upper=False)
    if m % 2 == 0:
        balanced = bound(half - 1, half, upper=True) / (4 * half)
        lower = max(lower, bound(half - 1, 0, upper=False) - balanced)
    return max(Fraction(0), lower)


def connectivity_bound(n, q=0, k=100, eps1=Fraction(1, 16), eps2=Fraction(1, 16)):
    """Lower bound on N vertices with q odd components in each graph."""
    if n < 2 or k < 0 or not (0 <= eps1 < 1 and 0 <= eps2 < 1):
        raise ValueError("Require N>=2, k>=0 and errors in [0,1)")
    if q < 0 or 3 * q > n or (n - q) % 2:
        raise ValueError("Impossible number of odd components for graphs without isolates")
    delta = eps1 * eps2
    if q == 0:
        return matching_bound(n // 2, k, delta)
    if q > k or 3 * delta >= 1:
        return Fraction(0)
    conditional_error = 2 * delta / (1 - delta)
    alignment = (1 - delta) / prod(range(n - q + 1, n + 1))
    return alignment * matching_bound((n - q) // 2, k - q, conditional_error)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--k", type=int, default=100)
    parser.add_argument("--eps1", type=Fraction, default=Fraction(1, 16))
    parser.add_argument("--eps2", type=Fraction, default=Fraction(1, 16))
    parser.add_argument("--odd-components", type=int, default=0)
    parser.add_argument("--max-n", type=int, default=174)
    args = parser.parse_args()
    q = args.odd_components
    if q < 0:
        parser.error("--odd-components must be nonnegative")
    start = max(2, 3 * q)
    bounds = [
        (n, connectivity_bound(n, q, args.k, args.eps1, args.eps2))
        for n in range(start, args.max_n + 1, 2)
    ]
    if not bounds:
        parser.error("--max-n is below the minimum graph size")
    first_zero = next((n for n, value in bounds if not value), None)
    passes = [(n, value) for n, value in bounds if first_zero is None or n < first_zero]
    if passes:
        end, endpoint = passes[-1]
        worst_n, worst = min(passes, key=lambda pair: pair[1])
        print(f"Certified N from {start} through {end} in steps of two (q={q}).")
        print(f"Endpoint probability lower bound: {endpoint} (~{float(endpoint):.9g})")
        print(f"Smallest bound: {float(worst):.9g} at N={worst_n}.")
    if first_zero is not None:
        print(f"First inconclusive size: N={first_zero}.")
    if q == 0 and args.k == 100 and max(args.eps1, args.eps2) <= Fraction(1, 16):
        assert first_zero is None or first_zero > 174


if __name__ == "__main__":
    main()
