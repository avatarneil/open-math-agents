"""Exact giant bounds for two independent matching images (MO 286057(b)).

Let m=N/2. With 100-tuple relative error at most 1/256, the minorants
certify every even N through 204. For independent image laws this relative
error follows from individual errors at most 1/16 by the dot-product
argument in HelfgottTwoImageWindow.py. The matching result transfers to two
source graphs all of whose components are even, using a pairing within
each connected component. A matching path is then a walk in the union
of the original graphs. The threshold is strict: the non-giant vertices
can occupy at most floor((m-1)/10) red pairs when a giant is present.

At N=220,222,224 there are exact rational relative tuple laws with no
giant. For N>=226 there is the simpler two-invisible-halves construction
in HelfgottTwoImageWindow.py. The gap N=206,...,218 remains open here.

Surgery for the exact relative obstruction. Start with the uniform cycle
profile, whose mass is proportional to

    b(profile) = product_j (2*j)^(-C_j) / C_j! .

Write a_s=sum b(A) over profiles A of weight s. A giant of length at least
102 can be split into two parts greater than 50, preserving all tested
moments. The other giants have a unique visible companion profile A of
weight s in [m-101, floor((m-1)/10)]. Write r=m-s. A surgery cell (s,j)
moves b(A) times its signed weight from (A,j,r-j) to (A,r). At forced s
use nonpositive moves to exhaust the original mass b(A)/(2*r) of (A,r).
For other s, the weight is nonnegative and may spend at most the original
mass of (A,j,r-j). If this creates a giant of length >=102, split it as
above. Every donor is distinct by construction: A has total weight less
than the smallest medium part and the two larger parts are ordered.

All moments with no medium part are unchanged pointwise. Because all
medium sizes exceed 25, a test can select at most one medium part, j.
For each j, and each test of smaller cycles of weight w <= 50-j, the
effect is proportional to the sum of signed cell weights times the
multiplicity of j and a_(s-w). This follows from the factorial-moment
identity for b(A), by deleting the test multiset from A. The rational
linear system sets every such sum to zero. MatchingSharpLaw.lean lifts
uniform short binomial moments to exact relative permutation tuple laws
by stabilizer averaging and uniform transporters. These witnesses thereby
preclude any certificate using the relative tuple marginals alone.

Product information. At exact uniformity there are no extra affine
equalities on relative laws from requiring an independent factorization.
Indeed let W be the orthogonal complement of the cylinder-test functions
of degrees 0 through 100 in the real group algebra of S_N. W is invariant
under left and right translations, and its orthogonal projector P
commutes with translations. With z=P(delta_identity), any h in W
satisfies h*z=P(h)=h, where * denotes convolution. Thus, for sufficiently
small real a, the exact tuple laws U+a*h and U+a*z are nonnegative and
their convolution is U+a^2*h (invert the second factor for the relative
permutation convention). This realizes every direction locally about U,
also after taking the matching profile. Sign constraints on an IID
autocorrelation cannot be imposed on arbitrary unequal factors. The
argument places no far-from-uniform witness in the product model, and
leaves open whether product inequalities can force the giant at N=220
or above.

Run with --surgery to find bases with SciPy and verify their feasibility
over Q. The probability minorants use only the standard library and
rational arithmetic.
"""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache

from HelfgottTwoImageWindow import matching_bound, moment_ratios


def companion_intensities(cap):
    """Coefficients of (1-z)^(-1/2), through degree cap."""
    result = [Fraction(1)]
    for weight in range(1, cap + 1):
        result.append(result[-1] * Fraction(2 * weight - 1, 2 * weight))
    return result


def interval_bound(m, lo, hi, delta, *, cap, witness=0):
    """Lower expectation bound for an interval test, times a marked witness.

    The result omits the uniform intensity of the marked cycle multiset.
    A node tests g(total size of later cycles). Telescoping in decreasing
    size order gives g(0) plus one child (g(x+j)-g(x)) per present j-cycle,
    evaluated on the cycles strictly later than that j-cycle. Ties use a
    fixed order. The alternatives at a node are pointwise minorants; we
    keep the one whose expectation bound is higher. When some sizes cannot
    be tested, replace g(x) by a lower envelope over shifts of zero or at
    least the smallest omitted size. This allows continued expansion in
    the sizes that fit, including in negative subtrees.
    """
    budget = 50
    ratios = moment_ratios(m, budget)
    scale = 10**15
    # Store integer multiples of 1/scale. Every division rounds down,
    # including for negative terms, so the arithmetic stays rigorous.
    positive = [scale * ratio * (1 - (delta if w else 0))
                for w, ratio in enumerate(ratios)]
    negative = [scale * ratio * (1 + (delta if w else 0))
                for w, ratio in enumerate(ratios)]
    coefficients = [
        ((lo.numerator, lo.denominator), (hi.numerator, hi.denominator))
        for lo, hi in zip(positive, negative)
    ]

    def mean(coef, w):
        numerator, denominator = coefficients[w][coef < 0]
        return coef * numerator // denominator

    @cache
    def visit(values, cap, weight, repeats):
        if not any(values):
            return 0
        direct = mean(min(0, *values), weight)
        if not cap:
            return mean(values[0], weight)
        if weight + cap > budget:
            new_cap = budget - weight
            lowered = tuple(min(x, 0, *values[i + new_cap + 1:])
                            for i, x in enumerate(values))
            return visit(lowered, new_cap, weight, 0)
        result = mean(values[0], weight)
        for j in range(1, cap + 1):
            child = tuple((values[i + j] if i + j < len(values) else 0) - x
                          for i, x in enumerate(values))
            new_repeats = repeats + 1 if j == cap else 1
            result += visit(child, j, weight + j, new_repeats) // (2 * j * new_repeats)
        return max(direct, result)

    result = visit((0,) * lo + (1,) * (hi - lo + 1), cap, witness, 0)
    visit.cache_clear()
    return Fraction(result, scale)


def giant_bound(m, delta=Fraction(1, 256)):
    """Lower bound for a component strictly larger than 0.9 times 2m."""
    if m <= 87:
        return matching_bound(m, 100, delta)
    hi = (m - 1) // 10
    if m <= 101:
        # At most one part exceeds floor(m/2). If the observed total is
        # at most hi there must be such a part, and it is a giant.
        return interval_bound(m, 0, hi, delta, cap=m // 2)
    if m == 102:
        # Mark a common edge, and allow up to nine additional pairs in
        # cycles of size at most 49. The total observed weight S is 1..10.
        # A bad remainder has two parts >=50; their only possibilities
        # are (50,51) for S=1 and (50,50) for S=2. Thus on bad profiles
        # the witness count is at most C_50. On good profiles it is <=10.
        marked = interval_bound(m, 0, hi - 1, delta, cap=49, witness=1) / 2
        charge = (1 + delta) * moment_ratios(m, 50)[50] / 100
        return max(Fraction(0), (marked - charge) / hi)
    return Fraction(0)


def surgery_system(m, first):
    """Variables add (sign=-1) or remove medium parts at fixed small profile."""
    budget = 50
    assert budget // 2 < first <= budget
    intensities = companion_intensities(m)
    lo, hi = max(0, m - 101), (m - 1) // 10
    forced = range(lo, hi + 1)
    cells = []
    bounds = []
    for s in range(first):
        r = m - s
        for j in range(first, min(budget, r // 2) + 1):
            k = r - j
            parts = (j, k) if k <= budget else (j,)
            cells.append((s, parts))
            bounds.append((None, 0) if s in forced else
                          (0, Fraction(1, 4 * j * k * (1 + (j == k)))))

    rows = [[int(s == t) for s, parts in cells] for t in forced]
    rhs = [-Fraction(1, 2 * (m - s)) for s in forced]
    for j in range(first, budget + 1):
        for w in range(budget - j + 1):
            rows.append([parts.count(j) * intensities[s - w] if j in parts and s >= w else 0
                         for s, parts in cells])
            rhs.append(0)
    return cells, rows, rhs, bounds


def exact_surgery(m):
    """Find a surgery basis numerically and verify its solution over Q."""
    import numpy as np
    from scipy.optimize import linprog

    first = {110: 45, 111: 46, 112: 48}[m]
    cells, rows, rhs, bounds = surgery_system(m, first)
    proposal = linprog(
        np.zeros(len(cells)),
        A_eq=np.array(rows, float) * 1000,
        b_eq=np.array(rhs, float) * 1000,
        bounds=[tuple(None if endpoint is None else float(endpoint)
                      for endpoint in interval) for interval in bounds],
        method="highs-ds",
    )
    if not proposal.success:
        raise ArithmeticError(proposal.message)
    weights = [Fraction(0)] * len(cells)
    free = []
    for i, (guess, (_, upper)) in enumerate(zip(proposal.x, bounds)):
        if abs(guess) < 1e-10:
            continue
        if upper is not None and abs(guess - float(upper)) < 1e-10:
            weights[i] = upper
        else:
            free.append(i)

    system = [
        [Fraction(row[i]) for i in free] +
        [target - sum(a * b for a, b in zip(row, weights))]
        for row, target in zip(rows, rhs)
    ]
    for col in range(len(free)):
        pivot = next(j for j in range(col, len(system)) if system[j][col])
        system[col], system[pivot] = system[pivot], system[col]
        pivot_value = system[col][col]
        system[col] = [entry / pivot_value for entry in system[col]]
        for j, row in enumerate(system):
            if j != col and row[col]:
                system[j] = [a - row[col] * b for a, b in zip(row, system[col])]
    for col, i in enumerate(free):
        weights[i] = system[col][-1]

    for row, target in zip(rows, rhs):
        if sum(a * b for a, b in zip(row, weights)) != target:
            raise ArithmeticError("Moment equality failed")
    for weight, (lower, upper) in zip(weights, bounds):
        if (lower is not None and weight < lower) or (upper is not None and weight > upper):
            raise ArithmeticError("Donor or recipient bound failed")
    return {cell: weight for cell, weight in zip(cells, weights) if weight}


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--surgery", action="store_true",
                        help="Verify the exact moment witnesses at N=220,222,224")
    parser.add_argument("--min-n", type=int, default=176)
    parser.add_argument("--max-n", type=int, default=204)
    args = parser.parse_args()
    if args.surgery:
        for m in range(110, 113):
            moves = exact_surgery(m)
            print(f"N={2 * m}: exact giant-free law with {len(moves)} nonzero transfers")
        return
    if not (2 <= args.min_n <= args.max_n <= 204) or args.min_n % 2 or args.max_n % 2:
        parser.error("Use even endpoints between 2 and 204")
    for n in range(args.min_n, args.max_n + 1, 2):
        bound = giant_bound(n // 2)
        if bound <= 0:
            raise ArithmeticError(f"Expected a positive certificate at N={n}")
        print(f"N={n}: probability lower bound ~{float(bound):.10g}", flush=True)


if __name__ == "__main__":
    main()
