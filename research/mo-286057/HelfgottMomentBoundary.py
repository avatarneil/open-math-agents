"""Exact relative 100-tuple obstructions for a >90% matching component.

A cell specifies the total weight s of cycles shorter than a cutoff and
the multiset of tested larger cycles. All other cycles have size >50.
Within the cell choose the short profile A with unnormalized weight
b(A) = product (2*j)^(-C_j) / C_j!. Choose one feasible completion of the
large parts. The variables are multipliers of b(A), rather than masses.

When a binomial test selects short cycles of total weight w, deleting
them from A gives the coefficient a[s-w] times the intensity of the
selected multiset. Here a is the generating function of short profiles.
After cancelling the common intensity, all tests with the same w and
same large selection have identical equations. The empty test enforces
normalization to the mass of the uniform profile weights. Dividing all
cell masses by that mass yields a probability law.

Use the moment-to-transporter argument in MatchingSharpLaw.lean with
these realizations. MatchingHomPolynomial.lean gives the induced
pattern counts, and MatchingWeightedShuffle.lean lifts those counts to
exact relative permutation tuple marginals. The witnesses therefore
also obey any positive relative-error tolerance. Factorization as the
relative law of independent images is a separate question.

Run with NumPy, SciPy, and python-flint to check N=210,212,214,216,218.
The smaller bases can be checked without python-flint.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, prod

from HelfgottTwoImageGiant import companion_intensities


@cache
def partitions(total, minimum):
    if total == 0:
        return ((),)
    return tuple(
        (part,) + tail
        for part in range(minimum, total + 1)
        for tail in partitions(total - part, part)
    )


def boundary_system(m, cutoff):
    short = [Fraction(1)]
    for s in range(1, m + 1):
        # Logarithmic differentiation of exp(sum(z**j / (2*j))).
        previous = sum(short[s - j] for j in range(1, min(s, cutoff - 1) + 1))
        short.append(previous / (2 * s))

    completions = {}
    for s in range(m + 1):
        for large in partitions(m - s, cutoff):
            if large and 10 * large[-1] > 9 * m:
                continue
            visible = tuple(part for part in large if part <= 50)
            completions[s, visible] = large

    tests = [
        (w, selected)
        for total in range(51)
        for selected in partitions(total, cutoff)
        for w in range(51 - total)
    ]
    uniform = companion_intensities(m)
    targets = [
        uniform[m - w - sum(selected)] *
        prod(Fraction(1, 2 * j * i)
             for j, count in Counter(selected).items()
             for i in range(1, count + 1))
        for w, selected in tests
    ]
    return completions, short, tests, targets


def exact_witness(m, cutoff):
    """Use a numerical basis proposal and verify all identities over Q."""
    import numpy as np
    from scipy.optimize import linprog

    completions, short, tests, targets = boundary_system(m, cutoff)
    cells = list(completions)
    counts = np.zeros((51, len(cells)), dtype=np.int8)
    for column, (_, visible) in enumerate(cells):
        for part in visible:
            counts[part, column] += 1
    totals = np.array([s for s, _ in cells])
    padded = np.r_[np.zeros(50), np.array(short, dtype=float)]
    matrix = np.empty((len(tests), len(cells)))
    for index, ((w, selected), target) in enumerate(zip(tests, targets)):
        coeff = padded[50 + totals - w]
        for j, count in Counter(selected).items():
            for i in range(count):
                coeff = coeff * (counts[j] - i) / (i + 1)
        matrix[index] = coeff / float(target)
    proposal = linprog(
        np.zeros(len(cells)), A_eq=matrix, b_eq=np.ones(len(tests)),
        bounds=(0, None), method="highs-ds",
    )
    del matrix
    if not proposal.success:
        raise ArithmeticError(proposal.message)

    support = [i for i, weight in enumerate(proposal.x) if weight > 0]
    rows = []
    for w, selected in tests:
        selected_counts = Counter(selected)
        rows.append([
            short[s - w] * prod(comb(visible.count(j), count)
                                for j, count in selected_counts.items())
            if s >= w else Fraction(0)
            for s, visible in (cells[i] for i in support)
        ])

    if len(support) > 300:
        from flint import fmpq, fmpq_mat

        system = fmpq_mat([
            [fmpq(x.numerator, x.denominator) for x in row + [target]]
            for row, target in zip(rows, targets)
        ])
        reduced, rank = system.rref()
        if rank != len(support) or any(
            reduced[i, i] != 1 for i in range(len(support))
        ):
            raise ArithmeticError("Expected a full-rank consistent basis")
        weights = [Fraction(int(reduced[i, len(support)].p),
                            int(reduced[i, len(support)].q))
                   for i in range(len(support))]
    else:
        system = [row + [target] for row, target in zip(rows, targets)]
        for col in range(len(support)):
            pivot = next(i for i in range(col, len(system)) if system[i][col])
            system[col], system[pivot] = system[pivot], system[col]
            divisor = system[col][col]
            system[col] = [entry / divisor for entry in system[col]]
            for i, row in enumerate(system):
                if i != col and row[col]:
                    system[i] = [a - row[col] * b for a, b in zip(row, system[col])]
        weights = [system[i][-1] for i in range(len(support))]

    if any(weight < 0 for weight in weights):
        raise ArithmeticError("Negative rational weight")
    for row, target in zip(rows, targets):
        if sum(a * weight for a, weight in zip(row, weights)) != target:
            raise ArithmeticError("Rational moment equality failed")

    return {(cells[i][0], completions[cells[i]]): weight
            for i, weight in zip(support, weights) if weight}


if __name__ == "__main__":
    for m, cutoff in {105: 16, 106: 34, 107: 45, 108: 47, 109: 48}.items():
        witness = exact_witness(m, cutoff)
        print(f"N={2 * m}: exact giant-free law with {len(witness)} cells", flush=True)
