"""Exact checks of the block comparison and sequential bound through m=10."""
from collections import Counter
from fractions import Fraction
from math import comb, prod
import sys

from MatchingAssociationBounds import verify, zonal_spherical
from MatchingHamiltonianSpectrum import matchings_on


def overlay(left, right):
    unseen = set(range(len(left)))
    widths = []
    while unseen:
        x = min(unseen)
        width = 0
        while x in unseen:
            y = left[x]
            unseen.remove(x)
            unseen.remove(y)
            width += 1
            x = right[y]
        widths.append(width)
    return tuple(sorted(widths, reverse=True))


def check_orbital_action(m, shapes, omega, valency):
    partners = []
    for matching in matchings_on(list(range(2 * m))):
        partner = [0] * (2 * m)
        for a, b in matching:
            partner[a], partner[b] = b, a
        partners.append(partner)
    base = partners[0]
    representatives = {}
    for matching in partners:
        representatives.setdefault(overlay(base, matching), matching)
    for rho, anchor in representatives.items():
        counts = Counter((overlay(anchor, match), overlay(base, match))
                         for match in partners)
        for sigma in shapes:
            for row in omega.values():
                measured = sum(counts[sigma, tau] * row[tau] for tau in shapes)
                assert measured == valency[sigma] * row[sigma] * row[rho]


def check(m):
    shapes, omega = zonal_spherical(m)
    valency = verify(m, shapes, omega)
    if m <= 5:
        check_orbital_action(m, shapes, omega, valency)
    comparisons = 0
    for shape in shapes:
        row = omega[shape]
        k = m - shape[0]
        hamiltonian = Fraction(
            prod(2 * j - i for i, width in enumerate(shape)
                 for j in range(width) if i or j),
            prod(2 * j for j in range(1, m)),
        )
        assert row[(m,)] == hamiltonian
        assert abs(hamiltonian) <= Fraction(1, 2**k)
        bounds = [Fraction(1)]
        for t in range(1, (k + 1) // 2 + 1):
            j = t - 1
            bounds.append(bounds[-1] * (1 - Fraction(k - 2 * j, 3 * (m - 2 * j - 1))))
        positive = [
            sum(
                comb(t, i) * Fraction(2 ** (t - i), 3**t) *
                row[(2,) * i + (1,) * (m - 2 * i)]
                for i in range(t + 1)
            )
            for t in range(min(m // 2, (k + 1) // 2) + 1)
        ]
        for rho in shapes:
            available = sum(r // 2 for r in rho)
            for t in range(min(available, (k + 1) // 2) + 1):
                assert abs(row[rho]) <= positive[t] <= bounds[t], (m, shape, rho, t)
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    count = sum(check(m) for m in range(1, limit + 1))
    print(f"Verified {count} exact profile/shape/test-count comparisons through m={limit}.")
    print(f"Verified the zonal values by direct orbital action through m={min(limit, 5)}.")
