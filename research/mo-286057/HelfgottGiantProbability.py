"""Exact checks for the matching giant probability calculation."""

from fractions import Fraction
from math import comb

from HelfgottGiantDesign import cycle_profile, density_scale, h, matchings


def check_truncation():
    checks = 0
    for m in range(2, 43):
        for g in range((m - 1) // 2 + 1):
            coefficients = [h(g - u) / density_scale(m, u) for u in range(g + 1)]
            # A uniform full profile has expected count of cycles of width j
            # equal to h(m-j)/(2*j*h(m)). Above half there is at most one.
            uniform_tail = sum(h(s) / (2 * (m - s) * h(m)) for s in range(g + 1))
            assert sum(coefficients) == uniform_tail
            for s in range(g + 2):
                kept = Fraction(0)
                for t in range(g, -1, -1):
                    if t >= s:
                        kept += coefficients[t] * density_scale(m, t) * h(t - s)
                    loss = int(s <= g) - kept
                    bound = h(g - t + 1) * (2 * t - 1) * h(t - 1) if t else 0
                    assert 0 <= loss <= bound
                    checks += 1
    return checks


def overlay_largest(first, second):
    """Relabel first into the canonical pairs used by cycle_profile."""
    labels = {v: 2 * i + j for i, edge in enumerate(first) for j, v in enumerate(edge)}
    relabeled = tuple((labels[x], labels[y]) for x, y in second)
    return 2 * max(cycle_profile(len(first), relabeled))


def check_mixed_laws(n, cut_size, threshold):
    universe = list(matchings(tuple(range(n))))
    count = len(universe)
    preserves = [all((x < cut_size) == (y < cut_size) for x, y in matching)
                 for matching in universe]
    cut_count = sum(preserves)
    assert Fraction(cut_count, count) == Fraction(comb(n // 2, cut_size // 2),
                                                  comb(n, cut_size))
    # Deliberately unequal and independent factors.
    theta, phi = Fraction(1, 3), Fraction(2, 5)
    def mass(weight, inside):
        return (1 - weight) / count + weight * inside / cut_count

    uniform_hits = cut_hits = 0
    mixed_mass = Fraction(0)
    for i, first in enumerate(universe):
        for j, second in enumerate(universe):
            if overlay_largest(first, second) > threshold:
                uniform_hits += 1
                cut_hits += preserves[i] and preserves[j]
                mixed_mass += mass(theta, preserves[i]) * mass(phi, preserves[j])
    uniform = Fraction(uniform_hits, count**2)
    conditioned = Fraction(cut_hits, cut_count**2)
    assert uniform > conditioned
    assert mixed_mass == (1 - theta * phi) * uniform + theta * phi * conditioned
    return count**2


if __name__ == "__main__":
    profiles = check_truncation()
    pairs = check_mixed_laws(6, 2, 3) + check_mixed_laws(8, 2, 4)
    print(f"Exact checks passed for {profiles:,} cutoff, remainder and truncation "
          f"combinations and {pairs:,} independent ordered matching pairs.")
