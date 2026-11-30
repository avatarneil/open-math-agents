"""Check finite identities and bounds in HelfgottWidthEntropyAudit.html."""

from collections import Counter
from fractions import Fraction
from math import comb, log, sqrt

from HelfgottBinarySubspaceProduct import partitions
from HelfgottShortWidthCongruence import central, exact_profile_weights
from HelfgottWidthCapEntropy import finite_labelled_check, uniform_profile


def binomial_moment(profile, index):
    counts = Counter(profile)
    value = 1
    for width, multiplicity in Counter(index).items():
        value *= comb(counts[width], multiplicity)
    return value


def check_inversion():
    checked = 0
    for m, t in [(8, 2), (15, 3), (24, 4)]:
        reference = {profile: uniform_profile(profile) for profile in partitions(m)}
        inverted = dict(exact_profile_weights(m, t))
        assert all(weight > 0 for weight in inverted.values())
        indices = [profile for s in range(t + 1) for profile in partitions(s)]
        shorts = {tuple(sorted(j for j in profile if j <= t)) for profile in inverted}
        # With indices ordered by total width, the evaluation matrix is triangular.
        assert shorts == {tuple(sorted(index)) for index in indices}
        for row, profile in enumerate(indices):
            assert binomial_moment(profile, profile) == 1
            assert all(binomial_moment(profile, index) == 0 for index in indices[row + 1:])
        for index in indices:
            target = sum(p * binomial_moment(w, index) for w, p in reference.items())
            actual = sum(p * binomial_moment(w, index) for w, p in inverted.items())
            assert actual == target
            checked += 1
    return checked


def check_signed_rounding():
    signs = set()
    for t, cap in [(2, 4), (2, 7), (4, 7), (50, 52)]:
        for x in (4, 6, 8, 12):
            means = {j: Fraction(x**j, 2*j) for j in range(t + 1, cap + 1)}
            m = sum(j * mean for j, mean in means.items())
            assert m.denominator == 1
            bound = t + sum(means)
            if min(means[cap], means[cap - 1]) < bound + 1:
                continue
            for short in range(t + 1):
                counts = {j: mean.numerator // mean.denominator for j, mean in means.items()}
                delta = int(m) - short - sum(j * count for j, count in counts.items())
                assert delta == sum(j * (means[j] - counts[j]) for j in means) - short
                assert -t <= delta < sum(means)
                counts[cap] += delta
                counts[cap - 1] -= delta
                assert min(counts.values()) >= 0
                assert sum(j * count for j, count in counts.items()) == m - short
                assert all(abs(counts[j] - means[j]) <= bound + 1 for j in means)
                signs.add((delta > 0) - (delta < 0))
    assert signs == {-1, 0, 1}


def check_escape():
    m, t, cap = 12, 2, 4
    # A rational tilt e^g = 2^(-S) makes both conditional reference laws exact.
    reference = {w: uniform_profile(w) for w in partitions(m)}
    short = {w: sum(j for j in w if j <= t) for w in reference}
    tilted = {w: q / 2**short[w] for w, q in reference.items()}
    z0 = sum(q for w, q in tilted.items() if max(w) <= cap)
    z1 = sum(tilted.values()) - z0
    assert 0 < z0 < 1 and 0 < z1 < 1
    for p in (Fraction(1, 1000), Fraction(1, 20), Fraction(1, 2), Fraction(3, 4)):
        law = {
            w: (1-p) * q / z0 if max(w) <= cap else p * q / z1
            for w, q in tilted.items()
        }
        assert sum(law.values()) == 1
        assert sum(q for w, q in law.items() if max(w) > cap) == p
        mean_score = -float(sum(q * short[w] for w, q in law.items())) * log(2)
        deficit = sum(float(q) * log(q / reference[w]) for w, q in law.items())
        binary_entropy = -float(p)*log(p) - float(1-p)*log(1-p)
        gap = mean_score - log(z0) - deficit
        assert abs(gap - (float(p)*log(z1/z0) + binary_entropy)) < 1e-12
        assert max(0, gap) / (max(0, log(z1/z0)) + 2) <= sqrt(p)
    # Directly check the Poisson coefficient identity at the test tilt x=2.
    means = [Fraction(2**j if j > t else 1, 2*j) for j in range(1, cap + 1)]
    poisson_coefficient = [Fraction(1)] + [Fraction(0)] * m
    for mass in range(1, m + 1):
        poisson_coefficient[mass] = sum(
            j * means[j-1] * poisson_coefficient[mass-j]
            for j in range(1, min(cap, mass) + 1)
        ) / mass
    assert z0 == poisson_coefficient[m] / (2**m * central(m))


def check_giant_mixture():
    checked = 0
    for m, r0, r1 in [(12, 0, 2), (25, 2, 5), (120, 5, 11), (1000, 85, 99)]:
        length = r1 - r0 + 1
        # If residual width is at most r1 < m/2, the largest component is unique.
        relative_mass = [
            central(s) / (2*(m-s)*central(m)) for s in range(r1 + 1)
        ]
        average = [Fraction(0)] * (r1 + 1)
        for r in range(r0, r1 + 1):
            row = [2*(m-r)*central(m-r)*central(r-s) for s in range(r + 1)]
            assert sum(q * w for q, w in zip(relative_mass, row)) == 1
            for s, density in enumerate(row):
                average[s] += density / length
        assert sum(q * w for q, w in zip(relative_mass, average)) == 1
        assert all(density**2 <= Fraction(16*m, length) for density in average)
        checked += 1
    return checked


if __name__ == "__main__":
    pins = finite_labelled_check(m=6, t=2, cap=5)
    moments = check_inversion()
    check_signed_rounding()
    check_escape()
    mixtures = check_giant_mixture()
    print(f"Checked {pins} labelled pins, {moments} exact moments, signed rounding, "
          f"the escape identity and {mixtures} exact kernel mixtures.")
