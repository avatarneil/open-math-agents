"""Exact finite checks for the asymmetric matching variance proof."""

from fractions import Fraction
from math import atanh, comb, prod, sqrt

from HelfgottLongOrbitSpectrum import overlay
from MatchingAssociationBounds import hook_dim, verify, zonal_spherical
from MatchingHamiltonianSpectrum import matchings_on


def h(j):
    return Fraction(comb(2 * j, j), 4**j)


def retained(r, g, t):
    return sum(h(g - u) * h(u - r) for u in range(max(r, t), g + 1))


def uniform_giant(m, g):
    # The component of width m-r, if present, is unique for r <= g < m/2.
    return sum(h(r) / (2 * (m - r) * h(m)) for r in range(g + 1))


def check_cutoff(m, g):
    for r in range(m):
        assert retained(r, g, 0) == int(r <= g)
    p = uniform_giant(m, g)
    assert p == sum(h(g - u) / (2 * (m - u) * h(m - u)) for u in range(g + 1))
    for t in range(1, g + 1):
        delta = h(g - t + 1) * sum(h(j) for j in range(t))
        assert delta == h(g - t + 1) * (2 * t - 1) * h(t - 1)
        for r in range(g + 1):
            discarded = 1 - retained(r, g, t)
            assert 0 <= discarded <= delta
            if r >= t:
                assert discarded == 0


def check_overlap(m, s):
    n = 2 * m
    w = m // 4 + 1
    probability = Fraction(1, prod(n - 2 * j - 1 for j in range(s)))
    markov = probability * Fraction(comb(m, s), comb(w, s))
    assert markov <= Fraction(16, n)**s


def check_spectrum(m):
    shapes, omega = zonal_spherical(m)
    valency = verify(m, shapes, omega)
    total = sum(valency.values())
    dimensions = {shape: hook_dim(tuple(2 * r for r in shape)) for shape in shapes}
    g = (m - 1) // 2  # Include more than one truncation strength at small m.
    check_cutoff(m, g)

    for t in range(g + 1):
        kernel = {rho: retained(m - rho[0], g, t) for rho in shapes}
        scalars = {
            shape: sum(valency[rho] * kernel[rho] * omega[shape][rho]
                       for rho in shapes) / total
            for shape in shapes
        }
        mean = scalars[(m,)]
        nontrivial = [shape for shape in shapes if shape != (m,)]
        assert all(scalars[shape] == 0 for shape in nontrivial if m - shape[0] <= t)
        weights = {shape: dimensions[shape] * scalars[shape]**2 for shape in nontrivial}
        trace = sum(weights.values())
        assert trace == sum(valency[rho] * (kernel[rho] - mean)**2
                            for rho in shapes) / total
        assert trace <= mean * (1 - mean) <= Fraction(1, 4)
        for rho in shapes:
            if 4 * rho.count(1) <= m:
                assert 4 * sum(r // 2 for r in rho) >= m
                bound = (1 - Fraction(t + 1, 6 * m))**((t + 4) // 4)
                covariance = sum(weights[shape] * omega[shape][rho] for shape in weights)
                assert abs(covariance) <= trace * bound

        if m <= 5:
            matchings = []
            for matching in matchings_on(list(range(2 * m))):
                partner = [0] * (2 * m)
                for a, b in matching:
                    partner[a], partner[b] = b, a
                matchings.append(partner)
            base = matchings[0]
            base_row = [kernel[overlay(base, other)] - mean for other in matchings]
            representatives = {}
            for matching in matchings:
                representatives.setdefault(overlay(base, matching), matching)
            for rho, anchor in representatives.items():
                direct = sum(value * (kernel[overlay(anchor, other)] - mean)
                             for value, other in zip(base_row, matchings)) / total
                spectral = sum(weights[shape] * omega[shape][rho] for shape in weights)
                assert direct == spectral, (m, t, rho)


if __name__ == "__main__":
    for m in range(1, 10):
        check_spectrum(m)
    for m in range(1, 100):
        check_cutoff(m, (m - 1) // 10)
    for m in (400, 401, 800, 1000, 10_000):
        check_overlap(m, 50)
    limit = atanh(sqrt(0.1))
    print("Exact overlap, convolution, trace and orbital covariance checks passed.")
    print(f"Strict 90% uniform limit: {limit:.12f}")
    for m in (100, 500, 1000):
        print(f"m={m}: {float(uniform_giant(m, (m - 1) // 10)):.12f}")
