#!/usr/bin/env python3
"""Exact checks for the Hamiltonian assembly, with no P3/dual rate search."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod

from MatchingAssociationBounds import zee

from HelfgottNearBandMiddle import (
    D, all_matchings, cat, dim2, overlay, pieri_g, zon,
)


def log_interval(value):
    """Natural log enclosed by a rational atanh series and geometric tail."""
    def series(x):
        t = (x - 1) / (x + 1)
        partial = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(24))
        return partial, partial + 2 * t ** 49 / (49 * (1 - t * t))

    shift = 0
    while value < 1:
        value *= 2
        shift -= 1
    while value > 2:
        value /= 2
        shift += 1
    lo, hi = series(value)
    a, b = series(Q(2))
    return lo + min(shift * a, shift * b), hi + max(shift * a, shift * b)


def entropy_lb(*probabilities):
    return -sum(p * log_interval(p)[1] for p in probabilities if p)


def f_upper(s):
    return log_interval(Q(2))[1] - entropy_lb(1 - s, s / 3, s / 3, s / 3)


def check_rates():
    beta = Q(1000, 2001)
    col = f_upper((beta - Q(1, 10)) / (2 * (1 - Q(1, 10))))
    band = f_upper(beta / 2)
    t = Q(499, 500)
    near_band = -t * beta * log_interval(Q(2))[0] + (1 - t * beta) * f_upper(
        beta * (1 - t) / (2 * (1 - t * beta))
    )

    def psi(alpha):
        return (1 + alpha - 2 * beta) * log_interval(Q(2))[1] - beta * entropy_lb(
            alpha / beta, 1 - alpha / beta
        )

    alpha, xi = Q(7, 20), Q(3, 40)
    p, q = (alpha - xi) / (1 - beta), xi / beta
    coeff = 1 - alpha - 2 * (beta - xi)
    ln2_lo, _ = log_interval(Q(2))
    # Binary entropy is at most ln(2); here the two ln(2) coefficients combine.
    phi = (coeff + 1 - beta) * log_interval(Q(2))[1] - beta * entropy_lb(q, 1 - q)
    slope = -ln2_lo + log_interval((1 - p) / p)[1]
    bounds = dict(column=col, band=band, near_band_endpoint=near_band,
                  hook_A=max(psi(Q(1, 10)), psi(alpha)), hook_B=phi)
    for name, value in bounds.items():
        assert value < -Q(1, 1000), name
        print(f"{name}: rate upper bound {float(value):.8f} nats per edge")
    assert slope < 0


def check_pieri_and_spectrum():
    count = 0
    for m in range(2, 10):
        parts, omega = zon(m)
        for shape in parts:
            value = Q(prod(2*j-i for i, row in enumerate(shape) for j in range(row)
                           if i or j), 2**(m-1) * factorial(m-1))
            assert omega[shape][(m,)] == value
            assert (value == 0) == (len(shape) >= 3 and shape[2] >= 2)
            if value:
                assert (value > 0) == (len(shape) % 2 == 1)
        for c in range(1, m - 3):
            for b in range(2, (m - c)//2 + 1):
                a = m - c - b
                core = (a, b)
                _, core_omega = zon(a + b)
                shape = core + (1,)*c
                # Average over all profiles of the overlay with a fixed anchor.
                coefficient = 0
                for rho in parts:
                    radial_sum = Q(0)
                    for k in range(len(rho) + 1):
                        for indices in combinations(range(len(rho)), k):
                            if sum(rho[i] for i in indices) == c:
                                rest = tuple(r for i, r in enumerate(rho) if i not in indices)
                                radial_sum += Q(-1, 2)**(c - k) * core_omega[core][rest]
                    weight = Q(2**(m-len(rho))*factorial(m), D(m)*zee(rho))
                    coefficient += weight * radial_sum * omega[shape][rho]
                coefficient *= Q(dim2(shape), comb(m, c))
                g = Q((2*a+1)*2*b, (2*a+c+1)*(2*b+c))
                assert coefficient == g == pieri_g(core, shape, c)
                ratio = (Q(dim2(shape), dim2(core)) * abs(omega[shape][(m,)] / core_omega[core][(a+b,)])
                         * Q(D(c)*D(a+b), D(m)*cat(c)) / g)
                assert ratio == Q(m*(c+1), (a+b)*2**c) * Q(2*a*(2*b-1), (2*a+c)*(2*b+c-1))
                count += 1
    print(f"{count} exact Pieri and M ratios (m <= 9), including tied rows and b=2")


def check_labelled():
    m = 5
    shape, core = (2, 2, 1), (2, 2)
    matchings = list(all_matchings(range(2*m)))
    root = matchings[0]
    _, omega = zon(m)
    _, core_omega = zon(m-1)
    d = dim2(shape)
    for B in (1, 2, 3):
        # B=3 is the inclusive low-degree boundary.
        mu = {x: (1 + (omega[shape][overlay(root, x)]/2 if B < 3 else Q(0)))/D(m)
              for x in matchings}
        masses = {(): sum(mu.values())}
        for x, weight in mu.items():
            for k in range(1, B + 1):
                for pin in combinations(x, k):
                    masses[pin] = masses.get(pin, 0) + weight
        for pin, mass in masses.items():
            assert mass == Q(D(m-len(pin)), D(m))
        energies = []
        for edge in combinations(range(2*m), 2):
            residual = [(tuple(e for e in x if e != edge), weight/masses[(edge,)])
                        for x, weight in mu.items() if edge in x]
            energy = sum(w*v*core_omega[core][overlay(x, y)]
                         for x, w in residual for y, v in residual)
            energies.append(energy)
        g = Q(4, 6)
        left = g * (Q(1, 4*d*d) if B < 3 else 0)
        closed = sum(energies) * Q(1, (2*m-1)**2*m)
        assert left <= closed <= Q(1, 2*m-1)*max(energies)
        if B == 1:
            assert left > 0
        if B == 3:
            assert all(e == 0 for e in energies)
    print("Labelled m=5 checks passed at c=B, c<B and b+c=B")


if __name__ == "__main__":
    check_rates()
    check_pieri_and_spectrum()
    check_labelled()
