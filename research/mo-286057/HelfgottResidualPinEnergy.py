#!/usr/bin/env python3
"""Verify the 49-pin commuting-transposition budget and its Hamiltonian charges."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

from Helfgott206GiantCross import exact_coef, generic_coef, h_abs, hook_dim, shape
from HelfgottFractionalProjectors import downward
from MatchingAssociationBounds import zonal_spherical


@lru_cache(None)
def small_profile_spherical(nu, profile):
    """Delete marked common edges and expand the derivative at the small width."""
    if sum(nu) == sum(profile):
        return zonal_at_width(sum(profile))[nu][profile]
    return sum(weight * small_profile_spherical(eta, profile)
               for eta, weight in downward(nu))


@lru_cache(None)
def zonal_at_width(k):
    return zonal_spherical(k)[1]


@lru_cache(None)
def polynomial_bound(n, omega):
    """Optimize E[(1 + b1*S + ... + bd*S**d)**2] over the b's."""
    degree = (len(omega)-1)//2
    a = [sum((-1)**j * comb(k, j) * omega[j] for j in range(k+1))/2**k
         for k in range(2*degree+1)]
    falling = [comb(n, k)*factorial(k)*a[k] for k in range(2*degree+1)]
    moments, stirling = [], [1]
    for _ in range(2*degree+1):
        moments.append(sum(x*y for x, y in zip(stirling, falling)))
        stirling = [0] + [stirling[i-1] + i*stirling[i]
                         for i in range(1, len(stirling))] + [1]
    a = [[moments[i+j] for j in range(1, degree+1)] + [moments[i]]
         for i in range(1, degree+1)]
    for j in range(degree):
        if a[j][j] == 0:
            return polynomial_bound(n, omega[:-2]) if degree > 1 else F(1)
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(degree):
            if i != j:
                a[i] = [v-a[i][j]*w for v, w in zip(a[i], a[j])]
    return 1-sum(row[-1]*moments[i] for i, row in enumerate(a, 1))


@lru_cache(None)
def pair_bounds(nu, degree=3):
    r = sum(nu)
    u = small_profile_spherical(nu, (2,))
    v = small_profile_spherical(nu, (3,))
    w = small_profile_spherical(nu, (2, 2))
    moments = (F(1), u, w) + tuple(small_profile_spherical(nu, (2,)*k)
                                  for k in range(3, 2*degree+1))
    scale = 10**6
    bounds = [F(1), F(0)]
    for d in range(2, r + 1):
        worst = F(0)
        mean = d * (1 - u) / 2
        for t in range(d // 2 + 1):
            adjacent = d - 2*t
            separate = comb(d, 2) - t - adjacent
            if separate < 0 or adjacent in (1, 2):
                continue
            var = d * (1-u*u)/4 + (
                t*(1-u*u) + adjacent*(v-u*u) + separate*(w-u*u)
            )/2
            assert var >= 0
            squared = min(var / (var + mean**2), polynomial_bound(t + (adjacent+2)//3, moments))
            assert 0 <= squared <= 1
            scaled = squared * scale**2
            ceil = F(isqrt(scaled.numerator // scaled.denominator) + 1, scale)
            worst = max(worst, ceil)
        bounds.append(worst)
    return tuple(bounds)


def affine_bound(nu):
    r = sum(nu)
    bounds = pair_bounds(nu)
    return max(bounds[d]-F(r-d, r) for d in range(2, r+1))


def budget(nu, eps):
    r = sum(nu)
    # For every x and Q, E[H/r | Q] <= (1+eps)*p_B / Pr(Q).
    # Multiply by Pr(Q)^2, sum, and use the exact sum and variance.
    return affine_bound(nu)*(1 + eps**2) + (1+eps)/(2*r-1)


def charge(lam, nu, factor):
    m, r = sum(shape(*lam)), sum(shape(*nu))
    return h_abs(lam, m) * F(factorial(m), factorial(r)) * hook_dim(
        tuple(2*v for v in shape(*nu))
    ) / exact_coef(lam, nu) * factor


def main():
    for nu in ((5, 1, 1, 1, 1), (4, 2, 1, 1, 1)):
        for profile in ((2,), (3,), (2, 2), (2, 2, 2)):
            k = sum(profile)
            direct = sum(generic_coef(nu, eta)*vals[profile]
                         for eta, vals in zonal_at_width(k).items())
            assert small_profile_spherical(nu, profile) == direct * F(factorial(k), factorial(sum(nu)))
    eps = F(1, 16)
    ns = [(32, 1, 23), (33, 1, 23), (32, 1, 24), (32, 2, 23)]
    factors = [1+eps**2] + [budget(shape(*nu), eps) for nu in ns[1:]]
    assert factors == [F(257, 256), F(1500172931, 28928000000),
                       F(1413282259, 28928000000), F(91025509, 1808000000)]
    lam = (42, 1, 63)
    assert charge(lam, ns[1], factors[1]) < F(7938810, 10**9)
    assert charge(lam, ns[0], 1+eps) > F(18552141, 10**9)
    hook = shape(*ns[0])
    assert small_profile_spherical(hook, (2,)) == F(173, 770)
    assert F(783, 1000)**2 > (1+F(173, 770))/2
    print('residual state, intercept, normalized energy budget')
    for nu, factor in zip(ns, factors):
        print(nu, affine_bound(shape(*nu)) if sum(shape(*nu)) == 57 else '-', factor)
    print('ambient leg, previous 50-pin charge, 49-pin charge using each of its three lifts')
    for leg in (60, 63, 64, 65, 66, 67, 68, 70):
        lam = (106-leg, 1, leg-1)
        if not all(a>=b for a,b in zip(lam, ns[1])):
            continue
        print(leg, float(charge(lam, ns[0], 1+eps)),
              *(float(charge(lam, nu, f)) if all(a>=b for a,b in zip(lam,nu))
                else None for nu,f in zip(ns[1:], factors[1:])))


if __name__ == '__main__':
    main()
