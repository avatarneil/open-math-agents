"""Exact arithmetic for the two-image large-component theorem."""

from fractions import Fraction as Q
from math import comb

ETA = Q(1, 256)
UPPER = 1 + ETA
LOWER = 1 - ETA


def bridge_failure(mean_floor):
    """Limit from the empty and full overlap terms of two length-50 routes."""
    return 1 - LOWER**2 / (UPPER * (1 + 1 / mean_floor))


def exterior(rho, visits, failure, threshold):
    loss = sum(Q(threshold-i, threshold) * comb(visits, i) *
               rho**i * (1-rho)**(visits-i) for i in range(threshold))
    return UPPER * loss + failure * visits * rho / threshold


def joined_core_bound(failure):
    """Certify an upper root of f <= 2*failure + sqrt(f*variance)."""
    variance = ETA * Q(101, 99)
    lo, hi = 2*failure, Q(1)
    for _ in range(60):
        mid = (lo+hi)/2
        if (mid - 2*failure)**2 >= mid*variance:
            hi = mid
        else:
            lo = mid
    assert hi >= 2*failure and (hi-2*failure)**2 >= hi*variance
    return hi


def probability(rho, both, prefactor):
    if both:
        mean_floor = Q(prefactor)**51 * (rho/26)**49
        visits = 101
    else:
        mean_floor = Q(prefactor)**26 * (rho/25)**24 / 26**25
        visits = 51
    failure = bridge_failure(mean_floor)
    marked_loss = min(exterior(rho, visits, failure, t)
                      for t in range(1, visits+1))
    split = joined_core_bound(failure) if both else 0
    return 1 - 10*marked_loss - split


def verify():
    cases = [(Q(27,1000),True,1000,Q(14,1000)),
             (Q(3,100),True,1000,Q(148,1000)),
             (Q(1,10),True,1000,Q(666,1000)),
             (Q(51,1000),False,20000,Q(13,10000)),
             (Q(52,1000),False,20000,Q(317,10000)),
             (Q(6,100),False,20000,Q(215,1000))]
    for rho,both,prefactor,floor in cases:
        value = probability(rho,both,prefactor)
        print(f'coverage={rho}, both={both}, coefficient={prefactor}, '
              f'liminf > {value.numerator * 10**9 // value.denominator}/10^9')
        assert value > floor
    # The coefficient comparison also proves the polynomial for all z>=0.
    for k in (2,3,10,100):
        from collections import defaultdict
        coeff = defaultdict(int)
        for i in range(k-1):
            for h,c in ((0,1),(1,-2),(2,1)):
                coeff[i+h] += (k-1-i)*c
        assert {i:c for i,c in coeff.items() if c} == {0:k-1,1:-k,k:1}
    print('Six probability bounds and the high-moment coefficient identities passed.')


if __name__ == '__main__':
    verify()
