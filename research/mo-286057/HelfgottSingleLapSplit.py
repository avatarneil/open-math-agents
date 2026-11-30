"""Exact rational checks for the single-lap trace improvement."""

from fractions import Fraction as Q

from HelfgottAnchoredWindowAudit import CAP, N0, higher, loss, unicyclic
from HelfgottDeepShortNeighborhood import P, local_bounds
from HelfgottThreeConnectedCutoff import (
    A, IMPROVED_U, LOCAL_RATIO, M, S, survival_score,
)


def multi_lap():
    def tail(k):
        if not k:
            return Q(202, 203)
        seam = Q(1, 2) if k % 2 else Q(201, 202)
        return seam / (S * (S - 1)**((k - 1)//2))

    total = Q(0)
    for p in range(2, 101, 2):
        for d in range(2*p, 101, p):
            tails = (100 - d)//2
            mass = sum(tail(a)*tail(tails - a) for a in range(tails + 1))
            total += mass / (S - 1)**((d - p)//2)
    return total


U = 1 + multi_lap()


def trace_constant(n, u):
    return CAP * loss(n) * (u + higher(n))


def local_margin(n, u):
    score = survival_score(LOCAL_RATIO) + survival_score(Q(M, n))
    return (1 - Q(A, n))*score - Q(n, P) - trace_constant(n, u)


def local_cutoff(u):
    lo, hi = N0, 2*P
    assert local_margin(lo, u) > 0 > local_margin(hi, u)
    while hi - lo > 1:
        middle = (lo + hi)//2
        if local_margin(middle, u) > 0:
            lo = middle
        else:
            hi = middle
    assert local_margin(lo, u) > 0 >= local_margin(lo + 1, u)
    return lo


def confidence(lo, hi, cap, depth, u):
    delta, baseline, disconnected = local_bounds(lo, cap, depth)
    upper = Q(hi, P) + trace_constant(lo, u)
    conditional = 1 - delta - (upper - baseline)/(disconnected - baseline)
    startup = 1 - CAP * Q(100*303*lo, (lo - 99)*(cap + 1))
    assert startup > 0
    return startup * max(0, conditional)


def deep_endpoint(lo, cap, depth, u):
    delta, baseline, disconnected = local_bounds(lo, cap, depth)
    boundary = P*(disconnected - delta*(disconnected - baseline)
                  - trace_constant(lo, u))
    return (boundary.numerator - 1)//boundary.denominator


def main():
    assert 0 < U - 1 < Q(25, 10**49)
    assert U < IMPROVED_U < unicyclic(S)
    print(f"Repeated-lap correction: {float(U - 1):.12g}")
    print(f"Local cutoff, prior: {local_cutoff(IMPROVED_U)}")
    print(f"Local cutoff, new:   {local_cutoff(U)}")

    hi = 118*10**50
    grid = ((N0, 10**40, 3, Q("0.8395")),
            (10**40, 10**50, 5, Q("0.8392")),
            (10**50, hi, 8, Q("0.03994")))
    for lo, upper, depth, goal in grid:
        prior = confidence(lo, upper, 330_000, depth, unicyclic(S))
        new = confidence(lo, upper, 330_000, depth, U)
        print(f"[{lo:.3g}, {upper:.3g}], depth {depth}: "
              f"{float(prior):.12g} -> {float(new):.12g}")
        assert new > goal
    assert confidence(10**50, 12*10**51, 330_000, 8, U) > Q("0.02627")
    assert confidence(10**50, 12*10**51, 330_000, 8, unicyclic(S)) == 0

    lo = 10**50
    prior, new = (deep_endpoint(lo, 33_000, 8, u)
                  for u in (unicyclic(S), U))
    assert new > 123*10**50 > prior
    print(f"Deep cutoff, prior: {prior}")
    print(f"Deep cutoff, new:   {new}")


if __name__ == "__main__":
    main()
