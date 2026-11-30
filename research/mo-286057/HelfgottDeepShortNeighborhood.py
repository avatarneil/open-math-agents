"""Exact probability and endpoint checks for the deep short-neighborhood audit."""

from fractions import Fraction
from math import comb

from HelfgottAnchoredWindowAudit import CAP, N0, higher, loss, scale, unicyclic
from HelfgottFiniteConnectivity import GRID, ceil_ratio, certificate
from HelfgottThreeImageAudit import pooled_bound

STARTUP_CAP = 330_000
P = scale(102)


def trace_constant(n):
    return CAP * loss(n) * (unicyclic(102) + higher(n))


def local_bounds(n, cap, depth, old_replay=False):
    h = Fraction(1, 1 + 102 * 101**(depth - 1))
    nodes = cap * (101**depth - 1) // 100
    delta = CAP * Fraction(cap * nodes + 204 * comb(nodes, 2), n - 4*depth + 1)
    if old_replay:
        leaves = 101 * cap
        assert depth == 2
        delta = CAP * Fraction(8 * (cap + 8*203) * (leaves + comb(leaves, 2)), n - 7)
    baseline = (1 - Fraction(26*cap, n))**2
    big_short = Fraction(4*cap, n)
    disconnected = (1 - 26*big_short)**2 + (1 - 26*max(h, big_short))**2
    return delta, baseline, disconnected


def confidence(lo, hi, cap, depth, old_replay=False):
    delta, baseline, disconnected = local_bounds(lo, cap, depth, old_replay)
    upper = Fraction(hi, P) + trace_constant(lo)
    # Rewrite 1 - (upper-baseline)/(disconnected-baseline) so both
    # monotone trace lower bounds can be evaluated at the left endpoint.
    conditional = 1 - delta - (upper - baseline)/(disconnected - baseline)
    startup = 1 - CAP * Fraction(100 * 303 * lo, (lo - 99) * (cap+1))
    return startup * max(0, conditional)


def endpoint(lo, cap, depth, old_replay=False):
    delta, baseline, disconnected = local_bounds(lo, cap, depth, old_replay)
    boundary = P * (disconnected - delta*(disconnected-baseline) - trace_constant(lo))
    return (boundary.numerator - 1)//boundary.denominator


def small_orders():
    best = Fraction(1)
    for n in range(2, 4501):
        h = min(100, n//2)
        mean = ceil_ratio(GRID*n, h+1) + sum(
            ceil_ratio(GRID*17*(h+1-s)*comb(n//2, s//2)**2,
                       16*(h+1)*comb(n, s))
            for s in range(2, h+1)
        )
        k, bad = certificate(n)
        startup = 1 if k == n//2 else 1 - Fraction(mean, GRID*(k+1))
        best = min(best, startup * (1 - Fraction(bad, GRID)))
    assert best > Fraction(7, 10**6)
    print(f"Small-order minimum certificate: {float(best):.12g}")


def main():
    cases = (
        (N0, 10**40, 3, Fraction(8012, 10**4)),
        (10**40, 10**50, 5, Fraction(8008, 10**4)),
        (10**50, 118*10**50, 8, Fraction(158, 10**5)),
    )
    for lo, hi, depth, goal in cases:
        result = confidence(lo, hi, STARTUP_CAP, depth)
        assert result > goal
        print(f"[{lo:.3g}, {hi:.8g}], depth {depth}: {float(result):.12g}")

    cap = 33_000
    for depth, old in ((2, True), (2, False), (8, False)):
        hi = endpoint(10**50, cap, depth, old)
        print(f"Depth {depth}, old replay {old}: {hi:.13g}, exact {hi}")

    assert endpoint(10**50, cap, 8) >= 11823235218*10**42
    for n in (6 * 10**22, N0):
        assert 2 - pooled_bound(n, 101, 669955523203566169623898) > Fraction(8, 10**4)
    small_orders()


if __name__ == "__main__":
    main()
