"""Exact certificates for the stationary first-hit bound.

Run with python3 -I HelfgottOneShoreUpperLoad.py.
Only the displayed decimal approximations use floating point.
"""

from fractions import Fraction as Q

UPPER = Q(17, 16)
CYLINDER_LOWER = Q(255, 256)
REPLICA_EXCESS_50 = Q(31, 1000)
BRIDGE_LOWER = 1 - REPLICA_EXCESS_50**2
LOOKBACK = 25
WINDOW = 51


def upper_root(target, order):
    """Least nonnegative multiple of 10^-6 whose power reaches target."""
    denominator = 10**6
    lo, hi = 0, 2 * denominator
    assert 0 < target <= 2**order
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Q(mid, denominator)**order >= target:
            hi = mid
        else:
            lo = mid
    result = Q(hi, denominator)
    assert result**order >= target
    return result


def load_cutoffs():
    """Return the lookback, second-moment excess, and positive cutoff slack."""
    for j in range(1, LOOKBACK + 1):
        replicas = 50 // j
        second_moment = upper_root(UPPER**2, replicas)
        deviation = second_moment + 1 - 2 * CYLINDER_LOWER
        cutoff = upper_root(deviation / (4 * Q(33, 1000)), 2)
        yield j, deviation, cutoff


def bridge_disconnect(p, prefactor):
    assert (1 + REPLICA_EXCESS_50)**2 > UPPER
    mean = prefactor**26 * p**24
    return 1 - BRIDGE_LOWER**2 / (UPPER + BRIDGE_LOWER / mean)


def giant_floor(p, prefactor):
    q = 1 - p
    allowance = UPPER * q**WINDOW
    weight = 10 * p
    for j, deviation, cutoff in load_cutoffs():
        repetitions = WINDOW - LOOKBACK if j == LOOKBACK else 1
        mass = p * repetitions * q**j
        weight += 10 * mass * (1 + cutoff)
        allowance += mass * deviation / (4 * cutoff)

    assert weight >= 2
    return 1 - 10 * allowance - weight**2 / (2 * (weight - 1)) * bridge_disconnect(p, prefactor)


def main():
    # Density and probability columns are both in units of 1/10,000.
    cases = [
        (710, 25, 48),
        (730, 14, 86),
        (770, 13, 364),
        (820, 12, 532),
        (900, 11, 1160),
        (1000, 10, 1798),
        (1100, 9, 1825),
        (1200, 8, 386),
        (1400, 7, 1545),
        (1700, 6, 3136),
    ]
    for density, prefactor, floor in cases:
        p = Q(density, 10_000)
        bound = giant_floor(p, prefactor)
        assert bound > Q(floor, 10_000), (p, prefactor, floor, float(bound))
        print(f"p = {float(p):.2%}, C = {prefactor:2d}, "
              f"liminf > {floor / 100:.2f}% (bound {float(bound):.8%})")


if __name__ == "__main__":
    main()
