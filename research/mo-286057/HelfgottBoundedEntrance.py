"""Rational probability certificates for stationary rays in refined graph cells."""

from fractions import Fraction as F
from functools import cache


@cache
def lower_root(value, order):
    """Lower endpoint after rational bisection on [0,2]."""
    lo, hi = F(0), F(2)
    for _ in range(72):
        mid = (lo + hi) / 2
        if mid**order <= value:
            lo = mid
        else:
            hi = mid
    return lo


def donor_failure(h, kappa):
    assert h % 2 == 0 and 2 <= h <= 50
    r = 100 // h
    excess = lower_root(F(17, 16), r) + F(1, 2**71) - 1
    bridge_upper = 1 + kappa / 16  # r*h > 50
    return 1 - lower_root((1 - excess**2)**r / bridge_upper, r - 1)


def prefix_probabilities(theta, depth=50):
    first = F(1, 2) - theta / 6
    turn = 1 - theta / 2
    return [F(1)] + [first * turn**(j - 1) for j in range(1, depth + 1)]


def giant_floor(theta, rho, bridge_length, kappa):
    prefix = prefix_probabilities(theta)
    normalizer = sum(1 / value for value in prefix[2::2])
    weights = [1 / (value * normalizer) for value in prefix[2::2]]
    assert sum(weights) == 1
    collision = sum(p*p*c for p, c in zip(weights, prefix[2::2]))
    assert collision == 1 / normalizer
    upper = 1 + kappa / 16
    variance = upper * (1 + (1 / rho - 1) * collision) - 1
    return 1 - F(82, 9) * (donor_failure(bridge_length, kappa) + variance)


def check_cut():
    u = F(1, 10)
    for v in [F(0), F(1, 82), F(1, 20), u]:
        loss = 2*v*(1-v) + (u-v)**2 / (u*(1-u))
        assert loss == F(9, 82) + F(82, 9)*(v-F(1, 82))**2
    assert 2*u*(1-u) > F(9, 82)


if __name__ == "__main__":
    check_cut()
    for theta, rho, h, kappa, claimed in [
        (F(1,5),F(6,1000),50,F(1,16),F(1384,10000)),
        (F(1,4),F(2,1000),50,F(1,16),F(2048,10000)),
        (F(3,10),F(5,10000),50,F(1,16),F(1170,10000)),
        (F(2,5),F(5,100000),50,F(1,16),F(4026,10000)),
        (F(3,5),F(1,10**7),50,F(1,16),F(4323,10000)),
        (F(1),F(1,10**14),50,F(1,16),F(5055,10000)),
        (F(2,5),F(2,10000),32,F(1),F(183,10000)),
        (F(1),F(1,10**13),32,F(1),F(1100,10000)),
        (F(1),F(1,10**13),24,F(1),F(2025,10000)),
    ]:
        answer = giant_floor(theta, rho, h, kappa)
        assert answer > claimed
        print(f"Triple share {theta}, donors {rho}, bridge {h}, "
              f"kappa {kappa}: probability > {float(claimed):.4%}")
