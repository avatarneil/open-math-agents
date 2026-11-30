"""Exact certificates for the stationary horizon and donor bridge bounds."""

from fractions import Fraction as F
from functools import cache

HORIZONS = tuple(range(2, 51, 2))
SCALE = 10**14
UPPER_CAP = F(17, 16)
TWO_SIDED = F(1, 16)


def root_ceiling(value, degree):
    """Return the least multiple of 1/SCALE above or equal to the root."""
    low, high = 0, 2 * SCALE
    assert 0 <= value <= 2**degree
    while low < high:
        mid = (low + high) // 2
        if F(mid, SCALE)**degree >= value:
            high = mid
        else:
            low = mid + 1
    return F(low, SCALE)


@cache
def excess(width):
    assert 1 <= width <= 100
    return root_ceiling(UPPER_CAP, 100 // width) - 1


def upper(width, kappa):
    return 1 + kappa * excess(width)


def bridge_defect(width, kappa):
    replicas = 100 // width
    assert width % 2 == 0 and replicas >= 2
    ratio = (1 - excess(width)**2)**replicas / upper(width * replicas, kappa)
    success_lower = root_ceiling(ratio, replicas - 1) - F(1, SCALE)
    assert 0 < success_lower and success_lower**(replicas - 1) <= ratio
    return 1 - success_lower


def prefix_survival(root_triples, other_triples):
    survival = [F(1), F(1, 2) - root_triples / 6]
    for crossing in range(1, max(HORIZONS)):
        triples = other_triples if crossing % 2 else root_triples
        survival.append(survival[-1] * (1 - triples / 2))
    return survival


def moment_coefficients(root_triples, other_triples, kappa):
    """Return A, B in the upper bound E[Y²]-1 <= A+B(1/rho-1)+o(1)."""
    c = prefix_survival(root_triples, other_triples)
    inverse_sum = sum(1 / c[t] for t in HORIZONS)
    weights = {t: 1 / (c[t] * inverse_sum) for t in HORIZONS}
    assert sum(weights.values()) == 1
    width_mass = [F(0) for _ in range(101)]
    for t, pt in weights.items():
        for u, pu in weights.items():
            shorter = min(t, u)
            for i in range(shorter):
                width_mass[t + u - i] += pt * pu * (c[i] - c[i + 1])
            width_mass[max(t, u)] += pt * pu * c[shorter]
    assert sum(width_mass) == 1
    a = sum(width_mass[h] * (upper(h, kappa) - 1) for h in range(1, 101))
    b = sum(weights[t]**2 * c[t] * upper(t, kappa) for t in HORIZONS)
    assert sum(weights[t]**2 * c[t] for t in HORIZONS) == 1 / inverse_sum
    return a, b


def bad_cost(tau):
    assert tau >= F(9, 10)
    v = (tau / 10 - F(9, 100)) / (tau - F(9, 50))
    assert 0 <= v < F(1, 10)
    return 2 * v * (1 - v) + tau * (v - F(1, 10))**2 / F(9, 100)


def certify(root, other, rho, kappa, width, claimed_floor=None):
    a, b = moment_coefficients(root, other, kappa)
    variance = a + b * (1 / rho - 1)
    delta = bridge_defect(width, kappa)
    # Finite rational grid to choose a witness. Global optimality is unnecessary.
    candidates = (F(i, 100) for i in range(90, 601))
    bound, tau = max((1 - (delta + t * variance) / bad_cost(t), t)
                     for t in candidates)
    if claimed_floor is not None:
        assert bound > claimed_floor
    print(f"triples {root}, {other}; rho={rho}; κ={kappa}; bridge={width}; "
          f"τ={tau}; calculated lower bound={float(bound):.8%}")
    return bound


if __name__ == "__main__":
    # Each nonnegative table entry is a strict floor in units of 0.001%.
    rows = [
        (F(3, 10), F(3, 10), F(1, 200), 83333, 86221),
        (F(2, 5), F(2, 5), F(1, 1000), 88831, 91568),
        (F(0), F(3, 5), F(1, 200), 87670, 90450),
        (F(0), F(0), F(3, 50), None, None),
        (F(3, 10), F(3, 10), F(1, 2000), 12448, 15595),
        (F(2, 5), F(2, 5), F(1, 20000), 40630, 43746),
        (F(1), F(1), F(1, 10**14), 50798, 53897),
        (F(1), F(1), F(1, 10**13), 87251, 90045),
    ]
    for root, other, rho, floor_50, floor_32 in rows:
        for width, floor in [(50, floor_50), (32, floor_32)]:
            claim = F(floor, 100_000) if floor is not None else None
            bound = certify(root, other, rho, TWO_SIDED, width, claim)
            if floor is None:
                assert bound < 0
    certify(F(1), F(1), F(1, 10**13), F(1), 32, F(11334, 100_000))
