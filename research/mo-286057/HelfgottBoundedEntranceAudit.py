"""Exact rational checks for the bounded-entrance audit."""

from fractions import Fraction as F

U = F(17, 16)


def excess_upper(width):
    """Round U**(1/floor(100/width)) - 1 upward to 10^-12."""
    replicas = 100 // width
    scale = 10**12
    low, high = 0, scale // 16
    while low < high:
        mid = (low + high) // 2
        if F(scale + mid, scale)**replicas >= U:
            high = mid
        else:
            low = mid + 1
    return F(high, scale)


def probability_bounds(rho, root_triples, other_triples, depth, kappa):
    s = 1 - rho
    q0 = F(1, 2) - root_triples / 6
    turns = (1 - other_triples / 2, 1 - root_triples / 2)
    prefix = [1, q0]
    for index in range(1, depth):
        prefix.append(prefix[-1] * turns[(index - 1) % 2])
    coefficients = [
        (prefix[k] - prefix[k + 1]) / s**k for k in range(depth)
    ] + [prefix[depth] / (rho * s**(depth - 1))]
    assert sum(prefix[k] - prefix[k + 1] for k in range(depth)) + prefix[-1] == 1
    lower = 1 - excess_upper(depth)**2
    second = sum(
        weight * (1 + kappa * excess_upper(2 * depth - k))
        for k, weight in enumerate(coefficients)
    )
    delta = 1 - (1 - excess_upper(50)**2)**2 / (1 + kappa / 16)
    return lower, second - lower**2, delta / s**depth, delta


def certify(rho, root_triples, other_triples, depth, cut, floor):
    lower, variance, charge, delta = probability_bounds(
        rho, root_triples, other_triples, depth, F(1, 16)
    )
    gap = lower * cut - charge
    assert gap > 0 and gap**2 > variance * cut * (1 - cut)
    missed = (1 - rho) * cut + rho * delta
    assert 1 - 10 * missed > floor
    print(f"depth {depth}, cut {float(cut):.5f}: floor > {float(floor):.4%}")


if __name__ == "__main__":
    certify(F(1, 200), F(3, 10), F(3, 10), 50, F(712, 10000), F(291, 1000))
    certify(F(1, 1000), F(2, 5), F(2, 5), 50, F(447, 10000), F(55, 100))
    certify(F(1, 200), F(0), F(3, 5), 50, F(497, 10000), F(505, 1000))
    rho = F(3, 50)
    _, _, _, delta = probability_bounds(rho, F(0), F(0), 50, F(1, 16))
    missed = F(257, 256) * (1 - rho)**51 + 51 * rho * delta
    assert 1 - 10 * missed > F(395, 1000)
    print("Pure-pair bulk with 6% donors: floor > 39.5%")
