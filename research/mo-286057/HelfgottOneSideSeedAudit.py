"""Certify the strengthened one-side bounds with exact rational arithmetic."""

from fractions import Fraction as Q


def rounded_root(value: Q, degree: int, scale: int = 10**9) -> Q:
    """Round a root in [0, 1] down to a multiple of 1/scale."""
    low, high = 0, scale + 1
    target = value.numerator * scale**degree
    while high - low > 1:
        mid = (low + high) // 2
        if mid**degree * value.denominator <= target:
            low = mid
        else:
            high = mid
    return Q(low, scale)


def main() -> None:
    minimum_n = 10**9
    h = 48
    # sqrt(N) > 30000. Exactly one assigned image can lie in D, none in H.
    mu_floor = 59999
    assert 2 * (Q(1, 3) - Q(96, minimum_n)) * 300 * (300 - Q(1, 30000)) > mu_floor
    collision_error = Q(3 * h**2 - h, minimum_n - 2 * h)
    upper = Q(17, 16)
    for lower, cases in (
        (Q(15, 16), [(Q(67, 1000), Q(1, 60))]),
        (
            Q(255, 256),
            [
                (Q(2361, 50000), Q(1, 4000)),
                (Q(296, 6250), Q(1, 150)),
                (Q(19, 400), Q(1, 74)),
            ],
        ),
    ):
        weights = [
            lower
            * rounded_root(lower / upper, 49 - s)
            * (1 - Q(9900, minimum_n * (49 - s)))
            * (1 - Q(50 - s, 2 * mu_floor))
            for s in range(h + 1)
        ]
        assert all(0 < weight <= lower for weight in weights)
        assert all(a > b for a, b in zip(weights, weights[1:]))
        for rho, claimed_probability in cases:
            mass = sum(rho * (1 - rho)**s * weight for s, weight in enumerate(weights))
            mass -= collision_error
            probability = 10 * (mass - Q(9, 10))
            assert probability > claimed_probability
            print(f"{float(rho):.3%} marked: mass bound {float(mass):.10f}, "
                  f"probability bound {float(probability):.10f} > {claimed_probability}")


if __name__ == "__main__":
    main()
