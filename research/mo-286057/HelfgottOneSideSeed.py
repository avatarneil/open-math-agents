"""Check the rational constants in HelfgottOneSideSeed.html."""

from fractions import Fraction as Q


def geometric_bound(rho: Q, lower: Q, upper: Q) -> Q:
    return sum(
        rho * (1 - rho) ** s * lower * (1 - (upper / lower - 1) / (49 - s))
        for s in range(49)
    )


def main() -> None:
    n = 10**9
    assert (Q(1, 3) - Q(96, n)) * 299**2 > 29000
    residual_factor = (1 - Q(19500, n)) * (1 - Q(25, 29000))
    collision_error = Q(6 * 48**2, n - 96)
    cases = (
        ("Fixed A, two-sided", Q(67, 1000), Q(15, 16), Q(90088, 100000)),
        ("Independent, upper only", Q(19, 400), Q(255, 256), Q(90071, 100000)),
    )
    for label, rho, lower, rounded_down in cases:
        mass = residual_factor * (
            geometric_bound(rho, lower, Q(17, 16)) - collision_error
        )
        probability = 10 * (mass - Q(9, 10))
        assert mass > rounded_down
        assert probability > Q(1, 150)
        print(f"{label}: mass ≥ {float(mass):.9f}, probability ≥ {float(probability):.9f}")

    print(f"Uniform first-hit at 3%: {float(1 - Q(97, 100)**49):.6%}")


if __name__ == "__main__":
    main()
