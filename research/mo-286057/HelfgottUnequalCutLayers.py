"""Numerical checks for the two-layer fixed-cut formula."""

from decimal import Decimal, localcontext


def layers(beta, epsilon):
    """Return the cut mass, the residual LL, RR, and crossing ratios."""
    r = beta / (1 - beta)
    closure_ll = beta ** -50

    def at(delta):
        ll = 1 - delta
        rr = 1 - r**2 * delta
        crossing = 1 + r * delta
        ll_power = ll**50
        p = (1 + epsilon - ll_power) / (closure_ll - ll_power)
        return p, ll, rr, crossing

    low, high = Decimal(0), epsilon / 40
    for _ in range(220):
        delta = (low + high) / 2
        p, ll, _, crossing = at(delta)
        if ((1 - p) * ll**49 * crossing >= 1 - epsilon
                and (1 - p) * crossing**50 <= 1 + epsilon):
            low = delta
        else:
            high = delta
    return at(low)


def verify():
    with localcontext() as ctx:
        ctx.prec = 100
        slack = Decimal("1e-60")
        checked = 0
        for epsilon in map(Decimal, ("1e-8", "0.01", "0.0625")):
            previous = Decimal(0)
            for numerator in range(10, 51):
                beta = Decimal(numerator) / 100
                p, ll, rr, crossing = layers(beta, epsilon)
                assert p > previous
                previous = p
                mixed_lower = (1 - p) * ll**49 * crossing
                cross_upper = (1 - p) * crossing**50
                assert min(abs(mixed_lower - (1 - epsilon)),
                           abs(cross_upper - (1 + epsilon))) < slack
                if numerator == 10:
                    assert cross_upper < 1 + epsilon - slack
                for small in range(51):
                    for large in range(51 - small):
                        cross = 50 - small - large
                        ratio = (1 - p) * ll**small * rr**large * crossing**cross
                        if cross == 0:
                            ratio += p * beta**-small * (1 - beta)**-large
                        assert 1 - epsilon - slack <= ratio <= 1 + epsilon + slack
                        checked += 1
                if epsilon == Decimal("0.01") and numerator in (10, 50):
                    print(f"beta={beta}, p={p:.12E}, p^2={p*p:.12E}")
        print(f"Checked {checked:,} degree-50 pattern ratios.")


if __name__ == "__main__":
    verify()
