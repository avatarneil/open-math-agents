"""Certify identical-source thin donor floors with rational arithmetic."""

from fractions import Fraction


def cap_excess(width):
    """Bound (17/16)**(1/floor(100/width)) - 1 from above."""
    replicas = 100 // width
    scale = 10**15
    low, high = 0, scale // 16
    while low < high:
        middle = (low + high) // 2
        if 16 * (scale + middle)**replicas >= 17 * scale**replicas:
            high = middle
        else:
            low = middle + 1
    return Fraction(low, scale)


def certify(entrance, bridge, kappa, cut):
    """Bound the probability a given bulk cell misses the reference."""
    assert max(2 * entrance, entrance + 2 * bridge) <= 100

    def lower(width):
        return 1 - cap_excess(width)**2

    def upper(width):
        return 1 + kappa * cap_excess(width)

    mean = lower(entrance)
    variance = upper(2 * entrance) - mean**2
    bad = upper(entrance) - lower(entrance + bridge)**2 / upper(
        entrance + 2 * bridge
    )
    gap = mean * cut - bad
    assert 0 <= bad < mean
    assert gap > 0 and gap**2 > variance * cut * (1 - cut)
    # (mean*p - bad)^2 / (p*(1-p)) is increasing for p > bad/mean.
    return 1 - 10 * cut


if __name__ == "__main__":
    for entrance, bridge, upper_cut, two_sided_cut in (
        (2, 49, "0.080813123", "0.013150668"),
        (4, 48, "0.088864762", "0.013933761"),
        (6, 47, "0.095661155", "0.014587748"),
    ):
        for name, kappa, cut in (
            ("upper-only", Fraction(1), upper_cut),
            ("two-sided", Fraction(1, 16), two_sided_cut),
        ):
            floor = certify(entrance, bridge, kappa, Fraction(cut))
            print(f"t={entrance}, l={bridge}, {name}: {float(floor):.8%}")
