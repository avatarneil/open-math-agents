"""Check shared-edge patterns and certify thin-donor probability floors."""

from fractions import Fraction
from itertools import product


def check_four_edge_entrances():
    """Exponents of N, d and s obtained by pinning each turn independently."""
    expected = {
        "1": (0, -1, 0), "2": (-1, 0, 0), "3": (-1, 0, 0), "4": (0, 0, -1),
        "12": (0, -2, 0), "13": (-1, -1, 0), "14": (0, -1, -1),
        "23": (-1, -1, 0), "24": (-1, 0, -1), "34": (0, -1, -1),
        "123": (0, -3, 0), "124": (0, -2, -1),
        "134": (0, -2, -1), "234": (0, -2, -1), "1234": (1, -4, -1),
    }
    actual = {}
    for edges in product((0, 1), repeat=4):
        if not any(edges):
            continue
        turns = [left + right for left, right in zip(edges, edges[1:])]
        label = "".join(str(i) for i, edge in enumerate(edges, 1) if edge)
        actual[label] = (
            sum(edges) - sum(turn > 0 for turn in turns),
            -edges[0] - turns.count(2),
            -edges[-1],
        )
    assert actual == expected
    print("Verified all 15 nonempty four-edge entrance overlaps.")


def check_bridge_overlaps(length):
    """Group every subset by sufficient statistics for its pinning exponent."""
    # previous edge, selected edges, runs, touched ends, single pins, double pins
    states = {(0, 0, 0, 0, 0, 0)}
    for position in range(length):
        following = set()
        for (prev, count, runs, ends, singles, doubles), edge in product(states, (0, 1)):
            following.add((
                edge, count + edge, runs + (edge and not prev),
                ends + edge * (int(position == 0) + int(position == length - 1)),
                singles + (position > 0 and prev != edge),
                doubles + (prev and edge),
            ))
        states = following

    for _, count, runs, ends, singles, doubles in states:
        assert singles == 2 * runs - ends
        assert count - singles - doubles == ends - runs
        # Convert the direct N, rho, b exponents to the run-factor basis.
        assert -singles - doubles == 2 * (ends - runs) - ends - doubles
        if 0 < count < length:
            assert ends <= runs
            assert ends < runs or ends + doubles > 0
        elif count == length:
            assert (runs, ends, singles, doubles) == (1, 2, 0, length - 1)
    print(f"Verified all {length}-edge bridge overlap patterns by grouped enumeration.")


def excess_upper(width):
    """Round the width-specific density excess upward using integer comparisons."""
    copies = 100 // width
    denominator = 10**15
    below, above = -1, denominator // 16
    while above - below > 1:
        mid = (below + above) // 2
        if 16 * (denominator + mid)**copies < 17 * denominator**copies:
            below = mid
        else:
            above = mid
    return Fraction(above, denominator)


def probability_floor(t, length, kappa, cut, *, load_bound=False):
    assert 2 * t <= 100
    if load_bound:
        assert 2 * length <= 100
        first_bridge_width, second_bridge_width = length, 2 * length
        entrance_mass = 1
    else:
        assert t + 2 * length <= 100
        first_bridge_width, second_bridge_width = t + length, t + 2 * length
        entrance_mass = 1 + kappa * excess_upper(t)

    mean = 1 - excess_upper(t)**2
    variance = 1 + kappa * excess_upper(2 * t) - mean**2
    success_weight = ((1 - excess_upper(first_bridge_width)**2)**2
                      / (1 + kappa * excess_upper(second_bridge_width)))
    bad_weight = entrance_mass - success_weight
    p = Fraction(cut)
    gap = mean * p - bad_weight
    assert 0 <= bad_weight < mean
    assert 0 < p < Fraction(1, 10)
    assert gap > 0 and gap**2 > variance * p * (1 - p)
    return 1 - 10 * p


if __name__ == "__main__":
    check_four_edge_entrances()
    for bridge in (47, 48, 49, 50):
        check_bridge_overlaps(bridge)

    for t, bridge, load_bound, upper, both in (
        (2, 49, False, "0.080813123", "0.013150668"),
        (4, 48, False, "0.088864762", "0.013933761"),
        (6, 47, False, "0.095661155", "0.014587748"),
        (4, 50, True, "0.079927901", "0.007322044"),
    ):
        for name, kappa, cut in (
            ("upper only", Fraction(1), upper),
            ("two-sided", Fraction(1, 16), both),
        ):
            floor = probability_floor(t, bridge, kappa, cut, load_bound=load_bound)
            print(f"t={t}, length={bridge}, {name}: {float(floor):.6%}")

    lengths = [(t, length) for t in range(1, 51) for length in range(1, 51)]
    assert max(length for t, length in lengths if t + 2 * length <= 100) == 49
    assert max(length for t, length in lengths if 2 * length <= 100) == 50
    rho_power = Fraction(-7, 2)
    assert rho_power + 4 == Fraction(1, 2)
    assert 49 * rho_power - 51 * rho_power == 7
