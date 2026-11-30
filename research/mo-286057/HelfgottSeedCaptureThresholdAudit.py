"""Exact arithmetic checks for the direct seed-capture audit."""

from fractions import Fraction as F
from math import comb, factorial, prod

LOWER = F(15, 16)
UPPER = F(17, 16)


def falling(value, order):
    return prod(value - i for i in range(order))


def verify_sextic():
    roots = (2, 3, 5, 6, 10, 11)

    def polynomial(x):
        return prod(x - root for root in roots)

    coefficients = (19800, -16200, 6300, -1500, 232, -22, 1)
    for x in range(7):
        # Each falling factorial equals j! times the corresponding binomial.
        assert polynomial(x) == sum(
            coefficient * falling(x, j)
            for j, coefficient in enumerate(coefficients)
        )
    for x in range(1000):
        assert 6300 * falling(x, 2) + 232 * falling(x, 4) <= 240000 * x + 94 * polynomial(x)
        assert 1500 * falling(x, 3) + 22 * falling(x, 5) <= 250000 * x + 142 * polynomial(x)
    assert 1000 >= 2 * max(roots)
    assert 94 * 1000**2 >= 64 * 6532
    assert 142 * 1000 >= 64 * 1522

    for load, floor in [(F("3.255"), F(1, 10**23)), (F("3.26"), F(1, 10**22))]:
        h = 16200 * load - 17820
        a = 6300 * load**2 + 232 * load**4
        b = h + 1500 * load**3 + 22 * load**5

        def cross(x, y):
            return sum(x**k * y**(18 - k) for k in range(19))

        gap = LOWER * b**19 + (1 - LOWER) * h**19 - UPPER * (
            a**19 + load**6 * cross(a, b)
        )
        envelope = 1980 * cross(240000 * load + 94 * 1980, h + 250000 * load + 142 * 1980)
        assert h > 0 and gap > floor * envelope > 0
        print(f"Sextic at {load}: probability floor exceeds {floor}")


def verify_upper_only():
    below, above = F("9.0509943235"), F("9.0509943236")

    def collision_ratio(load):
        return (20 * load - 99) / load**2

    assert collision_ratio(below)**50 < UPPER < collision_ratio(above)**50
    assert F(9) < below < above < F(99, 10)

    # A strict rational counterexample, including more than 10% empty cells.
    hit = F("0.89999999999999")
    counts = {0: 1 - hit, 10: 11 * hit - below, 11: below - 10 * hit}
    assert min(counts.values()) > 0
    assert sum(counts.values()) == 1
    assert sum(x * probability for x, probability in counts.items()) == below
    ratios = [
        sum(probability * falling(x, j) for x, probability in counts.items()) / below**j
        for j in range(12)
    ]
    assert ratios[0] == ratios[1] == 1
    assert all(ratios[j] >= ratios[j + 1] for j in range(2, 11))
    assert 1 < ratios[2] and ratios[2]**50 < UPPER
    print(f"Upper-only cutoff lies strictly between {float(below)} and {float(above)}")


def verify_two_sided_lower():
    load = F("2.4915")
    stencil = (0, 0, 376446993986, -498449331096, 389706577020,
               -257680401115, 121029975432, -53284612253, 17899005989,
               -5902765357, 1544122420, -406869193, 87191552)
    delta = [
        F(sum(coefficient * comb(j, x) * (-1)**(j - x)
              for j, coefficient in enumerate(stencil) if j >= x), 10**14)
        for x in range(len(stencil))
    ]
    assert sum(delta) == 0 and sum(x * shift for x, shift in enumerate(delta)) == 0
    exp_lower = sum((-load)**j / factorial(j) for j in range(36))
    assert exp_lower > 0
    for x, shift in enumerate(delta):
        assert exp_lower * load**x / factorial(x) + shift > (F("0.10001") if x == 0 else 0)
    for j in range(1, 101):
        moment = load**j + sum(falling(x, j) * shift for x, shift in enumerate(delta))
        ratio = moment / load**j
        assert ratio > 0 and LOWER**j < ratio**100 < UPPER**j
    print("Two-sided lower construction at 2.4915 passes")


def verify_concentrating_histogram():
    load = F("2.494")
    roots = (1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14)
    coefficients = [F(1)]
    # Multiply in the falling-factorial basis using x(x)_j=(x)_{j+1}+j(x)_j.
    for root in roots:
        coefficients = [c + d for c, d in zip(
            [c * (1 - F(j, root)) for j, c in enumerate(coefficients)] + [0],
            [0] + [-c / root for c in coefficients],
        )]
    scale = 2**52
    maximum = 1 + coefficients[1] * load
    for j, c in enumerate(coefficients[2:], start=2):
        power = 100 // j
        target = UPPER if c > 0 else LOWER
        left, right = 0, 2 * scale
        while right - left > 1:
            mid = (left + right) // 2
            if F(mid, scale)**power <= target:
                left = mid
            else:
                right = mid
        endpoint = right if c > 0 else left
        maximum += c * load**j * F(endpoint, scale)
    assert maximum < F("0.0999959")
    print("Concentrating-histogram upper bound at 2.494 is below 0.0999959")


if __name__ == "__main__":
    verify_sextic()
    verify_upper_only()
    verify_two_sided_lower()
    verify_concentrating_histogram()
