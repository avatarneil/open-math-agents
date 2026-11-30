"""Independent rational certificates for the odd-image transfer."""

from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial


def log_series(x, terms=20):
    """Enclose log(x) for 1 <= x <= 2 by a rational atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lower = 2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + tail


def log_bounds(x):
    assert x >= 1
    shifts = 0
    while x > 2:
        shifts += 1
        x /= 2
    lo, hi = log_series(x)
    log2_lo, log2_hi = log_series(Q(2))
    return lo + shifts * log2_lo, hi + shifts * log2_hi


def entropy_bounds(total, chosen):
    """Enclose total * H(chosen / total)."""
    if chosen in (0, total):
        return Q(0), Q(0)
    assert 0 < chosen < total
    lo, hi = log_bounds(total / chosen)
    co_lo, co_hi = log_bounds(total / (total - chosen))
    return chosen * lo + (total - chosen) * co_lo, chosen * hi + (total - chosen) * co_hi


def budget_slack(ratio, threshold):
    matching_ratio = Q("2.04338")
    return matching_ratio / ratio - 1 - (matching_ratio - 1) * threshold


def baseline():
    ratio, threshold = Q("2.007"), Q(".0172")
    slack = budget_slack(ratio, threshold)
    assert slack == Q(45263131, 250875000000)
    assert 11325 * slack < Q("2.04338") < 11326 * slack
    width = 1 / ratio
    assert Q(".709") ** 2 > 1 - width
    assert 2 * log_bounds(1 / Q(".709"))[0] > Q(".68")
    assert log_bounds(Q(2014, 7))[1] < Q("5.67")
    correction = Q(7, 4014) * Q("6.67")
    assert correction == Q(4669, 401400)
    assert Q(".68") * threshold - correction > Q(".00006")
    assert 2 * Q(".541") / 20 > Q(".05")
    assert Q(".05") * threshold > Q(".00006")
    print("2.007 baseline certified")


def improvement():
    ratio, threshold = Q("2.00935"), Q(".01622")
    cut, shift = Q(".49934"), Q(".00066")
    width = 1 / ratio
    remainder = Q("0.5") - width - shift
    assert budget_slack(ratio, threshold) > 0
    assert 0 < shift < cut - width
    assert 2 * (cut - width) < 1 - width
    assert remainder < 1 - cut
    assert 2 * (1 - 2 * cut + shift) < 1 - cut

    odd_decay = Q(".6931")
    assert log_bounds(1 / (width**2 + (1 - width)**2))[0] > odd_decay
    one = entropy_bounds(1 - width, cut - width)[1]
    high = (remainder * log_bounds(Q(".5") / width)[1]
            + entropy_bounds(1 - cut + remainder, remainder)[1])
    low = (entropy_bounds(Q(".5") + width + shift, shift)[1]
           + entropy_bounds(1 - cut, 1 - 2 * cut + shift)[1]
           - entropy_bounds(cut - shift, cut - width - shift)[0])
    assert one < Q(".011178")
    assert high < Q(".011186")
    assert low < Q(".011172")
    assert odd_decay * threshold - max(one, high, low) > Q(".000056")
    assert Q(".05") * threshold > Q(".00005")
    print("2.00935 improved ratio certified")


def check_finite_tests():
    """Check the mixed-sample and shifted-overlap inequalities on small integers."""
    for n in range(4, 37):
        for s in range(2, n // 2 + 1):
            for w in range(2, s):
                for a in range(w + 1):
                    assert comb(n - w, s - a) >= comb(n - w, s - w)
                if w % 2:
                    continue
                for shift in range(1, s - w + 1):
                    d = s - w - shift
                    denominator = comb(s - shift, w)
                    hi = sum(comb(s, j) * comb(n - s, j)
                             * comb(s - j - shift, w) for j in range(d + 1))
                    lo = sum(comb(s, x) * comb(n - s, s - x)
                             * comb(w + shift - x - 1, w) for x in range(shift))
                    assert hi <= denominator * Q(s, w)**d * comb(n - s + d, d)
                    cap = n - 2 * s + shift - 1
                    assert lo <= comb(s + w + shift, shift - 1) * max(
                        comb(n - s, k) for k in range(n - 2 * s, cap + 1)
                    )
    print("Finite mixed-sample and overlap inequalities checked")


def check_conditional_laws():
    """Test exact tuple fibers for different even/odd laws and fixed dummy padding."""
    for n, q in ((5, 1), (6, 2), (7, 1)):
        for aligned in (q - 1, q):
            target = tuple(range(aligned))
            for parity in (0, 1):
                counts = {}
                mass = 0
                for perm in permutations(range(n)):
                    if set(perm[:aligned]) != set(target):
                        continue
                    if sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:]) % 2 != parity:
                        continue
                    mass += 1
                    residual = perm[aligned:]
                    t = n - 2 - aligned
                    image = residual[:t]
                    counts[image] = counts.get(image, 0) + 1
                assert mass * comb(n, aligned) == factorial(n) // 2
                assert len(counts) == factorial(n - aligned) // factorial(2)
                assert set(counts.values()) == {factorial(aligned)}
    print("Conditional tuple laws checked on even/odd permutation fibers")


if __name__ == "__main__":
    baseline()
    improvement()
    check_finite_tests()
    check_conditional_laws()
