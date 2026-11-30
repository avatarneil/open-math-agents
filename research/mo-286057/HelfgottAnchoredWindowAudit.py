"""Exact endpoint checks for the repaired anchored window argument."""

from fractions import Fraction
from math import comb, prod

from HelfgottFourFullAudit import success_bound

N0 = 583 * 10**21
CAP = Fraction(17, 16)


def loss(n):
    return Fraction(n, n - 4950)


def scale(s):
    return s * s * (s - 1)**24


def short(s, n):
    return CAP * loss(n) * sum(
        Fraction(4**j, 2*j) for j in range(1, 1 + (s - 1)//2)
    )


def rank_count(k):
    total = 0
    for leaves in range(3):
        surplus = 2*k + leaves
        for branches in range(1, surplus + 1):
            chains = branches + leaves + k
            pairings = prod(range(1, 2*chains, 2))
            total += (comb(surplus - 1, branches - 1) * pairings
                      * comb(100, chains) * (surplus + 1)**(surplus + 1))
    return 400 * total


def bell(size):
    counts = [1]
    for n in range(size):
        counts.append(sum(comb(n, j) * counts[j] for j in range(n + 1)))
    return counts[size]


RANKS = tuple(rank_count(k) for k in range(6))
BELL = bell(100)


def higher(n):
    return sum(Fraction(RANKS[k], n**k) for k in range(1, 6)) + Fraction(BELL, n**6)


def unicyclic(s):
    def tail(length):
        if length == 0:
            return Fraction(1)
        return Fraction(1, s * (s - 1)**((length - 1)//2))

    total = Fraction(0)
    for lap in range(2, 101, 2):
        for core in range(lap, 101, lap):
            tails = (100 - core)//2
            total += sum(tail(a)*tail(tails-a) for a in range(tails + 1)) / (
                (s - 1)**((core - lap)//2)
            )
    return total


def strict_floor(value):
    return (value.numerator - 1) // value.denominator


def three(inflate_identical):
    lower = N0
    for s in range(10, 103, 2):
        multiplier = CAP * loss(lower)
        distinct = multiplier * (unicyclic(s) + higher(lower))
        killed = 520 * (s - 1) * short(s, lower) / lower
        identical = multiplier if inflate_identical else 1
        upper = strict_floor((2 - distinct - killed) * scale(s) / identical)
        assert upper >= lower, (s, lower, upper)
        lower = upper + 1
    return upper


def four(inflate_identical):
    start = 10**100
    assert success_bound(N0, 10**30, 200_000) > 0
    assert success_bound(10**30, start, 10**8) > 0

    s, t = 102, 10**25
    assert 2 <= t <= scale(s)
    multiplier = CAP * loss(start)
    short_mean = short(s, start)
    distinct = multiplier * (unicyclic(s) + higher(start))
    identical = multiplier if inflate_identical else 1
    count_density = identical * Fraction(1, scale(s)) + (short_mean + distinct)/start
    small_mean = short_mean + distinct / (1 - Fraction(t - 1, scale(s)))
    w = (1 + Fraction(1, t - 1)) * count_density + small_mean/start

    fixed = 1 + 2*w*(RANKS[0] + 40000) + higher(start)
    upper = strict_floor((2/multiplier - fixed) / w**26)
    target = 254 * 10**1352
    margin = 2 - multiplier * (fixed + target * w**26)
    assert upper >= target and margin > 0
    return upper, margin


def main():
    target = 1112 * 10**49
    for inflate_identical in (True, False):
        name = "Original numerical envelope" if inflate_identical else "Pointwise envelope"
        upper_three = three(inflate_identical)
        upper_four, margin = four(inflate_identical)
        assert upper_three >= target
        digits = str(upper_four)
        print(name)
        print(f"  Three-image last integer: {upper_three}")
        print(f"  Four-image last integer begins {digits[:12]} ({len(digits)} digits)")
        print(f"  Four-image trace margin at 2.54e1354: {float(margin):.10g}")


if __name__ == "__main__":
    main()
