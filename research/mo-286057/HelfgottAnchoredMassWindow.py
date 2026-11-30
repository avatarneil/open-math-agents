"""Exact certificates for the finite anchored mass and count windows."""

from fractions import Fraction as Q
from functools import cache
from math import comb

from HelfgottFourFullAudit import KAPPA, N0, bell_number, rank_weight, success_bound

BELL = bell_number(100)
RANKS = [rank_weight(k) for k in range(6)]


def transfer(n):
    return 1 / (1 - Q(comb(100, 2), n))


def higher_ranks(n):
    return sum(Q(RANKS[k], n**k) for k in range(1, 6)) + Q(BELL, n**6)


def tree_scale(s):
    return s**2 * (s - 1)**24


@cache
def cyclic(s):
    tails = [Q(1)] + [Q(1, s * (s - 1)**((a - 1)//2)) for a in range(1, 50)]
    total = Q(0)
    for common in range(50):
        core = 100 - 2 * common
        lap_weight = sum(
            Q(1, (s - 1)**((core - lap)//2))
            for lap in range(2, core + 1, 2) if core % lap == 0
        )
        total += lap_weight * sum(tails[a] * tails[common-a] for a in range(common + 1))
    return total


def short_count(s, n):
    return KAPPA * transfer(n) * sum(Q(4**j, 2*j) for j in range(1, (s + 1)//2))


def three(lower, upper, s):
    trace = KAPPA * transfer(lower) * (
        Q(upper, tree_scale(s)) + cyclic(s) + higher_ranks(lower)
    )
    return trace + 520 * (s - 1) * short_count(s, lower) / lower


def verify():
    lower = N0
    for s in range(10, 103, 2):
        # Binary search the last order passing this uniform interval test.
        lo, hi = lower, 2 * tree_scale(s) + 1
        assert three(lower, lo, s) < 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if three(lower, mid, s) < 2:
                lo = mid
            else:
                hi = mid
        lower = lo + 1
    assert lower - 1 >= 10**52
    print("Three-image giant through", lower - 1)

    # Below the new conditional estimate's starting point, use the audit.
    split = 10**30
    four_start = 10**100
    assert success_bound(N0, split, 200_000) > 0
    assert success_bound(split, four_start, 10**8) > 0
    s = 102
    density = KAPPA * transfer(four_start) * (
        Q(1, tree_scale(s)) + (cyclic(s) + higher_ranks(four_start)) / four_start
    ) + short_count(s, four_start) / four_start
    # The small-component bound upgrades the supported choice to W density.
    t = 10**25
    small = short_count(s, four_start) + (
        KAPPA * transfer(four_start) * (cyclic(s) + higher_ranks(four_start))
        / (1 - Q(t - 1, tree_scale(s)))
    )
    weighted = (1 + Q(1, t - 1)) * density + small / four_start
    cyclic_four = 1 + 2 * weighted * (RANKS[0] + 40000) + higher_ranks(four_start)
    coefficient = weighted**26
    strict_boundary = (2 / (KAPPA * transfer(four_start)) - cyclic_four) / coefficient
    last = (strict_boundary.numerator - 1) // strict_boundary.denominator
    assert last >= 2 * 10**1354
    print(f"Four-image connectivity through {str(last)[:9]} × 10^{len(str(last))-9}")


if __name__ == "__main__":
    verify()
