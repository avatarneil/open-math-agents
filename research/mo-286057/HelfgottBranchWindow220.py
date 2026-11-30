"""Rational closed-union witness sieve for the two-image giant."""

from fractions import Fraction
from functools import cache
from math import comb, factorial

from HelfgottNewFiniteGeneralWindow import DELTA, _residual, component_sets
from HelfgottTwoImageOddWindow import block_selections, cut_failure


@cache
def closed_with_components(n, q, w, sizes):
    """Mean number of closed w-sets and disjoint unordered residual component sets."""
    assert w + sum(sizes) <= 100
    p = (n - 3*q) // 2
    choices = block_selections(p, q, w)
    terms = (
        count * other * _residual(p-a, q-b, p-c, q-d, sizes)
        for a, b, count in choices
        for c, d, other in choices
    )
    return sum(terms, Fraction(0)) / comb(n, w)


def local(n, q, w, cap, correction_cap):
    lower = (1-DELTA) * closed_with_components(n, q, w, ())
    for s in range(2, cap+1):
        charge = (1+DELTA) * closed_with_components(n, q, w, (s,))
        correction = best = Fraction(0)
        # For a component of size s, include every predecessor through a
        # chosen size cutoff. Break ties by an arbitrary fixed label order.
        for t in range(2, min(s, correction_cap, (100-w-s)//2)+1):
            correction -= (1-DELTA) * closed_with_components(n, q, w, (t, s))
            correction += (1+DELTA) * sum(
                closed_with_components(n, q, w, (u, t, s))
                for u in range(2, t+1)
            )
            best = min(best, correction)
        lower -= charge + best
    return lower


def bound(n, q, correction_cap):
    witnesses = range(n-201, (n+9)//10)
    cap = 101 - witnesses.stop
    assert 2 <= witnesses.start < witnesses.stop and witnesses.stop-1 <= cap
    total = sum(local(n, q, w, cap, correction_cap) for w in witnesses)
    total -= (1+DELTA) * sum(component_sets(n, q, (s,)) for s in range(cap+1, 101))
    return total


def main():
    special = {
        (220, 4): 4250599, (220, 6): 8967874,
        (221, 3): 6960896, (221, 5): 18773747,
        (222, 4): 1392572, (222, 6): 6225179,
    }
    deferred = {(220, 2), (221, 1), (222, 2)}
    for n in range(220, 223):
        covered = []
        for q in range(n % 2 or 2, n//3 + 1, 2):
            if (n, q) in deferred:
                continue
            floor = special.get((n, q))
            if floor is not None:
                lower = bound(n, q, 20)
                assert lower >= Fraction(floor, 10**9), (n, q, lower)
                print(f"N={n}, q={q}: probability >= {floor}/10^9")
            else:
                lower = 1 - cut_failure(n, q)
                if lower <= 0:
                    lower = bound(n, q, 0)
            assert isinstance(lower, Fraction) and lower > 0, (n, q)
            covered.append((lower, q))
        lower, q = min(covered)
        print(f"N={n}: {len(covered)} profiles, minimum >= "
              f"{lower.numerator * 10**9 // lower.denominator}/10^9 at q={q}")
    assert bound(222, 2, 20) < 0


if __name__ == "__main__":
    main()
