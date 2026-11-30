"""Exact interval checks and a small exhaustive audit of the period bound."""

from fractions import Fraction
from itertools import product
from math import comb

C = Fraction(17, 16)
BANDS = (
    (20_000_000, 100_000_000, 27),
    (100_000_000, 10**9, 32),
    (10**9, 10**11, 40),
    (10**11, 21 * 10**14, 51),
)


def periods(half_length):
    return [2 * j for j in range(1, half_length // 2 + 1)
            if half_length % j == 0]


def row_bound(d):
    return sum((d - h + 1) * len(periods(h - 1)) for h in range(2, d + 1))


def trace_bound(n, d):
    pool = n - 3 * d + 4
    assert pool > 0
    size = 2**d
    return Fraction(n, size) + C * (
        Fraction(n, pool) * (1 + Fraction(row_bound(d), size))
        + Fraction(n * comb(4 * d - 4, 2)**2, 2 * pool**2)
    )


def cut_bound(n):
    total = Fraction()
    for t in range(3, n // 2 + 1, 3):
        term = Fraction(comb(n // 3, t // 3))
        for offset in range(0, min(99, t), 3):
            term *= Fraction((t - offset - 1) * (t - offset - 2),
                             (n - offset - 1) * (n - offset - 2))
        total += term
    return C * total


def cyclic_core(first, second):
    """Return the cyclically reduced sign sequence, starting at the right seam."""
    mismatches = [i for i, (a, b) in enumerate(zip(first, second)) if a != b]
    if len(mismatches) <= 1:
        return ()
    start, end = mismatches[0], mismatches[-1]
    # In C3, subtracting the opposite sign equals retaining the minuend.
    return ((second[end],)
            + tuple(-sign for sign in first[start + 1:end][::-1])
            + (-first[start],)
            + second[start + 1:end])


def check_period_rows():
    for d in range(2, 9):
        words = list(product((-1, 1), repeat=d))
        for first in words:
            count = 0
            for second in words:
                core = cyclic_core(first, second)
                if core:
                    count += sum(core == core[:p] * (len(core) // p)
                                 for p in periods(len(core) // 2))
            assert count <= row_bound(d)


if __name__ == "__main__":
    check_period_rows()
    assert all(cut_bound(n) < 1 for n in range(3, 286, 3))
    print("Cut bound passed for all multiples of three through 285.")
    for lower, upper, d in BANDS:
        bound = max(trace_bound(lower, d), trace_bound(upper, d))
        assert 4 * (d // 2) <= 100 and bound < 2
        print(f"[{lower:,}, {upper:,}], d={d}: endpoint bound {float(bound):.9f}")
