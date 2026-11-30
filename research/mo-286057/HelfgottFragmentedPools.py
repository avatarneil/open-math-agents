"""Exact numerical margins and overlap counts for the fragmented-pool theorem."""

from fractions import Fraction
from math import comb


def check_overlap_counts(length):
    # Record whether the previous edge was prescribed, the number prescribed,
    # and the number of incident internal positions seen so far.
    states = {(False, 0, 0)}
    for position in range(length):
        states = {
            (chosen, count + chosen, internal + (position > 0 and (previous or chosen)))
            for previous, count, internal in states
            for chosen in (False, True)
        }
    for _, count, internal in states:
        if count == length:
            assert internal == length - 1
        else:
            assert internal >= count


def check_row(theta, length, moment, visits, miss_upper, ceiling):
    lower, upper = Fraction(15, 16), Fraction(17, 16)
    assert 0 < miss_upper < 1 and length * moment <= 50
    assert (1 - miss_upper) ** (moment - 1) < lower**moment / upper
    lower_tail = sum(
        comb(101, i) * theta**i * (1 - theta) ** (101 - i)
        for i in range(visits)
    )
    outside = upper**2 * lower_tail + 101 * theta * miss_upper**2 / visits
    assert outside < ceiling < Fraction(1, 10)
    check_overlap_counts(length)
    print(f"coverage {theta}, limiting outside mass below {ceiling}")


if __name__ == "__main__":
    check_row(Fraction(1, 40), 2, 25, 1, Fraction(67377, 10**6), Fraction(99, 1000))
    check_row(Fraction(3, 100), 16, 3, 1, Fraction(119373, 10**6), Fraction(953, 10000))
    check_row(Fraction(2, 25), 25, 2, 3, Fraction(172795, 10**6), Fraction(924, 10000))
