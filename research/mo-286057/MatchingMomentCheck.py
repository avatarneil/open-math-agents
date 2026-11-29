#!/usr/bin/env python3
"""Exact checks of the bounded-cycle mixture for MathOverflow 286057.

For k-wise marginals the joint falling-factorial moments of the short-cycle
counts have weighted degree at most r=floor(k/2). For any profile i with
weighted size s<=r its probability is

    product((1/(2*j))**i[j] / i[j]!) * R(m,s) * tail(m-s,r-s).

This checks every required moment by grouping the remaining factorial
factors by their weighted size. In particular only r+1 scalar checks
are needed even when there are millions of short profiles.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import factorial, perm


@cache
def correction(m, s):
    if s == 0:
        return Fraction(1)
    return correction(m, s - 1) * Fraction(2 * (m - s + 1), 2 * (m - s + 1) - 1)


def check_tuples(m, r, strength, weights):
    from collections import Counter
    from MatchingDesignCheck import count_red_patterns, joint_pattern_counts

    def profiles(j, remaining):
        if j > r:
            yield []
            return
        for count in range(remaining // j + 1):
            for suffix in profiles(j + 1, remaining - j*count):
                yield [count] + suffix

    mixed = Counter()
    for counts in profiles(1, r):
        short = [j for j, count in enumerate(counts, 1) for _ in range(count)]
        weight = weights[sum(short)]
        for j, count in enumerate(counts, 1):
            weight /= (2*j)**count * factorial(count)
        blocks, remainder = divmod(m-sum(short), r+1)
        lengths = short + [r+1]*(blocks-remainder) + [r+2]*remainder
        blue = [-1] * (2*m)
        start = 0
        for length in lengths:
            for i in range(length):
                left, right = 2*(start+i)+1, 2*(start+(i+1) % length)
                blue[left], blue[right] = right, left
            start += length
        joint = joint_pattern_counts(tuple(blue), strength)
        for key, multiplicity in joint.items():
            mixed[key] += weight*multiplicity
    red = count_red_patterns(mixed)
    uniform = Fraction(1, perm(2*m, strength))
    for x in red:
        for y in red:
            assert mixed[x, y] / (red[x]*red[y]) == uniform
    print(f"All {len(red)**2} source/target pattern pairs give probability {uniform}.")


def check(vertices, strength, enumerate_tuples=False):
    if vertices % 2 or strength < 2:
        raise ValueError("use even vertex count and strength at least two")
    m, r = vertices // 2, strength // 2
    d = r + 1
    if m < d*d - 1:
        raise ValueError("the uniform filling bound needs m >= d²−1")

    # [z^j](1-z)^(-1/2) and [z^j](1-z)^(1/2).
    h = [Fraction(1)]
    for j in range(1, r + 1):
        h.append(h[-1] * Fraction(2*j - 1, 2*j))
    b = [Fraction(1)] + [h[j] - h[j-1] for j in range(1, r + 1)]
    weights = []
    for s in range(r + 1):
        tail = sum(b[u] * correction(m-s, u) for u in range(r-s+1))
        weights.append(correction(m, s) * tail)
        assert weights[s] > 0
        blocks, remainder = divmod(m-s, d)
        assert blocks >= remainder and (blocks-remainder)*d + remainder*(d+1) == m-s

    # For a fixed factorial observable indexed by a multi-index of weighted
    # size t, divide both sides by its factor product (1/(2*j))**a[j].
    # Summing the excess counts with weighted size j gives h[j].
    for t in range(r + 1):
        assert sum(h[j]*weights[t+j] for j in range(r-t+1)) == correction(m, t)
    print(f"N={vertices}, k={strength}: all {r+1} moment identities hold over the rationals.")
    print(f"Every profile has positive weight, the weights sum to one, and the cap is {2*(d+1)}.")
    if m % d == r:
        mean = sum(correction(m, j) / 2 for j in range(1, d))
        assert mean < r
        print(f"The expected short mass is below the required residue {r}, excluding cap {2*d}.")
    if enumerate_tuples:
        check_tuples(m, r, strength, weights)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int, default=5200)
    parser.add_argument("--strength", type=int, default=100)
    parser.add_argument("--enumerate-tuples", action="store_true",
                        help="independently enumerate marked tuples in every short profile (small cases)")
    args = parser.parse_args()
    check(args.vertices, args.strength, args.enumerate_tuples)
