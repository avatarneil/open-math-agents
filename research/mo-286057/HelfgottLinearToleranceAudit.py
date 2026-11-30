#!/usr/bin/env python3
"""Exact width-100 grid with different numbers of odd components."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

from HelfgottTwoImageGiant import giant_bound
from HelfgottTwoImageOddWindow import block_selections, connected

DELTA = Q(1, 256)


def selections(n, q, size):
    return block_selections((n - 3*q)//2, q, size)


def weight(n, size):
    return min(Q(1), Q(10*size, n))


def cut_failure(n, left, right):
    result = Q(0)
    for size in range(2, n//2 + 1):
        a = sum(mult for _, _, mult in selections(n, left, size))
        b = sum(mult for _, _, mult in selections(n, right, size))
        inflation = comb(n-100, size-100) if size > 100 else 1
        result += weight(n, size) * Q(a*b*inflation, comb(n, size))
    return (1 + DELTA) * result


@cache
def mean(n, left, right, size):
    if left > right:
        return mean(n, right, left, size)
    numerator = sum(x*y*connected(a, b, c, d)
                    for a, b, x in selections(n, left, size)
                    for c, d, y in selections(n, right, size))
    return Q(numerator, comb(n, size)*factorial(size))


def signed_term(index, moment, upper):
    sign = 1 if index % 2 else -1
    return sign * (1 + DELTA*sign*(1 if upper else -1)) * moment


def marked_bound(n, left, right, witness):
    assert n - witness <= 201 and 10*witness < n
    pairs = witness//2
    # Pure-pair cycles. With at most four stubs a component cannot mix
    # a triple with any other block on the same shore.
    moments = [Q(1)]
    for r in range(1, 9):
        remaining = n - (r-1)*witness
        a = (remaining - 3*left)//2
        b = (remaining - 3*right)//2
        ratio = Q(0) if min(a, b) < pairs else Q(
            comb(a, pairs)*comb(b, pairs)*connected(pairs, 0, pairs, 0),
            r*comb(remaining, witness)*factorial(witness))
        moments.append(moments[-1]*ratio)
    lower = sum(signed_term(r, moments[r], False) for r in range(1, 9))
    failure = Q(0)
    for size in range(2, 101):
        if size == witness:
            upper = (1 + DELTA)*moments[1] - lower
        else:
            upper = (1 + DELTA)*mean(n, left, right, size)
            partial = Q(0)
            for r in range(1, min(7, (100-size)//witness)+1):
                if moments[r]:
                    partial += signed_term(
                        r, moments[r]*mean(n-r*witness, left, right, size), True)
                if r % 2:
                    upper = min(upper, partial)
        failure += weight(n-10*witness, size)*upper
    return lower - failure


def finite_bound(n, left, right):
    if right == 0:
        return giant_bound(n//2, DELTA), "matching giant"
    lower = 1 - cut_failure(n, left, right)
    if lower > 0:
        return lower, "closed sets"
    if n <= 201:
        return 1 - (1 + DELTA)*sum(
            weight(n, size)*mean(n, left, right, size)
            for size in range(2, n//2+1)), "connected components"
    return marked_bound(n, left, right, 2 if n <= 203 else 4), "marked components"


def check_finite(start, end):
    counts = Counter()
    weakest = (Q(1), None)
    misses = []
    for n in range(start, end+1):
        for right in range(n % 2, n//3+1, 2):
            for left in range(n % 2, right+1, 2):
                lower, method = finite_bound(n, left, right)
                if lower > 0:
                    counts[method] += 1
                    weakest = min(weakest, (lower, (n, left, right)))
                else:
                    misses.append((n, left, right, float(lower), method))
    print(f"Orders {start}–{end}: {dict(counts)}", flush=True)
    print(f"Weakest certified bound {float(weakest[0]):.9g} at {weakest[1]}", flush=True)
    assert not misses, misses


def check_lifted():
    import Helfgott206GiantCross as lifted

    lifted.lD = cache(lifted.lD)
    # Residual (n, B) = (202, 49) for both (N, q) = (203, 1), (204, 2).
    m, budget = 101, 49
    margin = lifted.certificate(m, B=budget, eps=Q(0))
    h0 = lifted.h_abs((m, 0, 0), m)
    epsilon = Q(1, 2**208)
    eta = 2*epsilon/(1-epsilon)
    lower = margin - eta*(h0-margin) - h0*eta**2*comb(2*m, 2*budget)
    assert lower > Q(8, 100)
    print(f"Conditional Hamiltonian probability at least 0.08 ({float(lower):.9g}).")


def check_slack():
    ratio = Q("2.04338")
    perturbed = Q("2.043380001")
    q_max = 2**44-1
    width = ((perturbed-1)*q_max + perturbed) * 10**9
    width = (width.numerator + width.denominator-1)//width.denominator
    min_n = (ratio*width).__ceil__()
    assert (perturbed-ratio)*width >= (perturbed-1)*q_max + perturbed
    # Certify log(2) via the geometric tail of 2 atanh(1/3).
    x = Q(1, 3)
    log_two_upper = 2*(sum(x**(2*k+1)/(2*k+1) for k in range(7))
                       + x**15/(15*(1-x*x)))
    assert log_two_upper / 50000 < Q("0.0000287")/2
    print(f"Deletion slack holds for w ≥ {width}, implied by N ≥ {min_n} at the stated ratio.",
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--finite", nargs=2, type=int, metavar=("START", "END"))
    parser.add_argument("--lifted", action="store_true", help="check the residual 202-label case")
    args = parser.parse_args()
    check_slack()
    if args.finite:
        start, end = args.finite
        if not 2 <= start <= end <= 205:
            parser.error("finite endpoints must lie in 2..205")
        check_finite(start, end)
    if args.lifted:
        check_lifted()
