#!/usr/bin/env python3
"""Check the explicit exploration cutoff and the perturbed exact-pin certificate."""
import argparse
from fractions import Fraction as Q
from math import factorial


def check_cutoff():
    cutoff = 2**44
    # Bound the exponential meeting term by reciprocating a Taylor lower sum.
    exponent = Q(31**2, 128)
    partial_exp = sum(exponent**k / factorial(k) for k in range(16))
    assert partial_exp > 1500

    # L/q decreases above the cutoff, and L <= 8 + log2(q)/6.
    # Use q^(1/3) >= 2^14, so exp(-q^(1/3)/64) <= 2^-256.
    marginal = Q(3, 2**14) + Q(256 * 16, cutoff) + Q(512 * 32, 2**22)
    marginal += Q(3, 2**256)
    failure = 2 * marginal + Q(1, 1500)
    assert failure < Q(9, 1000)
    print(f'q >= 2^44: two-root failure < {float(failure):.9f}')


def check_endpoint():
    from HelfgottMiddleInteriorAudit import assembly, grid

    delta = Q('0.043380001')
    beta = 1 / (2 + delta)
    grid(delta, Q('.005'), (1 - (1 - 2 * delta) * beta) / 2,
         Q('.005'), Q('.0214'), clip_row=False)
    assembly(delta)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--spectral', action='store_true', help='rerun the perturbed grids')
    args = parser.parse_args()
    check_cutoff()
    if args.spectral:
        check_endpoint()
