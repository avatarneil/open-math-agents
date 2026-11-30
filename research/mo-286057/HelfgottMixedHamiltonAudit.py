#!/usr/bin/env python3
"""Exact arithmetic checks for mixed Hamiltonian assembly and deletion."""
from argparse import ArgumentParser
from fractions import Fraction as Q

R = Q("2.04338")
R_PLUS = Q("2.043380001")
BETA = 1 / R_PLUS
THIN = Q(".005")
ARM = Q(".04")
CUTOFF = 2**44
GAMMA = Q(".0000287")
MATCHING_CAP_RATE = Q(".00005")


def check_constants():
    assert Q(".48938") < BETA < Q(1, 2)
    assert 1000 * (Q(1, 2) - BETA) > 1
    assert ARM + THIN == Q(".045")
    assert THIN < ARM
    assert GAMMA - MATCHING_CAP_RATE / 2 == Q(".0000037")

    q_max = CUTOFF - 1
    rhs = (R_PLUS - 1) * q_max + R_PLUS
    width = (rhs / (R_PLUS - R)).__ceil__()
    order = (R * width).__ceil__()
    assert (R_PLUS - R) * width >= rhs
    assert (R_PLUS - R) * (width - 1) < rhs
    assert order > 10 * q_max
    print(f"Deletion slack sufficient at width {width:,} or order {order:,}.")
    print("Net matching decay at the stated cap is .0000037 per edge.")


def check_rounded_starts():
    # Exercise the unit repair from every small ordered start to every
    # target sum between the box extrema.
    cases = 0
    for a in range(2, 10):
        for b in range(2, a + 1):
            for c in range(1, 8):
                lo = (2, 2, 1)
                hi = (a, b, c)
                for t in range(sum(lo), sum(hi) + 1):
                    for A in range(2, a + 1):
                        for K in range(2, min(A, b) + 1):
                            for C in range(1, c + 1):
                                coords = [A, K, C]
                                while sum(coords) < t:
                                    i = next(i for i in (0, 1, 2) if coords[i] < hi[i])
                                    coords[i] += 1
                                    assert coords[0] >= coords[1]
                                while sum(coords) > t:
                                    i = next(i for i in (1, 0, 2) if coords[i] > lo[i])
                                    coords[i] -= 1
                                    assert coords[0] >= coords[1]
                                assert sum(coords) == t
                                assert all(x <= y <= z for x, y, z in zip(lo, coords, hi))
                                cases += 1
    print(f"Ordered integer repair checked on {cases:,} small start/target pairs.")


def check_boundary_grids():
    from HelfgottMiddleHookBoundaryAudit import certify_grid

    for b_max in (THIN, Q(0)):
        rate, rounding, _, _ = certify_grid(R_PLUS - 2, b_max, 20_000)
        assert rate > GAMMA
        assert rounding < Q("1.84")
        print(f"Boundary b/m <= {float(b_max):g}: rate {float(rate):.12g}, "
              f"rounding derivative bound {float(rounding):.12g}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundary", action="store_true", help="rerun the perturbed boundary grids")
    options = parser.parse_args()
    check_constants()
    check_rounded_starts()
    if options.boundary:
        check_boundary_grids()
