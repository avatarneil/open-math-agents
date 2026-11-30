"""Exact interval checks for the three-image short-mass argument."""

from fractions import Fraction
from math import comb

from HelfgottAnchoredWindowAudit import CAP, N0, higher, loss, scale, unicyclic

SHORT_CAP = 33_000
GOOD_MIN = 102
GOOD_MAX = 203
TARGET = 1162 * 10**49


def main():
    startup = CAP * Fraction(100 * 303 * N0, N0 - 99)
    assert startup < SHORT_CAP

    paths = SHORT_CAP * (GOOD_MIN - 1)
    bad = CAP * Fraction(
        8 * (SHORT_CAP + 8 * GOOD_MAX) * (paths + comb(paths, 2)), N0 - 7
    )
    assert bad < Fraction(2804, 10**9)

    short_fraction = Fraction(1, 1 + GOOD_MIN * (GOOD_MIN - 1))
    disconnected_trace = 2 * (1 - bad) * (1 - 26 * short_fraction)**2
    trace_upper = (
        Fraction(TARGET, scale(GOOD_MIN))
        + CAP * loss(N0) * (unicyclic(GOOD_MIN) + higher(N0))
    )
    assert trace_upper < Fraction(1_989_629, 10**6)
    assert disconnected_trace > Fraction(1_989_913, 10**6)
    print(f"Short mass expectation upper bound {float(startup):.10g}")
    print(f"Neighborhood failure upper bound {float(bad):.10g}")
    print(f"Trace upper bound at target {float(trace_upper):.10g}")
    print(f"Expected trace lower bound under certain disconnection {float(disconnected_trace):.10g}")


if __name__ == "__main__":
    main()
