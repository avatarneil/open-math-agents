"""Rational certificates for the independent traffic bounds."""

from fractions import Fraction as F
from math import comb

EPS = F(1, 16)
U = 1 + EPS**2
A1, A2, A50 = (F(x, 10**6) for x in (607, 1214, 30777))
for upper, replicas in ((A1, 100), (A2, 50), (A50, 2)):
    assert (1 + upper)**replicas >= 1 + EPS
L = 1 - A50**2
V = EPS * A2 + 2 * A1**2


def certificate(rho, both):
    if both:
        mean_floor = 1000**51 * (rho / 26)**49
        visits = 101
    else:
        mean_floor = 20000**26 * (rho / 25)**24 / 26**25
        visits = 51
    delta = 1 - L**2 / (U + L / mean_floor)
    split = F(0)
    if both:
        # Any value above 2δ satisfying the squared inequality is an upper bound.
        split = F(126, 10000)
        assert split >= 2 * delta and (split - 2 * delta)**2 >= split * V
    exterior, threshold = min(
        (
            U * sum((t - i) * comb(visits, i) * rho**i * (1 - rho)**(visits - i)
                    for i in range(t)) / t + delta * visits * rho / t,
            t,
        )
        for t in range(1, visits + 1)
    )
    return 1 - split - 10 * exterior, threshold


if __name__ == "__main__":
    for rho, both, claimed in (
        ("0.0245", True, "0.024"),
        ("0.027", True, "0.197"),
        ("0.03", True, "0.349"),
        ("0.10", True, "0.818"),
        ("0.0471", False, "0.0039"),
        ("0.051", False, "0.154"),
        ("0.052", False, "0.187"),
        ("0.06", False, "0.395"),
    ):
        lower, threshold = certificate(F(rho), both)
        assert lower > F(claimed)
        print(rho, "both" if both else "one", threshold, f"{float(lower):.9f}")
