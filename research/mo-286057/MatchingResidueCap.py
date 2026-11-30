"""Exact first- and second-moment obstructions to a cap of 2(r+1).

Here 2m is the number of vertices and r=floor(k/2) is the number of
prescribed matching edges seen by a k-tuple. C_j counts the components
with j red edges. For an exact law E C_j = R_j/(2j), where
R_t = product_{i<t} (m-i)/(m-i-1/2). Each ordered pair of distinct
components of widths i,j has mean R_(i+j)/(4ij) when i+j<=r.

Write S_t=sum_{j<=t} j C_j, d=r+1, c=m mod d. If every component has
width <=d then S_r=c mod d. For c>0, when S_r=c necessarily S_c=c;
when S_r>=c+d, c S_r>=c(c+d). Thus always c S_r+d S_c>=c(c+d).
For m>=r(r+2), R_j < m/(m-j) <= (r+2)/(r+1), j=1,...,r.
The expectation of the left side is less than
c(2r+1)(r+2)/(2(r+1)) < c(r+2) <= c(c+d). This rules out the cap
for every nonzero residue at the same sizes as the upper construction.

For c=0, set Z=C_1+C_2+C_3+C_4 and mu=1/2+1/4+1/6+1/8=25/24.
Whenever Z>0, S_r is a positive multiple of d, hence at least d.
If r>=8, exact tuple uniformity gives E Z >= mu and
E Z^2 <= (mu+mu^2) * m/(m-8) by the factorial moment formulas.
Cauchy-Schwarz then gives P(Z>0) >= (25/49)(1-8/m).
For m>400 this exceeds 1/2. But E S_r/d < r(r+2)/(2(r+1)^2) < 1/2,
contradicting d P(Z>0) <= E S_r. In particular, for every r>=20 and
m>=r(r+2) the optimal cap is 2(r+2), in EVERY residue. The k=100
specialization is 104 vertices for all even orders 2m>=5200.

At strength 100 the same optimum holds for relative tuple errors up to
1/256. Fix any nonnegative factorial test: counting its prescribed edges
expresses its expectation as a sum of nonnegative ordered-tuple
probabilities, up to a fixed positive factor. Its expectation therefore
lies between (1-epsilon) and (1+epsilon) times its uniform value. This
applies separately to both means in the positive-residue argument and
to E[Z] and E[Z^2], since Z^2 expands with nonnegative factorial
coefficients. For c>0 the previous expectation comparison gains a factor
1+epsilon; (257/256)*101/102 < 1. For c=0 the lower bound on P(Z>0)
gains (1-epsilon)^2/(1+epsilon), while the required upper bound becomes
(1+epsilon)/2. At epsilon=1/256 and m=2600 the former is already
larger; the gap increases with m, and smaller errors only help. The
exact upper construction is admissible for every positive tolerance.

The code evaluates the exact moments as a numerical check of both
obstructions. The all-size estimates in the argument above are analytic.
"""

from fractions import Fraction
from math import prod


def ratio(m, length):
    return prod(Fraction(2 * (m - i), 2 * (m - i) - 1) for i in range(length))


def mean_mass(m, width):
    return sum((ratio(m, j) / 2 for j in range(1, width + 1)), Fraction())


def obstruction(m, r):
    """Return lower and upper sides of the necessary inequalities."""
    d = r + 1
    c = m % d
    if c:
        return c * (c + d), c * mean_mass(m, r) + d * mean_mass(m, c)
    if r < 8:
        raise ValueError("the four-width second moment requires strength at least 16")
    widths = range(1, 5)
    expected = sum(ratio(m, j) / (2 * j) for j in widths)
    second = expected + sum(ratio(m, i + j) / (4 * i * j) for i in widths for j in widths)
    return expected**2 / second, mean_mass(m, r) / d


def main():
    epsilon = Fraction(1, 256)
    assert (1 + epsilon) * Fraction(101, 102) < 1
    lower = (1 - epsilon)**2 / (1 + epsilon) * Fraction(25, 49) * (1 - Fraction(8, 2600))
    upper = (1 + epsilon) / 2
    assert lower > upper
    print(f"k=100, relative error 1/256: lower {lower} > upper {upper}")
    for r in (20, 50):
        d = r + 1
        start = r * (r + 2)
        for m in range(start, start + d):
            lower, upper = obstruction(m, r)
            assert lower > upper, (m, r, lower, upper)
            if m % d == 0:
                print(f"r={r}, m={m}, residue zero: P(Z>0) >= {float(lower):.8f}, "
                      f"cap would require <= {float(upper):.8f}")
        print(f"r={r}: checked all {d} residues starting at m={start}")


if __name__ == "__main__":
    main()
