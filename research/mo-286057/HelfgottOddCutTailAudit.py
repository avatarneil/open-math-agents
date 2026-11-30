"""Exact checks for the odd cut-tail audit. Requires Python 3 only."""

from fractions import Fraction
from itertools import combinations, product

D = Fraction(17, 16)
B = 2**50
t = Fraction(1_001_213_227, 10**9)
y = 2 - t
difference = t**50 - y**50
p = difference / (B + difference)
mono = (1 - (y**48 - y**50) / difference) / 2
patterns = tuple(product((0, 1), repeat=3))
mass = {
    z: mono if z[0] == z[1] == z[2] else (1 - 2 * mono) / 6
    for z in patterns
}
assert sum(mass.values()) == 1 and min(mass.values()) > 0

cross_moments = [t**f for f in range(51)]
internal_moments = [y**i for i in range(51)]
checked = 0
for h in range(4):
    max_pairs = (100 - h) // 2
    for marks in combinations(range(3), h):
        for assignment in product((0, 1), repeat=h):
            density = 2**h * sum(
                mass[z] for z in patterns
                if tuple(z[index] for index in marks) == assignment
            )
            for i in range(max_pairs + 1):
                for f in range(max_pairs + 1 - i):
                    ratio = (1 - p) * internal_moments[i] * cross_moments[f]
                    if f == 0:
                        ratio += p * density * 2**i
                    assert 2 - D < ratio < D, (marks, assignment, i, f)
                    checked += 1

q = p * mono
assert q * B > Fraction(1191, 20_000)

b = Fraction(9, 20)
lam = b / (1 - b)
assert lam * b**-50 - 1 - lam > 16 * B
assert 400 * B * 103**8 < 49 * (2**38 - 2) * 400**8
print(f"Verified {checked} strict limiting cylinder inequalities exactly.")
print("Verified q > 1191 / (20000 * 2**50) and both cutoff comparisons.")
