"""Exact verifier for the one-triple extremum. Python 3 standard library only."""

from fractions import Fraction as F
from math import comb

B = 2**50
D, H = F(17, 16), F(15, 16)

# Keys are (number marked, number marked on odd side, internal pairs, crossings).
# These seven identities are established algebraically in the companion note.
equalities = {
    (2, 2, 0, 49): 1,
    (2, 2, 48, 1): -1,
    (2, 2, 49, 0): 1,
    (3, 2, 0, 48): 1,
    (3, 2, 48, 0): -1,
    (3, 3, 47, 1): -1,
    (3, 3, 48, 0): 1,
}


def powers(value):
    return [value**i for i in range(51)]


def verify():
    t_lo = F("1.00130378200035")
    t_hi = F("1.00130378200037")
    assert H * t_lo**48 < D * (2 - t_lo)**48
    assert H * t_hi**48 > D * (2 - t_hi)**48

    t0 = F("1.00105")
    t_min = [t0, t0, t_lo, t_lo]
    t_max = [t0, t0, t_hi, t_hi]
    cross_min = [powers(t) for t in t_min]
    cross_max = [powers(t) for t in t_max]
    internal_min = [powers(2 - t) for t in t_max]
    internal_max = [powers(2 - t) for t in t_min]

    scaled_q_min = (D - H * (2 - t_lo) / t_lo) / 2
    scaled_q_max = (D - H * (2 - t_hi) / t_hi) / 2
    assert F("0.06372070409330") < scaled_q_min
    assert scaled_q_max < F("0.06372070409333")

    # Density for a complete pattern with two or three odd-side labels.
    r_two_min = H / (2 - t_lo)**48
    r_two_max = H / (2 - t_hi)**48
    r_three_min = H / ((2 - t_lo)**47 * t_hi)
    r_three_max = H / ((2 - t_hi)**47 * t_lo)
    r_low_min = (8 * (1 - scaled_q_max / B) - 3 * r_two_max - r_three_max) / 4
    r_low_max = (8 * (1 - scaled_q_min / B) - 3 * r_two_min - r_three_min) / 4
    density_min = [r_low_min, r_low_min, r_two_min, r_three_min]
    density_max = [r_low_max, r_low_max, r_two_max, r_three_max]
    assert min(density_min) > 0

    scaled_q_prime = F(49, 48)
    low_prime = F(1, 96) - 2 * scaled_q_prime / B
    density_prime = [low_prime, low_prime, F(0), -F(1, 24)]
    t_prime = [F(21, 1250), F(21, 1250), F(1, 48), F(1, 48)]
    seen_equalities = set()
    strict_checks = 0
    for h in range(4):
        max_pairs = (100 - h) // 2
        for odd_marks in range(h + 1):
            extension_weights = [
                (odd_marks + j, F(comb(3 - h, j), 2 ** (3 - h)))
                for j in range(4 - h)
            ]
            for i in range(max_pairs + 1):
                for f in range(max_pairs + 1 - i):
                    key = (h, odd_marks, i, f)
                    closure = F(2) ** (h + i - 50) if f == 0 and odd_marks == h else 0
                    slope = closure * scaled_q_prime + sum(
                        weight * (density_prime[l] + (f - i) * t_prime[l])
                        for l, weight in extension_weights
                    )
                    if key in equalities:
                        assert slope == equalities[key]
                        seen_equalities.add(key)
                        continue
                    assert -1 < slope < 1, (key, slope)
                    lower = closure * scaled_q_min + sum(
                        weight * density_min[l] * internal_min[l][i] * cross_min[l][f]
                        for l, weight in extension_weights
                    )
                    upper = closure * scaled_q_max + sum(
                        weight * density_max[l] * internal_max[l][i] * cross_max[l][f]
                        for l, weight in extension_weights
                    )
                    assert H < lower <= upper < D, key
                    strict_checks += 1
    assert seen_equalities == equalities.keys()
    print(f"Verified {strict_checks} strict cylinder inequalities and slopes.")
    print("0.06372070409330 < 2^50 Q(1/16) < 0.06372070409333")


if __name__ == "__main__":
    verify()
