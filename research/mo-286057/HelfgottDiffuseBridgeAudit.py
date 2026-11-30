"""Exact probability floors for the unlayered capped-core combination."""

from fractions import Fraction as F

EPS = F(1, 16)
UPPER = 1 + EPS**2
A1, A2, A50 = (F(value, 10**6) for value in (607, 1214, 30777))
for cap, replicas in ((A1, 100), (A2, 50), (A50, 2)):
    assert (1 + cap)**replicas >= 1 + EPS

LOWER = 1 - A50**2
TRAFFIC = EPS * A2 + 2 * A1**2


def lower_bound(density, shores, prefactor):
    visits = (51, 50) if shores == 2 else (51,)
    mean_floor = (
        prefactor**51 * density**49 if shores == 2
        else prefactor**26 * density**24
    )
    miss = 1 - LOWER**2 / (UPPER + LOWER / mean_floor)
    weights = [10 * count * density for count in visits]
    assert min(weights) >= 2
    cap = sum(weight**2 / (2 * (weight - 1)) for weight in weights)
    traffic = TRAFFIC if shores == 2 else 0
    return 1 - 10 * UPPER * (1 - density)**sum(visits) - cap * miss - traffic


if __name__ == "__main__":
    for density, shores, prefactor, floor in (
        ("0.0245", 2, 39, "0.02149"),
        ("0.0240", 2, 40, "0.000279"),
        ("0.0238", 2, 41, "0.01733"),
        ("0.0237", 2, 41, "0.00272"),
        ("0.0480", 1, 20, "0.02582"),
        ("0.0471", 1, 21, "0.03387"),
        ("0.0467", 1, 21, "0.00803"),
        ("0.0466", 1, 21, "0.00124"),
    ):
        bound = lower_bound(F(density), shores, prefactor)
        assert bound > F(floor), (density, shores, prefactor, float(bound))
        print(density, shores, prefactor, f"{float(bound):.9f}")
