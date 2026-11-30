"""Exact rational certificates for the terminal and three-image probability rows."""
from fractions import Fraction as Q

U = Q(17, 16)
ROOT_EXCESS = Q(121323, 10**8)
assert (1 + ROOT_EXCESS) ** 50 > U


def terminal(p):
    q = 1 - p
    survival = 1 - ROOT_EXCESS * q / p
    assert survival > 0
    delta = 1 - survival**50 / U
    cutoff = Q(103, 100)
    weight = 10 * p * sum((cutoff * q) ** j for j in range(13))
    assert weight >= 2
    excess = U * q**13
    for j in range(1, 13):
        replicas = 50 // j
        assert 2 * j * replicas <= 100
        excess += (
            U * p * q**j * Q(replicas - 1, replicas) ** (replicas - 1)
            / (replicas * cutoff ** (j * (replicas - 1)))
        )
    return 1 - weight**2 * delta / (2 * (weight - 1)) - 10 * excess


def joint(seed, visits, p, first_upper):
    first_lower = Q(255, 256)
    short = first_upper * (1 - seed) ** visits
    short += visits * seed * (1 - first_lower**2 / first_upper)
    coverage = 1 - short / (1 - p)
    assert coverage > 0
    return coverage, coverage * terminal(p)


if __name__ == "__main__":
    for density, floor in [("0.36", "0.0268"), ("0.60", "0.4426")]:
        bound = terminal(Q(density))
        assert bound > Q(floor)
        print(f"p={density} terminal > {float(Q(floor)):.4%} (certificate {float(bound):.8%})")

    rows = [
        ("0.01", 101, "0.60", "0.027", "0.48", "0.082", "0.45", "0.043"),
        ("0.02", 101, "0.82", "0.086", "0.63", "0.274", "0.54", "0.154"),
        ("0.03", 101, "0.90", "0.116", "0.71", "0.382", "0.55", "0.173"),
        ("0.03", 51, "0.74", "0.063", "0.57", "0.191", "0.51", "0.113"),
    ]
    for seed, visits, same, same_floor, tuned, tuned_floor, upper, upper_floor in rows:
        for density, floor, first_upper in [
            (same, same_floor, Q(257, 256)),
            (tuned, tuned_floor, Q(257, 256)),
            (upper, upper_floor, U),
        ]:
            coverage, bound = joint(Q(seed), visits, Q(density), first_upper)
            assert bound > Q(floor)
            print(f"seed={seed} h={visits} p={density} first U={first_upper} "
                  f"coverage={float(coverage):.8%} joint={float(bound):.8%}")
