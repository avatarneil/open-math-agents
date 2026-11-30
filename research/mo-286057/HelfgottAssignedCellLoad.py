"""Certify the displayed probability floors using exact rational arithmetic."""
from fractions import Fraction as Q


def terminal_floor(p):
    q = 1 - p
    upper = Q(17, 16)
    delta = 1 - Q(15, 16) ** 2 / upper
    cutoff = Q(103, 100)
    depth = 12
    normalized_cap = p * sum((q * cutoff) ** j for j in range(depth + 1))
    excess = upper * q ** (depth + 1)
    for j in range(1, depth + 1):
        replicas = 50 // j
        assert 2 * j * replicas <= 100
        moment_factor = Q(replicas - 1, replicas) ** (replicas - 1)
        excess += (
            upper * p * q**j * moment_factor
            / (replicas * cutoff ** (j * (replicas - 1)))
        )
    weight = 10 * normalized_cap
    assert weight >= 2
    return 1 - weight**2 * delta / (2 * (weight - 1)) - 10 * excess


def coverage_floor(seed, visits, coverage):
    upper = Q(257, 256)
    delta = 1 - Q(255, 256) ** 2 / upper
    short = upper * (1 - seed) ** visits + visits * seed * delta
    return 1 - short / (1 - coverage)


if __name__ == "__main__":
    rows = [
        ("0.01", 101, "0.60", "0.90", "0.055"),
        ("0.02", 101, "0.82", "3.01", "0.43"),
        ("0.03", 101, "0.90", "3.50", "0.64"),
        ("0.03", 51, "0.74", "2.41", "0.27"),
    ]
    for seed, visits, coverage, terminal_percent, joint_percent in rows:
        first = coverage_floor(Q(seed), visits, Q(coverage))
        terminal = terminal_floor(Q(coverage))
        joint = first * terminal
        assert first > 0
        assert 100 * terminal > Q(terminal_percent)
        assert 100 * joint > Q(joint_percent)
        print(
            f"p={coverage}  first={float(first):.8%}  "
            f"terminal={float(terminal):.8%}  joint={float(joint):.8%}"
        )
