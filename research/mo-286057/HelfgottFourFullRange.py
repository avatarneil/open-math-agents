"""Exact arithmetic checks for four-image full connectivity."""
from fractions import Fraction as Q
from math import comb, prod

from HelfgottThreeImageAudit import pooled_bound

MIN_N = 583 * 10**21
M = 669955523203566169623898
KAPPA = Q(17, 16)
LENGTH = 100


def chain_bound(excess):
    """Bound the weighted count over cyclic graphs with branch vertices."""
    total = 0
    for leaves in range(3):
        surplus = 2 * excess + leaves
        for branches in range(1, surplus + 1):
            chains = branches + leaves + excess
            if chains > LENGTH:
                continue
            degree_lists = comb(surplus - 1, branches - 1)
            pairings = prod(range(1, 2 * chains, 2))
            length_lists = comb(LENGTH, chains)
            local_weight = (surplus + 1) ** (surplus + 1)
            total += 4 * LENGTH * degree_lists * pairings * length_lists * local_weight
    return total


def bell(n):
    values = [1]
    for k in range(n):
        values.append(sum(comb(k, j) * values[j] for j in range(k + 1)))
    return values[n]


def density(n):
    return Q(M, M - 1) * (Q(1, M) + Q(12, 5 * n))


def upper_bound(max_n, history_multiplier):
    tuple_loss = 1 / (1 - Q(comb(LENGTH, 2), MIN_N))
    unicyclic = 2 * history_multiplier * density(MIN_N) * (
        4 * LENGTH**2 + chain_bound(0)
    )
    complex_cycles = sum(Q(chain_bound(k), MIN_N**k) for k in range(1, 6))
    complex_cycles += Q(bell(LENGTH), MIN_N**6)
    tree = max(n * (history_multiplier * density(n))**26
               for n in (MIN_N, max_n))
    return KAPPA * tuple_loss * (1 + unicyclic + complex_cycles + tree)


def verify():
    assert pooled_bound(MIN_N, 101, M) - Q(MIN_N, M) < Q(6, 5)
    assert upper_bound(25 * 10**618, Q(1)) < Q("1.953")
    for label, max_n, multiplier, guarantee in (
        ("10^507", 10**507, Q(10000), Q("0.9323")),
        ("10^619", 10**619, Q(51, 50), Q("0.00666")),
        ("2.5 × 10^619", 25 * 10**618, Q(1001, 1000), Q("0.000023")),
    ):
        relaxed = upper_bound(max_n, multiplier)
        joint_success = (1 - 1 / multiplier) * (2 - relaxed)
        assert joint_success > guarantee
        print(f"Through {label}, connectivity probability > {guarantee} "
              f"(conditional expected count bound {float(relaxed):.12f})")


if __name__ == "__main__":
    verify()
