"""Exact arithmetic certificate for the fourth-image trace bounds."""

from fractions import Fraction as Q
from math import comb

from HelfgottPathPeriods import codebook_sizes
from HelfgottThreeImageAudit import pooled_bound

MIN_N = 583 * 10**21
MAX_N = 10**507
CELL = 4 * 10**20
BAD = Q(1, 500)
UPPER = Q(17, 16)
WORDS = 669955523203566169623898
STEPS = 50


def verify():
    assert sum(codebook_sizes(102, (None, 25, 25))) == WORDS
    additive = pooled_bound(MIN_N, 101, WORDS) - Q(MIN_N, WORDS)
    assert additive < Q(6, 5)

    # The pooled additive bound decreases, as does this Markov bound.
    early_failure = CELL * (Q(1, WORDS) + Q(6, 5 * MIN_N)) / BAD
    assert early_failure < Q("0.710192")

    slots = 2 * STEPS
    pairs = comb(slots, 2)
    cyclic_ratio = Q(pairs**2, CELL)
    tree_ratio = Q(STEPS**4, CELL)
    assert 0 < cyclic_ratio < 1
    assert 0 < tree_ratio < 1

    catalan = comb(slots, STEPS) // (STEPS + 1)
    # Bernoulli's inequality bounds N^q/(N)_q uniformly over q ≤ 100.
    tuple_loss = 1 / (1 - Q(pairs, MIN_N))
    trace = UPPER * tuple_loss * (
        1 + 2 * cyclic_ratio / (1 - cyclic_ratio)
        + Q(2 * catalan * MAX_N, CELL**26) / (1 - tree_ratio)
    )
    failure_trace = 2 * (1 - BAD / (2 * (Q(1, 10) - BAD)))**STEPS
    assert trace < Q("1.155844")
    assert failure_trace > Q("1.19760")
    late_failure = trace / failure_trace
    assert late_failure < Q(97, 100)
    assert (1 - early_failure) * (1 - late_failure) > Q("0.0101055")
    print(f"Markov failure bound: {float(early_failure):.12f}")
    print(f"Expected trace bound: {float(trace):.12f}")
    print(f"Trace on failure: {float(failure_trace):.12f}")
    print(f"Joint success bound: {float((1-early_failure)*(1-late_failure)):.12f}")


if __name__ == "__main__":
    verify()
