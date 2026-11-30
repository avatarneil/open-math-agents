"""Exact certificates for the unequal width-100 frontier at orders 219 and 220."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from HelfgottMixedFiniteFrontier import CAP, FLOOR, closed_witness, local, residual_limit


def fourth_order_window(n, a, b, floor, cap):
    """Apply fourth-order Bonferroni credits to the first residual component."""
    def moment(w, sizes):
        return local(n, a, b, w, tuple(sorted(sizes)))

    cutoff = 79
    answer = -cap * sum(moment(0, (s,)) for s in range(cutoff + 1, 101))
    widths = range(n - residual_limit(a), (n + 9) // 10)
    assert min(widths) >= 2 and max(widths) <= cutoff
    for w in widths:
        answer += floor * moment(w, ())
        for s in range(2, cutoff + 1):
            # The empty predecessor list charges every size-s component.
            charge = cap * moment(w, (s,))
            credit = best = Q(0)
            budget = 100 - w - s
            assert budget >= 0
            for t in range(2, min(s, budget // 2) + 1):
                credit += floor * moment(w, (t, s))
                credit -= cap * sum(moment(w, (d, t, s)) for d in range(2, t + 1))
                best = max(best, credit)
                if t <= 12 and 4 * t <= budget:
                    third = sum(
                        moment(w, (*sizes, s))
                        for sizes in combinations_with_replacement(range(2, t + 1), 3)
                    )
                    fourth = sum(
                        moment(w, (*sizes, s))
                        for sizes in combinations_with_replacement(range(2, t + 1), 4)
                    )
                    best = max(best, credit + floor * third - cap * fourth)
            answer -= charge - best
    return answer


def main():
    denominator = 10**9
    # Reproduce the archived closed-window positivity with exact relative marginals.
    archived = closed_witness(219, 1, 5, Q(1), Q(1), corrections=16)
    assert archived * denominator // 1 == 13_751_479
    print("Archived (219, 1, 5), one exact: > 13751479/10^9")

    cases = (
        (219, 1, 5, FLOOR, CAP, 4_814_496),
        (220, 0, 4, Q(1), Q(1), 8_312_683),
        (220, 2, 4, Q(1), Q(1), 925_433),
    )
    for n, a, b, floor, cap, numerator in cases:
        lower = fourth_order_window(n, a, b, floor, cap)
        assert 0 < Q(numerator, denominator) < lower < Q(numerator + 1, denominator)
        print(f"New ({n}, {a}, {b}): > {numerator}/10^9", flush=True)
        local.cache_clear()


if __name__ == "__main__":
    main()
