"""Exact rational bounds for the mixed-length old-to-old trace."""
from fractions import Fraction as Q

from HelfgottAnchoredWindowAudit import CAP, higher, loss
from HelfgottDeepShortNeighborhood import P, local_bounds

S = 102
LENGTHS = range(0, 51, 2)
SCALES = {0: S, **{length: S**2 * (S - 1)**(length//2 - 1)
                   for length in LENGTHS if length}}
TOTAL = sum(SCALES.values())
WEIGHTS = {length: Q(scale, TOTAL) for length, scale in SCALES.items()}


def tail(length):
    if not length:
        return Q(1)
    return Q(1, S * (S - 1)**((length - 1)//2))


def paired_tails(length):
    return sum(tail(a) * tail(length - a) for a in range(length + 1))


def repeated():
    total = Q(0)
    for left in LENGTHS:
        for right in LENGTHS:
            for tails in range(min(left, right)):
                core = left + right - 2*tails
                for lap in range(2, core//2 + 1, 2):
                    if core % lap == 0:
                        total += (WEIGHTS[left] * WEIGHTS[right] *
                                  paired_tails(tails) / (S - 1)**((core - lap)//2))
    return total


def nested():
    total = Q(0)
    for short in LENGTHS:
        for long in range(short + 2, 51, 2):
            gap = long - short
            for stem in range(gap//2):
                core = gap - 2*stem
                for lap in range(2, core + 1, 2):
                    if core % lap == 0:
                        total += (2 * WEIGHTS[short] * WEIGHTS[long] *
                                  paired_tails(short) / (S - 1)**((core - lap)//2))
    return total


def boundary(scale, correction):
    lower_order = 10**50
    replay, baseline, disconnected = local_bounds(lower_order, 33_000, 8)
    trace = CAP * loss(lower_order) * (1 + correction + higher(lower_order))
    limit = scale * (disconnected - replay * (disconnected - baseline) - trace)
    return (limit.numerator - 1)//limit.denominator


def main():
    repeat, nest = repeated(), nested()
    assert 0 < repeat < Q(27, 10**49)
    assert 0 < nest < Q(45, 10**48)
    assert repeat + nest < Q(5, 10**47)
    assert Q(101, 100) - Q(1, 10**48) < Q(TOTAL, P) < Q(101, 100)
    last = boundary(TOTAL, repeat + nest)
    assert last >= 12508 * 10**48
    print(f"Route count multiplier {float(Q(TOTAL, P)):.12g}")
    print(f"Repeated correction {float(repeat):.12g}")
    print(f"Nested correction {float(nest):.12g}")
    print(f"Last certified integer {last}")


if __name__ == "__main__":
    main()
