"""Exact rational checks for the reported clean-schedule endpoints."""

from fractions import Fraction as Q
from math import comb

from HelfgottAnchoredWindowAudit import CAP, N0, four, higher, loss, scale

S = 102
P = scale(S)
M = 33_000
A = 10**19
Q_STAR = Q(1, 1 + S * (S - 1))
START = 10**100
TARGETS = {
    3: 12 * 10**51,
    4: 122 * 10**1353,
    5: 708 * 10**35230,
    6: 112 * 10**916053,
}


def tail_bound(length):
    if length == 0:
        return Q(202, 203)
    factor = Q(1, 2) if length % 2 else Q(201, 202)
    return factor / (S * (S - 1)**((length - 1) // 2))


def cyclic_bound():
    total = Q(0)
    for prefix in range(50):
        for suffix in range(50 - prefix):
            core = 100 - 2 * (prefix + suffix)
            for lap in range(2, core + 1, 2):
                if core % lap == 0:
                    total += tail_bound(prefix) * tail_bound(suffix) / (
                        (S - 1)**((core - lap) // 2)
                    )
    return total


def score(q):
    return ((1 - 26 * q) / (1 - q))**2


def main():
    addresses = (S - 1) * M
    bad_numerator = CAP * 8 * (M + 8 * 203) * (addresses + comb(addresses, 2))
    assert CAP * Q(100 * 303 * N0, N0 - 99) < M
    assert bad_numerator <= A * Q(N0 - 7, N0)

    cyclic = cyclic_bound()
    assert Q(101985319757, 10**11) < cyclic < Q(101985319759, 10**11)

    def distinct(n):
        return CAP * loss(n) * (cyclic + higher(n))

    def slack(n, m):
        return (1 - Q(A, n)) * (score(Q(M, n)) + score(Q_STAR)) - (
            Q(m, P) + distinct(n)
        )

    split = 10**30
    for left, right in ((N0, split), (split, TARGETS[3])):
        gap = slack(left, right)
        assert gap > 0
        print(f"Three images on [{left}, {right}], margin >= {float(gap):.9g}")
    boundary = 12041978037642310595766906798611707125272288399277920
    assert slack(N0, N0) > 0
    assert slack(boundary, boundary) > 0 >= slack(boundary + 1, boundary + 1)

    anchored, _ = four(False)
    assert START <= TARGETS[4] <= anchored < 123 * 10**1353

    t = P // 2
    overhead = distinct(START) / (1 - Q(A, START)) + 26 * M * Q_STAR
    density = (1 + Q(1, t - 1)) * (Q(1, P) + overhead / START)
    density += overhead / ((1 - Q(t - 1, P)) * (S - 1) * START)
    seed = P - 10**7
    assert density <= Q(1, seed)

    cap, multiplier, allowance = 1000, Q(43, 40), Q(17, 20)
    a, b, weight_factor = Q(107, 100), Q(1063, 1000), Q(102, 101)
    assert seed > 669955523203566169623898
    assert multiplier * (cap - weight_factor * a) >= weight_factor * b * cap
    assert multiplier * cap**25 <= N0**25
    assert cap**26 <= allowance * N0**25
    assert a + b * allowance < 2

    for j in (1, 2, 3):
        exponent = 26**j
        repeat = (exponent - 26) // 25
        numerator = allowance.numerator * seed**exponent * multiplier.denominator**repeat
        denominator = allowance.denominator * multiplier.numerator**repeat
        if j == 1:
            assert 118 * 10**1353 * denominator <= numerator < 119 * 10**1353 * denominator
        else:
            assert START <= TARGETS[3 + j]
            assert TARGETS[3 + j] * denominator <= numerator
    print("Exact endpoint comparisons passed for four, five, and six images.")


if __name__ == "__main__":
    main()
