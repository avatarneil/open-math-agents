"""Exact checks conditional on the short-mass and local cleanliness bounds."""

from fractions import Fraction
from math import log10

from HelfgottAnchoredWindowAudit import (
    CAP, N0, higher, loss, scale, unicyclic,
)

from HelfgottFourFullAudit import M as WORD_COUNT

S = 102
P = scale(S)
M = 33_000
A = 10**19
LOCAL_RATIO = Fraction(1, 1 + S * (S - 1))


def survival_score(short_fraction, normalize=True):
    survival = 1 - 26 * short_fraction
    if normalize:
        survival /= 1 - short_fraction
    return survival**2


def improved_unicyclic():
    def tail(length):
        if length == 0:
            return Fraction(2 * S - 2, 2 * S - 1)
        junction_mass = (
            Fraction(1, 2) if length % 2 else Fraction(2 * S - 3, 2 * S - 2)
        )
        return junction_mass / (S * (S - 1)**((length - 1)//2))

    total = Fraction(0)
    for lap in range(2, 101, 2):
        for core in range(lap, 101, lap):
            tails = (100 - core)//2
            total += sum(tail(a) * tail(tails - a) for a in range(tails + 1)) / (
                (S - 1)**((core - lap)//2)
            )
    return total


IMPROVED_U = improved_unicyclic()


def margin(n, improved):
    bad = Fraction(A, n)
    if improved:
        failure_score = survival_score(LOCAL_RATIO) + survival_score(Fraction(M, n))
        cyclic = IMPROVED_U
    else:
        failure_score = 2 * survival_score(LOCAL_RATIO, normalize=False)
        cyclic = unicyclic(S)
    return failure_score * (1 - bad) - Fraction(n, P) - CAP * loss(n) * (
        cyclic + higher(n)
    )


def last_order(improved):
    lower, upper = N0, 2 * P
    assert margin(lower, improved) > 0 > margin(upper, improved)
    while upper - lower > 1:
        middle = (lower + upper)//2
        if margin(middle, improved) > 0:
            lower = middle
        else:
            upper = middle
    return lower


def recurrence_start():
    lower = 10**100
    cutoff = P//2
    clean_probability = 1 - Fraction(A, lower)
    distinct = CAP * loss(lower) * (IMPROVED_U + higher(lower)) / clean_probability
    deficit = 26 * M * LOCAL_RATIO
    count_density = Fraction(1, P) + (distinct + deficit)/lower
    small_count = (distinct + deficit) / (1 - Fraction(cutoff - 1, P))
    weight_density = (1 + Fraction(1, cutoff - 1)) * count_density
    weight_density += small_count / ((S - 1) * lower)
    startup_scale = P - 10**7
    assert weight_density <= Fraction(1, startup_scale)
    return startup_scale


def main():
    target = 118 * 10**50
    baseline, improved = (last_order(option) for option in (False, True))
    assert baseline < target <= improved
    assert margin(baseline, False) > 0 >= margin(baseline + 1, False)
    assert margin(improved, True) > 0 >= margin(improved + 1, True)
    print(f"Original local certificate ends at {baseline}")
    print(f"Sharpened local certificate ends at {improved}")
    print(f"Sharpened target margin: {float(margin(target, True)):.12g}")
    print(f"Sharpened unicyclic bound before transfer: {float(IMPROVED_U):.12g}")

    startup_scale = recurrence_start()
    # This fits within the density domain of the existing conditional estimate.
    assert startup_scale > WORD_COUNT
    h = 1000
    d = Fraction(43, 40)
    weight_factor = Fraction(S, S - 1)
    a, b = Fraction("1.07"), Fraction("1.063")
    assert d * (h - a * weight_factor) >= b * weight_factor * h
    assert d * h**25 <= N0**25
    final_allowance = Fraction(17, 20)
    assert Fraction(h**26, N0**25) <= final_allowance
    for j in (1, 2, 3):
        power = 26**j
        exponent = (power - 26)//25
        exact_threshold = final_allowance * startup_scale**power / d**exponent
        upper = exact_threshold.numerator // exact_threshold.denominator
        assert upper >= 10**100
        print(f"{3 + j} images: log10 of the threshold is {log10(upper):.10f}")


if __name__ == "__main__":
    main()
