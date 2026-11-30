"""Exact marked-cycle sieve for a strict giant with odd components."""

from fractions import Fraction
from functools import cache

from HelfgottNewFiniteGeneralWindow import (
    DELTA, bonferroni, component_sets, minimal_sets, witness_moment,
)


@cache
def joint(n, q, w, sizes, upper):
    """Bound the mean count of component sets with a disjoint pure cycle."""
    assert tuple(sorted(sizes)) == sizes and sum(sizes) <= 100
    terms = []
    for r in range(1, min(8, (100 - sum(sizes)) // w)+1):
        moment = witness_moment(n, q, w, r)
        terms.append(moment * component_sets(n-r*w, q, sizes) if moment else 0)
    bounds = [bonferroni(terms[:r], upper=upper)
              for r in range(1 if upper else 2, len(terms)+1, 2)]
    if upper:
        return min([(1 + DELTA)*component_sets(n, q, sizes), *bounds])
    return max([Fraction(0), *bounds])


def local_charge(n, q, w, cap):
    d = (n + 9) // 10 - w
    assert 0 < d and n-w <= 201 and cap + w <= 100
    small = tuple(minimal_sets(d))
    singletons = tuple(range(d, cap + 1))
    charge = sum(joint(n, q, w, (s,), True) for s in singletons)
    charge += sum(joint(n, q, w, s, True) for s in small)

    eligible = tuple(s for s in singletons if s != w)
    # Each singleton uses its own prefix of earlier eligible sizes.
    # Their three-term Bonferroni contributions are nonnegative pointwise.
    for s in eligible:
        predecessors = tuple(t for t in eligible if t <= s and s + 2*t <= 100)
        correction = best = Fraction(0)
        for i, t in enumerate(predecessors):
            correction -= joint(n, q, w, (t, s), False)
            correction += sum(joint(n, q, w, (u, t, s), True)
                              for u in predecessors[:i + 1])
            best = min(best, correction)
        charge += best

    # When an eligible singleton is present, it already suffices.
    # Discount each smaller candidate by a three-term absence bound.
    small_credit = Fraction(0)
    for sizes in small:
        credit = best = Fraction(0)
        group = tuple(t for t in eligible if t <= 30)
        for i, t in enumerate(group):
            credit += joint(n, q, w, (*sizes, t), False)
            credit -= sum(joint(n, q, w, (*sizes, u, t), True) for u in group[:i + 1])
            best = max(best, credit)
        small_credit += best
    return charge - small_credit


def check(n=214, q=2, ws=(14,16,18)):
    assert all(w % 2 == 0 and 10*w < n for w in ws)
    assert len(set(ws)) == len(ws)
    cap = 100 - max(ws)
    assert max(ws) <= cap
    assert all(w + v >= (n + 9) // 10 for w in ws for v in ws if w != v)
    total = sum(joint(n, q, w, (), False) - local_charge(n, q, w, cap) for w in ws)
    total -= (1 + DELTA)*sum(component_sets(n, q, (s,)) for s in range(cap + 1,101))
    return total


if __name__ == '__main__':
    for n, q, ws, millionths in (
        (214, 2, (14, 16, 18), 9895),
        (217, 3, (16, 18, 20), 7302),
        (218, 4, (18, 20), 1698),
    ):
        lower = check(n, q, ws)
        assert lower >= Fraction(millionths, 10**6) > 0
        print(f"{n=}, {q=}, witnesses={ws}: lower bound {millionths}/1000000")
