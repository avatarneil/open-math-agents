"""Exact relative-law sieve for pairs and triples beyond order 205."""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial

from HelfgottTwoImageOddWindow import block_selections, connected, cut_failure

DELTA = Fraction(1, 256)
BUDGET = 100


@cache
def witness_moment(n, q, w, r):
    """Uniform mean of the number of unordered r-sets of pure pair cycles."""
    p = (n - 3*q) // 2
    j = w // 2
    if r*j > p:
        return Fraction(0)
    result = Fraction(connected(j, 0, j, 0)**r, factorial(r))
    for i in range(r):
        result *= Fraction(comb(p-i*j, j)**2, comb(n-i*w, w)*factorial(w))
    return result


def component_sets(n, q, sizes):
    """Uniform mean of the number of unordered component sets of given sizes."""
    p = (n - 3*q) // 2
    return _residual(p, q, p, q, sizes)


@cache
def _residual(p, q, other_p, other_q, sizes):
    if not sizes:
        return Fraction(1)
    s, *rest = sizes
    n = 2*p + 3*q
    if s > n:
        return Fraction(0)
    value = Fraction(0)
    for a, b, count in block_selections(p, q, s):
        for c, d, other in block_selections(other_p, other_q, s):
            value += count * other * connected(a, b, c, d) * _residual(
                p-a, q-b, other_p-c, other_q-d, tuple(rest))
    return value / (comb(n, s)*factorial(s)*sizes.count(s))


def bonferroni(moments, *, upper):
    total = Fraction(0)
    for r, moment in enumerate(moments, 1):
        sign = 1 if r % 2 else -1
        error = DELTA * sign * (1 if upper else -1)
        total += sign * (1 + error) * moment
    return total


def marked_linear(n, q, w):
    assert w % 2 == 0 and n-w <= 201 and 10*w < n
    moments = [witness_moment(n, q, w, r) for r in range(1, min(8, 2*(BUDGET//(2*w)))+1)]
    lower = bonferroni(moments, upper=False)
    charge = 0
    for s in range(2, 101):
        if s == w:
            bound = (1 + DELTA) * component_sets(n, q, (s,)) - lower
        else:
            bound = marked_count(n, q, w, (s,))
        charge += min(Fraction(1), Fraction(10*s, n-10*w)) * bound
    return lower - charge


def marked_count(n, q, w, sizes):
    """Upper bound restricted to outcomes with a witness disjoint from the set."""
    upper = (1 + DELTA) * component_sets(n, q, sizes)
    terms = []
    for r in range(1, min(7, (BUDGET-sum(sizes))//w)+1):
        moment = witness_moment(n, q, w, r)
        terms.append(moment * component_sets(n-r*w, q, sizes) if moment else 0)
        if r % 2:
            upper = min(upper, bonferroni(terms, upper=True))
    return upper


def minimal_sets(threshold, prefix=()):
    size = sum(prefix)
    if size >= threshold:
        if size-prefix[0] < threshold:
            yield prefix
        return
    for s in range(prefix[-1] if prefix else 2, threshold):
        yield from minimal_sets(threshold, (*prefix, s))


def marked_subsets(n, q, w):
    """Charge minimal threshold-crossing sets of residual small components."""
    assert w % 2 == 0 and n-w <= 201 and 10*w < n
    moments = [witness_moment(n, q, w, r) for r in range(1, min(8, 2*(BUDGET//(2*w)))+1)]
    lower = bonferroni(moments, upper=False)
    threshold = (n+9)//10 - w
    candidates = [(s,) for s in range(threshold, 101)]
    candidates.extend(minimal_sets(threshold))
    assert all(sum(sizes) <= BUDGET for sizes in candidates)
    charge = sum(marked_count(n, q, w, sizes) for sizes in candidates)
    return lower - charge


def overlap_credit(n, q, w, sizes):
    """Lower bound on overcount from two or more large residual components."""
    def joint(selected, *, upper):
        terms = []
        for r in range(1, min(8, (BUDGET-sum(selected))//w)+1):
            moment = witness_moment(n, q, w, r)
            terms.append(moment * component_sets(n-r*w, q, selected) if moment else 0)
        bounds = [bonferroni(terms[:r], upper=upper)
                  for r in range(1 if upper else 2, len(terms)+1, 2)]
        if upper:
            return min((1 + DELTA)*component_sets(n, q, selected), *bounds) if bounds else (
                (1 + DELTA)*component_sets(n, q, selected))
        return max([Fraction(0), *bounds])

    assert w not in sizes and min(sizes) + w >= (n+9)//10
    assert 3*max(sizes) <= BUDGET
    return (sum(joint(selected, upper=False)
                for selected in combinations_with_replacement(sizes, 2)) -
            sum(joint(selected, upper=True)
                for selected in combinations_with_replacement(sizes, 3)))


def main():
    missing_by_order = {
        211: [1], 213: [1], 214: [2], 215: [1], 216: [2],
        217: [1, 3], 218: [2, 4], 219: [1, 3],
    }
    for n in range(206, 220):
        w = n-200 if n % 2 == 0 else n-201
        rows = {}
        for q in range(n % 2 or 2, n//3 + 1, 2):
            lower = 1 - cut_failure(n, q)
            if lower <= 0:
                lower = marked_linear(n, q, w)
            if lower <= 0:
                lower = max(lower, marked_subsets(n, q, w))
            if lower <= 0:
                sizes = tuple(s for s in range((n+9)//10-w, 31) if s != w)
                lower = max(lower, marked_subsets(n, q, w) + overlap_credit(n, q, w, sizes))
            assert isinstance(lower, Fraction)
            rows[q] = lower
        missing = [q for q, lower in rows.items() if lower <= 0]
        assert missing == missing_by_order.get(n, []), (n, missing)
        worst = min((lower, q) for q, lower in rows.items() if lower > 0)
        print(n, 'missing', missing, 'worst positive', float(worst[0]), 'at q', worst[1])


if __name__ == '__main__':
    main()
