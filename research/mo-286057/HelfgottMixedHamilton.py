"""Verify the enlarged lifted region and mixed exact/upper-cap rates."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, prod

from HelfgottMiddleInteriorAudit import cell, cut, log_bound
from HelfgottMiddleHookBoundaryAudit import decimal_log, entropy


RATIO = Q("2.043380001")
BETA = 1 / RATIO


def lifted_region():
    # One exact input kills the low degrees, so a/m <= 1-beta suffices.
    edge = Q(1, 200)
    total = Q(9, 10)
    boxes = [(edge, 1 - BETA, edge, total / 2, 0)]
    counts = Counter()
    worst = Q(-100)
    goal = Q(1, 1000)
    while boxes:
        a, A, b, B, depth = boxes.pop()
        rectangle = [(a, b), (A, b), (A, B), (a, B)]
        polygon = cut(cut(rectangle, -1, 1, Q(0)), 1, 1, total)
        if not polygon:
            continue
        bound, path = cell(BETA, polygon, goal)
        if bound <= -goal:
            counts[path] += 1
            worst = max(worst, bound)
            continue
        assert depth < 20, (a, A, b, B, bound)
        p, q = (a + A) / 2, (b + B) / 2
        boxes.extend((x, X, y, Y, depth + 1)
                     for x, X in [(a, p), (p, A)]
                     for y, Y in [(b, q), (q, B)])
    assert counts
    print("Interior lifted cells", dict(counts), "certified supremum <=", float(worst))


def entropy_rates():
    # Residual pin density in the band corner, or the column corner.
    for u, label in [(Q(1, 10), "band"), (Q(45, 1000), "column")]:
        t = (BETA - u) / (1 - u)
        h = entropy(decimal_log, t, 1 - t)[0]
        s = t / 2
        exact = log_bound(2) - entropy(decimal_log, 1-s, s/3, s/3, s/3)[0]
        assert exact < 0
        if label == "band":
            weak = log_bound(2, 1 - 2 * BETA) + log_bound(2) - h
        else:
            weak = log_bound(2, 1 - 2 * BETA + u)
        combined = ((1-u)*exact + weak) / 2
        assert combined < -Q(1, 1000)
        print(label, "weak <=", float(weak), "exact <=", float((1-u)*exact),
              "mixed <=", float(combined))


def finite_content_check():
    for n in range(2, 61):
        for b in range(1, n//2+1):
            a = n - b
            value = Q(prod(range(1, 2*b-2, 2)), 2**b * prod(range(a, n)))
            assert value <= Q(n, 2*a*b*comb(n,b))
    print("Two-row content bound verified through 60 matching edges.")


if __name__ == "__main__":
    finite_content_check()
    entropy_rates()
    lifted_region()
