"""Exact certificate for two partitions of minimum cell order three."""

from fractions import Fraction as F
from math import comb, prod

CAP = F(17, 16)


def falling(n, r):
    return prod(range(n-r+1, n+1))


def closed_cut(left, right, t):
    """Bound the probability of a closed t-set throughout [left, right]."""
    assert 3 <= t <= left//2 and left <= right
    budget = min(t, 100)
    scores = [0] * (budget + 1)
    scores[budget] = 1
    for a in range(budget - 1, -1, -1):
        scores[a] = (left-a) * max(
            (falling(t-a-1, min(size, budget-a)-1)
             * scores[min(a+size, budget)]
             for size in (3, 4, 5) if size <= t-a),
            default=0,
        )
    return CAP * comb(right//3, t//3) * F(scores[0], falling(left, budget))


def exp_upper(x):
    assert 0 <= x < 8
    return (1 - x/8) ** -8


def path_floor(left, right, qlow, qhigh, d):
    """Lower bound on the expected squared component-mass sum."""
    assert left <= right and 0 <= qlow <= qhigh <= 1
    m = (d+1)//2
    assert 10*m <= 100
    pool = left - 5*m + 1
    pair_pool = left - 10*m + 4
    if pair_pool <= 0:
        return F(0)
    base = [2*i-3*(i//2) for i in range(d)]
    charge = max(b + 4*((d-i)//2) for i, b in enumerate(base))
    discount = 1 - exp_upper(F(2*charge, pool))/2
    if discount < 0:
        return F(0)
    wide = max(0, qlow - F(5*m, left))
    known = exp_upper(F(2*sum(base), pool)) * (1-discount*wide)**(2*(d//2))
    loss = d//2 + (1 + 2*qhigh*F(left, pool))*sum(i//2 for i in range(1, d))
    a = 1 - loss/pool
    survive = 1 - CAP*(1-a)
    if survive <= 0:
        return F(0)
    trace = CAP*(F(left, pair_pool)*a + right*known/2**(d+1))
    return survive**2/trace


def upper_bad(right, s, exception):
    q = max(F(1, 10), F(s+1, right) if s else F(0))
    assert q <= F(1, 2)
    score = q*q+(1-q)**2
    return score + (1-score)*exception


def main():
    direct_worst = max(
        sum((closed_cut(n, n, t) for t in range(max(3, (n+9)//10), n//2+1)), F(0))
        for n in range(3, 281)
    )
    assert direct_worst < 1
    print("3–280: direct cut upper bound", rounded(direct_worst, up=True))

    bands = ((281, 500, 125), (501, 800, 135), (801, 1200, 143),
             (1201, 1399, 145), (1400, 9999, 0))
    previous = 280
    for start, end, s in bands:
        assert start == previous+1
        left = start
        margin = F(1)
        intervals = 0
        lengths = [10]*20
        while left <= end:
            right = min(end, left + left//50)
            exception = sum((closed_cut(left, right, t) for t in range(3, s+1)), F(0))
            assert exception < 1
            need = upper_bad(right, s, exception)
            for bin_id in range(20):
                qlow, qhigh = F(bin_id, 20), F(bin_id+1, 20)
                for d in sorted(range(4, 21), key=lambda d: abs(d-lengths[bin_id])):
                    got = path_floor(left, right, qlow, qhigh, d)
                    if got > need + F(1, 200):
                        margin = min(margin, got-need)
                        lengths[bin_id] = d
                        break
                else:
                    raise AssertionError((left, right, s, bin_id, float(need)))
            left = right+1
            intervals += 1
        print(f"{start}–{end}: {intervals} integer intervals, cut through {s}, "
              f"margin > {rounded(margin)}")
        previous = end
    assert previous == 9999


def rounded(value, up=False):
    scaled = value*10**6
    integer = scaled.__ceil__() if up else scaled.__floor__()
    return f"{integer//10**6}.{integer%10**6:06d}"


if __name__ == "__main__":
    main()
