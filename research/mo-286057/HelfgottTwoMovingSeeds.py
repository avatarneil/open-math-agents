"""Exact checks for the finite density guarantees and cycle-count formulas."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, perm


def finite_bounds():
    n = 10**6
    upper = Q(17, 16)
    lower = 1 - (upper - 1)**2

    def cycle_bound(rho, k):
        return ((1 - rho)**(2*k + 1) + Q(k, n)) / (1 - Q(2*k, n))**(2*k)

    rho = Q(238, 10000)
    assert 10*rho*(lower/10 - upper*cycle_bound(rho, 49)) > Q(17, 100000)

    root_upper = Q(100061, 100000)
    assert root_upper**100 >= upper
    rho = Q(24, 1000)
    overlap = (1 - Q(99, n)/rho)*(1 - root_upper*(1-rho))/rho
    assert 10*rho*(overlap/10 - upper*cycle_bound(rho, 49)) > Q(5, 100000)

    rho = Q(227, 10000)
    assert 1 - 10*cycle_bound(rho, 50) - 1/(n*rho**2) > Q(4, 1000)


def finite_counts():
    n, s = 8, 2
    m = (n - s)//2
    red_pairs = [(i, i+1) for i in range(s, n, 2)]
    traces = {}
    for k in (1, 2):
        for length in (k, k+1):
            traces[length] = [
                tuple(pair[::direction] for pair, direction in zip(pairs, directions))
                for pairs in permutations(red_pairs, length)
                for directions in product((1, -1), repeat=length)
            ]

    totals = {k: [0, 0] for k in (1, 2)}
    for p in permutations(range(n)):
        blue = {}
        for a, b in red_pairs:
            blue[p[a]] = p[b]
            blue[p[b]] = p[a]
        x = len(set(p[:s]) & set(range(s)))
        for k in totals:
            long = sum(
                all(blue.get(a[1]) == b[0] for a, b in zip(path, path[1:]))
                for path in traces[k+1]
            )
            short = sum(
                all(blue.get(a[1]) == b[0] for a, b in zip(cycle, cycle[1:] + cycle[:1]))
                for j in range(1, k+1) for cycle in traces[j]
            )
            totals[k][0] += long + short
            totals[k][1] += x*(long + short)

    def count(k, denominator):
        long = Q(2**(2*k+1)*perm(m, k+1)*perm(m, k), perm(denominator, 2*k))
        short = sum(Q(2**(2*j)*perm(m, j)**2, perm(denominator, 2*j)) for j in range(1, k+1))
        return long + short

    for k, (ordinary, pinned) in totals.items():
        assert Q(ordinary, factorial(n)) == count(k, n)
        assert Q(pinned, factorial(n)) == Q(s*s, n)*count(k, n-1)


if __name__ == "__main__":
    finite_bounds()
    finite_counts()
    print("Finite thresholds and exhaustive N=8 count checks passed.")
