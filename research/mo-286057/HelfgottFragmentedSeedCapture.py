"""Exact probability checks for a sparse family of seeds joining through old cells."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod


@cache
def lower_root(value, degree):
    lo, hi = F(0), F(2)
    for _ in range(64):
        mid = (lo + hi) / 2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid
    return lo


@cache
def a(width):
    return lower_root(F(17, 16), 100//width) + F(1, 2**63) - 1


def path_failure(k, kappa):
    h = 2*k
    r = 100//h
    return 1 - lower_root((1-a(h)**2)**r/(1+kappa*a(r*h)), r-1)


def empty_bound(load, kappa, degree=20):
    assert degree % 2 == 0
    terms = [F(1), -load]
    for j in range(2, degree+1):
        moment_factor = 1 + kappa*a(j) if j % 2 == 0 else 1-a(j)**2
        terms.append((-load)**j / factorial(j) * moment_factor)
    return sum(terms)


def rational_overlap_identity(k):
    # A segment of the path starts on the seed shore and ends on that shore.
    # Count by dynamic programming to include all subsets even at length fifty.
    states = {(0, 0, 0, 0, 0): 1}  # previous bit, runs, ends, old doubles, seed interiors touched
    h = 2*k
    for edge in range(h):
        new = {}
        for (prev, runs, ends, doubles, touched), count in states.items():
            for bit in (0, 1):
                key = (bit, runs+int(bit and not prev), ends+bit*int(edge in (0,h-1)),
                       doubles+int(edge%2 == 1 and bit and prev),
                       touched+int(edge%2 == 0 and edge != 0 and (prev or bit)))
                new[key] = new.get(key, 0)+count
        states = new
    assert sum(states.values()) == 2**h
    assert sum(freq for (_, c, e, od, si), freq in states.items() if e>c)==1
    assert all(od-si == e-c for _, c, e, od, si in states)


if __name__ == "__main__":
    for k in (1, 6, 25):
        rational_overlap_identity(k)
    for load,k,kappa,floor in [
        (F(231,100),1,F(1,16),F(98,100000)),
        (F(232,100),1,F(1,16),F(107,10000)),
        (F(5,2),25,F(1,16),F(287,10000)),
        (F(3),25,F(1,16),F(3168,10000)),
        (F(5,2),1,F(1),F(556,10000)),
        (F(3),6,F(1),F(567,10000)),
    ]:
        p = 1-10*(empty_bound(load,kappa)+load*path_failure(k,kappa))
        assert p > floor, (load,k,kappa,float(p))
        print(f"Load {load}, k={k}, kappa={kappa}: success > {float(floor):.5f}")
    for load,floor in [(65,F(89,10000)),(100,F(892,10000)),(200,F(1773,10000))]:
        x = (1-floor)/10
        delta = path_failure(25,F(1))
        v = F(1,load)+a(2)
        assert x > delta and (x-delta)**2 > v*x*(1-x)
    # Bonferroni through degree 50, with concentration through width 100.
    load = F(2302585093,10**9)
    assert sum((-load)**j/factorial(j) for j in range(51)) < F(1,10)
    print("Upper-only covariance bounds and the one-exact probability limit passed.")
