"""Check finite-mean attachment and the strict-giant floors with rational arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import factorial, isqrt, prod

U = Q(17, 16)
GRID = 10**10


@lru_cache(None)
def excess(d):
    r = 100 // d
    assert r >= 1
    low, high = GRID, 2*GRID
    while high-low > 1:
        mid = (low+high)//2
        if Q(mid, GRID)**r >= U:
            high = mid
        else:
            low = mid
    return Q(high, GRID)-1


def sqrt_up(x):
    return Q(isqrt(x.numerator*GRID**2//x.denominator)+1, GRID)


def atom_at_zero(lam, turns, width, k):
    degree = 2*len(turns)
    vals = [prod(Q((x-t)*(x-t-1), t*(t+1)) for t in turns)
            for x in range(degree+1)]
    upper = vals[0]
    assert upper == 1 and all(v >= 0 for v in vals)
    for j in range(1, degree+1):
        vals = [v-u for u,v in zip(vals, vals[1:])]
        term = vals[0]*lam**j/factorial(j)
        a = excess(width*j)
        upper += term*(1+k*a if term >= 0 else 1-a*a)
    return min(upper, 1)


def giant_floor(p, lam, certificates, two_sided, initial_shore=0):
    k = Q(1,16) if two_sided else Q(1)
    q = [1-x for x in p]
    miss = (1+k/16)*q[initial_shore]**51*q[1-initial_shore]**50
    outside = miss
    for s in (0,1):
        if p[s] == 0:
            continue
        delta = atom_at_zero(lam, certificates[s], 2-s, k)
        theta = Q(1)
        best = delta
        for i in range(101):
            if 0 < i <= 50:
                theta *= q[(s+i)%2]
                variance = k*excess(2*i)+2*excess(i)**2
                best = min(best, theta*delta+min(theta,1-theta)*sqrt_up(delta*variance))
            if (initial_shore+i)%2 == s:
                outside += p[s]*best
    return 1-10*outside


def check_factorials():
    n = 7
    successor = (1, 0, 3, 2, 5, 6, 4)
    source, target = {0,1}, {2,3,4}
    tests = (1,2)
    sums = dict.fromkeys(tests, 0)
    for permutation in permutations(range(n)):
        hits = sum(permutation[successor[i]] in target
                   for i in range(n) if permutation[i] in source)
        for j in tests:
            sums[j] += prod(hits-i for i in range(j))
    for j in tests:
        disjoint = sum(len(set(edges) | {successor[i] for i in edges}) == 2*j
                       for edges in permutations(range(n),j))
        multiplicity = prod((len(source)-i)*(len(target)-i) for i in range(j))
        assert sums[j] == disjoint*multiplicity*factorial(n-2*j)


if __name__ == "__main__":
    check_factorials()
    for marks, lam, two, nodes, threshold in [
        ((".05",".05"), 3, True, [(1,4,8),(1,4,8)], ".0058"),
        ((".05",".05"), 5, True, [(3,6,11),(3,6,11)], ".58"),
        ((".03",".03"), 5, True, [(3,6,11),(3,6,11)], ".16"),
        ((".025",".025"), 7, True, [(4,8,14),(4,8,14)], ".024"),
        ((".05",".05"), 5, False, [(4,8,13),(3,7,12)], ".092"),
        ((".03",".03"), 12, False, [(10,18),(10,17)], ".024"),
        (("0",".06"), 5, True, [(),(3,6,11)], ".19"),
        (("0",".06"), 10, False, [(),(8,15)], ".037"),
    ]:
        p = tuple(map(Q, marks))
        ans = max(giant_floor(p, lam, nodes, two, shore) for shore in (0,1))
        assert ans > Q(threshold), (marks,lam,float(ans))
        print(f"{marks}  mean {lam}  two-sided {two}: {float(ans):.8%}")
