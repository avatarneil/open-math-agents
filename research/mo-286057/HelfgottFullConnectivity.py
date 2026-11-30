"""Exact finite checks for the alternating exploration and its connectivity bound."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial


def cycles(groups):
    successor = [None] * sum(map(len, groups))
    for group in groups:
        assert len(group) >= 2
        for u, v in zip(group, group[1:] + group[:1]):
            successor[u] = v
    return tuple(successor)


def explore(old, source, image, inverse, seed, start, rounds):
    pinned = []
    domains, targets = set(), set()
    current = start
    for i in range(rounds):
        assert current not in targets and current not in seed
        x = inverse[current]
        pinned.append((x, current))
        domains.add(x)
        targets.add(current)
        other = source[x]
        if other in domains:
            return "collision", i, tuple(pinned)
        y = image[other]
        pinned.append((other, y))
        domains.add(other)
        targets.add(y)
        if y in seed:
            return "hit", i, tuple(pinned)
        current = old[y]
        if current in targets:
            return "collision", i, tuple(pinned)
    return "exhausted", rounds, tuple(pinned)


def component(old, source, image, seed):
    vertices = set(seed)
    stack = list(vertices)
    blue = dict((image[x], image[y]) for x, y in enumerate(source))
    while stack:
        v = stack.pop()
        for u in (old[v], blue[v]):
            if u not in vertices:
                vertices.add(u)
                stack.append(u)
    return vertices


def check_transcripts(old_groups, new_groups, h):
    old, source = cycles(old_groups), cycles(new_groups)
    n = len(old)
    seed = set(old_groups[0])
    start = next(v for v in range(n) if v not in seed)
    law = Counter()
    failure = 0
    for pi in permutations(range(n)):
        inverse = [0] * n
        for x, y in enumerate(pi):
            inverse[y] = x
        outcome = explore(old, source, pi, inverse, seed, start, h)
        law[outcome] += 1
        outside = start not in component(old, source, pi, seed)
        assert not outside or outcome[0] != "hit"
        failure += outside
    for (_, _, pins), count in law.items():
        assert len(set(x for x, _ in pins)) == len(pins)
        assert len(set(y for _, y in pins)) == len(pins)
        assert count == factorial(n - len(pins))
    totals = Counter()
    for (kind, i, _), count in law.items():
        totals[kind, i] += Fraction(count, factorial(n))
    q = Fraction(n - len(seed), n)
    assert totals["exhausted", h] <= q**h
    for i in range(h):
        loss = Fraction(2*i, n-2*i) + Fraction(2*i+1, n-2*i-1)
        assert totals["collision", i] <= q**i * loss
    assert Fraction(failure, factorial(n)) <= sum(
        count for (kind, _), count in totals.items() if kind != "hit"
    )
    return len(law)


def check_rounding():
    c, q = Fraction(17, 16), Fraction(1, 10)
    error = c * 2*q*(1+3*q)/(1-q)**2
    assert error == Fraction(221, 648)
    assert c / (1-error) < 2
    assert 1-c*10**50*q**51-error > Fraction(55, 100)
    for n in range(2, 200):
        h = n//4
        for m in range(2, n//10+1):
            q0 = Fraction(m, n)
            assert 1 - c*n*q0**(h+1) - error > Fraction(55, 100)
    for n in (200, 2000, 10**50, 5*10**50, 10**100, 10**1000):
        m = n//10
        steps = 0
        # Every supported descent below is bounded entirely in integer arithmetic.
        while m:
            m_next = (2*m**51)//n**50
            assert m_next < m
            m = m_next
            steps += 1
        assert steps <= 2


if __name__ == "__main__":
    cases = [
        ([(0, 1, 2), (3, 4, 5)], [(0, 1), (2, 3), (4, 5)], 2),
        ([(0, 1, 2, 3), (4, 5)], [(0, 1, 2), (3, 4, 5)], 2),
        ([(0, 1, 2, 3, 4), (5, 6)], [(0, 1), (2, 3), (4, 5, 6)], 3),
        ([(0, 1, 2, 3), (4, 5), (6, 7)], [(0, 1, 2), (3, 4), (5, 6, 7)], 3),
        ([(0, 1, 2, 3, 4, 5), (6, 7)], [(0, 1), (2, 3), (4, 5), (6, 7)], 3),
    ]
    leaves = sum(check_transcripts(*case) for case in cases)
    check_rounding()
    print(f"Passed {len(cases)} graph pairs, {leaves} terminal cylinders and exact bounds.")
