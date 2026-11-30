"""Independent finite checks for the cubic and two-shore trace calculations."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product


def pairings(ports):
    if not ports:
        yield {}
        return
    start, *rest = ports
    for end in rest:
        for matching in pairings([p for p in rest if p != end]):
            yield {**matching, start: end, end: start}


def walks(matching, root, length):
    def visit(vertex, arrival, path):
        if len(path) == length:
            yield vertex, path
            return
        for port in range(3 * vertex, 3 * vertex + 3):
            if port != arrival:
                other = matching[port]
                yield from visit(other // 3, other, path + ((port, other),))
    yield from visit(root, None, ())


def classify(first, second):
    edges = {tuple(sorted(edge)) for edge in first + second}
    rank = len(edges) - len({p // 3 for edge in edges for p in edge}) + 1
    if first == second or rank >= 2:
        return ('diagonal' if first == second else 'higher',)
    assert rank == 1
    a = 0
    while a < min(len(first), len(second)) and first[a] == second[a]:
        a += 1
    b = 0
    while a + b < min(len(first), len(second)) and first[-1-b] == second[-1-b]:
        b += 1
    left = first[a:len(first)-b]
    right = second[a:len(second)-b]
    core = left + tuple((q, p) for p, q in reversed(right))
    h = len(core)
    p = next(k for k in range(1, h + 1) if h % k == 0 and core == core[:k] * (h // k))
    assert len({edge[0] // 3 for edge in core[:p]}) == p
    assert all(core[j][1] != core[(j+1) % h][0] for j in range(h))
    if not left or not right:
        assert h == 1
        return ('insertion', a, b, p)
    if h == p:
        assert core[0][0] // 3 != core[len(left)][0] // 3
        tail_vertices = [{p // 3 for edge in tail for p in edge}
                         for tail in (first[:a], first[len(first)-b:])]
        assert not tail_vertices[0] & tail_vertices[1]
    return ('single' if h == p else 'repeat', a, b, p)


def cubic():
    cases = Counter()
    for matching in pairings(list(range(6))):
        for n, m in product(range(1, 6), repeat=2):
            if abs(n-m) > 1:
                continue
            for root in range(2):
                by_end = defaultdict(list)
                for end, path in walks(matching, root, m):
                    by_end[end].append(path)
                for end, first in walks(matching, root, n):
                    for second in by_end[end]:
                        kind = classify(first, second)
                        cases[kind[0]] += 1
                        if kind[0] == 'repeat':
                            _, a, b, p = kind
                            if (n-a-b) % p == 0:
                                cases['coincident repeat'] += 1
    assert all(cases[k] for k in ('single', 'repeat', 'coincident repeat', 'insertion', 'higher'))
    return cases


@lru_cache(None)
def endpoint(m, a, b, budget, on_opposite):
    """Mass for one marked endpoint. A/B exclude the active departure."""
    if budget == 0:
        return F(0)
    hit = F(1, m) if on_opposite else F(0)
    if budget < 2 or m < 2:
        return hit
    first_miss = F(m-b, m)
    if not on_opposite:
        hit += first_miss / (m-1)
    if m > 2 and m-1 >= a:
        hit += first_miss * F(m-1-a, m-1) * endpoint(m-2, a, b, budget-2, on_opposite)
    return hit


def brute_endpoint(n, a, b, budget):
    """Enumerate raw bijections for feasible source pairs/triples on each shore."""
    left_branch = set(range(1, a+1))
    right_branch = set(range(b))
    left_pairs = {i: (i+1 if (i-a-1) % 2 == 0 else i-1) for i in range(a+1, n)}
    right_pairs = {i: (i+1 if (i-b) % 2 == 0 else i-1) for i in range(b, n)}
    hits = Counter()
    for perm in permutations(range(n)):
        inverse = {q: p for p, q in enumerate(perm)}
        port, shore = 0, 0
        for _ in range(budget):
            reply = perm[port] if shore == 0 else inverse[port]
            shore ^= 1
            if reply in (right_branch if shore else left_branch):
                hits[shore, reply] += 1
                break
            port = (right_pairs if shore else left_pairs)[reply]
    from math import factorial
    return F(hits[0, 1], factorial(n)), F(hits[1, 0], factorial(n))


def endpoints():
    cases = 0
    for n, a, b in ((5, 2, 3), (6, 5, 0), (6, 5, 6), (7, 2, 3)):
        for budget in range(1, n+1):
            same, other = brute_endpoint(n, a, b, budget)
            assert same == endpoint(n, a, b, budget, False)
            assert other == (endpoint(n, a, b, budget, True) if b else 0)
            cases += 1
    for n in range(3, 19):
        for a, b in product(range(n), range(n+1)):
            if not a+b or (n-1-a) % 2 or (n-b) % 2:
                continue
            for budget in range(1, n+1):
                same = endpoint(n, a, b, budget, False) if a else F(0)
                cross = endpoint(n, a, b, budget, True) if b else F(0)
                mass = a*same + b*cross
                assert 0 <= mass <= 1
                # Frozen comparison with initial counts, no previously used branches.
                delta = F(1, max(1, n-budget-1))
                base = a+b-F(a*b, n)
                eta = F(a*b, max(1, n-budget-1))-F(a*b, n)
                if budget < n and base > eta:
                    if b:
                        assert cross <= 1/(base-eta)
                    if a:
                        assert same <= (1-F(b, n)+delta)/(base-eta)
                cases += 1
    return cases


def parity():
    # Exact normalized frozen kernel on two shores.
    for n in range(1, 17):
        for a, b in product(range(1, n+1), repeat=2):
            den = a+b-F(a*b, n)
            aa, ab = a*(1-F(b, n))/den, b/den
            ba, bb = a/den, b*(1-F(a, n))/den
            assert aa+ab == ba+bb == 1
            lam = aa+bb-1
            assert lam == -F(a*b, n)/den
            for k in range(1, 9):
                correction = (lam**(2*k) + 2*lam**(2*k+1) + lam**(2*k+2))/4
                assert correction == lam**(2*k)*(1+lam)**2/4
                assert 0 <= correction <= F(1, 4*(k+1)**2)


if __name__ == '__main__':
    print('Cubic ordered path pairs:', dict(cubic()))
    print('Endpoint, budget and frozen-law checks:', endpoints())
    parity()
    print('Frozen two-type parity identity and bound passed.')
