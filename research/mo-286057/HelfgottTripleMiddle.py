"""Exact certificates for finite two-triple-partition connectivity."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod

CAP = F(17, 16)


def direct(n, t):
    """Union bound on closed t-sets from a fixed first partition."""
    return CAP * comb(n // 3, t // 3) * prod(
        F((t-a-1)*(t-a-2), (n-a-1)*(n-a-2))
        for a in range(0, min(t, 99), 3)
    )


@lru_cache(maxsize=4)
def rooted_distribution(n, depth=33):
    """Bound the expected number of components of at most s labels."""
    states = {1: F(1)}
    stopped = {}
    for k in range(depth):
        for j in (0, 1, 2):
            next_states = {}
            for b, p in states.items():
                if j == 0 and b == k:
                    stopped[b] = p / (3*b)
                    continue
                if j == 0:
                    next_states[b] = p
                    continue
                growth = F(n-3*b, n-3*k-j)
                for bb, weight in ((b, 1-growth), (b+1, growth)):
                    if weight:
                        next_states[bb] = next_states.get(bb, F(0)) + p*weight
            states = next_states
    for b, p in states.items():
        stopped[b] = stopped.get(b, F(0)) + p/(3*b)
    return {b: CAP*n*p for b,p in stopped.items()}


def rooted(n, s):
    return sum(p for b, p in rooted_distribution(n).items() if 3*b <= s)


@lru_cache(None)
def collision_numerators(h):
    """Bounds for successful two-collision and arbitrary three-collision cores."""
    no_gap = 0
    with_gap = 0
    pairs = 0
    successful_pairs = 0
    triples = 0
    for j in range(2*h-2):
        first = 2*j - 3*(j//2)
        second = max(0, first-1)
        second_after_gap = max(0, 2*j-1-3*max(0, (j-1)//2))
        third = max(0, 2*j-2-3*max(0, (j-2)//2))
        request_pairs = no_gap*second + with_gap*second_after_gap
        triples += pairs*third
        pairs += request_pairs
        triples += pairs*third
        # For a closed core with exactly two collisions, the second
        # cannot be an off-path draw following a fresh requested label.
        same_query = first*second
        pairs += request_pairs + same_query
        successful_pairs += request_pairs + same_query
        no_gap += first
        with_gap += first
    return successful_pairs, triples


@lru_cache(None)
def trace_terms(d):
    terms = []
    for h in range(2, d+1):
        intervals = d-h+1
        partners = 2**(h-2)
        periods = sum((h-1) % j == 0 for j in range(1, (h-1)//2+1))
        pairs, triples = collision_numerators(h)
        terms.append((3*h-4, intervals*(partners+periods),
                      intervals*partners*pairs, intervals*partners*triples))
    return terms


def trace(n, d):
    return (n + CAP*sum(
        a*F(n, n-offset) + b*F(n, (n-offset)**2)
        + c*F(n, (n-offset)**3) for offset, a, b, c in trace_terms(d)
    )) / 2**d


def simple_score(u, v, s, d, exception):
    """Interval bound for a uniform mixture of all words through length d."""
    m = (d+1)//2
    pool = u-3*m+1
    pair_pool = u-6*m+1
    rank_factor = prod(
        (1+F(2*j-3*(j//2), pool))**2 for j in range(d)
    )
    words = 1 + sum(2**(k+1) for k in range(1, d+1))
    loss = sum(2**(k+1)*sum(
        int(j % 2 == 0)+(j//2 if j < k else 0) for j in range(1, k+1)
    ) for k in range(1, d+1))
    return CAP*(F(u, pair_pool) + v*rank_factor/words
                + F(2*u*loss, pool*(s+3)*words)) + 2*exception


SIMPLE_INTERVALS = (
    (342, 3600, 144, 12),
    (3601, 39706, 180, 15),
    (39707, 126902, 189, 18),
    (126903, 134999, 192, 18),
)

TRACE_INTERVALS = (
    (135000, 400000, 20),
    (400000, 20000000, 25),
)


def report(u, v, estimate):
    rounded = (estimate * 10**9).__ceil__()
    print(f"{u:>9}–{v:<9} {rounded // 10**9}.{rounded % 10**9:09d}")


if __name__ == '__main__':
    small = max(rooted(n, 3*(n//6)) for n in range(288, 340, 3))
    assert small < 1
    report(288, 339, small)
    assert SIMPLE_INTERVALS[0][0] == 342
    previous = 341
    for u, v, s, d in SIMPLE_INTERVALS:
        assert u == previous + 1
        assert 6*((d+1)//2) <= 100
        score = simple_score(u, v, s, d, rooted(u, s)*F(v,u))
        assert score < 2
        report(u, v, score)
        previous = v
    for u, v, d in TRACE_INTERVALS:
        assert u <= previous + 1
        assert 4*(d//2) <= 100
        score = max(trace(u, d), trace(v, d))
        assert score < 2
        report(u, v, score)
        previous = v
    assert previous == 20_000_000
