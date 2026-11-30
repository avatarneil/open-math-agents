"""Check the joint factorial moments of pure pair cycles and the deletion slack."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import factorial, prod


def falling(n, k):
    return prod(n-i for i in range(k))


def incidence_labels(n, triples):
    sizes = [3]*triples + [2]*((n-3*triples)//2)
    assert sum(sizes) == n
    return [i for i, size in enumerate(sizes) for _ in range(size)]


def profiles(n, left, right):
    """Count cycle profiles under a uniform relative bijection."""
    a, b = incidence_labels(n, left), incidence_labels(n, right)
    left_size = max(a) + 1
    vertex_count = left_size + max(b) + 1
    tally = Counter()
    for image in permutations(range(n)):
        parent = list(range(vertex_count))
        def root(node):
            while node != parent[node]:
                node = parent[node]
            return node
        for i, j in enumerate(image):
            parent[root(a[i])] = root(left_size + b[j])
        blocked = {root(i) for i in range(left)}
        blocked.update(root(left_size + i) for i in range(right))
        cells = Counter(root(i) for i in range(left_size))
        sizes = tuple(sorted(size for r, size in cells.items() if r not in blocked))
        tally[sizes] += 1
    return tally


def check(n, left, right):
    tally = profiles(n, left, right)
    weights = sum(tally.values())
    assert weights == factorial(n)
    n_left, n_right = (n-3*left)//2, (n-3*right)//2
    for k1 in range(4):
        for k2 in range(3):
            for k3 in range(2):
                degrees = (k1, k2, k3)
                vertices = sum(j*k for j, k in enumerate(degrees, 1))
                if vertices > n//2:
                    continue
                total = sum(mass * prod(falling(profile.count(j), k)
                                        for j, k in enumerate(degrees, 1))
                            for profile, mass in tally.items())
                expected = Q(4**vertices * falling(n_left, vertices)
                             * falling(n_right, vertices), falling(n, 2*vertices))
                expected /= prod((2*j)**k for j, k in enumerate(degrees, 1))
                assert Q(total, weights) == expected
    return weights


if __name__ == "__main__":
    r, s, xi = Q("2.04338"), Q("2.043380001"), Q(1, 10**10)
    assert s/r - 1 - (s-1)*xi > Q(3, 10**10)
    count = sum(check(*case) for case in [
        (6,0,0), (6,0,2), (7,1,1), (8,0,2), (8,2,2)])
    print(f"Verified cycle factorial moments over {count:,} labelled bijections.")
