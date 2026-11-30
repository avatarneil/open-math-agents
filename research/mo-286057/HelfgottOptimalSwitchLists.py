"""Exact finite checks for the universal switch-list threshold."""

from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def profiles(n, minimum=1):
    if n == 0:
        yield ()
    for size in range(minimum, n + 1):
        for tail in profiles(n - size, size):
            yield (size, *tail)


def check_cost_bound():
    checked = 0
    for m in range(1, 25):
        for profile in profiles(m):
            cost = Fraction(m - len(profile), m)
            single = Fraction(profile.count(1), m)
            double = Fraction(2 * profile.count(2), m)
            for b in (Fraction(0), Fraction(1, 4)):
                left = single + double * b
                right = 1 - 2 * cost * (1 - b)
                assert left >= right
                if max(profile) <= 2:
                    assert left == right
            checked += 1
    return checked


def switch(matching, u, v):
    """Apply the label transposition (u v) to a partner array."""
    a, b = matching[u], matching[v]
    if a == v:
        return matching
    result = list(matching)
    result[u], result[b] = b, u
    result[v], result[a] = a, v
    return tuple(result)


def partition(*matchings):
    classes = [-1] * len(matchings[0])
    count = 0
    for root, label in enumerate(classes):
        if label >= 0:
            continue
        classes[root] = count
        todo = [root]
        while todo:
            vertex = todo.pop()
            for matching in matchings:
                neighbor = matching[vertex]
                if classes[neighbor] < 0:
                    classes[neighbor] = count
                    todo.append(neighbor)
        count += 1
    return tuple(classes)


def check_distances(m):
    base = tuple(i ^ 1 for i in range(2 * m))
    queue = deque([base])
    distance = {base: 0}
    transpositions = list(combinations(range(2 * m), 2))
    while queue:
        red = queue.popleft()
        assert distance[red] == m - len(set(partition(red, base)))
        for u, v in transpositions:
            blue = switch(red, u, v)
            if blue not in distance:
                distance[blue] = distance[red] + 1
                queue.append(blue)
    assert len(distance) == factorial(2 * m) // (2**m * factorial(m))
    return len(distance)


def threshold_bracket():
    # a^51 = 1/10. The formula 1/(2 sum a^i) is decreasing.
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(70):
        middle = (lo + hi) / 2
        if 10 * middle**51 < 1:
            lo = middle
        else:
            hi = middle
    def critical(x):
        return 1 / (2 * sum(x**i for i in range(50)))
    low, high = critical(hi), critical(lo)
    assert Fraction("0.024651326201") < low < high < Fraction("0.024651326202")
    assert hi**50 < Fraction(1, 4)


def check_orbit_deletion(r):
    """Remove identity from the matching stabilizer and keep all one-tuples exact."""
    order = 2**r * factorial(r)
    dimension = 1 + (r - 1) ** 2 + r**2
    assert 2 * dimension < order
    counts = [[Fraction(0) for _ in range(2 * r)] for _ in range(2 * r)]
    total = Fraction(0)
    for perm in permutations(range(r)):
        fixed = [i for i in range(r) if perm[i] == i]
        for flips in product(range(2), repeat=r):
            if len(fixed) == r and not any(flips):
                continue
            # Kernel for the permutation matrix and signed permutation matrix.
            kernel = 1 + (r - 1) * (len(fixed) - 1)
            kernel += r * sum(1 - 2 * flips[i] for i in fixed)
            weight = Fraction(1, order) * (1 + Fraction(kernel, order - dimension))
            assert weight > 0
            total += weight
            for i, j in enumerate(perm):
                for end in range(2):
                    counts[2 * i + end][2 * j + (end ^ flips[i])] += weight
    assert total == 1
    assert all(x == Fraction(1, 2 * r) for row in counts for x in row)


if __name__ == "__main__":
    threshold_bracket()
    for r in (3, 4):
        check_orbit_deletion(r)
    print("Exact orbit deletion and all ordered one-tuples checked on 6 and 8 labels")
    print("Exact critical constant lies in (0.024651326201, 0.024651326202)")
    print(f"Checked the linear cost inequality on {check_cost_bound()} profiles")
    print("Verified switch distances by BFS:", [check_distances(m) for m in range(1, 6)])
