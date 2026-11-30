"""Exact finite regression checks for HelfgottPolynomialCleanup.html.

Run with python3. Pattern enumeration uses shorter halves; the proof of the
100-step bound uses the core argument rather than exhaustive enumeration.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations


def words(half):
    """Each pair of edge-simple halves is a partial bijection of their slots."""
    slots = range(half)
    for shared in range(half + 1):
        for positions in combinations(slots, shared):
            for reused in permutations(slots, shared):
                second = list(range(half, 2 * half))
                for position, edge in zip(positions, reused):
                    second[position] = edge
                yield tuple(slots) + tuple(second)


def analyze(word):
    length = len(word)
    parent = list(range(length))

    def root(position):
        while parent[position] != position:
            position = parent[position]
        return position

    endpoints = {}
    for index, edge in enumerate(word):
        pair = (index, (index + 1) % length)
        if index % 2:
            pair = pair[::-1]
        if edge in endpoints:
            for old, new in zip(endpoints[edge], pair):
                parent[root(new)] = root(old)
        else:
            endpoints[edge] = pair

    edges = [(root(left), root(right)) for left, right in endpoints.values()]
    degrees = Counter(node for pair in edges for node in pair)
    departures = Counter(root(index) for index in range(length))
    excess = {node: degrees[node] - departures[node] - 1 for node in degrees}
    u = sum(max(value, 0) for value in excess.values())
    w = sum(max(-value, 0) for value in excess.values())
    e, v = len(edges), len(degrees)

    if e == v - 1:
        half = length // 2
        assert word[:half] == word[half:][::-1]
        assert all(value == -1 for value in excess.values())
        assert sum(node % 2 == 0 for node in degrees) == half // 2 + 1
        return "tree", w

    core = edges
    while core:
        core_degree = Counter(node for pair in core for node in pair)
        pruned = [pair for pair in core if all(core_degree[n] > 1 for n in pair)]
        if len(pruned) == len(core):
            break
        core = pruned
    assert core
    assert sum(core_degree.values()) // 2 - len(core_degree) == e - v
    assert all(value <= max(core_degree[node] // 2 - 1, 0)
               for node, value in excess.items())
    assert u <= e - v
    assert w - u == length - 2 * e + v
    if e == length:
        assert (u, w, e - v) == (0, 0, 0)
        return "distinct", w
    if u == e - v:
        assert w == length - e >= 1
    return "repeated cyclic", w


def check_stationarity():
    # Irregular bipartite multigraph with a double physical edge.
    incidence = ((2, 1, 0), (0, 1, 3), (1, 0, 0))
    left = tuple(map(sum, incidence))
    right = tuple(map(sum, zip(*incidence)))
    mass = sum(left)
    good = {0, 1}
    h = sum(left[node] for node in good)
    stationary = tuple(Q(degree, mass) for degree in left)
    start = tuple(Q(degree, h) if node in good else Q(0)
                  for node, degree in enumerate(left))

    def propagate(weights, degrees, rows):
        return tuple(sum(weight * count / degree
                         for weight, count, degree in zip(weights, column, degrees))
                     for column in zip(*rows))

    right_stationary = tuple(Q(degree, mass) for degree in right)
    assert propagate(stationary, left, incidence) == right_stationary
    assert propagate(right_stationary, right, tuple(zip(*incidence))) == stationary
    right_start = propagate(start, left, incidence)
    assert all(weight <= Q(mass, h) * stationary_weight
               for weight, stationary_weight in zip(right_start, right_stationary))
    # The first right block is leaky. Its other two labels come from good cells.
    assert right_start[0] == Q(2, h) <= Q(right[0], h)


def schedule(growth_end, alpha, rate, penalty, final_y):
    x, y_previous = alpha, None
    for j in range(2, growth_end + 1):
        y = final_y / rate ** (growth_end - j)
        if y_previous is not None:
            assert 100 * y_previous >= penalty * y
        x = min(1, 26 * x + 25 * alpha) - penalty * y
        assert 0 < x < 1 and penalty > 1
        y_previous = y
    assert 26 * x + 25 * alpha > 1
    assert 100 * y_previous + alpha > 1


def check_schedules():
    q = Q(26, 100)
    assert 26 * Q(11, 10) / 100 / (1 - Q(26, 90)) == Q(1287, 3200)
    assert 1 + q / (1 - q) == Q(50, 37)
    for r in range(2, 31):
        d = 2 * 26 ** (r - 1) - 1
        schedule(r, Q(1, d), 50, Q(2), Q(1, 40))
        if r == 2:
            continue
        published = (1 + Q(1287, 3200)) / d
        b = sum(q ** i for i in range(1, r - 1))
        improved = (1 + b) / (d + b)
        assert Q(1, d) < improved < published
        for alpha in (published, Q(1, 2)):
            schedule(r - 1, alpha, 90, Q(11, 10), Q(1, 100))
        for alpha in (improved + Q(1, 10_000 * d), Q(1, 2)):
            # Find rational choices approaching the limiting schedule.
            for power in range(2, 40):
                epsilon = Q(1, 2 ** power)
                rate = 100 * (1 - epsilon)
                penalty = 1 + epsilon / 2
                final_y = (1 - alpha) / 100 + epsilon
                loss = penalty * final_y * sum(
                    Q(26, rate) ** i for i in range(r - 2)
                )
                ideal = min(1, (2 * 26 ** (r - 2) - 1) * alpha)
                if 26 * (ideal - loss) + 25 * alpha > 1:
                    schedule(r - 1, alpha, rate, penalty, final_y)
                    break
            else:
                raise AssertionError((r, alpha))


if __name__ == "__main__":
    for half in (2, 4, 6):
        counts = Counter(analyze(word)[0] for word in words(half))
        assert counts["tree"] == counts["distinct"] == 1
        print(f"Half {half}: {dict(counts)}")
    first = tuple(range(50))
    assert analyze(first + first[::-1]) == ("tree", 51)
    assert analyze(tuple(range(100))) == ("distinct", 0)
    bridge = tuple(range(99)) + (0,)
    assert analyze(bridge) == ("repeated cyclic", 1)
    check_stationarity()
    check_schedules()
    print("100-step fixtures, irregular stationarity, and schedules for r=2..30 passed.")
