"""Independent exact-arithmetic and finite checks for the three-color word audit."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

WIDTH = 100
EPS = F(1, 16)
GRID = 10**14


def words_by_length(visits):
    states = {((0, 0, 0), -1): 1}
    for _ in range(3 * visits):
        following = Counter()
        for (counts, last), multiplicity in states.items():
            for color, count in enumerate(counts):
                if color != last and count < visits:
                    updated = list(counts)
                    updated[color] += 1
                    following[tuple(updated), color] += multiplicity
        states = following
    return states[(visits,) * 3, 0]


def root_floor(value, degree):
    """Greatest grid point in [0, 2] whose power is at most value."""
    low, high = 0, 2 * GRID
    assert value < F(high, GRID)**degree
    while high - low > 1:
        mid = (low + high) // 2
        if F(mid, GRID)**degree <= value:
            low = mid
        else:
            high = mid
    return F(low, GRID)


def bridge_failure(edges):
    moments = WIDTH // edges
    assert edges % 2 == 0 and moments >= 2
    width = edges * moments
    a_upper = root_floor(1 + EPS, moments) + F(1, GRID) - 1
    assert WIDTH // width == 1
    upper = 1 + EPS**2
    success_power = (1 - a_upper**2)**moments / upper
    return 1 - root_floor(success_power, moments - 1)


def check_product_envelope():
    # A multi-affine difference has its minimum at a box vertex.
    for x in product((-EPS, EPS), repeat=3):
        a, b, c = x
        envelope = 1 + 3 * EPS**2 + (1 + EPS**2 / 3) * sum(x)
        value = (1 + a) * (1 + b) * (1 + c)
        assert value <= envelope
        if a == b == c:
            assert value == envelope


def check_overlap_patterns():
    """Check the run identities used in the proper-overlap estimate."""
    for length in range(2, 11):
        for reused in product((False, True), repeat=length):
            if not any(reused) or all(reused):
                continue
            edges = sum(reused)
            runs = sum(now and not before for before, now
                       in zip((False,) + reused, reused))
            endpoints = int(reused[0]) + int(reused[-1])
            once = sum(left != right for left, right in zip(reused, reused[1:]))
            twice = sum(left and right for left, right in zip(reused, reused[1:]))
            assert edges - once - twice == endpoints - runs
            assert runs >= endpoints
            assert runs > endpoints or endpoints + twice > 0


def make_words(visits):
    return [
        word for word in product(range(3), repeat=3 * visits)
        if word[-1] == 0
        and all(word.count(color) == visits for color in range(3))
        and all(a != b for a, b in zip(word, word[1:]))
    ]


def check_records():
    """Replay shared prefixes and check exact stationarity on mixed cell sizes."""
    words = make_words(2)
    assert len(words) == words_by_length(2)
    n = 13
    cycle = (1, 2, 0, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11)
    rng = Random(75100)
    outcomes = Counter()
    for _ in range(80):
        images = [rng.sample(range(n), n) for _ in range(3)]
        inverses = [{x: a for a, x in enumerate(image)} for image in images]
        marked = set(images[0][:3])

        def trace(word, root, equations):
            vertices = [root]
            for color in word:
                x = vertices[-1]
                u = inverses[color][x]
                v = cycle[u]
                y = images[color][v]
                equations[color][u] = x
                equations[color][v] = y
                vertices.append(y)
            return vertices

        left, right = rng.sample(words, 2)
        common = next(i for i, (a, b) in enumerate(zip(left, right)) if a != b)
        for root in range(n):
            equations = [{}, {}, {}]
            first = trace(left, root, equations)
            second = trace(right, root, equations)
            assert first[:common + 1] == second[:common + 1]
            good = len(set(first + second)) == len(left) + len(right) - common + 1
            for color, table in enumerate(equations):
                traversals = left.count(color) + right.count(color) - left[:common].count(color)
                assert len(table) <= 2 * traversals <= 8
                if good:
                    assert len(table) == 2 * traversals
            outcomes[good] += 1
            # Replay using only the equations in the record.
            reverse = [{x: u for u, x in table.items()} for table in equations]
            for word, expected in ((left, first), (right, second)):
                x = root
                for color, y in zip(word, expected[1:]):
                    x = equations[color][cycle[reverse[color][x]]]
                    assert x == y
        for word in (left, right):
            ends = [trace(word, root, [{}, {}, {}])[-1] for root in range(n)]
            assert len(set(ends)) == n
            assert sum(x in marked for x in ends) == len(marked)
    assert all(outcomes[good] for good in (True, False))


def main():
    check_product_envelope()
    check_overlap_patterns()
    check_records()
    assert 4 * 25 == WIDTH
    count = words_by_length(25)
    assert count == 608_695_337_916_084_784_736
    direct = 1 - (1 - EPS**2)**2 / (1 + EPS**2)
    short, long = bridge_failure(32), bridge_failure(50)
    assert short < F(2_571_223, 10**9)
    assert long < F(5_777_161, 10**9)
    cases = (
        ("original", 3 * EPS**2 + EPS**3, (direct, short, long),
         ((76_096, 85_183, 81_977), (62_789, 71_876, 68_670))),
        ("sharp", 3 * EPS**2, (direct, short, long),
         ((76_316, 85_403, 82_197), (63_009, 72_096, 68_890))),
        ("exact tuples", F(0), (F(0),), ((98_521,), (85_214,))),
    )
    for label, distortion, failures, targets in cases:
        for exponent, thresholds in zip((18, 19), targets):
            diagonal = F(10**exponent - 1, count)
            floors = [1 - 10 * failure - 9 * (distortion + diagonal) for failure in failures]
            for floor, threshold in zip(floors, thresholds):
                assert floor > F(threshold, 100_000)
            print(f"{label:12} 1e-{exponent}: " + "  ".join(f"{float(floor):.6%}" for floor in floors))


if __name__ == "__main__":
    main()
