from itertools import combinations


def perfect_matchings(labels):
    if not labels:
        yield ()
        return
    for j in range(1, len(labels)):
        for tail in perfect_matchings(labels[1:j] + labels[j + 1 :]):
            yield ((labels[0], labels[j]),) + tail


def blue_matching(m, mask):
    def flip(label):
        return label ^ ((mask >> (label // 2)) & 1)

    return tuple((flip(2 * i + 1), flip(2 * ((i + 1) % m))) for i in range(m))


def widths(m, red, blue):
    neighbors = [[] for _ in range(2 * m)]
    for u, v in red + blue:
        neighbors[u].append(v)
        neighbors[v].append(u)
    seen = set()
    result = []
    for vertex in range(2 * m):
        if vertex in seen:
            continue
        stack = [vertex]
        seen.add(vertex)
        size = 0
        while stack:
            u = stack.pop()
            size += 1
            for v in neighbors[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        assert size % 2 == 0
        result.append(size // 2)
    return sorted(result)


def gap_widths(m, mask):
    zeros = [i for i in range(m) if not (mask >> i) & 1]
    if not zeros:
        return [m] if m % 2 else [m // 2, m // 2]
    return sorted(b - a for a, b in zip(zeros, zeros[1:] + [zeros[0] + m]))


def check_orbit_counts():
    for m in range(1, 15):
        t = 9 * m // 10
        red = blue_matching(m, 0)
        count = 0
        for mask in range(2**m):
            actual = widths(m, red, blue_matching(m, mask))
            assert actual == gap_widths(m, mask), (m, mask, actual)
            count += max(actual) > t
        assert count == m * 2 ** (m - t - 1) + m % 2


def check_universal_list():
    m = 4
    masks = range(2**m)
    blue = [blue_matching(m, mask) for mask in masks]
    rows = [
        sum(1 << mask for mask in masks if widths(m, red, blue[mask]) == [m])
        for red in perfect_matchings(tuple(range(2 * m)))
    ]
    assert len(rows) == 105

    def covers(masks):
        hits = sum(1 << mask for mask in masks)
        return all(row & hits for row in rows)

    assert covers((0, 1, 3, 4, 5, 6, 11))
    assert not any(covers(candidate) for candidate in combinations(masks, 6))


if __name__ == "__main__":
    check_orbit_counts()
    check_universal_list()
    print("Checked gap widths and counts through m=14 and the minimum list at m=4.")
