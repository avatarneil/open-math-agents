"""Independent finite audits. Run directly with Python 3; no dependencies."""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import perm


def successor(cells):
    result = [None] * sum(map(len, cells))
    for cell in cells:
        for i, x in enumerate(cell):
            assert result[x] is None
            result[x] = cell[(i + 1) % len(cell)]
    assert sorted(result) == list(range(len(result)))
    return tuple(result)


def affine_span(points):
    if not points:
        return set()
    return {
        xor_subset(points, mask)
        for mask in range(1, 1 << len(points))
        if bin(mask).count("1") % 2
    }


def xor_subset(points, mask):
    answer = 0
    for i, point in enumerate(points):
        if mask & (1 << i):
            answer ^= point
    return answer


def local_affine(size):
    # Test the entire addition table, independently of basis enumeration.
    return tuple(
        p for p in permutations(range(size))
        if all(p[x ^ y] == p[x] ^ p[y] ^ p[0]
               for x in range(size) for y in range(size))
    )


def check_fixture(size, a, b, steps):
    n = len(a)
    full = n // size * size
    local = local_affine(size)
    assert len(local) == {4: 24, 8: 1344}[size]
    frames = tuple(
        tuple(i * size + x for i, block in enumerate(blocks) for x in block)
        + tuple(range(full, n))
        for blocks in product(local, repeat=n // size)
    )

    def span(record, x):
        return affine_span(tuple(y for y in record if y // size == x // size))

    @lru_cache(None)
    def counterpart_counts(pairs, direction, point):
        answers = Counter()
        for g in frames:
            if all(g[q] == p for p, q in pairs):
                answer = g.index(point) if direction else g[point]
                answers[answer] += 1
        return answers

    @lru_cache(None)
    def check_query(pairs, inverse, point):
        p = tuple(p for p, _ in pairs)
        q = tuple(q for _, q in pairs)
        known, other = (p, q) if inverse else (q, p)
        assert point not in span(known, point)
        block = point // size * size
        allowed = set(range(block, block + size)) - span(other, point)
        counts = counterpart_counts(pairs, inverse, point)
        assert counts.keys() == allowed
        assert len(set(counts.values())) == 1

    @lru_cache(None)
    def check_bad_labels(record, block, xmap):
        old = span(record, block)
        old_union = set().union(*(span(record, x)
                                  for x in range(0, full, size)))
        old_bad, added_bad, direct = set(), set(), set()
        for x in set(range(block, block + size)) - old:
            y = xmap[x]
            if y in old_union:
                old_bad.add(x)
            if y // size == block // size and old and (x ^ y) in {
                u ^ min(old) for u in old
            } - {0}:
                added_bad.add(x)
            if y < full and y in span(record + (x,), y):
                direct.add(x)
        assert direct == old_bad | added_bad
        assert len(old_bad) <= len(old_union)
        direction_counts = Counter(
            x ^ xmap[x] for x in range(block, block + size)
            if xmap[x] // size == block // size
        )
        assert len(added_bad) <= len(old) * max(direction_counts.values(), default=0)

    crossed = successful = remainder_visits = 0
    for g in frames:
        inverse = tuple(g.index(x) for x in range(n))
        marginal = [Counter() for _ in range(steps + 1)]
        touched = 0
        for root in range(n):
            p, q = root, inverse[root]
            stopped = p >= full
            records = ((p, q),)
            marginal[0][p] += 1
            visited_remainder = stopped
            for t in range(1, steps + 1):
                use_a = t % 2 == 1
                x, xmap = (p, a) if use_a else (q, b)
                point = xmap[x]
                if not stopped:
                    before_x = tuple(pair[0 if use_a else 1] for pair in records[:-1])
                    check_bad_labels(before_x, x // size * size, xmap)
                    current = before_x + (x,)
                    stopped = point >= full or point in span(current, point)
                    if not stopped:
                        check_query(records, use_a, point)
                        crossed += x // size != point // size
                p, q = (point, inverse[point]) if use_a else (g[point], point)
                marginal[t][p] += 1
                records += ((p, q),)
                visited_remainder |= p >= full
            touched += visited_remainder
            if not stopped:
                successful += 1
                assert len({p for p, _ in records}) == steps + 1
        assert all(counts == Counter(range(n)) for counts in marginal)
        assert touched <= (steps + 1) * (n - full)
        remainder_visits += touched
    assert successful > 0
    if full > size:
        assert crossed > 0
    if full < n:
        assert remainder_visits > 0
    print(f"N={n}, block={size}, frames={len(frames)}, "
          f"query fibers={check_query.cache_info().currsize}, "
          f"bad-label sets={check_bad_labels.cache_info().currsize}, "
          f"crossings={crossed}, complete traces={successful}")


def check_endpoint():
    # Enumerate all perfect matchings by an independent recursion.
    def matchings(labels):
        if not labels:
            yield ()
            return
        x = labels[0]
        for y in labels[1:]:
            rest = tuple(v for v in labels if v != x and v != y)
            for edges in matchings(rest):
                yield ((x, y),) + edges

    for matching in matchings(tuple(range(8))):
        left = sum(y < 4 for x, y in matching)
        right = sum(x >= 4 for x, y in matching)
        assert left == right
    example = ((0, 4), (1, 5), (2, 6), (3, 7),
               (8, 9), (10, 11), (12, 13), (14, 15))
    assert not any(x < 4 and y < 4 for x, y in example)
    assert any(8 <= x < y < 12 for x, y in example)
    print("Verified the complementary-block obstruction and a four-block repair.")


def check_cut_cap():
    for n in (1000, 1001, 1002, 1003):
        size = 2 * (n // 4)
        # The first shore can contain exactly size/2 pairs.
        assert size // 2 <= (n - 3 * (n % 2)) // 2
        for j in range(1, 101):
            for a in range(j + 1):
                assert perm(n, j) <= 3**j * perm(size, a) * perm(n - size, j - a)
    print("Checked the balanced-cut likelihood ratio at four consecutive orders.")


if __name__ == "__main__":
    check_fixture(4, successor(((0, 4, 8), (1, 2), (3, 6), (5, 7))),
                  successor(((1, 5, 8), (0, 2), (3, 7), (4, 6))), 4)
    check_fixture(8, successor(((0, 1, 2), (3, 4, 5), (6, 7))),
                  successor(((0, 4), (1, 5), (2, 6), (3, 7))), 3)
    check_endpoint()
    check_cut_cap()
