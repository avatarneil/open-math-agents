"""Check the circuit-partition formula against explicit matchings."""

from collections import Counter
from itertools import product
from random import Random


def null_basis(rows, width):
    """Return a basis of the binary nullspace, with rows packed into integers."""
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    basis = []
    for free in range(width):
        if free in pivots:
            continue
        vector = 1 << free
        for pivot, row in sorted(pivots.items()):
            if (row & vector).bit_count() % 2:
                vector |= 1 << pivot
        basis.append(vector)
    return basis


def direct_widths(circles, pairs, orientations):
    m = sum(map(len, circles))
    red = [None] * (2 * m)
    blue = [v ^ 1 for v in range(2 * m)]
    for circle in circles:
        for a, b in zip(circle, circle[1:] + circle[:1]):
            red[2 * a + 1] = 2 * b
            red[2 * b] = 2 * a + 1
    for (a, b), bit in zip(pairs, orientations):
        for end in (0, 1):
            u, v = 2 * a + end, 2 * b + (end ^ bit)
            blue[u], blue[v] = v, u
    visited = set()
    widths = []
    for v in range(2 * m):
        if v in visited:
            continue
        start = v
        width = 0
        while True:
            visited.update((v, blue[v]))
            v = red[blue[v]]
            width += 1
            if v == start:
                break
        widths.append(width)
    return sorted(widths)


def formula_widths(circles, pairs, orientations):
    s = len(pairs)
    marks = {token: edge for edge, pair in enumerate(pairs) for token in pair}
    incidence = []
    prefix = [0] * s
    joins = [0] * s
    arcs = []
    for v, circle in enumerate(circles):
        at = [(i, marks[token]) for i, token in enumerate(circle) if token in marks]
        base = 1 << (s + v)
        running = 0
        if not at:
            arcs.append((len(circle), base))
        for j, (position, edge) in enumerate(at):
            previous = at[j - 1][0]
            arc_weight = (position - previous) % len(circle) or len(circle)
            arcs.append((arc_weight, base ^ running))
            prefix[edge] ^= running
            joins[edge] ^= base
            running ^= 1 << edge
        incidence.append(running)
    cycle_basis = null_basis(incidence, s)
    joining_rows = [
        row ^ (bit << edge) for edge, (row, bit) in enumerate(zip(prefix, orientations))
    ]
    matrix = []
    for left in cycle_basis:
        row = 0
        for j, right in enumerate(cycle_basis):
            entry = sum(
                (joining_row & right).bit_count()
                for i, joining_row in enumerate(joining_rows)
                if left & (1 << i)
            ) % 2
            row |= entry << j
        matrix.append(row)
    rank = len(cycle_basis)
    assert all((matrix[i] >> j) & 1 == (matrix[j] >> i) & 1
               for i in range(rank) for j in range(rank))
    expected_count = len(circles) - s + rank + len(null_basis(matrix, rank))

    # Use y,h directly to construct the functionals from the same joining equations.
    colors = null_basis(incidence + [row ^ join for row, join in zip(joining_rows, joins)],
                        s + len(circles))
    weights = Counter()
    for weight, functional in arcs:
        signature = tuple((functional & color).bit_count() % 2 for color in colors)
        weights[signature] += weight
    assert expected_count == len(weights)
    return sorted(weights.values())


def check(circles, pairs, expected=None):
    count = 0
    for bits in product((0, 1), repeat=len(pairs)):
        direct = direct_widths(circles, pairs, bits)
        assert direct == formula_widths(circles, pairs, bits)
        if expected is not None:
            assert direct == expected(bits)
        count += 1
    return count


def ring(n, path_width):
    circles = []
    fresh = 2 * n
    for i in range(n):
        tokens = list(range(fresh, fresh + 2 * (path_width - 1)))
        fresh += len(tokens)
        circles.append([2 * i + 1] + tokens[:path_width-1]
                       + [2 * ((i + 1) % n)] + tokens[path_width-1:])
    return circles, [(2 * i, 2 * i + 1) for i in range(n)]


def check_exact_budget(rng):
    for sizes in ([51] * 100, [5000], [51] * 71 + [1399, 23, 7]):
        m = sum(sizes)
        circles = []
        start = 0
        for size in sizes:
            circles.append(list(range(start, start + size)))
            start += size
        long = [circle for circle in circles if len(circle) >= 51]
        for budget in (9 * m // 510, 9 * m // 100):
            chosen = long[:budget + 1]
            pairs = [(left[-1], right[0]) for left, right in zip(chosen, chosen[1:])]
            reserved = {token for pair in pairs for token in pair}
            available = []
            for circle in chosen:
                remaining = [token for token in circle if token not in reserved]
                available.extend(zip(remaining[::2], remaining[1::2]))
            padding = budget - len(pairs)
            assert len(available) >= padding
            pairs.extend(available[:padding])
            for _ in range(50):
                bits = [rng.randrange(2) for _ in pairs]
                width = max(direct_widths(circles, pairs, bits))
                assert width >= sum(map(len, chosen)) - padding
                assert 10 * width > 9 * m
    return 300


def main():
    rng = Random(286057)
    count = 0
    for _ in range(500):
        m = rng.randint(1, 22)
        cuts = [0] + [i for i in range(1, m) if rng.randrange(4) == 0] + [m]
        circles = [list(range(a, b)) for a, b in zip(cuts, cuts[1:])]
        positions = rng.sample(range(m), 2 * rng.randint(0, min(7, m // 2)))
        count += check(circles, list(zip(positions[::2], positions[1::2])))
    for n in range(3, 10):
        ell = 26
        circles, pairs = ring(n, ell)
        count += check(circles, pairs, lambda bits: (
            [2 * ell * n] if (n - sum(bits)) % 2 else [ell * n, ell * n]
        ))
    print(f"Verified {count:,} switch orientations and "
          f"{check_exact_budget(rng)} exact-budget witnesses.")


if __name__ == "__main__":
    main()
