"""Check mixed-color residual transitions and completions using integer arithmetic."""
from collections import Counter
from itertools import permutations, product
from random import Random


def partitions(ports):
    if not ports:
        yield ()
        return
    first, *rest = ports
    for tail in partitions(rest):
        yield ((first,), *tail)
        for i, block in enumerate(tail):
            yield (*tail[:i], (first, *block), *tail[i + 1 :])


def index(blocks):
    return {port: vertex for vertex, block in enumerate(blocks) for port in block}


def groups(vertices, links):
    components = [{vertex} for vertex in vertices]
    for u, v in links:
        left = next(group for group in components if u in group)
        right = next(group for group in components if v in group)
        if left is not right:
            left.update(right)
            components.remove(right)
    return components


def boundaries(blocks, sides):
    owner = index(blocks)
    edges = [tuple(owner[port] for port in side) for side in sides]
    return [
        {side for side, (u, _) in zip(sides, edges) if u in group}
        for group in groups(range(len(blocks)), edges)
    ]


def short(boundary, blocks):
    ports = {port for side in boundary for port in side}
    return len(boundary) <= 2 and all(len(block) == 2 for block in blocks if ports.intersection(block))


def complete(blocks, red, blue):
    owner = index(blocks)
    for order in permutations(blue):
        for flips in product((False, True), repeat=len(red)):
            links = [
                (owner[u], owner[v])
                for a, b, flip in zip(red, order, flips)
                for u, v in zip(a, b[::-1] if flip else b)
            ]
            if len(groups(range(len(blocks)), links)) == 1:
                return True
    return False


def step(blocks, a, b, flip):
    owner = index(blocks)
    links = [(owner[u], owner[v]) for u, v in zip(a, b[::-1] if flip else b)]
    used = set(a + b)
    records = [
        (group, tuple(p for v in group for p in blocks[v] if p not in used))
        for group in groups(range(len(blocks)), links)
    ]
    return records


def check(blocks, red, blue, totals):
    owner = index(blocks)
    sides = red + blue
    components = boundaries(blocks, sides)
    brief = [part for part in components if short(part, blocks)]
    special = {v for v, block in enumerate(blocks) if len(block) > 2}
    incident = {side: {owner[p] for p in side} for side in sides}
    edges = set(map(frozenset, incident.values()))
    loop_count = sum(len(vertices) == 1 and bool(vertices & special) for vertices in incident.values())
    excess = sum(len(block) - 2 for block in blocks)
    regular_births = Counter()
    special_births = Counter()

    def potential(parts):
        return sum(3 - len(part) for part in parts)

    for a, b in product(red, blue):
        left, right = incident[a], incident[b]
        left_special, right_special = bool(left & special), bool(right & special)
        cleanup = bool(brief)
        if cleanup:
            selected = brief[0]
            if a not in selected and b not in selected:
                continue
            other = b if a in selected else a
            if other in selected or incident[other] & special:
                continue
            if len(selected) == 1 and len(incident[other]) == 1:
                continue
        elif left_special and right_special:
            continue
        elif left_special or right_special:
            if left & right or any(frozenset((u, v)) in edges for u, v in product(left, right)):
                continue

        surviving_sides = tuple(side for side in sides if side not in (a, b))
        for flip in (False, True):
            records = step(blocks, a, b, flip)
            residual = tuple(block for _, block in records if block)
            assert all(len(block) >= 2 for block in residual)
            assert sum(len(block) - 2 for block in residual) == excess
            new_owner = index(residual)
            new_loops = sum(
                new_owner[u] == new_owner[v] and len(residual[new_owner[u]]) > 2
                for u, v in surviving_sides
            )
            assert new_loops <= loop_count
            new_brief = [
                part for part in boundaries(residual, surviving_sides) if short(part, residual)
            ]
            if cleanup:
                assert all(block for _, block in records)
                assert potential(new_brief) < potential(brief)
                assert all(len(group) == 1 for group, _ in records if group & special)
            else:
                assert potential(new_brief) <= 4
                for group, block in records:
                    if not block:
                        assert len(group) == 1 and group <= left & right
                    if len(block) == 2:
                        for u in group:
                            for v in group - {u}:
                                assert (u in left and v in right) or (v in left and u in right)
                if new_brief:
                    if left_special:
                        special_births[a, b] = 1
                    elif right_special:
                        special_births[b, a] = 1
                    else:
                        regular_births[a, b] = 1
            totals["cleanup orientations" if cleanup else "ordinary orientations"] += 1
    for births in (regular_births, special_births):
        counts = Counter(a for a, _ in births)
        assert all(count <= 6 for count in counts.values())


def main():
    totals = Counter()
    rng = Random(1859)
    for r in range(1, 13):
        red = tuple((2 * i, 2 * i + 1) for i in range(r))
        blue = tuple((2 * i, 2 * i + 1) for i in range(r, 2 * r))
        candidates = partitions(list(range(4 * r))) if r <= 2 else (
            sampled_partition(r, rng) for _ in range(1500)
        )
        for blocks in candidates:
            if min(map(len, blocks)) < 2:
                continue
            totals["residual states"] += 1
            check(blocks, red, blue, totals)
            if r <= 4 and len(boundaries(blocks, red + blue)) <= r + 1:
                assert complete(blocks, red, blue)
                totals["eligible completion states"] += 1
    print(dict(totals))


def sampled_partition(r, rng):
    deck = list(range(4 * r))
    rng.shuffle(deck)
    blocks = []
    while len(deck) >= 2:
        size = min(len(deck), rng.choice((2, 2, 2, 2, 3, 4, 5)))
        if len(deck) == size + 1:
            size += 1
        blocks.append(tuple(deck[:size]))
        del deck[:size]
    return tuple(blocks)


if __name__ == "__main__":
    main()
