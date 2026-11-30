"""Exhaustively check the folded maximum for up to four reference pairs."""

from itertools import combinations_with_replacement


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for i, second in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1:]):
            yield ((first, second),) + tail


def largest_component(vertex_count, edges):
    neighbors = [[] for _ in range(vertex_count)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    unseen = set(range(vertex_count))
    largest = 0
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            vertex = stack.pop()
            size += 1
            for neighbor in neighbors[vertex]:
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    stack.append(neighbor)
        largest = max(largest, size)
    return largest


def folded_check(pair_count):
    vertex_count = 2 * pair_count
    all_matchings = list(matchings(list(range(vertex_count))))
    masks = range(1 << pair_count)
    variants = {
        a: [
            tuple((u ^ ((mask >> (u // 2)) & 1),
                   v ^ ((mask >> (v // 2)) & 1)) for u, v in a)
            for mask in masks
        ]
        for a in all_matchings
    }
    checked = 0
    for a, b in combinations_with_replacement(all_matchings, 2):
        # Contract the reference pairs before finding folded components.
        folded_edges = [(u // 2, v // 2) for u, v in a + b]
        target = largest_component(pair_count, folded_edges)
        actual = max(largest_component(vertex_count, changed + b)
                     for changed in variants[a])
        assert actual == 2 * target, (a, b, actual, target)
        checked += 1
    return checked


if __name__ == "__main__":
    for m in range(1, 5):
        print(f"m={m}: {folded_check(m)} matching pairs passed")
