"""Check the exact maximum width against a fixed representative on every sphere."""
from itertools import combinations


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for i, b in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i+1:]):
            yield ((a, b),) + tail


def maps(edges):
    result = [0] * (2*len(edges))
    for u, v in edges:
        result[u], result[v] = v, u
    return tuple(result)


def profile(first, second):
    seen = set()
    parts = []
    for root in range(len(first)):
        if root in seen:
            continue
        width = 0
        u = root
        while u not in seen:
            seen.update((u, first[u]))
            u = second[first[u]]
            width += 1
        parts.append(width)
    return tuple(sorted(parts))


def part_counts(parts):
    best = {}
    for size in range(1, len(parts)+1):
        for subset in combinations(parts, size):
            best.setdefault(sum(subset), size)
    return best


def check(m):
    reference = tuple(v ^ 1 for v in range(2*m))
    spheres = {}
    for edges in matchings(tuple(range(2*m))):
        partner = maps(edges)
        spheres.setdefault(profile(reference, partner), []).append(partner)
    for p, sphere in spheres.items():
        left = part_counts(p)
        for q, others in spheres.items():
            right = part_counts(q)
            predicted = max(w for w in left.keys() & right.keys() if left[w] + right[w] <= w+1)
            fixed = others[0]
            actual = max(max(profile(partner, fixed)) for partner in sphere)
            assert actual == predicted, (m, p, q, actual, predicted)
            assert (actual == m) == (len(p)+len(q) <= m+1)
    return len(spheres)**2


if __name__ == "__main__":
    count = sum(check(m) for m in range(1, 7))
    print(f"Checked all {count} ordered profile pairs through 12 labels.")
