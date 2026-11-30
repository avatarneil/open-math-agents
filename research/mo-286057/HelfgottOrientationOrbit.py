"""Check endpoint orientations of a folded Hamiltonian matching on small orders."""

from itertools import product


def all_matchings(points):
    if not points:
        yield ()
        return
    first, *rest = points
    for j, second in enumerate(rest):
        for tail in all_matchings(rest[:j] + rest[j + 1:]):
            yield ((first, second),) + tail


def folded_cycle(m, mask):
    def left(j):
        return 2 * j + ((mask >> j) & 1)

    return tuple((left(i) ^ 1, left((i + 1) % m)) for i in range(m))


def widths(m, first, second):
    parent = list(range(2 * m))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for edges in (first, second):
        for a, b in edges:
            parent[root(a)] = root(b)
    sizes = {}
    for i in range(2 * m):
        component = root(i)
        sizes[component] = sizes.get(component, 0) + 1
    return sorted(size // 2 for size in sizes.values())


def reflected_widths(m, difference):
    stops = [j for j in range(m) if not (difference >> j) & 1]
    if not stops:
        return [m] if m % 2 else [m // 2, m // 2]
    successive = stops[1:] + [stops[0] + m]
    return sorted(end - start for start, end in zip(stops, successive))


def verify_gaps():
    cases = 0
    for m in range(3, 14):
        base = folded_cycle(m, 0)
        t = 9 * m // 10
        count = 0
        for mask in range(1 << m):
            observed = widths(m, base, folded_cycle(m, mask))
            assert observed == reflected_widths(m, mask)
            count += observed[-1] > t
            cases += 1
        assert count == m * (1 << (m - t - 1)) + m % 2
    return cases


def verify_local_cubes():
    cases = 0
    for m in range(3, 6):
        cycle = [folded_cycle(m, x) for x in range(1 << m)]
        for anchor in all_matchings(list(range(2 * m))):
            largest = [max(widths(m, anchor, image)) for image in cycle]
            for start, length in product(range(m), range(1, m)):
                free = sum(1 << ((start + j) % m) for j in range(length))
                best = {}
                for mask, size in enumerate(largest):
                    fixed = mask & ~free
                    best[fixed] = max(size, best.get(fixed, 0))
                assert len(best) == 1 << (m - length)
                assert min(best.values()) >= length + 1
                cases += len(best)
    return cases


if __name__ == "__main__":
    print(f"Verified {verify_gaps():,} gap profiles and the exact success counts.")
    print(f"Verified {verify_local_cubes():,} intervals with specified exterior bits.")
