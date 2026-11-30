"""Check the odd/even parity dichotomy for Hamiltonian folded matchings."""


def folded_cycle(size):
    return tuple((2 * i + 1, 2 * ((i + 1) % size)) for i in range(size))


def counterexample(size):
    """Return the adverse A for the fixed folded_cycle(size) at even size."""
    cells = size // 2
    # Site order S_0,T_1,S_1,T_2,...,S_(n-1),T_0.
    def source(i):
        return 2 * (i % cells)

    def sink(i):
        return 2 * ((i - 1) % cells) + 1

    matching = []
    for i in range(cells):
        for lane in range(2):
            # At sources token 1 is type 1. At sinks token 0 is type 1.
            tail = 2 * sink(i) + (1 ^ lane)
            head = 2 * source(i + 1) + lane
            if cells % 2 == 0 and i == cells - 1:
                head ^= 1  # Merge the type-0 circuit with one type-1 circuit.
            matching.append((tail, head))
    return tuple(matching)


def image(matching, mask):
    return tuple((u ^ ((mask >> (u // 2)) & 1), v ^ ((mask >> (v // 2)) & 1))
                 for u, v in matching)


def widths(a, b):
    neighbors = [[0] * (2 * len(a)) for _ in range(2)]
    for color, matching in enumerate((a, b)):
        for u, v in matching:
            neighbors[color][u] = v
            neighbors[color][v] = u
    seen = set()
    result = []
    for start in range(2 * len(a)):
        if start in seen:
            continue
        vertex = start
        width = 0
        while vertex not in seen:
            mid = neighbors[0][vertex]
            seen.update((vertex, mid))
            vertex = neighbors[1][mid]
            width += 1
        result.append(width)
    return sorted(result)


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for index, partner in enumerate(rest):
        for matching in matchings(rest[:index] + rest[index + 1:]):
            yield ((first, partner), *matching)


def check():
    for size in range(4, 15, 2):
        a, b = counterexample(size), folded_cycle(size)
        min_width = (size + 3) // 4
        maxima = [0, 0]
        for mask in range(1 << size):
            circuits = widths(a, image(b, mask))
            parity = bin(mask).count("1") % 2
            assert len(circuits) % 2 == parity
            assert min(circuits) >= min_width
            if parity == 0:
                assert 10 * max(circuits) <= 9 * size
            maxima[parity] = max(maxima[parity], max(circuits))
        assert maxima[1] == size
        print(f"m={size}: largest widths by parity {maxima}")

    for size in (1, 3, 5):
        b = folded_cycle(size)
        images = [[image(b, mask) for mask in range(1 << size)
                   if bin(mask).count("1") % 2 == parity] for parity in range(2)]
        count = 0
        for a in matchings(list(range(2 * size))):
            assert all(any(widths(a, partner) == [size] for partner in coset)
                       for coset in images)
            count += 1
        print(f"m={size}: both parity classes give a full tour for all {count} A")


if __name__ == "__main__":
    check()
