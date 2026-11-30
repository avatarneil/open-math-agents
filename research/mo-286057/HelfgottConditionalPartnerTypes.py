"""Exact finite checks for HelfgottConditionalPartnerTypes.html (stdlib only)."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for index, second in enumerate(rest):
        for tail in matchings(rest[:index] + rest[index + 1:]):
            yield ((first, second), *tail)


def cap(red, blue, size):
    neighbors = [[] for _ in range(size)]
    for a, b in (*red, *blue):
        neighbors[a].append(b)
        neighbors[b].append(a)
    unseen = set(range(size))
    largest = 0
    while unseen:
        stack = [unseen.pop()]
        count = 0
        while stack:
            vertex = stack.pop()
            count += 1
            for partner in neighbors[vertex]:
                if partner in unseen:
                    unseen.remove(partner)
                    stack.append(partner)
        largest = max(largest, count)
    return largest


def finite_overlay_checks():
    for size in (6, 8, 10):
        states = list(matchings(range(size)))
        rows = [
            frozenset(index for index, blue in enumerate(states)
                      if 10 * cap(red, blue, size) <= 9 * size)
            for red in states
        ]
        degrees = {len(row) for row in rows}
        assert len(degrees) == 1
        assert len(set(rows)) == len(states)
        assert Fraction(len(states) - len(rows[0]), len(states)) == hamiltonian(size)
        print(f"N={size}: {len(states)} matchings, bad degree {len(rows[0])}, distinct rows")
        if size == 6:
            types = {left & right for left, right in product(rows, repeat=2)}
            sizes = Counter(map(len, types))
            assert sizes == {3: 35, 7: 15}
            print(f"  225 ordered 2-contexts give {len(types)} exact types: {dict(sorted(sizes.items()))}")


def hamiltonian(size):
    return prod((Fraction(2 * j, 2 * j + 1) for j in range(1, size // 2)),
                start=Fraction(1))


def full_type_example():
    neighborhoods = (frozenset((0, 1)), frozenset((0, 2)))
    red_target = Fraction(1, 3)
    allowed_means_by_type = {}
    for a, b in product(range(2), repeat=2):
        common = neighborhoods[a] & neighborhoods[b]
        allowed_means_by_type.setdefault(common, set()).add(Fraction(a + b, 2))
    assert all(red_target < min(means) or red_target > max(means)
               for means in allowed_means_by_type.values())
    print("Literal full-type, two-coordinate test fails at red target 1/3.")


if __name__ == "__main__":
    finite_overlay_checks()
    full_type_example()
    assert hamiltonian(102) > Fraction(1, 17)
    print(f"N=102 Hamiltonian proportion: {float(hamiltonian(102)):.12f} > 1/17.")
