"""Check the size-budget sieve and its use after fixing complete chains."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial

from HelfgottMixedConnectivity import falling, incidence_labels, profiles


def subset_counts(sizes):
    signed = Counter({0: 1})
    unsigned = Counter({0: 1})
    for size in sizes:
        for total, count in list(signed.items()):
            signed[total + size] -= count
        for total, count in list(unsigned.items()):
            unsigned[total + size] += count
    return signed, unsigned


def check_size_budget():
    cases = 0
    for count in range(8):
        for sizes in combinations_with_replacement(range(1, 7), count):
            for budget in range(1, 11):
                short = tuple(size for size in sizes if size <= budget)
                signed, unsigned = subset_counts(short)
                retained = sum(signed[j] for j in range(budget + 1))
                overflow = sum(unsigned[j] for j in range(budget + 1, 2 * budget + 1))
                assert abs(int(not short) - retained) <= overflow
                cases += 1
    return cases


def check_coefficients():
    checked = 0
    for n, left, right in [(6, 0, 2), (7, 1, 1), (8, 0, 2), (8, 2, 2)]:
        n_left, n_right = (n - 3 * left) // 2, (n - 3 * right) // 2
        signed_totals, unsigned_totals = Counter(), Counter()
        for sizes, mass in profiles(n, left, right).items():
            signed, unsigned = subset_counts(sizes)
            for degree, value in signed.items():
                signed_totals[degree] += mass * value
            for degree, value in unsigned.items():
                unsigned_totals[degree] += mass * value
        for j in range(n // 2 + 1):
            shared = Fraction(4**j * falling(n_left, j) * falling(n_right, j),
                              falling(n, 2 * j))
            unsigned = Fraction(comb(2 * j, j), 4**j)
            signed = unsigned if j == 0 else -unsigned / (2 * j - 1)
            assert Fraction(signed_totals[j], factorial(n)) == shared * signed
            assert Fraction(unsigned_totals[j], factorial(n)) == shared * unsigned
        checked += factorial(n)
    return checked


def cycles(left, right, assignments):
    neighbors = {}
    for source, target in assignments:
        a, b = (0, left[source]), (1, right[target])
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    seen = set()
    count = 0
    for start in neighbors:
        if start in seen:
            continue
        stack = [start]
        component = set()
        while stack:
            node = stack.pop()
            if node in component:
                continue
            component.add(node)
            stack.extend(neighbors[node])
        seen.update(component)
        count += all(node[1] > 0 and len(neighbors[node]) == 2 for node in component)
    return count


def check_transcripts():
    # One triple on each shore. The residual keeps original cell IDs,
    # including the distinguished triple ID 0 on each shore.
    left = right = incidence_labels(7, 1)
    ports = {cell: {i for i, v in enumerate(left) if v == cell} for cell in [1, 2]}
    checked = 0
    for image in permutations(range(7)):
        all_edges = set(enumerate(image))
        expected = cycles(left, right, all_edges)
        for width in range(1, 5):
            for edges in combinations(sorted(all_edges), width):
                used = [{edge[shore] for edge in edges} for shore in (0, 1)]
                if any(used_ports & pair and not pair <= used_ports
                       for used_ports in used for pair in ports.values()):
                    continue
                if cycles(left, right, edges):
                    continue
                rest = all_edges.difference(edges)
                assert cycles(left, right, rest) == expected
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"Checked {check_size_budget():,} pointwise size budgets.")
    print(f"Checked signed and unsigned coefficients over {check_coefficients():,} bijections.")
    print(f"Checked residual cycle preservation on {check_transcripts():,} partial transcripts.")
