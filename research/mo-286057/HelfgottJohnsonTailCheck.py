#!/usr/bin/env python3
"""Exact checks of the top Johnson growth step, using only the standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, lcm, prod


def subsets(m, k):
    return [sum(1 << i for i in indices) for indices in combinations(range(m), k)]


@lru_cache(maxsize=None)
def popcount(mask):
    return bin(mask).count("1")


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def projection(m, k):
    """Return coefficients and kernel as integers over a common denominator."""
    coefficients = [Q(1)] * (k + 1)
    for j in reversed(range(k)):
        coefficients[j] = -(k - j) * coefficients[j + 1] / (m - k + 1 - j)
    denominator = lcm(*(c.denominator for c in coefficients))
    integers = [int(c * denominator) for c in coefficients]
    kernel = [sum(integers[j] * comb(d, j) for j in range(d + 1))
              for d in range(k + 1)]
    return integers, kernel, denominator


def check_projection():
    cases = 0
    for m in range(2, 11):
        for k in range(1, min(m // 2, 3) + 1):
            _, kernel, denominator = projection(m, k)
            index = subsets(m, k)
            for a in subsets(m, k - 1):
                containing = [b for b in index if a & b == a]
                for c in index:
                    assert sum(kernel[popcount(b & c)] for b in containing) == 0
            for a, c in product(index, repeat=2):
                entry = sum(kernel[popcount(a & b)] * kernel[popcount(b & c)]
                            for b in index)
                assert entry == denominator * kernel[popcount(a & c)]
            rank = comb(m, k) - comb(m, k - 1)
            assert len(index) * kernel[k] == denominator * rank
            cases += 1
    print(f"Projection identities and exact trace rank: {cases} matrices")


def monochromatic_sets(labels, k):
    blocks = defaultdict(list)
    for i, label in enumerate(labels):
        if label >= 0:
            blocks[label].append(i)
    return tuple(sorted(sum(1 << i for i in indices)
                        for block in blocks.values()
                        for indices in combinations(block, k)))


def score(left, right, kernel):
    return sum(kernel[popcount(a & b)] for a in left for b in right)


def spectra(k, labels, kernel, denominator):
    assignments = set(permutations(labels))
    orbit = Counter(monochromatic_sets(a, k) for a in assignments)
    base = monochromatic_sets(labels, k)
    length = len(assignments)
    energy = Q(score(base, base, kernel), denominator)
    return orbit, base, length, energy


def check_conditional():
    # Assignments can involve ineligible labels (-1) and different cell sizes.
    cases = 0
    for m, k in [(4, 2), (5, 2), (6, 2), (6, 3), (7, 3)]:
        _, kernel, denominator = projection(m, k)
        rank = comb(m, k) - comb(m, k - 1)
        profiles = {(0,) * m, (-1,) * m}
        for a in range(1, m):
            for b in range(1, m - a + 1):
                profiles.add((0,) * a + (1,) * b + (-1,) * (m - a - b))
        laws = [spectra(k, v, kernel, denominator) for v in sorted(profiles)]
        for (_, left, _, e_left), (right_orbit, _, count, e_right) in product(laws, repeat=2):
            # Equivariance fixes the first assignment without changing the moment.
            values = [(score(left, right, kernel), n) for right, n in right_orbit.items()]
            assert sum(value * n for value, n in values) == 0
            observed = Q(sum(value**2 * n for value, n in values), denominator**2 * count)
            assert observed == e_left * e_right / rank
            unprojected = len(left) * sum(len(right) * n for right, n in right_orbit.items())
            assert observed <= Q(unprojected, count * rank)
            cases += 1
    print(f"Conditional cross moment and rank ratio: {cases} ordered profile pairs")


def match_colors(cycles):
    colors = [[], [], []]
    offset = 0
    for length in cycles:
        for i in range(length):
            color = 2 if length % 2 and i == length - 1 else i % 2
            colors[color].append((offset + i, offset + (i + 1) % length))
        offset += length
    return [color for color in colors if color]


def abs_kernel(coefficients):
    return [sum(abs(coefficients[j]) * comb(d, j) for j in range(d + 1))
            for d in range(len(coefficients))]


def check_mass(n, s, t, cells, colored_tables):
    # Build the new components from all colors, including ineligible old cells.
    roots = list(range(len(cells)))

    def root(i):
        while roots[i] != i:
            i = roots[i]
        return i

    for table in colored_tables:
        for a, b in table:
            roots[root(a)] = root(b)
    masses = Counter()
    for a, size in enumerate(cells):
        masses[root(a)] += size
    small_mass = sum(size for size in masses.values() if size < t)
    ineligible = sum(size for size in cells if size < s)
    occupied_limit = sum((size // s)**2 for size in masses.values() if size < t)
    confined = []
    for table in colored_tables:
        counts = [value for (a, b), value in table.items()
                  if cells[a] >= s and cells[b] >= s and masses[root(a)] < t]
        assert len(counts) <= occupied_limit <= Q(n * t, s**2)
        confined.append(counts)
    assert sum(map(sum, confined)) >= small_mass - 2 * ineligible
    assert max(map(sum, confined)) >= Q(small_mass - 2 * ineligible, 3)
    return confined


def check_witness(counts, n, s, t, k):
    mass = sum(counts)
    kept = [count for count in counts if count >= 2 * k]
    assert mass - sum(kept) <= (2 * k - 1) * Q(n * t, s**2)
    if not kept:
        return False
    h = sum(comb(count, k) for count in counts)
    lower = Q(sum(kept)**k, 2**k * factorial(k)) * Q(s**2, n * t)**(k - 1)
    assert h >= lower
    if sum(kept) >= Q(mass, 2):
        assert h >= Q(mass**k, 4**k * factorial(k)) * Q(s**2, n * t)**(k - 1)
    return True


def overlap_counts(counts, j):
    """Pairs of witnesses by overlap, as ordered pairs including the diagonal."""
    overlap = [0] * (j + 1)
    for count in counts:
        if count < j:
            continue
        for ell in range(1, j + 1):
            overlap[ell] += comb(count, j) * comb(j, ell) * comb(count - j, j - ell)
    overlap[0] = sum(comb(count, j) for count in counts)**2 - sum(overlap)
    return overlap


def uniform_overlap_upper(n, m, sizes, j, ell):
    pairs = comb(m, j) * comb(j, ell) * comb(m - j, j - ell)
    if not pairs:
        return 0
    if ell:
        r = 2 * j - ell
        assignments = sum(size**r for size in sizes)**2
    else:
        r = 2 * j
        assignments = sum(size**j for size in sizes)**4
    return Q(pairs * assignments, falling(n, 2 * r))


def check_enumeration():
    total = 0
    full_width = set()
    for cycles in [(2, 2, 2), (2, 2, 2, 2), (2, 2, 3), (2, 3, 3)]:
        n = sum(cycles)
        colors = match_colors(cycles)
        for color in colors:
            assert len(set(sum((list(arc) for arc in color), []))) == 2 * len(color)
        blocks = {6: [(2, 2, 2), (3, 2, 1)], 7: [(2, 2, 3), (3, 4)],
                  8: [(2, 2, 2, 2), (3, 3, 2), (4, 4)]}[n]
        for sizes in blocks:
            s = min(size for size in sizes if size >= 2)
            labels = tuple(i for i, size in enumerate(sizes) for _ in range(size))
            cases = [(color_id, k, *projection(len(color), k))
                     for color_id, color in enumerate(colors)
                     for k in range(1, len(color) // 2 + 1)]
            sums = defaultdict(Counter)
            mass_thresholds = {min(n, 2 * s + 1), n}
            eligible_sizes = [size for size in sizes if size >= s]
            # Enumerate label permutations, preserving multiplicities and parity.
            for image in permutations(range(n)):
                parity = sum(a > b for a, b in combinations(image, 2)) % 2
                tables = [Counter((labels[image[a]], labels[image[b]]) for a, b in color)
                          for color in colors]
                confined = {t: check_mass(n, s, t, sizes, tables) for t in mass_thresholds}
                for color_id, k, coefficients, kernel, denominator in cases:
                    color = colors[color_id]
                    roles = [monochromatic_sets(
                        tuple(labels[image[arc[role]]] if sizes[labels[image[arc[role]]]] >= s else -1
                              for arc in color), k) for role in (0, 1)]
                    left, right = roles
                    f = score(left, right, kernel)
                    g = score(left, right, abs_kernel(coefficients))
                    counts = [v for (a, b), v in tables[color_id].items()
                              if sizes[a] >= s and sizes[b] >= s]
                    h = [sum(comb(v, j) for v in counts) for j in range(1, k + 1)]
                    assert abs(f) <= g
                    for t, color_counts in confined.items():
                        check_witness(color_counts[color_id], n, s, t, k)
                    # Bound each lower-level incidence term via extension counts.
                    for j in range(1, k + 1):
                        count = sum(comb(popcount(a & b), j) for a in left for b in right)
                        assert count <= (2 * s)**(2 * (k - j)) * h[j - 1]
                        if j == k:
                            assert count == h[-1]
                    m = len(color)
                    x = Q(s**2, n)
                    # c_j <= (k/m)^(k-j) (k-j)! and ||U||_1 <= N(2s)^(k-1).
                    envelope = factorial(k) * (Q(k * n, m))**k * n * (4 * x)**(k - 1)
                    envelope += sum(factorial(k - j) * (4 * k * n / Q(m) * x)**(k - j)
                                    * h[j - 1] for j in range(1, k + 1))
                    assert Q(g, denominator) <= envelope
                    record = sums[color_id, k]
                    record[parity] += f**2
                    record["g2"] += g**2
                    for j in range(1, k + 1):
                        for ell, count in enumerate(overlap_counts(counts, j)):
                            record[j, ell] += count
                    for a, b in combinations(left, 2):
                        if a & b:
                            continue
                        for c, d in combinations(right, 2):
                            if c & d == 0 and kernel[popcount(a & c)] * kernel[popcount(b & d)]:
                                full_width.add(k)
                                break
                total += 1
            for color_id, k, _, _, _ in cases:
                stats = sums[color_id, k]
                for j in range(1, k + 1):
                    for ell in range(j + 1):
                        bound = uniform_overlap_upper(n, len(colors[color_id]), eligible_sizes, j, ell)
                        assert Q(stats[j, ell], factorial(n)) <= bound
                # Parity conditioning preserves widths <= N-2 by a transposition
                # of two unused source coordinates.
                if 4 * k <= n - 2:
                    assert stats[0] == stats[1]
                # The law with density 1 +/- eps gives a direct weak-transfer test.
                eps = Q(1, 7)
                assert abs(eps * (stats[0] - stats[1])) <= eps * stats["g2"]
    print(f"Matching and mixed pair/triple cases: {total} relabelings")
    assert full_width == {1, 2}
    # At k=25 a single eligible block could contain all 100 endpoints.
    # Choose the same two disjoint index sets on either side, in opposite order.
    k = 25
    _, kernel, _ = projection(2 * k, k)
    selected = ((1 << k) - 1, ((1 << k) - 1) << k)
    pin_count = sum(popcount(mask) for mask in selected * 2)
    assert kernel[0] != 0 and pin_count == 100
    print("Nonzero full-width terms: 4, 8 and 100 pins")


def schedule(c):
    a = Q(1, 10)
    endpoint = (1 + c / 25) / 2 + (25 - c) / 100
    maximum_gap = (25 - c) / 96
    stages = 0
    while a < endpoint:
        b = min(a + maximum_gap, 3 * a / 2, endpoint)
        assert a < b < 1 and b < 2 * a
        assert 25 - 48 * (b - a) > c
        if a <= Q(1, 2):
            assert 48 * (b - 2 * a) < 0
        else:
            assert 48 * (b - 1) < 0
        a = b
        stages += 1
    assert 25 * (2 * endpoint - 1) > c
    return stages, endpoint


def check_asymptotic_algebra():
    # H_j^2 disjoint exponent and overlapping exponent after envelope weighting.
    k = 25
    for j in range(1, k + 1):
        assert (2 * j - 2) + 2 * (k - j) == 2 * k - 2
        for overlap in range(1, j + 1):
            assert (2 * j - overlap - 1) + 2 * (k - j) == 2 * k - overlap - 1
    # The positivity and weak-error ratios reduce to powers of t/N and t/s^2.
    n, t = 10**12, 10**7
    for s in (10**5, 10**8):
        x = Q(s**2, n)
        threshold = n * Q(s**2, t)**(k - 1)
        second_moment = Q(n)**(2 - k) * s**(2 * k - 2)
        assert second_moment / threshold**2 == Q(t, s)**(2 * k - 2) / n**k
        envelope = n**2 * max(1, x**(2 * k - 2))
        assert envelope / threshold**2 == max(Q(t, s**2), Q(t, n))**(2 * k - 2)
        assert second_moment / threshold == Q(t, n)**(k - 1)
    # For m >= eta*N, the rank loss costs eta^(-k) and H^2 costs
    # eta^(-2k). The absolute envelope squared costs at most eta^(-2k),
    # so the weak probability term costs at most eta^(-4k) before slack.
    # A clipped t <= s^(3/2) gives t/s^2 <= s^(-1/2). At a log^B
    # seed with eta = log^(-E), these tests keep every exponent strict.
    for e in (1, 10, 100):
        b = 6 * e
        assert b * (k - 1) > 4 * k * e
        assert Q(b, 2) > e
        assert Q(b, 2) * (k - 1) > k * e
    # A nonvacuous discard test with two dense and two sparse occupied cells.
    assert check_witness([55, 49, 2, 1], 400, 40, 100, 25)
    for c in map(Q, ["24", "24.9", "24.99", "24.999"]):
        stages, endpoint = schedule(c)
        print(f"c={c}: {stages} growth stages, endpoint exponent {endpoint}")


if __name__ == "__main__":
    check_projection()
    check_conditional()
    check_enumeration()
    check_asymptotic_algebra()
