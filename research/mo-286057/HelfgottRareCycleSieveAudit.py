"""Independent exact checks for the pair-cycle sieve and its cylinder transfer."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(range(len(items)), size)


def check_overflow():
    checked = 0
    for count in range(6):
        for sizes in product(range(1, 5), repeat=count):
            for cutoff in range(1, 7):
                short = tuple(size for size in sizes if size <= cutoff)
                retained = 0
                prefix_expansion = 0
                overflow = 0
                for subset in subsets(short):
                    total = sum(short[i] for i in subset)
                    sign = (-1) ** len(subset)
                    if total <= cutoff:
                        retained += sign
                    if cutoff < total <= 2 * cutoff:
                        overflow += 1
                        last = subset[-1]
                        if total - short[last] <= cutoff and last == len(short) - 1:
                            prefix_expansion += sign
                remainder = int(not short) - retained
                assert remainder == prefix_expansion
                assert abs(remainder) <= overflow
                checked += 1

    # With cutoff 2, the retained sums have opposite signs.
    assert sum((-1) ** len(s) for s in subsets((2, 2))
               if 2 * len(s) <= 2) == -1
    assert sum((-1) ** len(s) for s in subsets((1, 1, 1, 1))
               if len(s) <= 2) == 3
    return checked


def cycle_sizes(image, left_mate, right_mate):
    inverse = {target: source for source, target in enumerate(image)}
    pending = set(left_mate)
    sizes = []
    while pending:
        start = min(pending)
        stack = [start]
        component = set()
        closed = True
        while stack:
            port = stack.pop()
            if port in component:
                continue
            component.add(port)
            pending.discard(port)
            if port in left_mate:
                stack.append(left_mate[port])
            else:
                closed = False
            target = image[port]
            if target in right_mate:
                stack.append(inverse[right_mate[target]])
            else:
                closed = False
        if closed:
            sizes.append(len(component) // 2)
    return tuple(sizes)


def check_transcript_and_error():
    # Fix a completed path from the left triple to the right triple.
    mate = {3: 4, 4: 3, 5: 6, 6: 5}
    transcript = {0: 3, 3: 4, 4: 0}
    residual_sources = (1, 2, 5, 6)
    residual_mate = {2: 3, 3: 2}
    conditional = Counter()
    signed = Counter()
    unsigned = Counter()
    unconditional_absence = 0
    for image in permutations(range(7)):
        sizes = cycle_sizes(image, mate, mate)
        unconditional_absence += not sizes
        if any(image[i] != j for i, j in transcript.items()):
            continue
        residual = tuple(residual_sources.index(image[i]) for i in residual_sources)
        assert cycle_sizes(residual, residual_mate, residual_mate) == sizes
        conditional[residual] += 1
        for subset in subsets(sizes):
            total = sum(sizes[i] for i in subset)
            signed[total] += (-1) ** len(subset)
            unsigned[total] += 1
    assert Fraction(unconditional_absence, factorial(7)) == Fraction(4, 5)
    assert len(conditional) == factorial(4) and set(conditional.values()) == {1}
    for j in range(3):
        fj = Fraction(4**j * falling(1, j)**2, falling(4, 2*j))
        uj = Fraction(comb(2*j, j), 4**j)
        aj = -uj / (2*j - 1) if j else uj
        assert Fraction(signed[j], 24) == fj * aj
        assert Fraction(unsigned[j], 24) == fj * uj
    assert 1 + Fraction(signed[1], 24) == Fraction(5, 6)

    # Global density in [1-eta, 1+eta]. A narrower cylinder can
    # gain more than eta after conditioning on the completed path.
    eta = Fraction(1, 4)
    inside = [1 + eta if residual[0] == 0 else 1 - eta for residual in conditional]
    inside_mass = sum(inside)
    outside_density = (factorial(7) - inside_mass) / (factorial(7) - 24)
    assert 1 - eta <= outside_density <= 1 + eta
    narrower_ratio = (sum(x for x, r in zip(inside, conditional) if r[0] == 0)
                      / inside_mass) / Fraction(1, 4)
    assert narrower_ratio == Fraction(10, 7) > 1 + eta

    # Exact signed perturbation: loss on the negative cycle coefficient.
    cycles = [r for r in conditional if cycle_sizes(r, residual_mate, residual_mate)]
    density = {r: 1 + eta if r in cycles else 1 - eta / 5 for r in conditional}
    assert sum(density.values()) == 24
    tilted_absence = sum(v for r, v in density.items() if r not in cycles) / 24
    assert tilted_absence == Fraction(5, 6) - eta / 6
    return len(conditional), narrower_ratio


def check_endpoint_comparison():
    cases = 0
    for n in range(9, 23):
        budget = n // 5
        depletion = 5
        for left in range(n + 1):
            for right in range(n + 1 - left):
                if not left + right:
                    continue
                j = left + right - Fraction(left * right, n)
                gap = depletion + left * right * (
                    Fraction(1, n - budget - 1) - Fraction(1, n))
                correction = Fraction(depletion + 1, n - budget - 1)
                if j <= gap:
                    continue
                for m in range(n - budget, n + 1):
                    for a in range(min(left, m) + 1):
                        for b in range(min(right, m) + 1):
                            if left + right - a - b > depletion:
                                continue
                            mass = b + Fraction((m - b) * a, m - 1)
                            assert mass >= j - gap
                            if b:
                                assert 1 / mass <= 1 / (j - gap)
                            if a:
                                assert Fraction(m - b, m - 1) / mass <= (
                                    1 - Fraction(right, n) + correction) / (j - gap)
                            cases += 1
    return cases


if __name__ == "__main__":
    print(f"Verified {check_overflow():,} ordered size-cutoff expansions and both remainder signs.")
    completions, ratio = check_transcript_and_error()
    print(f"Verified {completions} residual completions, signed tilt, and conditional ratio {ratio}.")
    print(f"Verified {check_endpoint_comparison():,} exact endpoint comparisons.")
