"""Independent exact checks for the fragmented-seed capture audit."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, prod
from subprocess import run
from sys import argv, executable

import HelfgottFluctuatingSeedLoads as witness

EPS = F(1, 16)
LOW, HIGH = 1 - EPS, 1 + EPS


def bracket(value, degree):
    """Return rational brackets for a positive root in [0, 2]."""
    assert 0 <= value <= 2**degree
    lo, hi = F(0), F(2)
    for _ in range(65):
        mid = (lo + hi) / 2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid
    return lo, hi


def moments(histogram, max_order):
    # Binomial basis gives all factorial moments after multiplying by j!.
    from math import factorial

    return [
        factorial(j) * sum(mass * comb(x, j) for x, mass in enumerate(histogram))
        for j in range(max_order + 1)
    ]


def check_witness_data():
    for deviations in witness.DEVIATIONS:
        histogram, reference = witness.rational_histogram(deviations)
        load = witness.MIXTURE_LOAD
        assert [m / load**j for j, m in enumerate(moments(histogram, 100))] == reference

    roots = witness.ROOTS
    ordinary = [prod(x - r for r in roots) for x in range(len(roots) + 1)]
    coefficients = [19800, -16200, 6300, -1500, 232, -22, 1]
    for x, value in enumerate(ordinary):
        assert sum(c * prod(x-i for i in range(j))
                   for j, c in enumerate(coefficients)) == value

    load = F(303, 100)
    h = 16200 * load - 17820
    norm = [c * load**j for j, c in enumerate(coefficients)]
    even, odd = norm[2] + norm[4], -norm[3] - norm[5]
    native = defaultdict(F)
    cap = F(0)
    even_cap = F(240000 * load + 94 * 1980, even)
    odd_cap = F(250000 * load + 142 * 1980, odd)
    sextic_cap = F(31000 * load + 64 * 1980, norm[6])
    for (i, j, k), multiplier in witness.read_certificate().items():
        assert multiplier >= 0 and 4*i + 5*j + 6*k <= 94
        cap += multiplier * even_cap**i * odd_cap**j * sextic_cap**k
        if not multiplier:
            continue
        for p in range(i+1):
            a = F(comb(i, p) * norm[2]**p * norm[4]**(i-p), even**i)
            for q in range(j+1):
                b = F(comb(j, q) * (-norm[3])**q * (-norm[5])**(j-q), odd**j)
                term = (p, q, i-p, j-q, k)
                weight = multiplier * a * b
                native[term] += weight
                for index, coefficient in enumerate(norm[2:]):
                    shifted = list(term)
                    shifted[index] += 1
                    native[tuple(shifted)] -= weight * coefficient / h

    gap = F(0)
    for term, weight in native.items():
        assert sum(j * count for j, count in enumerate(term, 2)) <= 100
        gap += weight * (1 if not any(term) else LOW if weight >= 0 else HIGH)
    floor = gap / (1980 * cap / h)
    assert gap > F(1, 20000) and floor > F(7, 10**28)
    print(f"Independent native expansion: gap {float(gap):.10g}, floor {float(floor):.10g}")


def overlap_states(length):
    """Compress all 2^length edge subsets by their path statistics."""
    # Previous edge, shared edges, runs, touched ends, doubly pinned
    # old turns, doubly pinned seed turns.
    states = {(0, 0, 0, 0, 0, 0)}
    for position in range(length):
        updated = set()
        for previous, edges, runs, ends, old2, seed2 in states:
            updated.add((0, edges, runs, ends, old2, seed2))
            updated.add((
                1, edges+1, runs+1-previous,
                ends+int(position in (0, length-1)),
                old2+previous*(position % 2),
                seed2+previous*int(position % 2 == 0),
            ))
        states = updated
    return states


def check_overlaps():
    for k in range(1, 26):
        for _, edges, runs, ends, old2, seed2 in overlap_states(2*k):
            old_hit = edges - old2
            seed_hit = edges - ends - seed2
            assert old2 + seed2 == edges - runs
            assert edges - old_hit - seed_hit == ends - runs
            if 0 < edges < 2*k:
                assert runs >= ends and (runs > ends or ends > 0)
            elif edges == 2*k:
                assert (ends-runs, ends+seed2) == (1, k+1)


def diffuse_excess(width):
    return bracket(HIGH, 100 // width)[1] - 1


def miss_bound(k, kappa):
    width = 2*k
    replicas = 100 // width
    mean = 1 - diffuse_excess(width)**2
    moment = 1 + kappa * diffuse_excess(replicas*width)
    return 1 - bracket(mean**replicas / moment, replicas-1)[0]


def empty_bound(load, kappa):
    from math import factorial

    total = 1 - load
    for order in range(2, 21):
        excess = diffuse_excess(order)
        factor = 1 - excess**2 if order % 2 else 1 + kappa * excess
        total += (-load)**order / factorial(order) * factor
    return total


def check_capture_bounds():
    cases = [
        ("2.31", 1, EPS, "0.00098"), ("2.32", 1, EPS, "0.01070"),
        ("2.5", 25, EPS, "0.02870"), ("3", 25, EPS, "0.31680"),
        ("2.5", 1, F(1), "0.05560"), ("3", 6, F(1), "0.05670"),
    ]
    for load_str, k, kappa, floor in cases:
        load = F(load_str)
        delta = miss_bound(k, kappa)
        success = 1 - 10*(empty_bound(load, kappa) + load*delta)
        assert success > F(floor)
        print(f"Load {load_str}, k={k}: success ≥ {float(success):.10f}")

    for load, floor in [(65, "0.0089"), (100, "0.0892"), (200, "0.1773")]:
        x = (1 - F(floor)) / 10
        delta = miss_bound(25, F(1))
        variance = F(1, load) + diffuse_excess(2)
        assert x > delta and (x-delta)**2 > variance*x*(1-x)

    from math import factorial

    load = F("2.302585093")
    assert sum((-load)**j / factorial(j) for j in range(51)) < F(1, 10)


if __name__ == "__main__":
    check_overlaps()
    check_witness_data()
    check_capture_bounds()
    if "--full" in argv:
        run([executable, witness.__file__], check=True)
