"""Check the capped-profile entropy argument against small labelled matching spaces."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, log, prod

from HelfgottShortWidthCongruence import exact_profile_weights


def matchings(labels):
    if not labels:
        yield ()
        return
    for index in range(1, len(labels)):
        edge = (labels[0], labels[index])
        for rest in matchings(labels[1:index] + labels[index + 1:]):
            yield (edge,) + rest


def profile(blue):
    partner = dict(blue)
    partner.update((v, u) for u, v in blue)
    remaining = set(partner)
    widths = []
    while remaining:
        start = current = min(remaining)
        width = 0
        while True:
            remaining.remove(current)
            remaining.remove(current ^ 1)
            current = partner[current ^ 1]
            width += 1
            if current == start:
                break
        widths.append(width)
    return tuple(sorted(widths))


def uniform_profile(widths):
    m = sum(widths)
    denominator = prod((2*j)**c * factorial(c) for j, c in Counter(widths).items())
    return Fraction(4**m, comb(2*m, m) * denominator)


def finite_labelled_check(m, t, cap):
    # Enumerate the reference and group the actual labelled pins by profile.
    orbits, tests = Counter(), {}
    for blue in matchings(tuple(range(2*m))):
        widths = profile(blue)
        orbits[widths] += 1
        pins = tests.setdefault(widths, Counter())
        for size in range(1, t + 1):
            pins.update(combinations(blue, size))
    reference_total = sum(orbits.values())
    assert all(Fraction(n, reference_total) == uniform_profile(w) for w, n in orbits.items())

    # Refill every short profile with the feasible long profile having largest
    # uniform orbit mass. All feasible fillings give the same pin vector.
    joint = Counter()
    if t == 2:
        r1 = Fraction(2*m, 2*m-1)
        r2 = r1 * Fraction(2*m-2, 2*m-3)
        shorts = {(1,1): r2/8, (2,): r2/4, (1,): r1/2-r2/4}
        shorts[()] = 1-sum(shorts.values())
    else:
        shorts = {tuple(sorted(x for x in w if x <= t)): p for w,p in exact_profile_weights(m,t)}
    assert min(shorts.values()) > 0
    for short, mass in shorts.items():
        options = [w for w in orbits if max(w) <= cap and tuple(x for x in w if x <= t) == short]
        joint[max(options, key=orbits.get)] += mass
    assert sum(joint.values()) == 1
    pins = Counter()
    for widths, mass in joint.items():
        for pin, n in tests[widths].items():
            pins[pin] += mass * n / orbits[widths]
    for size in range(1, t+1):
        assert sum(len(pin) == size for pin in pins) == comb(2*m, 2*size) * prod(range(1, 2*size, 2))
        expected = Fraction(1, prod(2*m-2*i-1 for i in range(size)))
        assert all(p == expected for pin,p in pins.items() if len(pin) == size)
    check_entropy_identity(joint, m, t, cap)
    return len(pins)


def check_entropy_identity(joint, m, t, cap):
    # The change of measure is valid at any positive x, including x=2.
    x = 2
    means = {j: Fraction(x**j if j > t else 1, 2*j) for j in range(1, cap+1)}
    expected_short = sum(p * sum(j for j in w if j <= t) for w, p in joint.items())
    reference_kl = sum(float(p)*log(p/uniform_profile(w)) for w,p in joint.items())
    poisson_kl = 0.0
    for widths, p in joint.items():
        counts = Counter(widths)
        weight = prod(means[j]**count / factorial(count) for j,count in counts.items())
        poisson_kl += float(p)*(log(p/weight) + float(sum(means.values())))
    correction = (m - float(expected_short))*log(x) - float(sum(means.values()))
    correction += log(Fraction(comb(2*m,m),4**m))
    assert abs(reference_kl-poisson_kl-correction) < 1e-11


def test_packing():
    cases = 0
    # Choose integer x to make every mean exact. No root-finding or floating
    # comparison is used for the integer feasibility and deviation tests.
    for t, cap in [(2,4), (2,7), (4,7), (50,52)]:
        for x in [4,6,8]:
            means = {j: Fraction(x**j,2*j) for j in range(t+1,cap+1)}
            m = sum(j*v for j,v in means.items())
            assert m.denominator == 1
            for short in range(t+1):
                counts = {j: v.numerator//v.denominator for j,v in means.items()}
                gap = int(m) - short - sum(j*n for j,n in counts.items())
                counts[cap] += gap
                counts[cap-1] -= gap
                # At small x the bounded correction may exceed a small mean.
                if min(means[cap],means[cap-1]) < t + sum(means) + 1:
                    continue
                assert min(counts.values()) >= 0
                assert sum(j*n for j,n in counts.items()) == m-short
                assert all(abs(counts[j]-means[j]) <= t+sum(means)+1 for j in means)
                cases += 1
    assert cases >= 150
    return cases


if __name__ == "__main__":
    checked = sum(finite_labelled_check(m,2,5) for m in (5,6))
    # A second independent check at t=2 uses the closed orbit count on
    # all short profiles and an arbitrary feasible cap-four refill.
    for m in (8,15,27):
        law = {tuple(sorted(w)): p for w,p in exact_profile_weights(m,2)}
        check_entropy_identity(law,m,2,4)
    print(f"Verified {checked} labelled pins, 3 strength-two entropy identities, and {test_packing()} rounded profiles.")
