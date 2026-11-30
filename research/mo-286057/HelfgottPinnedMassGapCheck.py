#!/usr/bin/env python3
"""Exhaustive rational check for N=8, k=2. Run with python3, without -O."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import perm, prod

N = 8
K = 2
M = N // 2
VERTICES = tuple(range(N))


def edge(a, b):
    return tuple(sorted((a, b)))


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for b in rest:
        for completion in matchings([v for v in rest if v != b]):
            yield ((a, b),) + completion


def partners(matching):
    result = [None] * N
    for a, b in matching:
        result[a], result[b] = b, a
    return tuple(result)


def pin_index(weights):
    index = defaultdict(list)
    for matching, weight in weights.items():
        for pins in combinations(matching, K):
            index[pins].append((matching, weight))
    return dict(index)


def pin_masses(index):
    return {pins: sum(weight for _, weight in entries)
            for pins, entries in index.items()}


def partner_law(entries, mass, vertex, partner_maps):
    counts = Counter()
    for matching, weight in entries:
        counts[partner_maps[matching][vertex]] += weight
    return {v: Fraction(weight, mass) for v, weight in counts.items()}


def modal(law):
    return min(law, key=lambda v: (-law[v], v))


def disagreement(left, right):
    return 1 - sum(p * right.get(v, 0) for v, p in left.items())


def rooted_delta(red, blue, partner_maps):
    total = 0
    for r, red_weight in red.items():
        for b, blue_weight in blue.items():
            for root in VERTICES:
                vertex = root
                width = 0
                while True:
                    vertex = partner_maps[b][partner_maps[r][vertex]]
                    width += 1
                    if vertex == root:
                        break
                if width >= K + 2:
                    total += red_weight * blue_weight
    return Fraction(total, N * sum(red.values()) * sum(blue.values()))


def check():
    universe = tuple(matchings(VERTICES))
    partner_maps = {matching: partners(matching) for matching in universe}
    # Distinct positive laws, including a blue tilt by edge rather than atom.
    red = {matching: 1 + 19 * (matching == universe[0]) for matching in universe}
    blue = {matching: 2 + 7 * ((0, 2) in matching) for matching in universe}
    red_total, blue_total = sum(red.values()), sum(blue.values())
    assert all(weight > 0 for weight in red.values())
    assert all(weight > 0 for weight in blue.values())
    assert any(red[r] * blue_total != blue[r] * red_total for r in universe)

    red_index, blue_index = pin_index(red), pin_index(blue)
    red_mass, blue_mass = pin_masses(red_index), pin_masses(blue_index)
    uniform_pin_mass = Fraction(1, prod(N - 2 * i + 1 for i in range(1, K + 1)))
    assert all(Fraction(len(entries), len(universe)) == uniform_pin_mass
               for entries in red_index.values())
    r = {p: Fraction(w, red_total) / uniform_pin_mass for p, w in red_mass.items()}
    q = {p: Fraction(w, blue_total) / uniform_pin_mass for p, w in blue_mass.items()}
    b_red, b_blue = min(r.values()), min(q.values())
    s = prod(Fraction(N - 2 * i, N - 2 * i + 1) for i in range(1, K + 1))
    frame_count = perm(N, 2 * K + 1)

    red_laws = {(p, x): partner_law(entries, red_mass[p], x, partner_maps)
                for p, entries in red_index.items() for x in VERTICES
                if all(x not in pair for pair in p)}
    blue_laws = {(p, x): partner_law(entries, blue_mass[p], x, partner_maps)
                 for p, entries in blue_index.items() for x in VERTICES
                 if all(x not in pair for pair in p)}
    modes = {key: modal(law) for key, law in red_laws.items()}

    weighted_e = red_weighted_e = red_weighted_error = Fraction(0)
    fresh_error = switched_fresh_error = fresh_mismatch = Fraction(0)
    weighted_fresh_error = Fraction(0)
    paired_e = red_pair_disagreement = Fraction(0)
    frames = Counter()
    fresh_geometry = Counter()
    for frame in permutations(VERTICES, 2 * K + 1):
        a, b, c, d, t = frame
        switched = (a, c, b, d, t)
        frames[switched] += 1
        p = tuple(sorted((edge(a, b), edge(c, d))))
        p_switched = tuple(sorted((edge(a, c), edge(b, d))))
        blue_pins = tuple(sorted((edge(b, c), edge(d, t))))
        assert blue_pins == tuple(sorted(edge(*switched[i:i + 2])
                                         for i in range(1, 2 * K, 2)))
        alpha, alpha_switched = red_laws[p, t], red_laws[p_switched, t]
        beta = blue_laws[blue_pins, a]
        e = disagreement(alpha, beta)
        e_switched = disagreement(alpha_switched, beta)
        red_error = 1 - alpha[modes[p, t]]
        blue_error = 1 - max(beta.values())
        assert e >= max(red_error, blue_error)
        pair_disagreement = disagreement(alpha, alpha_switched)
        assert pair_disagreement <= e + e_switched

        weighted_e += r[p] * q[blue_pins] * e
        red_weighted_e += r[p] * e
        red_weighted_error += r[p] * red_error
        paired_e += e + e_switched
        red_pair_disagreement += pair_disagreement

        # For m=4 and k=2, selecting k pins outside the two switched
        # edges forces the full residual matching on each side.
        frame_mismatch = Fraction(0)
        for left, left_weight in red_index[p]:
            fresh = tuple(pair for pair in left if pair not in p)
            fresh_geometry[left, fresh, a] += 1
            wrong = partner_maps[left][a] != modes[fresh, a]
            weighted_fresh_error += r[p] * Fraction(left_weight, red_mass[p]) * wrong
            for right, right_weight in red_index[p_switched]:
                fresh_switched = tuple(pair for pair in right if pair not in p_switched)
                wrong_switched = partner_maps[right][a] != modes[fresh_switched, a]
                mismatch = fresh != fresh_switched
                assert partner_maps[left][a] != partner_maps[right][a]
                assert wrong or wrong_switched or mismatch
                probability = Fraction(left_weight * right_weight,
                                       red_mass[p] * red_mass[p_switched])
                fresh_error += probability * wrong
                switched_fresh_error += probability * wrong_switched
                frame_mismatch += probability * mismatch
        assert frame_mismatch == pair_disagreement
        fresh_mismatch += frame_mismatch

    assert len(frames) == frame_count and set(frames.values()) == {1}
    expected_geometry = {
        (matching, pins, x)
        for matching in universe
        for pins in combinations(matching, K)
        for x in VERTICES if all(x not in pair for pair in pins)
    }
    assert set(fresh_geometry) == expected_geometry
    assert len(set(fresh_geometry.values())) == 1
    assert fresh_error == switched_fresh_error
    assert weighted_fresh_error == red_weighted_error
    assert b_red * fresh_error <= weighted_fresh_error
    assert frame_count <= fresh_error + switched_fresh_error + fresh_mismatch

    delta = rooted_delta(red, blue, partner_maps)
    assert delta == s * weighted_e / frame_count
    assert weighted_e >= b_blue * red_weighted_e
    assert weighted_e >= b_blue * b_red * paired_e / 2
    coupling_factor = Fraction(K * (M - K), M - 2)
    assert fresh_mismatch <= coupling_factor * red_pair_disagreement
    assert frame_count <= (2 + 2 * coupling_factor) * weighted_e / (b_red * b_blue)
    bound = s * b_red * b_blue / (2 + 2 * coupling_factor)
    assert delta >= bound

    print(f"N={N}, k={K}, matchings={len(universe)}, frames={frame_count}")
    print(f"s={s}, red floor={b_red}, blue floor={b_blue}")
    print(f"rooted delta = frame delta = {delta}; mass-gap bound = {bound}")
    print("Modal inequalities and fresh-pin coupling verified.")


if __name__ == "__main__":
    check()
