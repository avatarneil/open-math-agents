"""Check the incidence exploration and the explicit large-q probability bound."""

from fractions import Fraction as Q
from itertools import permutations


def cells(parts):
    result = []
    for size in parts:
        start = len(result)
        cell = tuple(range(start, start + size))
        result.extend([cell] * size)
    return result


def explore(layout, bijection, root, budget, prefer_left):
    # (side, port) distinguishes ports from different shores.
    live = {(0, port) for port in layout[0][root]}
    discovered = {(0, layout[0][root])}
    births = collisions = excess = 0
    degree_limit = max(len(cell) for shore in layout for cell in shore)
    arrivals = [0, 0]
    for t in range(1, budget + 1):
        if not live:
            break
        side, port = (min if prefer_left else max)(live)
        live.remove((side, port))
        opposite = 1 - side
        answer = bijection[side][port]
        arrivals[opposite] += 1
        cell = layout[opposite][answer]
        if (opposite, cell) in discovered:
            live.remove((opposite, answer))
            collisions += 1
        else:
            discovered.add((opposite, cell))
            live.update((opposite, value) for value in cell if value != answer)
            births += len(cell) >= 3
            excess += len(cell) - 2
        assert births <= excess <= (degree_limit-2) * births
        assert len(live) == len(layout[0][root]) + excess - 2 * collisions
        assert degree_limit * min(arrivals) >= t - degree_limit
    return collisions, births, len(live)


def check_uniform(left, right):
    n = sum(left)
    assert n == sum(right)
    degree_limit = max(left + right)
    q = max(sum(size >= 3 for size in shore) for shore in (left, right))
    layout = cells(left), cells(right)
    budget = min(4, n-1)
    count = births = collisions = 0
    for forward in permutations(range(n)):
        reverse = [0]*n
        for x, y in enumerate(forward):
            reverse[y] = x
        for preference in (True, False):
            c, b, _ = explore(layout, (forward, reverse), 0, budget, preference)
            collisions += c
            births += b
            count += 1
    upper_birth = Q(degree_limit*q*budget, n-budget)
    excess_rate = degree_limit * (degree_limit-2) * q
    upper_collision = (degree_limit*budget + Q(excess_rate*budget*(budget-1), 2*(n-budget))) / (n-budget)
    assert Q(births, count) <= upper_birth
    assert Q(collisions, count) <= upper_collision
    return count


def check_constants():
    k = 1024
    e_short = Q(4,k**8) + Q(3,k**4)
    total_collision_loss = 64*(Q(4,k**9) + Q(3,k**2))
    depletion = Q(2,k**12) + Q(8,k**5)
    tails = Q(128,k**4)
    g = 2*(e_short + total_collision_loss + depletion + tails) + Q(768,k**2)
    fail = Q(50,9)*Q(17,16)*g
    assert fail < Q(1,100)
    return fail


if __name__ == "__main__":
    floor = 1-check_constants()
    cases = sum(check_uniform(a, b) for a, b in [
        ([2,2,2], [3,3]), ([3,3], [2,2,2]), ([2,2,2,2], [3,3,2]),
        ([4,2], [2,2,2]), ([5,2], [3,2,2])
    ])
    print(f"Checked {cases} labelled explorations. Guaranteed giant probability above {int(100000*floor)/1000:.3f}%.")
