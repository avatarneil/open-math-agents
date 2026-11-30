"""Exact ordinary-step and cleanup checks on colored polygon boundary states."""
from fractions import Fraction
from math import comb
from random import Random


def pairings(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for i, partner in enumerate(rest):
        for other in pairings(rest[:i] + rest[i+1:]):
            yield ((first, partner),) + other


def defect(mates):
    unseen = set(mates)
    score = 0
    short = []
    while unseen:
        start = u = next(iter(unseen))
        polygon = []
        while True:
            polygon.append(u // 2)
            unseen.remove(u)
            unseen.remove(u ^ 1)
            u = mates[u ^ 1]
            if u == start:
                break
        if len(polygon) <= 2:
            short.extend(polygon)
            score += 3 - len(polygon)
    return score, short


def expose(mates, side, other, flip):
    updated = mates.copy()
    closures = 0
    for i in (0, 1):
        u, v = 2*side + i, 2*other + (i ^ flip)
        x, y = updated.pop(u), updated.pop(v)
        if x == v:
            closures += 1
        else:
            updated[x], updated[y] = y, x
    return updated, closures


def pure(mates, r):
    return sum(u < v < 2*r for u, v in mates.items())


def potential(r, a):
    return Fraction(4**a, 2*r*comb(2*a, a))


def check(pairs, r):
    mates = dict(pairs)
    mates.update((v, u) for u, v in pairs)
    score, short = defect(mates)
    a = pure(mates, r)
    if score:
        side = short[0]
        others = range(r, 2*r) if side < r else range(r)
        deaths = decreases = 0
        for other in others:
            for flip in (0, 1):
                result, closed = expose(mates, side, other, flip)
                deaths += bool(closed)
                decreases += pure(result, r) < a
                assert closed or defect(result)[0] < score
        assert deaths <= 2*(score+1) and decreases <= 4*a
        return 0
    deaths = births = losses = doubles = 0
    for red in range(r):
        for blue in range(r, 2*r):
            for flip in (0, 1):
                result, closed = expose(mates, red, blue, flip)
                d = a - pure(result, r)
                assert 0 <= d <= 2 and closed <= 1
                if closed:
                    deaths += 1
                else:
                    losses += d
                    doubles += d == 2
                    score_after = defect(result)[0]
                    assert score_after <= 4
                    births += score_after > 0
    n = 2*r*r
    assert deaths == 2*(r-a) and losses == 4*a*a
    assert doubles <= 2*a*a and births <= 12*r
    singles = losses - 2*doubles
    unchanged = n-deaths-singles-doubles
    weighted = sum(k*potential(r-1, a-i) for i, k in enumerate((unchanged,singles,doubles)) if k)
    correction = Fraction(r*doubles, (r-1)*n*4*a*(a-1)) if a >= 2 else 0
    assert weighted / (n*potential(r, a)) == 1-correction
    return 1


if __name__ == '__main__':
    random = Random(286057)
    for r in (2, 3, 4, 7, 11):
        labels = list(range(4*r))
        def samples():
            for _ in range(240):
                random.shuffle(labels)
                yield tuple(zip(labels[::2], labels[1::2]))
        total = clean = 0
        for p in pairings(labels) if r <= 3 else samples():
            total += 1
            clean += check(p, r)
        print(f'{r} sides per color: {total} states, {clean} clean, all passed')
