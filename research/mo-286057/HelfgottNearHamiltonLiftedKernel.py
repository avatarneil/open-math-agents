#!/usr/bin/env python3
"""Exact rational certificate with a positive mix of two cycle widths.

Run with argument 106 for N=212 or 107 for N=214.
Run with --quick to check all eigenvalues through m=8 against zonal sums.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, log, prod
import sys

from Helfgott206GiantCross import (
    D, b_cell, c_and_norm, conj, hook_dim, removals, shape,
)

SCALE = 1 << 90
B = 50
EPS = F(1, 16)


@lru_cache(None)
def content(part):
    return prod(2*j-i for i, row in enumerate(part) for j in range(row) if i or j)


@lru_cache(None)
def jack_scale(part):
    c, norm = c_and_norm(part)
    return c * norm


@lru_cache(None)
def edges(part):
    """Exact Pieri factors by corner, with a telescoped terminal column."""
    if not part:
        return ()
    if len(part) < 3 or part[2] == 1:
        a, b = part[0], part[1] if len(part) >= 2 else 0
        return tuple((shape(*sub), p) for sub, p in removals(a, b, max(0, len(part)-2), F(1), F))
    cj = conj(part)
    results = []
    for i, row in enumerate(part):
        if i + 1 < len(part) and row == part[i+1]:
            continue
        sub = part[:i] + ((row-1,) if row > 1 else ()) + part[i+1:]
        cjs = conj(sub)
        col = row-1
        factor = prod(b_cell(part, cj, r, col) / b_cell(sub, cjs, r, col) for r in range(i))
        results.append((sub, factor))
    return tuple(results)


@lru_cache(None)
def float_edges(part):
    return tuple((p, float(w)) for p, w in edges(part))


def fixed_weight(lam, nu, shared_cache=None):
    """Return SCALE times a lower bound on the Pieri path sum."""
    cache = {} if shared_cache is None else shared_cache
    cache[nu] = SCALE
    width = len(nu)

    def descend(part):
        if part not in cache:
            total = 0
            for sub, weight in edges(part):
                if len(sub) >= width and all(p >= q for p, q in zip(sub, nu)):
                    total += (descend(sub) * weight.numerator) // weight.denominator
            cache[part] = total
        return cache[part]

    return descend(lam)


def coef_lower(lam, nu, s, cache=None):
    return F(fixed_weight(lam, nu, cache), SCALE * 2**s) * jack_scale(lam) / jack_scale(nu)


@lru_cache(None)
def metric(nu, s, m):
    cap = (1+EPS) * (1 if s <= B else F(D(m-B), D(m-s)))
    return cap * F(factorial(m), factorial(m-s)) * hook_dim(tuple(2*v for v in nu))


@lru_cache(None)
def log_metric(nu, s, m):
    value = metric(nu, s, m) * jack_scale(nu) * 2**s
    return log(value.numerator) - log(value.denominator)


def choose(lam, m, max_s):
    # Pooling all states in one layer computes every path sum once.
    frontier = {lam: 1.0}
    best = (float("inf"), None, None)
    for s in range(max_s + 1):
        for nu, value in frontier.items():
            score = log_metric(nu, s, m) - log(value)
            if score < best[0]:
                best = score, nu, s
        if s == max_s:
            break
        nxt = defaultdict(float)
        for mu, value in frontier.items():
            for nu, w in float_edges(mu):
                nxt[nu] += value*w
        frontier = nxt
    return best[1:]


def survivor_shapes(m):
    yield (m,)
    for a in range(1, m):
        for b in range(1, min(a, m-a) + 1):
            yield (a, b) + (1,)*(m-a-b)
        for b in range(2, min(a, m-a-2) + 1):
            yield (a, b, 2) + (1,)*(m-a-b-2)


def eigen(lam, m, x):
    # Raw lift sums over common pins. A spanning (m-1)-cycle leaves one.
    correction = sum(w * content(nu) / jack_scale(nu) for nu, w in edges(lam))
    return (content(lam) + x * jack_scale(lam) * correction / 2) / D(m)


def validate_small():
    from MatchingAssociationBounds import zee, zonal_spherical

    for m in range(4, 9):
        parts, spherical = zonal_spherical(m)
        survivors = set(survivor_shapes(m))
        for lam in parts:
            expected = sum(
                F(2**m * factorial(m) * weight, 2**len(profile) * zee(profile) * D(m))
                * spherical[lam][profile]
                for profile, weight in [((m,), 1), ((m-1, 1), 2)]
            )
            actual = eigen(lam, m, F(2)) if lam in survivors else 0
            assert expected == actual, (m, lam)
    print("Exact eigenvalues and omitted sectors agree with zonal sums for m=4 through 8.")


def verify(m, weight):
    assert m > B
    groups = {}
    low = F(0)
    low_cache = {}
    counts = defaultdict(int)
    for lam in survivor_shapes(m):
        k = eigen(lam, m, weight)
        extra = len(lam) >= 3 and lam[2] == 2
        if lam == (m,):
            base = k
            continue
        if not k:
            counts["cancelled"] += 1
            continue
        if m-lam[0] <= B:
            theta = coef_lower(lam, (m-B,), B, low_cache) * F(factorial(m-B), factorial(m))
            assert theta > 0
            low = max(low, abs(k) * EPS**2 / theta)
            counts['low extra' if extra else 'low base'] += 1
        else:
            if extra:
                # A Hamiltonian child exists and is unique.
                child = lam[:2] + (1,)*(len(lam)-2)
                nu, s0 = choose(child, m-1, B-1)
                s = s0 + 1
            else:
                nu, s = choose(lam, m, m)
            charge = abs(k) * metric(nu, s, m) / coef_lower(lam, nu, s)
            groups[nu] = max(groups.get(nu, 0), charge)
            counts['high extra' if extra else 'high base'] += 1
    high = sum(groups.values())
    lower = (base - high - low) / max(1, weight)
    print(f'{m=}, {weight=}, {dict(counts)}, {len(groups)} groups')
    print(f'base={float(base):.12f}, high={float(high):.12f}, low={float(low):.12g}')
    millionths = lower * 10**6
    print(f'probability lower ≥ {millionths.numerator // millionths.denominator}/1000000')
    return lower


if __name__ == '__main__':
    if sys.argv[1:] == ["--quick"]:
        validate_small()
    else:
        assert verify(int(sys.argv[1]) if len(sys.argv) > 1 else 106, F(2)) > 0
