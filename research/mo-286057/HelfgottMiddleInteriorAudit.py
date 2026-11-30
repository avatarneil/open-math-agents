#!/usr/bin/env python3
"""Independent rational verification. NumPy only proposes fixed G paths."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial as fact, prod, sqrt
from types import SimpleNamespace

from HelfgottMiddleHookBoundaryAudit import decimal_log, entropy, rational_cut, certify_grid

ZERO, ONE = Q(0), Q(1)
MU = Q('.001')


def log_bound(value, coefficient=ONE):
    lo, hi = decimal_log(Q(value))
    return coefficient * (hi if coefficient >= 0 else lo)


def ell(value, sign=1):
    assert value >= 0
    return log_bound(value, sign * value) if value else ZERO


def f2(a, b, beta):
    return (log_bound(2, 1 + a + b - 2 * beta) + ell(a) + ell(b)
            + ell(beta - a - b) + ell(beta, -1))


def slope_upper(gap, retained, displacement):
    return log_bound(gap / (2 * retained), displacement)


def f1_bound(poly, beta, p, xi):
    a0, _ = p
    if xi < 0 or any(a - xi < MU or 1 - a - beta + xi < MU or beta - xi - b < 0
                    for a, b in poly):
        return None
    # Keep the tangent and the convex b-term coupled at each vertex.
    constant = (log_bound(2, 1 - 2 * beta + 2 * xi - a0)
                + ell(1 - beta) + ell(beta, -1) + ell(xi)
                + ell(a0 - xi, -1) + ell(1 - a0 - beta + xi, -1))
    return constant + max(
        slope_upper(1 - a0 - beta + xi, a0 - xi, a - a0)
        + log_bound(2, b) + ell(b) + ell(beta - xi - b)
        for a, b in poly)


def g_bound(poly, beta, p, xi, ups):
    z = beta - xi - ups
    if min(xi, ups, z) < 0 or any(
        1 - a - b - z < MU or (ups > 0 and b - ups < MU)
        or a - xi < b - ups + (MU if ups else 0) for a, b in poly
    ):
        return None
    a0, b0 = p
    r, t, v = a0 - xi, b0 - ups, 1 - a0 - b0 - z
    center = (log_bound(2, v - z) + ell(1 - beta) + ell(beta, -1)
              + ell(r, -1) + ell(t, -1) + ell(v, -1)
              + ell(xi) + ell(ups) + ell(z))
    return center + max(slope_upper(v, r, a - a0) + slope_upper(v, t, b - b0)
                        for a, b in poly)


def f1_candidates(poly, beta, p):
    lo = max(ZERO, max(a + beta - 1 + MU for a, _ in poly))
    hi = min(min(a - MU for a, _ in poly), min(beta - b for _, b in poly))
    if lo > hi:
        return ()
    a, b = p
    v, w = 1 - a - beta, beta - b
    linear = 4 * a + v - w
    discriminant = linear ** 2 - 12 * v * w
    options = [lo, hi]
    if discriminant >= 0:
        for sign in (-1, 1):
            root = Q(str((float(linear) + sign * sqrt(float(discriminant))) / 6))
            options.append(max(lo, min(hi, root)))
    return sorted(set(options))


def cut(poly, slope_a, slope_b, offset):
    """Intersect with slope_a*a + slope_b*b <= offset, retaining degenerate cells."""
    out = set()
    for p, q in zip(poly, poly[1:] + poly[:1]):
        fp = offset - slope_a * p[0] - slope_b * p[1]
        fq = offset - slope_a * q[0] - slope_b * q[1]
        if fp >= 0:
            out.add(p)
        if fp * fq < 0:
            t = fp / (fp - fq)
            out.add(tuple((1 - t) * x + t * y for x, y in zip(p, q)))
    if not out:
        return []
    # Rational half-plane and slope sort by direction around the mean.
    center = tuple(sum(p[i] for p in out) / len(out) for i in range(2))

    def direction(p):
        x, y = p[0] - center[0], p[1] - center[1]
        if x == 0:
            return (1 if y >= 0 else 3), ZERO
        return (0 if x > 0 else 2), y / x

    return sorted(out, key=direction)


def cell(beta, poly, goal):
    a0, b0 = (sum(p[i] for p in poly) / len(poly) for i in range(2))
    center = a0, b0
    candidates = []
    if max(a + b for a, b in poly) <= beta:
        candidates.append((max(f2(a, b, beta) for a, b in poly), 'F2'))
    for x in f1_candidates(poly, beta, center):
        bound = f1_bound(poly, beta, center, x)
        if bound is not None:
            candidates.append((bound, 'F1'))
    if candidates and min(candidates)[0] <= -goal:
        return min(candidates)
    # Reuse the untrusted search heuristic, without any source geometry or scores.
    from HelfgottMiddleInteriorCertificate import choose_G
    path = choose_G(SimpleNamespace(be=beta, mu=MU), poly, float(a0), float(b0))
    if path is not None:
        bound = g_bound(poly, beta, center, *(Q(str(float(v))) for v in path))
        if bound is not None:
            candidates.append((bound, 'G'))
    return min(candidates, default=(ONE, 'none'))


def grid(delta, b_lo, b_hi, a_lo, goal, clip_row=True):
    beta = 1 / (2 + delta)
    mass = 1 - (1 - 2 * delta) * beta
    a_hi = 1 - beta if clip_row else mass - b_lo
    # The initial rectangle covers every shape. Subdivision preserves closed edges.
    stack = [(a_lo, a_hi, b_lo, b_hi, 0)]
    counts = Counter()
    worst = (Q(-99), '')
    worst_box = None
    while stack:
        a, A, b, B, depth = stack.pop()
        poly = cut(cut([(a, b), (A, b), (A, B), (a, B)], -1, 1, ZERO), 1, 1, mass)
        if not poly:
            continue
        result = cell(beta, poly, goal)
        if result[0] <= -goal:
            counts[result[1]] += 1
            if result > worst:
                worst, worst_box = result, (a, A, b, B)
            continue
        assert depth < 20, (delta, result, a, A, b, B)
        p, q = (a + A) / 2, (b + B) / 2
        stack.extend((left, right, low, high, depth + 1)
                     for left, right in [(a, p), (p, A)] for low, high in [(b, q), (q, B)])
    assert counts
    print(f'delta={delta} b=[{float(b_lo)}, {float(b_hi)}] row_clip={clip_row}: '
          f'upper {float(worst[0]):.11g} via {worst[1]}, '
          f'box {tuple(map(float, worst_box))}, {dict(counts)}', flush=True)


def odd(n):
    return prod(range(1, 2 * n, 2))


def exact_t(a, b, c):
    rows = (a, b) + (1,) * c
    doubled = tuple(2 * r for r in rows)
    hooks = prod(r - j + sum(k > j for k in doubled[i + 1:])
                 for i, r in enumerate(doubled) for j in range(r))
    content = prod(abs(2 * j - i) for i, r in enumerate(rows)
                   for j in range(r) if i or j)
    m = sum(rows)
    return Q(content * fact(2 * m), odd(m) * hooks)


@lru_cache(maxsize=None)
def growth(start, end):
    if start == end:
        return ONE
    a, b, c = start
    rows = (a, b) + (1,) * c
    add = [2 * r - i for i, r in enumerate(rows) if not i or rows[i - 1] > r]
    add.append(-len(rows))
    remove = [2 * r - i - 1 for i, r in enumerate(rows)
              if i + 1 == len(rows) or rows[i + 1] < r]
    result = ZERO
    for i, content in enumerate((2 * a, 2 * b - 1, -c - 2)):
        if start[i] < end[i] and content in add:
            more = tuple(v + (j == i) for j, v in enumerate(start))
            weight = Q(prod(content - n for n in remove),
                       prod(content - n for n in add if content != n))
            result += weight * growth(more, end)
    return result


def finite():
    count, best = 0, ZERO
    for m in range(5, 19):
        for a in range(2, m - 2):
            for b in range(2, min(a, m - a - 1) + 1):
                c = m - a - b
                t = exact_t(a, b, c)
                h0 = Q(fact(m - 1) * 2 ** (m - 1), odd(m))
                for A in range(2, a + 1):
                    for K in range(2, min(A, b) + 1):
                        for C in range(1, c + 1):
                            n = A + K + C
                            x, y, z = a - A, b - K, c - C
                            s = m - n
                            if not 1 <= s <= 7:
                                continue
                            P, R, P0, R0 = 2*a+c, 2*b+c, 2*A+C, 2*K+C
                            lower = (Q(comb(s, z) * comb(x+y, x), max(x, y)+1)
                                     * Q(fact(A-1), 2**x * fact(a-1))
                                     * Q(odd(K-1), odd(b-1))
                                     * Q(2**z * fact(C+1), fact(c+1))
                                     * Q(P0*(P0+1)*R0*(R0-1), P*(P+1)*R*(R-1)))
                            gap2 = min(ONE, Q(2*(a-b)+1, 2*(A-K)+1))
                            assert (growth((A,K,C), (a,b,c)) / lower)**2 >= gap2
                            quotient = Q(odd(n), odd(m)) * t / (h0 * lower)
                            exponent_factor = (Q(2)**(x-z-b) *
                                Q(odd(n)*fact(a)*odd(b)*fact(x)*fact(y)*fact(z),
                                  odd(a)*fact(b)*fact(A)*odd(K)*fact(C)*fact(s)))
                            prefactor = (Q(4*m*b*(2*a-2*b+1)*(max(x,y)+1),
                                           P0*(P0+1)*R0*(R0-1))
                                         * Q((c+1)*A*(2*K-1), (C+1)*a*(2*b-1)))
                            assert quotient == exponent_factor * prefactor
                            assert prefactor <= Q(m**5, 600)
                            best = max(best, prefactor / Q(m**5, 600))
                            count += 1
    print(f'{count} exact finite pairs; max prefactor / (m^5/600) {float(best):.8f}', flush=True)


def assembly(delta):
    beta = 1 / (2 + delta)
    cut_at = 1 - 2 * delta

    def F(s):
        return log_bound(2) - entropy(decimal_log, 1-s, s/3, s/3, s/3)[0]

    near_band = log_bound(2, -cut_at * beta) + (1-cut_at*beta) * F(
        beta*(1-cut_at)/(2*(1-cut_at*beta)))
    rates = F(beta/2), F((beta-Q('.1'))/Q('1.8')), near_band
    assert max(rates) < -(Q('.00277') if delta == MU else Q('.0000287'))
    print(f'assembly {delta}: band, near-column (per residual edge), near-band endpoint '
          f'{tuple(map(float, rates))}', flush=True)
    if delta > MU:
        for bmax in (Q('.005'), ZERO):
            rate, loss, _, dual = certify_grid(delta, bmax, 20000)
            assert rate > Q('.0000287') and dual > Q('.09446') and loss < Q('1.84')
            print(f'boundary at bmax={bmax}: rates {float(rate):.10g}, {float(dual):.10g}', flush=True)
    else:
        rational_cut()


def crossing(rate):
    def exponent(m, pi_upper, sign):
        return (Q(20) + Q(5, 12) + sign * (
            log_bound(m, sign * 27) + log_bound(2, sign * 11)
            + log_bound(2 * pi_upper * m, sign * 2)
            + log_bound(2*m+1, sign * Q(1, 2)) + log_bound(600, -sign))
            - rate * m)

    lo, hi = 5000, 100_000_000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if exponent(mid, Q('3.141592653589794'), 1) < 0:
            hi = mid
        else:
            lo = mid
    pi_lo, pi_hi = Q('3.141592653589793'), Q('3.141592653589794')
    assert exponent(5000, pi_lo, -1) > 0
    assert exponent(lo, pi_lo, -1) > 0 and exponent(hi, pi_hi, 1) < 0
    assert Q(59, 2) / hi < rate  # Upper bound on the derivative of the log prefactor.
    print(f'rate {float(rate)}: first crossing at {hi} (exact pins)', flush=True)


if __name__ == '__main__':
    import sys

    finite()
    for delta_text, interior_text, strip_text in [
        ('.001', '.04715', '.01502'), ('.04338', '.02141', '.0000319'),
    ]:
        delta, interior, strip = map(Q, (delta_text, interior_text, strip_text))
        for clip_row in ([True, False] if '--extend' in sys.argv else [True]):
            grid(delta, Q('.005'), (1-(1-2*delta)/(2+delta))/2, Q('.005'), interior, clip_row)
            grid(delta, ZERO, Q('.005'), Q('.0028'), strip, clip_row)
        crossing(interior)
        crossing(strip)
        assembly(delta)
