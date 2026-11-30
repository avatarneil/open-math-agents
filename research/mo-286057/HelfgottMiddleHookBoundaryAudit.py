#!/usr/bin/env python3
"""Certify the small-second-row boundary. The default rational cut needs only Python."""
import argparse
from decimal import Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from functools import lru_cache


def atanh_log(value):
    """Rational log enclosure, with range reduction to [1, 2]."""
    def series(x):
        t = (x - 1) / (x + 1)
        partial = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(24))
        return partial, partial + 2 * t ** 49 / (49 * (1 - t * t))

    shift = 0
    while value < 1:
        value *= 2
        shift -= 1
    while value > 2:
        value /= 2
        shift += 1
    lo, hi = series(value)
    a, b = series(Q(2))
    return lo + min(shift * a, shift * b), hi + max(shift * a, shift * b)


_DOWN = Context(prec=44, rounding=ROUND_FLOOR)
_UP = Context(prec=44, rounding=ROUND_CEILING)


@lru_cache(maxsize=8192)
def decimal_log(value):
    """Only logs use Decimal. Enclose conversion and correctly rounded ln."""
    lo = _DOWN.divide(value.numerator, value.denominator)
    hi = _UP.divide(value.numerator, value.denominator)
    return Q(_DOWN.next_minus(_DOWN.ln(lo))), Q(_UP.next_plus(_UP.ln(hi)))


def entropy(log, *parts):
    endpoints = [(p, log(p)) for p in parts if p]
    return (-sum(p * hi for p, (_, hi) in endpoints),
            -sum(p * lo for p, (lo, _) in endpoints))


def binary(log, p):
    assert 0 < p < 1
    return entropy(log, p, 1 - p)


def psi_upper(log, alpha, beta):
    return (1 + alpha - 2 * beta) * log(Q(2))[1] - beta * binary(log, alpha / beta)[0]


def phi_upper(log, alpha, xi, beta):
    p, q = (alpha - xi) / (1 - beta), xi / beta
    coeff = 1 - alpha - 2 * (beta - xi)
    ln2 = log(Q(2))
    return (max(coeff * v for v in ln2) + (1 - beta) * binary(log, p)[1]
            - beta * binary(log, q)[0])


def slope_upper(log, alpha, xi, beta):
    p = (alpha - xi) / (1 - beta)
    return -log(Q(2))[0] + log((1 - p) / p)[1]


def rounding_upper(log, p_lo, p_hi, q_lo, q_hi):
    assert 0 < p_lo <= p_hi < 1 and 0 < q_lo <= q_hi < 1
    ln2_lo, ln2_hi = log(Q(2))
    # 2 ln 2 - H'(p) - H'(q) increases in both arguments.
    lo = 2 * ln2_lo - log((1 - p_lo) / p_lo)[1] - log((1 - q_lo) / q_lo)[1]
    hi = 2 * ln2_hi - log((1 - p_hi) / p_hi)[0] - log((1 - q_hi) / q_hi)[0]
    return max(-lo, hi)


def dual_upper(log, beta, u_max):
    tau = (beta - u_max - Q(1, 200)) / (6 * (1 - u_max))
    assert 0 < tau < Q(1, 4)
    return (1 - u_max) * (log(Q(2))[1] - entropy(log, 1 - 3 * tau, tau, tau, tau)[0])


def rational_cut():
    beta, split, xi = Q(1000, 2001), Q(37, 100), Q(3, 40)
    log = atanh_log
    a_rate = max(psi_upper(log, Q(19, 500), beta), psi_upper(log, split, beta))
    b_rate = phi_upper(log, split, xi, beta)
    slope = slope_upper(log, split, xi, beta)
    rounding = rounding_upper(log, Q('.58'), Q('.86'), Q('.148'), Q('.151'))
    dual = dual_upper(log, beta, Q('.045'))
    assert a_rate < -Q('.02938') and b_rate < -Q('.02480') and slope < -Q('1.05')
    assert rounding < 2 and dual < -Q('.10633')
    print(f'Rational cut (approximate display): A {float(a_rate):.9f}, B {float(b_rate):.9f}, '
          f'B slope {float(slope):.9f}, L {float(rounding):.9f}, dual {float(dual):.9f}')


def certify_grid(delta, bmax, cells):
    # NumPy only proposes xi and has no role in the accepted inequalities.
    from HelfgottMiddleHookBoundary import best_xi_float

    beta, half = 1 / (2 + delta), Q(1, 2)
    left, step = Q('.04'), (1 - beta - Q('.04')) / cells
    slack, rounding = Q('.003'), Q('.001')
    log = decimal_log
    worst, L, used_a = Q(-9), Q(0), 0
    for i in range(cells):
        a0 = left + i * step
        a1 = a0 + step
        branch_a = None
        if a1 + 4 * bmax + rounding <= beta:
            branch_a = max(psi_upper(log, a0 - 2 * rounding, beta), psi_upper(log, a1, beta))

        hi = min(a0 - slack, beta - 4 * bmax - slack)
        branch_b = None
        if hi >= slack:
            proposal = best_xi_float(float(a0), float(beta), float(slack), float(hi))
            xi = min(max(Q(str(round(proposal, 6))), slack), hi)
            branch_b = phi_upper(log, a0, xi, beta) + max(0, slope_upper(log, a0, xi, beta)) * step
        if branch_a is not None and (branch_b is None or branch_a <= branch_b):
            worst = max(worst, branch_a)
            used_a += 1
        else:
            assert branch_b is not None
            p_lo = (a0 - xi) / (1 - beta)
            p_hi = min(1 - (xi - rounding) / (1 - beta), (a1 - xi + rounding) / half)
            L = max(L, rounding_upper(log, p_lo, p_hi, (xi - rounding) / half, xi / beta))
            worst = max(worst, branch_b)

    dual = dual_upper(log, beta, left + bmax)
    return -worst, L, used_a, -dual


def grids():
    cases = [
        ('.001', '.005', 2000, '.02656', '.1063'),
        ('.01', '.005', 2000, '.02082', '.10378'),
        ('.02', '.005', 2000, '.01446', '.10096'),
        ('.04', '.005', 4000, '.00206', '.09539'),
        ('.04338', '.005', 20000, '.0000287', '.09446'),
        ('.001', '.02', 2000, '.02656', '.09558'),
        ('.04338', '.02', 20000, '.0000287', '.08358'),
        ('.04338', '0', 20000, '.0000287', '.09446'),
        ('.001', '.0618', 400, '.0000268', '.06510'),
    ]
    for delta, bmax, cells, g_min, d_min in cases:
        g, L, used_a, gd = certify_grid(Q(delta), Q(bmax), cells)
        print(f'delta={delta} b/m<={bmax} {used_a}/{cells-used_a} cells: '
              f'lifted={float(g):.10f}, L={float(L):.8f}, dual={float(gd):.10f}', flush=True)
        rounding_limit = Q('3.76') if bmax == '.0618' else Q('1.84')
        assert g > Q(g_min) and gd > Q(d_min) and L < rounding_limit, (delta, bmax)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--grid', action='store_true', help='also check the real grid with outward log enclosures')
    args = parser.parse_args()
    rational_cut()
    if args.grid:
        grids()
