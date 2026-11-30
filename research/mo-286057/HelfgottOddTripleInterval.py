"""Exact, standard-library certificate for the odd-cut law on 0 < eps <= 1/16."""

from math import comb

B = 2**50
R = 760  # The certificate covers 0 <= x <= 1/R, where x = t - 1.
P, C = 125, 101  # t0 = 1 + (C/P)x.


def add(*terms):
    result = [0] * max(map(len, terms))
    for term in terms:
        for i, coefficient in enumerate(term):
            result[i] += coefficient
    return result


def scale(poly, factor):
    return [factor * coefficient for coefficient in poly]


def mul(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def powers(poly):
    result = [[1]]
    for _ in range(50):
        result.append(mul(result[-1], poly))
    return result


def positive(poly, label):
    """Certify strict positivity for 0 < x <= 1/R, stripping initial zeros."""
    first = next(i for i, coefficient in enumerate(poly) if coefficient)
    coefficients = poly[first:]
    degree = len(coefficients) - 1
    # Bound each negative term by its value at 1/R and drop positive terms.
    bound = coefficients[0] * R**degree + sum(
        min(0, coefficient) * R**(degree - i)
        for i, coefficient in enumerate(coefficients[1:], 1)
    )
    assert bound > 0, label


def verify():
    # Exact comparisons for the small-cut and many-components bounds.
    assert 20 * (20**49 - 9**49) > 16 * B * 11 * 9**49
    assert 400 * B * 103**8 < 49 * (2**38 - 2) * 400**8

    plus, minus = powers([1, 1]), powers([1, -1])
    low_plus, low_minus = powers([P, C]), powers([P, -C])
    assert 15 * (R + 1)**48 > 17 * (R - 1)**48

    # All atom densities and H, D use K = 4B(1+x)S, S = (1+x)^48+(1-x)^48.
    K = scale(mul(plus[1], add(plus[48], minus[48])), 4 * B)
    q = scale(add(plus[49], scale(minus[49], -1)), 4)  # Numerator of q.
    r2 = scale(plus[1], 8 * B)
    r3 = scale(minus[1], 8 * B)
    rlow = add(
        scale(K, 2), scale(q, -2), scale(plus[1], -6 * B), scale(minus[1], -2 * B)
    )
    assert not any(add(scale(rlow, 4), scale(r2, 3), r3, scale(q, 8), scale(K, -8)))
    for label, density in [('closed', q), ('low', rlow), ('two', r2), ('three', r3)]:
        positive(density, label)
    upper = scale(plus[49], 8 * B)
    lower = scale(mul(plus[1], minus[48]), 8 * B)

    equalities = {
        (2, 2, 0, 49): 'upper',
        (2, 2, 48, 1): 'lower',
        (2, 2, 49, 0): 'upper',
        (3, 2, 0, 48): 'upper',
        (3, 2, 48, 0): 'lower',
        (3, 3, 47, 1): 'lower',
        (3, 3, 48, 0): 'upper',
    }
    seen = set()
    checked = 0
    for h in range(4):
        extensions = 2**(3 - h)
        for l in range(h + 1):
            weights = [
                comb(3 - h, k - l) if 0 <= k - l <= 3 - h else 0
                for k in range(4)
            ]
            low = scale(rlow, weights[0] + weights[1])
            high = add(scale(r2, weights[2]), scale(r3, weights[3]))
            for n in range((100 - h) // 2 + 1):
                factor = extensions * P**n
                # For positive f, increasing f at fixed n increases both
                # unflagged factors. The f = 0 test can see the closed atom.
                for f in sorted({0, 1, n} if n else {0}):
                    i = n - f
                    key = (h, l, i, f)
                    moment = add(
                        mul(low, mul(low_minus[i], low_plus[f])),
                        scale(mul(high, mul(minus[i], plus[f])), P**n),
                        scale(q, factor * 2**(h + i) if f == 0 and l == h else 0),
                    )
                    for edge, gap in (
                        ('lower', add(moment, scale(lower, -factor))),
                        ('upper', add(scale(upper, factor), scale(moment, -1))),
                    ):
                        assert gap[0] == 0, (key, edge)
                        if equalities.get(key) == edge:
                            assert not any(gap), (key, edge)
                            seen.add(key)
                        else:
                            positive(gap, (key, edge))
                    checked += 1
    assert seen == equalities.keys()
    print(f'Passed {checked} cylinder tests, including {len(seen)} polynomial identities.')


if __name__ == '__main__':
    verify()
