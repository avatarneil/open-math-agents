"""Exact balanced-cut constraints for independent 100-tuple matching images."""

from fractions import Fraction as F
from math import comb, factorial, prod


def pairings(s):
    return prod(range(1, 2 * s, 2))


def cut_counts(m, s):
    """Number of matchings with v internal edges on a fixed 2s-set."""
    return [
        comb(2 * s, 2 * (s - v)) * comb(2 * (m - s), 2 * (s - v))
        * factorial(2 * (s - v)) * pairings(v) * pairings(m - 2 * s + v)
        for v in range(s + 1)
    ]


def cut_envelope(m, s, q=50):
    """Sharp interval under the exact univariate moments, in count units."""
    counts = cut_counts(m, s)
    assert sum(counts) == pairings(m)
    if s <= q:
        return counts[s], counts[s]
    # Set x to the change of the s-th factorial moment. For s=q+2,
    # y is the change of the (s-1)-st factorial moment. Binomial inversion
    # gives count[v] + a*x + b*y >= 0 for all v.
    rows = [
        (count, (-1)**(s - v) * comb(s, v),
         (-1)**(s - 1 - v) * comb(s - 1, v) if v < s and s == q + 2 else 0)
        for v, count in enumerate(counts)
    ]
    assert s in (q + 1, q + 2)
    inequalities = [(c, a) for c, a, b in rows if b == 0]
    # Eliminate y by pairing its lower and upper bounds.
    inequalities += [
        (b * d - e * c, b * f - e * a)
        for c, a, b in rows if b > 0
        for d, f, e in rows if e < 0
    ]
    assert all(c >= 0 for c, a in inequalities if not a)
    lo = max(F(-c, a) for c, a in inequalities if a > 0)
    hi = min(F(-c, a) for c, a in inequalities if a < 0)
    return counts[s] + lo, counts[s] + hi


def shared_cut_bounds(m, s, lo, hi):
    """Upper bound for any pair, and lower bound for iid."""
    total = pairings(m)
    p = F(cut_counts(m, s)[s], total)
    lo, hi = lo / total, hi / total
    sets = comb(2 * m, 2 * s)
    mean = sets * p**2
    return mean, sets * (p * (lo + hi) - lo * hi)



def top_cut_eigenvalue(m, s):
    """Eigenvalue on the two-row constituent labelled (m-s,s)."""
    return F(sum(comb(2 * s, 2 * t) * pairings(t) * pairings(s - t)**2
                 * pairings(m - 2 * s + t) for t in range(s + 1)), pairings(m))


def hamilton_eigenvalue(m, shape):
    return F(prod(2 * j - i for i, row in enumerate(shape) for j in range(row)
                  if i or j), pairings(m))


def hamilton_shapes(m):
    """List every shape with a nonzero Hamiltonian eigenvalue."""
    for a in range(1, m + 1):
        yield (a,) + (1,) * (m - a)
        for b in range(2, min(a, m - a) + 1):
            yield (a, b) + (1,) * (m - a - b)


def check():
    for m in (103, 104):
        cuts = {}
        for s in range(m // 2 + 1):
            lo, hi = cut_envelope(m, s)
            cuts[s] = shared_cut_bounds(m, s, lo, hi)
        upper = sum(cuts[s][1] / (2 if 2 * s == m else 1)
                    for s in range(51, m // 2 + 1))
        coloring_cap = sum(cuts[min(s, m-s)][1] for s in range(m + 1))
        rows_charge = sum(
            (cuts[s][1] - cuts[s][0]) * abs(hamilton_eigenvalue(m, (m - s, s)))
            / top_cut_eigenvalue(m, s)
            for s in range(51, m // 2 + 1)
        )
        column_charge = coloring_cap / (m * (m + 1))
        baseline = hamilton_eigenvalue(m, (m,))
        margin = baseline - rows_charge - column_charge
        remaining = [abs(hamilton_eigenvalue(m, shape))
                     for shape in hamilton_shapes(m)
                     if len(shape) > 2 and shape[0] > 1 and shape[0] < m - 50]
        max_remainder = max(remaining)
        atom_density_cap = pairings(m - 50)
        assert margin > F(3, 40)
        assert max_remainder * (atom_density_cap - 1) > 1
        assert max_remainder * 10**30 < margin
        print(f'N={2*m}: uniform Hamiltonian probability {float(baseline):.8f}')
        print(f'  balanced cut upper (summed, unordered): {float(upper):.8f}')
        print(f'  two-row charge {float(rows_charge):.8f}, '
              f'column charge {float(column_charge):.8f}')
        print(f'  margin {float(margin):.8f}, '
              f'max remaining eigenvalue {float(max_remainder):.8g}')
        print(f'  raw tuple atom cap times remaining eigenvalue '
              f'{float(max_remainder * (atom_density_cap - 1)):.8g}')


if __name__ == '__main__':
    check()
