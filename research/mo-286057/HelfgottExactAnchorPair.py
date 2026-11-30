"""Exact finite checks for simultaneous matching designs at two fixed anchors."""

from fractions import Fraction as Q
from math import isqrt

from HelfgottGiantDesign import matchings


def matching_profile(red, blue):
    partners = []
    for matching in (red, blue):
        neighbors = dict(matching)
        neighbors.update((y, x) for x, y in matching)
        partners.append(neighbors)
    unseen = set(partners[0])
    sizes = []
    while unseen:
        start = unseen.pop()
        cycle = {start}
        x = start
        while True:
            y = partners[0][x]
            cycle.add(y)
            x = partners[1][y]
            if x == start:
                break
            cycle.add(x)
        unseen.difference_update(cycle)
        sizes.append(len(cycle) // 2)
    return tuple(sorted(sizes))


def solve(matrix, targets):
    rows = [list(row) + [b] for row, b in zip(matrix, targets)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(len(rows)):
            if i != j:
                factor = rows[i][j]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def small_reweighting():
    n = 10
    m = n // 2
    red = [(x, x + 1) for x in range(0, n, 2)]
    other = [(x, (x + 1) % n) for x in range(1, n, 2)]
    assert matching_profile(red, other) == (m,)
    omega = list(matchings(tuple(range(n))))
    # Draw (2,3) with mass 4/9. Split the remaining mass equally
    # between (1,2,2) and (1,4), and convert to density relative to U.
    row = {(2, 3): Q(21, 8), (1, 2, 2): Q(35, 8), (1, 4): Q(35, 32)}
    design = []
    for b in omega:
        p, q = matching_profile(red, b), matching_profile(other, b)
        weight = row.get(p, 0) * row.get(q, 0)
        if weight:
            assert 2 * max(p + q) <= 8
            distances = [min(abs(x-y), n-abs(x-y)) for x, y in b]
            basis = [1] + [distances.count(j) for j in range(1, m)]
            design.append((b, weight / len(omega), basis))
    gram = [[sum(w * f[i] * f[j] for _, w, f in design)
             for j in range(m)] for i in range(m)]
    coefficients = solve(gram, [Q(1)] + [Q(n, n-1)] * (m-1))
    weights = [(b, w * sum(a*x for a, x in zip(coefficients, f)))
               for b, w, f in design]
    assert all(w > 0 for _, w in weights)
    assert sum(w for _, w in weights) == 1
    for x in range(n):
        for y in range(x+1, n):
            assert sum(w for b, w in weights if (x, y) in b) == Q(1, n-1)
    return len(weights)


def square_root_parameter_check(m):
    """Integer powers of two bound the complete marked-error inequality."""
    n, s = 2*m, isqrt(m)
    groups = s // 100
    width = m // groups
    u = width // 3
    q = 2*s
    tail = 2*u - q
    assert 0 < tail <= (n-q)//2
    assert 2*(width + m % groups) <= 202*s
    # binom(n-q,tail) >= ((n-q)/tail)^tail.
    per_box = ((n-q)//tail).bit_length()-1
    log_dimension_lower = tail*per_box - 144*(2+(n+1).bit_length())
    log_n_upper = n.bit_length()
    log_row_upper = groups*(groups.bit_length()+log_n_upper)
    log_v_upper = 1+s*log_n_upper
    # eps^2 <= row^2 N^(q+s)/dimension; p >= N^(-s).
    log_eps_squared = 2*log_row_upper + (q+s)*log_n_upper - log_dimension_lower
    # eps * dim(V)^(5/2) < 1/4 suffices for a positive correction.
    assert log_eps_squared + 5*log_v_upper < -4


if __name__ == "__main__":
    size = small_reweighting()
    powers = range(14, 28)
    for exponent in powers:
        square_root_parameter_check(2**(2*exponent))
    print(f"Positive rational law on {size} matchings; all 45 edge probabilities "
          f"equal 1/9; both component caps are 8. Dyadic bounds passed at "
          f"{len(powers)} square-root scales.")
