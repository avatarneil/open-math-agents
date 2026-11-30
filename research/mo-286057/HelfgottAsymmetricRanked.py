#!/usr/bin/env python3
"""Exact finite checks for the signed kernel and its asymmetric comparison."""

from collections import Counter
from fractions import Fraction as Q

from HelfgottJointCyclesAudit import (
    beta,
    blue_matchings,
    candidate_prefixes,
    components,
    kernel_over_scale,
    multiplicity,
    partitions,
    weight,
    h,
)


def prefix_terms(profile, prefix, residual):
    """Return the coefficient times the design density at each strength."""
    m = sum(profile)
    a, last = prefix[:-1], prefix[-1]
    counts = Counter(profile)
    factor = Q(m - residual, last * multiplicity(prefix))
    return [
        factor * beta(residual - u) * kernel_over_scale(m, a, u, counts)
        for u in range(residual + 1)
    ]


def check_profile_norm():
    cases = tied = signed = 0
    for m in range(5, 19):
        for delta in (Q(1, 6), Q(1, 4), Q(2, 5)):
            cutoffs = tuple(range(1, int(delta * m / 2) + 1))
            if not cutoffs:
                continue
            candidates = list(candidate_prefixes(m, delta))
            for profile in partitions(m):
                checks = {}
                for prefix, residual in candidates:
                    k = len(prefix)
                    terms = prefix_terms(profile, prefix, residual)
                    indicator = int(profile[:k] == prefix)
                    assert sum(terms) == indicator
                    for t in cutoffs:
                        row = checks.setdefault((k, t), [Q(0), Q(0), Q(0)])
                        omitted = sum(terms[:t])
                        retained = sum(terms[t:])
                        assert omitted <= 0
                        row[0] += abs(omitted)
                        row[1] += abs(retained)
                        row[2] += indicator
                        tied += int(multiplicity(prefix) > 1 and retained != 0)
                for (k, t), (worst_error, worst_norm, indicator_count) in checks.items():
                    # These suprema over real tests with |F| <= 1 are exact.
                    assert indicator_count <= 1
                    assert worst_norm == indicator_count + worst_error
                    assert worst_error**2 <= Q(32 * t, m) / delta**(2 * k + 3)
                    assert not (worst_error > 0 and indicator_count > 0)
                    signed += int(worst_error > 0)
                    cases += 1
    assert tied and signed
    return cases, tied, signed


def one_factorization(n):
    """Round-robin matchings on labels 0 through n-1 for even n."""
    return [
        ((r, n - 1),) + tuple(
            ((r + j) % (n - 1), (r - j) % (n - 1))
            for j in range(1, n // 2)
        )
        for r in range(n - 1)
    ]


def overlay(red, blue):
    relabel = {v: i for i, v in enumerate(v for pair in red for v in pair)}
    return components(len(red), tuple((relabel[v], relabel[w]) for v, w in blue))


def mean(values):
    return sum(values) / len(values)


def check_asymmetric_rows():
    m, prefix, residual, t = 5, (3,), 2, 1
    anchors = one_factorization(2 * m)
    blue_law = list(blue_matchings(list(range(2 * m))))
    assert Counter(tuple(sorted(edge)) for row in anchors for edge in row) == {
        (v, w): 1 for v in range(2 * m) for w in range(v + 1, 2 * m)
    }
    retained = {
        profile: sum(prefix_terms(profile, prefix, residual)[t:])
        for profile in partitions(m)
    }
    z = sum(retained[p] * weight(p) / h(m) for p in retained)
    raw_rows, rows = [], []
    edge_checks = 0
    for red in anchors:
        profiles = [overlay(red, blue) for blue in blue_law]
        raw_rows.append([int(p[:1] == prefix) for p in profiles])
        row = [retained[p] - z for p in profiles]
        assert sum(row) == 0
        for edge in Counter(e for blue in blue_law for e in blue):
            assert sum(v for v, blue in zip(row, blue_law) if edge in blue) == 0
            edge_checks += 1
        rows.append(row)

    averaged = list(map(mean, zip(*rows)))
    variance = mean([v * v for v in averaged])
    row_norm = mean([v * v for v in rows[0]])
    assert 0 < variance < row_norm
    covariance = [
        mean([x * y for x, y in zip(row, other)])
        for row in rows for other in rows
    ]
    assert variance == mean(covariance)
    for i in range(len(rows)):
        assert covariance[i * len(rows) + i] == row_norm
        for j in range(len(rows)):
            if i != j:
                # The quadratic Taylor bound is an upper bound on exp(-x).
                assert abs(covariance[i * len(rows) + j]) <= row_norm * (
                    1 - Q((t + 1)**2, 24 * m) + Q((t + 1)**4, 2 * (24 * m)**2)
                )
    ordered = sorted(range(len(averaged)), key=lambda i: averaged[i], reverse=True)
    row_error = max(abs(int(p[:1] == prefix) - v) for p, v in retained.items())
    raw_center = Q(1, 6) * h(residual) / h(m)
    flat_checks = 0
    for size in (1, 9, 50, len(blue_law)):
        partner = ordered[:size]
        m_cap = Q(len(blue_law), size)
        assert mean([abs(averaged[i]) for i in partner])**2 <= m_cap * variance
        conditional = [mean([r[i] for r in raw_rows]) for i in partner]
        assert all(abs(v - raw_center - averaged[i]) <= 2 * row_error
                   for v, i in zip(conditional, partner))
        flat_checks += 1
    return len(blue_law), len(covariance), edge_checks, flat_checks


if __name__ == "__main__":
    cases, tied, signed = check_profile_norm()
    print(f"{cases} worst-case signed norm checks, {tied} tied-prefix cases, "
          f"{signed} nonzero omissions")
    matchings, covariances, edges, flat = check_asymmetric_rows()
    print(f"{matchings} partner matchings, {covariances} row covariances, "
          f"{edges} centered edge marginals, {flat} flat partner caps")
