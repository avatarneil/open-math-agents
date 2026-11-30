"""Exact interval certificates and a breadth-first search regression example."""

from collections import deque
from fractions import Fraction as Q
from math import comb

from HelfgottThreeConnectedCutoff import (
    CAP, IMPROVED_U, LOCAL_RATIO, N0, P, higher, loss, survival_score,
)


def startup_bound(n):
    return CAP * n * (Q(300, n - 99) + comb(100, 2) * Q(303, n - 99)**2)


def sharper_startup_bound(n):
    return CAP * n * (Q(150, n - 99) + comb(100, 2) * Q(303, n - 99)**2)


def collision_bound(n, cap):
    addresses = 101 * cap
    return CAP * Q(8 * (cap + 8 * 203) * (addresses + comb(addresses, 2)), n - 7)


def interval_bound(left, right, cap, mean_bound):
    baseline = survival_score(Q(cap, left))
    trace = Q(right, P) + CAP * loss(left) * (IMPROVED_U + higher(left))
    clean = 1 - collision_bound(left, cap)
    conditional = clean * (1 + baseline / survival_score(LOCAL_RATIO))
    conditional -= trace / survival_score(LOCAL_RATIO)
    assert 0 < conditional < 1
    return conditional, (1 - mean_bound(left) / cap) * conditional


def barbell_example():
    # A 97-edge trunk 0--...--97 and a parallel-edge cycle at each end.
    edges = [(i, i + 1) for i in range(97)]
    edges += [(0, 98)] * 2 + [(97, 99)] * 2
    side = [i % 2 for i in range(98)] + [1, 0]
    assert all(side[u] != side[v] for u, v in edges)
    incident = [[] for _ in side]
    for index, (u, v) in enumerate(edges):
        incident[u].append((index, v))
        incident[v].append((index, u))
    assert sorted(map(len, incident)) == [2] * 98 + [3, 3]

    seen_vertices = {48}
    seen_edges = set()
    queue = deque([48])
    collisions = []
    while queue:
        u = queue.popleft()
        for edge, v in incident[u]:
            if edge in seen_edges:
                continue
            seen_edges.add(edge)
            if v in seen_vertices:
                collisions.append(len(seen_edges))
            else:
                seen_vertices.add(v)
                queue.append(v)
    assert collisions == [98, 101], collisions
    return collisions


def main():
    assert Q(31875, 100) < startup_bound(N0) < Q("318.750001")
    assert Q(159375, 1000) < sharper_startup_bound(N0) < Q("159.375001")
    print("101-edge barbell collision queries:", barbell_example())
    ranges = (
        (N0, 10**30, 125_000, Q("0.908344"), Q("0.909505")),
        (10**30, 10**40, 10**6, Q("0.915706"), Q("0.915852")),
        (10**40, 21 * 10**49, 10**8, Q("0.900021"), Q("0.900023")),
        (21 * 10**49, 12 * 10**51, 10**8, Q("0.00319313"), Q("0.00319314")),
    )
    for left, right, cap, target, sharper_target in ranges:
        conditional, unconditional = interval_bound(left, right, cap, startup_bound)
        _, sharper = interval_bound(left, right, cap, sharper_startup_bound)
        assert unconditional > target
        assert sharper > sharper_target
        print(f"[{left:.6g}, {right:.6g}], B={cap:,}: "
              f"{float(conditional):.12f} conditional, "
              f"{float(unconditional):.12f} unconditional, "
              f"{float(sharper):.12f} with sharper startup")


if __name__ == "__main__":
    main()
