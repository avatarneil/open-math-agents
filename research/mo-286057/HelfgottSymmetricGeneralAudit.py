"""Bridge fixtures and exhaustive odd-order checks for the symmetric join audit."""
from HelfgottSymmetricGeneralJoins import (
    canon,
    gamma_connected,
    join_blocks,
    ncomp,
    set_partitions,
    solve,
    stabilizer,
)


def check_contractions():
    # A bridge between loop-bearing vertices, and a parallel pair that
    # becomes a loop on contraction. Edge 0 is selected in both graphs.
    dumbbell = {0: (0, 1), 1: (0, 0), 2: (1, 1)}
    parallel = {0: (0, 1), 1: (0, 1), 2: (2, 2)}
    examples = (
        (dumbbell, dumbbell, "lift"),
        (dumbbell, parallel, "lift"),
        (
            {**parallel, 3: (3, 3)},
            {**dumbbell, 3: (2, 2)},
            "tight",
        ),
    )
    for left, right, branch in examples:
        m = len(left)
        assert (ncomp(left) + ncomp(right) == m + 1) == (branch == "tight")
        stats = {"lift": 0, "tight": 0}
        glue = solve(left, right, stats)
        assert stats[branch] > 0
        if branch == "lift":
            assert glue[0][0] == 0
        else:
            assert glue[2][0] == 0
        assert set(glue) == set(left)
        assert {edge for edge, _ in glue.values()} == set(right)
        assert gamma_connected(left, right, glue)
    print("Verified three forced contraction fixtures, including bridge peeling.")


def check_odd(N):
    m = N // 2
    root = N - 1
    H = [(2 * i, 2 * i + 1) for i in range(m)] + [(root,)]
    stabilizer_with_root = [h + [root] for h in stabilizer(m)]
    seen = set()
    representatives = []
    for blocks in set_partitions(list(range(N))):
        if any(len(block) == 1 for block in blocks):
            continue
        P = canon(blocks)
        if P in seen:
            continue
        orbit = {canon([[h[x] for x in block] for block in P])
                 for h in stabilizer_with_root}
        seen.update(orbit)
        representatives.append((P, orbit, join_blocks(N, P, H)))
    for P, orbit, p_count in representatives:
        for Q, _, q_count in representatives:
            possible = any(join_blocks(N, R, Q) == 1 for R in orbit)
            assert possible == (p_count + q_count <= m + 2), (P, Q)
    count = len(representatives)
    print(f"Odd N={N}: {len(seen)} partitions, {count**2} orbit pairs verified.")


if __name__ == "__main__":
    check_contractions()
    for N in (3, 5, 7, 9):
        check_odd(N)
