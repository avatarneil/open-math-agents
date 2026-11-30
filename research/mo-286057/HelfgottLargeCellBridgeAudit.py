"""Exact uniform moments for layered cell bridges (MathOverflow 286057(b)).

Model.  pi is a permutation of [N].  Left cells are subsets of the source
labels, right cells subsets of the target labels.  A bridge of length d is
a sequence of nodes C_0,...,C_d alternating shores, C_0=A and C_d=B fixed,
C_i drawn from a fixed layer i (layers pairwise disjoint and disjoint from
A,B), together with d edges.  Edge i is a pair (u,w), u in the left one of
C_{i-1},C_i and w in the right one, prescribing pi(u)=w.  At every interior
node the two incident edges use distinct labels.  X counts bridges.

Every bridge prescribes d port assignments, and a pair prescribes 2d-j,
where j is the number of shared edges.  Disjoint layers force shared edges
to be position aligned.  Two different edges that reuse a label conflict
(pi injective), so conflicting pairs have probability zero.  The second moment
is computed exactly by a transfer matrix over positions, tracking whether
the node is shared and how many edges are shared.

All cells within a layer are taken of equal size so the count is exact.
"""
from fractions import Fraction
from itertools import permutations
from math import log, prod
import sys

def falling(n, k):
    return prod(range(n - k + 1, n + 1)) if k > 0 else 1

def moments(N, d, sizes, counts):
    """sizes[i], counts[i] for positions 0..d (counts[0]=counts[d]=1).
    Returns (E X, E X^2) exactly under the uniform permutation."""
    s, n = sizes, counts
    EX = Fraction(s[0] * s[d] * prod(n[i] * s[i] * (s[i] - 1) for i in range(1, d)),
                  falling(N, d))
    # dp[state] = {j: weight}; state = (node shared?, last edge shared?)
    # Node factors depend on (in shared, out shared) for shared nodes, so we
    # decide the outgoing edge when leaving a node.
    # Start: node 0 = A shared.  Its factor depends on edge 1 status.
    dp = {}
    a = s[0]
    dp[(True, True)] = {1: a}           # edge 1 shared: q_out = p_out
    dp[(True, False)] = {0: a * (a - 1)}  # (True, x): node0 shared, edge1 status x
    # key: (prev node shared, edge into current node shared)
    for i in range(1, d + 1):
        new = {}
        def add(key, j, w):
            if w == 0:
                return
            new.setdefault(key, {})
            new[key][j] = new[key].get(j, 0) + w
        for (prev_sh, in_sh), jw in dp.items():
            for cur_sh in (False, True):
                if in_sh and not cur_sh:
                    continue
                if i == d and not cur_sh:
                    continue  # B is shared
                if i == d:
                    bb = s[d]
                    f = bb if in_sh else bb * (bb - 1)
                    for j, w in jw.items():
                        add((True, None), j, w * f)
                    continue
                for out_sh in (False, True):
                    if out_sh and not cur_sh:
                        continue
                    si, ni = s[i], n[i]
                    if not cur_sh:
                        f = ni * (ni - 1) * (si * (si - 1)) ** 2
                    else:
                        k = int(in_sh) + int(out_sh)
                        lab = {0: si*(si-1)*(si-2)*(si-3),
                               1: si*(si-1)*(si-2),
                               2: si*(si-1)}[k]
                        f = ni * lab
                    for j, w in jw.items():
                        add((cur_sh, out_sh), j + int(out_sh), w * f)
        dp = new
    EX2 = Fraction(0)
    byj = {}
    for jw in dp.values():
        for j, w in jw.items():
            byj[j] = byj.get(j, 0) + w
    for j, w in byj.items():
        EX2 += Fraction(w, falling(N, 2 * d - j))
    return EX, EX2, byj

def brute(N, d, cells_by_pos, left_pos):
    """Enumerate all permutations; cells_by_pos[i] = list of cells (tuples)."""
    def paths():
        def rec(i, nodes):
            if i > d:
                yield list(nodes); return
            for C in cells_by_pos[i]:
                yield from rec(i + 1, nodes + [C])
        for nodes in rec(0, []):
            # choose labels: per edge, the label in each endpoint
            def erec(i, prev_out, acc):
                if i > d:
                    yield list(acc); return
                L = nodes[i-1] if left_pos[i-1] else nodes[i]
                R = nodes[i] if left_pos[i-1] else nodes[i-1]
                for u in L:
                    for w in R:
                        # label at node i-1 used by this edge:
                        lab_prev = u if left_pos[i-1] else w
                        if prev_out is not None and lab_prev == prev_out:
                            continue
                        lab_cur = w if left_pos[i-1] else u
                        yield from erec(i + 1, lab_cur, acc + [(u, w)])
            yield from erec(1, None, [])
    P = list(paths())
    tot1 = tot2 = 0; cnt = 0
    for perm in permutations(range(N)):
        x = sum(all(perm[u] == w for u, w in p) for p in P)
        tot1 += x; tot2 += x * x; cnt += 1
    return Fraction(tot1, cnt), Fraction(tot2, cnt)

def selfcheck():
    # N=8, d=3: A left {0,1}; layer1 right cells {0,1},{2,3}; layer2 left {2,3},{4,5}; B right {4,5}
    # left labels and right labels are both subsets of [N] (source/target coords).
    cells = [[(0, 1)], [(0, 1), (2, 3)], [(2, 3), (4, 5)], [(4, 5)]]
    left = [True, False, True, False]
    e1, e2 = brute(8, 3, cells, left)
    m1, m2, _ = moments(8, 3, [2, 2, 2, 2], [1, 2, 2, 1])
    assert (e1, e2) == (m1, m2), (e1, e2, m1, m2)
    cells = [[(0, 1, 2)], [(0, 1, 2), (3, 4, 5)], [(6, 7, 8)]]
    left = [True, False, True]
    e1, e2 = brute(9, 2, cells, left)
    m1, m2, _ = moments(9, 2, [3, 3, 3], [1, 2, 1])
    assert (e1, e2) == (m1, m2), (e1, e2, m1, m2)
    return True

ETA = Fraction(1, 256)

def report(label, N, d, sizes, counts):
    EX, EX2, byj = moments(N, d, sizes, counts)
    R = EX2 / EX**2
    fail = 1 - (1 - ETA)**2 / ((1 + ETA) * R)
    print(f"{label}: log10 mu={log(EX.numerator)/log(10)-log(EX.denominator)/log(10):.2f} "
          f"R-1={float(R-1):.3e} failure<= {float(fail):.6f}")
    return R

if __name__ == "__main__":
    print("brute-force agreement:", selfcheck())
    print("limit failure 1-(1-eta)^2/(1+eta) =", 1 - (1-ETA)**2/(1+ETA),
          "=", float(1 - (1-ETA)**2/(1+ETA)))
    N = 10**40
    for b in (10**2, 10**3, 10**4):
        rho = Fraction(1, 2)
        # d=50 left-left: positions even left (24 interior), odd right (25 interior)
        d = 50
        sizes = [b] * (d + 1)
        counts = [1] + [int(rho * N / (24 if i % 2 == 0 else 25) / b) for i in range(1, d)] + [1]
        report(f"two-sided d=50 b=1e{len(str(b))-1}", N, d, sizes, counts)
        d = 49
        sizes = [b] * (d + 1)
        counts = [1] + [int(rho * N / 24 / b) for i in range(1, d)] + [1]
        report(f"two-sided d=49 b=1e{len(str(b))-1}", N, d, sizes, counts)
    # one-large-side: right interior cells are triples / pairs
    for b in (10**2, 10**3, 10**4):
        for sm in (2, 3):
            d = 50
            sizes = [b if i % 2 == 0 else sm for i in range(d + 1)]
            counts = [1] + [int(Fraction(1, 2) * N / (24 if i % 2 == 0 else 25) / sizes[i])
                            for i in range(1, d)] + [1]
            report(f"one-sided d=50 small={sm} b=1e{len(str(b))-1}", N, d, sizes, counts)

def seed_merge_failure(rho_l, rho_r, f, eta=1/256, grid=4000):
    """Bound on P(S_L and S_R not joined) given each big cell fails to reach its
    same-shore seed with probability <= f.  Two routes:
    (i) pigeonhole: bridged label sets overlap once U_L+U_R < (rho_l+rho_r-1)N;
    (ii) X1 = #labels big-left -> big-right (2-port moments, Cantelli) must
        exceed U_L+U_R.  Markov on E U <= f rho N for both."""
    V = (1 + eta) - (1 - eta) ** 2
    best = 1.0
    if rho_l + rho_r > 1:
        best = min(best, f * (rho_l + rho_r) / (rho_l + rho_r - 1))
    mu = rho_l * rho_r
    for k in range(1, grid):
        s = k / grid * (1 - eta)
        v = V / (V + ((1 - eta) - s) ** 2) + f * (rho_l + rho_r) / (s * mu)
        best = min(best, v)
    return best

if __name__ == "__main__":
    f = float(1 - (1 - ETA) ** 2 / (1 + ETA))
    for rho in (1, 0.75, 0.5, 0.3, 0.1, 0.05):
        m = seed_merge_failure(rho, rho, f)
        print(f"seed merge rho={rho}: merge fail<={m:.4f}, opposite-shore pair fail<={2*f+m:.4f}")
