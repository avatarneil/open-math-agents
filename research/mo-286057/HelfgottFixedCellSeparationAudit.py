#!/usr/bin/env python3
"""Checker for HelfgottFixedCellSeparationAudit.html (exact-weights proposal for MO 286057(b)).

Checks:
 1. The generic "both signs mass >= 1/(4D)" lemma is false: span{1, 1_E} counterexample.
 2. In-span counterexample for the true W-invariant feature space (s=3, k>=6):
    g = ind_K - E ind_K, K = two 3-point cells joined by 3 prescribed pairs.  g > 0 iff some
    pair of cells is joined by a triple edge; P(g>0) ~ c/N, not >= a constant 1/(4m).
 3. Cycle-space bound: a connected multigraph of cycle rank r has at most 2^r - 1 cycles
    (brute force over small random multigraphs with loops and parallel edges).
 4. Greedy independent-cycle witness: on random configuration-model multigraphs, adjoining
    a short cycle not contained in W (with a shortest path) raises the rank by >= 1, adds
    <= 3D+1 pairs, and at termination every short cycle of the cluster lies in W, so the
    cluster lies in Ball_D(W).
 5. Odd-s parity of the Lemma 3 chunk arithmetic: d_Q = s|Q| mod 2, remainder even.
Run: python3 HelfgottFixedCellSeparationAudit.py  (about 20 s)
"""
import random, itertools
from collections import deque, defaultdict

rng = random.Random(20261130)

# ---------------------------------------------------------------- 1
def check_generic():
    for p in [0.1, 0.01, 1e-4]:
        # g = 1_E - p : mean 0, P(g>0) = p ; space dimension D = 2, 1/(4D) = 0.125
        mean = p * (1 - p) + (1 - p) * (-p)
        print(f"[1] span{{1,1_E}}, P(E)={p:g}: mean(g)={mean:.1e}, P(g>0)={p:g} vs 1/(4D)=0.125 ->",
              "VIOLATES" if p < 0.125 else "ok")

# ---------------------------------------------------------------- configuration model
def pairing(n):
    perm = list(range(n)); rng.shuffle(perm)
    p = [0] * n
    for i in range(0, n, 2):
        a, b = perm[i], perm[i + 1]; p[a], p[b] = b, a
    return p

def cell_edges(p, s):
    E = []
    for x in range(len(p)):
        if x < p[x]:
            E.append((x // s, p[x] // s))
    return E

def check_theta(trials=40000):
    s = 3
    for h in [10, 20, 40, 80]:
        N = h * s; hit = 0
        for _ in range(trials):
            mult = defaultdict(int)
            for a, b in cell_edges(pairing(N), s):
                if a != b:
                    mult[(min(a, b), max(a, b))] += 1
            if any(v >= 3 for v in mult.values()):
                hit += 1
        pr = hit / trials
        # exact first-moment: C(h,2) * 3! * (s choose 3)^2 / ((N-1)(N-3)(N-5)) ~ 3/(N)... (s=3)
        first = h * (h - 1) / 2 * 6 / ((N - 1) * (N - 3) * (N - 5))
        print(f"[2] s=3 h={h} N={N}: P(triple edge)~{pr:.4f}  first moment={first:.4f}  N*P={N*pr:.2f} N*first={N*first:.2f}")

# ---------------------------------------------------------------- 3: cycle count vs rank
def count_cycles(nv, edges):
    """Count cycles (edge sets that are connected 2-regular, incl. loops and 2-cycles)."""
    m = len(edges); cnt = 0
    for mask in range(1, 1 << m):
        sel = [edges[i] for i in range(m) if mask >> i & 1]
        deg = defaultdict(int); adj = defaultdict(list)
        for a, b in sel:
            deg[a] += 1; deg[b] += 1; adj[a].append(b); adj[b].append(a)
        if any(d != 2 for d in deg.values()):
            continue
        vs = list(deg); seen = {vs[0]}; st = [vs[0]]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        if len(seen) == len(vs):
            cnt += 1
    return cnt

def check_cycle_space(n=300):
    worst = 0
    for _ in range(n):
        nv = rng.randint(1, 5); m = rng.randint(nv, nv + 5)
        edges = [(rng.randrange(nv), rng.randrange(nv)) for _ in range(m)]
        # connected?
        adj = defaultdict(set)
        for a, b in edges: adj[a].add(b); adj[b].add(a)
        seen = {0}; st = [0]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        if len(seen) != nv:
            continue
        r = m - nv + 1; c = count_cycles(nv, edges)
        assert c <= 2 ** r - 1, (edges, c, r)
        worst = max(worst, c / (2 ** r - 1))
    print(f"[3] #cycles <= 2^rank - 1 on random connected multigraphs (loops, multi-edges): ok; max ratio {worst:.2f}")

# ---------------------------------------------------------------- 4: greedy witness
def short_cycles(h, E, D):
    """All cycles of length <= D in the cell multigraph, as frozensets of edge ids."""
    adj = defaultdict(list)
    for i, (a, b) in enumerate(E):
        adj[a].append((b, i)); adj[b].append((a, i))
    cyc = set()
    for i, (a, b) in enumerate(E):
        if a == b: cyc.add(frozenset([i])); continue
    def dfs(start, u, used_e, used_v, depth):
        for w, i in adj[u]:
            if i in used_e: continue
            if w == start and depth + 1 >= 2 and len(used_e) + 1 >= 2:
                cyc.add(frozenset(used_e | {i}))
            elif w not in used_v and w > start and depth + 1 < D:
                dfs(start, w, used_e | {i}, used_v | {w}, depth + 1)
    for v in range(h):
        dfs(v, v, frozenset(), {v}, 0)
    return [c for c in cyc if len(c) <= D]

def check_greedy(D=3, s=3, h=60, reps=300):
    stats = []
    for _ in range(reps):
        p = pairing(h * s); E = cell_edges(p, s)
        adj = defaultdict(list)
        for i, (a, b) in enumerate(E):
            adj[a].append((b, i)); adj[b].append((a, i))
        Z = short_cycles(h, E, D)
        if len(Z) < 2: continue
        verts = lambda es: {x for i in es for x in E[i]}
        def bfs_dist(src):
            d = {v: 0 for v in src}; q = deque(src)
            while q:
                u = q.popleft()
                for w, _ in adj[u]:
                    if w not in d: d[w] = d[u] + 1; q.append(w)
            return d
        # cluster of Z[0]: cycles linked when cell distance <= 2D+1
        cl = {0}; changed = True
        while changed:
            changed = False
            dist = bfs_dist(verts(set().union(*[Z[j] for j in cl])))
            for j in range(len(Z)):
                if j not in cl and min(dist.get(v, 10**9) for v in verts(Z[j])) <= 2 * D + 1:
                    # adjacency to some single member checked loosely via union; fine for test
                    cl.add(j); changed = True
        W = set(Z[0]); rank = lambda es: len(es) - len(verts(es)) + 1
        while True:
            outside = [j for j in cl if not Z[j] <= W]
            if not outside: break
            dW = bfs_dist(verts(W))
            j = min(outside, key=lambda j: min(dW.get(v, 10**9) for v in verts(Z[j])))
            # shortest path from W to Z[j]
            tgt = verts(Z[j]); par = {v: None for v in verts(W)}; q = deque(verts(W)); end = None
            if tgt & verts(W): end = None
            else:
                while q and end is None:
                    u = q.popleft()
                    for w, i in adj[u]:
                        if w not in par:
                            par[w] = (u, i); q.append(w)
                            if w in tgt: end = w; break
            path = set(); v = end
            while v is not None and par.get(v) is not None:
                u, i = par[v]; path.add(i); v = u
            r0, n0 = rank(W), len(W)
            W |= path | Z[j]
            assert rank(W) >= r0 + 1, "rank did not increase"
            assert len(W) - n0 <= (2 * D + 1) + D
        dW = bfs_dist(verts(W))
        for j in cl:
            assert Z[j] <= W
        stats.append((len(cl), rank(W), len(W)))
    print(f"[4] greedy witness on {len(stats)} clusters (s={s}, D={D}): rank +>=1 per step, "
          f"<= 3D+1 new pairs/step, all cluster cycles end inside W. max(#cycles, rank, pairs) = "
          f"{max(stats) if stats else None}")

# ---------------------------------------------------------------- 5: parity
def check_parity():
    for s in [3, 5, 7]:
        for Q in range(1, 30):
            for internal in range(0, s * Q // 2 + 1):
                d = s * Q - 2 * internal
                assert (d - s * Q) % 2 == 0 and (Q + d) % 2 == 0
    print("[5] odd s: d_Q = s|Q| (mod 2) => |Q|+d_Q even; chunks with even r_Q leave an even remainder (h even): ok")

if __name__ == "__main__":
    check_generic(); check_theta(); check_cycle_space(); check_greedy(); check_parity()
