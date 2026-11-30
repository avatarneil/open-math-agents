#!/usr/bin/env python3
"""Numerical companion to HelfgottFixedCells.lean (MO 286057(b), fixed-cell adversary).

Setting.  V has N = h*s points split into h cells of size s (the components of a fixed H;
only the partition matters).  A perfect matching B of V is a pairing of the N "half-edges",
so (cells, B) is a configuration-model multigraph of degree s.  Components of H u B are
components of this multigraph.

Section 1 (surgery).  Draw B uniformly.  Put D = floor(k/2).  Let S* be the cells on a
cycle of length <= D and R the cells within distance D of S*.  Build B1 by
  * keeping every B-pair inside R,
  * giving each dangling half-edge of R its own fresh "buffer" cell,
  * filling bounded chunks (one per R-component, plus fresh chunks) by a random pairing
    repaired by switchings until every cycle through a new pair has length >= D+1.
The script checks literally that R (cells and pairs) and the set of short-cycle cells
are the same for B and B1 (the hypothesis of Lemma 3 in the .lean note).  It checks
hom(F, B) = hom(F, B1) by brute force for random connected patterns F with <= k vertex
nodes, and shows that a cycle-free filler fails that test on every cyclic pattern.  It
compares tr A^j (A = cell quotient matrix): these agree for j <= D and differ beyond.
"Ball mode" is the variant of Lemma 2' (cycles <= 2D+1, radius 2D, new cycles
>= 2D+2).  There the script checks that every radius-D ball near S* is literally the
same and that every other ball is a tree; tr A^j then agrees up to j = 2D+1.

Section 2 (rarity of big clusters).  The mean number of R-components containing two
independent cycles, as h grows.  An unbounded cluster needs one, and the mean decays
like 1/h.

Section 3 (independence).  Suppose one image is Aut(M)-invariant, for some matching M.  Take
any b1, b2 with no edge in common with M.  An explicit g in Aut(M) makes M u g(b1) u b2
connected.  Then flips in Aut(M) make g(b1) u b2 alone a Hamiltonian cycle (Prop. 6).
Also a brute-force check of the bipartite connected-realisation lemma this uses.

Run: python3 HelfgottFixedCells.py   (about 1.5 minutes)
"""
import random
import itertools
from collections import deque, Counter
import numpy as np
import scipy.sparse as sp


# ---------------------------------------------------------------- configurations
def uniform_pairing(n, rng):
    perm = list(range(n))
    rng.shuffle(perm)
    p = [0] * n
    for i in range(0, n, 2):
        a, b = perm[i], perm[i + 1]
        p[a], p[b] = b, a
    return p


def nbrs(p, s, c):
    return [p[x] // s for x in range(c * s, c * s + s)]


def dist_avoiding(p, s, a, b, bad_x, limit, allowed=None):
    """Cell distance a->b in the multigraph minus the pair {bad_x, p[bad_x]}, capped."""
    if a == b:
        return 0
    bad = {bad_x, p[bad_x]}
    seen = {a: 0}
    dq = deque([a])
    while dq:
        c = dq.popleft()
        d = seen[c]
        if d >= limit:
            continue
        for x in range(c * s, c * s + s):
            if x in bad or p[x] < 0:
                continue
            e = p[x] // s
            if allowed is not None and e not in allowed:
                continue
            if e not in seen:
                if e == b:
                    return d + 1
                seen[e] = d + 1
                dq.append(e)
    return limit + 1


def short_cycle_cells(p, s, h, L):
    """Cells lying on a cycle of length <= L (loops length 1, double pairs length 2)."""
    out = set()
    for x in range(h * s):
        y = p[x]
        if y < x:
            continue
        a, b = x // s, y // s
        if a == b:
            out.add(a)
            continue
        if 1 + dist_avoiding(p, s, a, b, x, L - 1) <= L:
            out.add(a)
            out.add(b)
    return out


def multi_bfs(p, s, sources, limit):
    dist = {c: 0 for c in sources}
    dq = deque(sources)
    while dq:
        c = dq.popleft()
        if dist[c] >= limit:
            continue
        for e in nbrs(p, s, c):
            if e not in dist:
                dist[e] = dist[c] + 1
                dq.append(e)
    return dist


def components(p, s, cells):
    cells = set(cells)
    comp, out = {}, []
    for c0 in cells:
        if c0 in comp:
            continue
        stack, part = [c0], []
        comp[c0] = len(out)
        while stack:
            c = stack.pop()
            part.append(c)
            for e in nbrs(p, s, c):
                if e in cells and e not in comp:
                    comp[e] = len(out)
                    stack.append(e)
        out.append(part)
    return out


# ---------------------------------------------------------------- the surgery
def repair(p, s, free, g, rng, allowed):
    """free: half-edges to pair among themselves.  Pair randomly, then switch until no
    cycle of length <= g passes through a new pair.  Distances are computed inside
    `allowed` (the chunk), which is closed under all pairs."""
    free = list(free)
    rng.shuffle(free)
    for i in range(0, len(free), 2):
        a, b = free[i], free[i + 1]
        p[a], p[b] = b, a
    new = set(free)
    for _ in range(200000):
        badx = None
        for x in free:
            y = p[x]
            if y < x:
                continue
            a, b = x // s, y // s
            if a == b or 1 + dist_avoiding(p, s, a, b, x, g - 1, allowed) <= g:
                badx = x
                break
        if badx is None:
            return True
        x, y = badx, p[badx]
        u = rng.choice(free)
        v = p[u]
        if u in (x, y):
            continue
        if rng.random() < 0.5:
            u, v = v, u
        p[x], p[u] = u, x
        p[y], p[v] = v, y
    return False


def surgery(p, s, h, k, rng, r0, mode="sharp"):
    """Lemma 3 surgery, D = floor(k/2).  mode "sharp": S* = cells on cycles of length
    <= D, R = cells within D of S*, new cycles of length >= D+1.  mode "ball" (Lemma 2'):
    cycles of length <= 2D+1, radius 2D, new cycles of length >= 2D+2."""
    D = k // 2
    L, rad = (D, D) if mode == "sharp" else (2 * D + 1, 2 * D)
    star = short_cycle_cells(p, s, h, L)
    dist = multi_bfs(p, s, list(star), rad)
    R = set(dist)
    comps = components(p, s, R)
    q = [-1] * (h * s)
    for x in range(h * s):  # keep all pairs inside R
        if x // s in R and p[x] // s in R:
            q[x] = p[x]
    fresh = [c for c in range(h) if c not in R]
    rng.shuffle(fresh)
    fi = 0
    chunks = []
    for part in comps:
        dang = [x for c in part for x in range(c * s, c * s + s) if q[x] < 0]
        assert all(dist[x // s] == rad for x in dang)
        buf = fresh[fi:fi + len(dang)]
        fi += len(dang)
        for x, c in zip(dang, buf):  # one buffer cell per dangling half-edge
            q[x], q[c * s] = c * s, x
        extra = r0
        if (s * (len(part) + len(buf) + extra)) % 2:
            extra += 1
        more = fresh[fi:fi + extra]
        fi += extra
        chunks.append((set(part) | set(buf) | set(more),
                       [x for c in buf for x in range(c * s + 1, c * s + s)]
                       + [x for c in more for x in range(c * s, c * s + s)]))
    assert fi <= len(fresh), "not enough fresh cells: increase h"
    rest = fresh[fi:]
    while rest:
        size = r0 if len(rest) >= 2 * r0 else len(rest)
        if (s * size) % 2:
            size += 1
        block, rest = rest[:size], rest[size:]
        chunks.append((set(block), [x for c in block for x in range(c * s, c * s + s)]))
    for cells, free in chunks:
        assert repair(q, s, free, L, rng, cells), "repair failed"
    return q, star, R, comps, chunks


def filler(s, h, k, rng, r0):
    """Control: bounded chunks with no cycle of length <= D at all (the Theorem 3 filler)."""
    q = [-1] * (h * s)
    cells = list(range(h))
    while cells:
        size = r0 if len(cells) >= 2 * r0 else len(cells)
        if (s * size) % 2:
            size += 1
        block, cells = cells[:size], cells[size:]
        assert repair(q, s, [x for c in block for x in range(c * s, c * s + s)],
                      k // 2, rng, set(block))
    return q


# ---------------------------------------------------------------- checks
def region(p, s, star, D):
    cells = set(multi_bfs(p, s, list(star), D))
    pairs = frozenset((x, p[x]) for c in cells for x in range(c * s, c * s + s)
                      if p[x] // s in cells)
    return cells, pairs


def quotient(p, s, h):
    rows = [x // s for x in range(h * s)]
    cols = [p[x] // s for x in range(h * s)]
    return sp.csr_matrix((np.ones(h * s), (rows, cols)), shape=(h, h))


def traces(A, jmax):
    out, P = [], sp.identity(A.shape[0], format="csr")
    for _ in range(jmax):
        P = P @ A
        out.append(int(round(P.diagonal().sum())))
    return out


def random_pattern(n, s, rng):
    """Connected pattern on n vertex nodes: an F-cell label per node (blocks of size <= s)
    and a partial matching of B-edges.  Returns (fc, edges, cyclomatic number of Gamma)."""
    while True:
        fc, sizes = [], Counter()
        for _ in range(n):
            opts = [c for c in sizes if sizes[c] < s] + [len(sizes)]
            c = rng.choice(opts)
            fc.append(c)
            sizes[c] += 1
        nodes = list(range(n))
        rng.shuffle(nodes)
        m = rng.randint(1, n // 2)
        edges = [(nodes[2 * i], nodes[2 * i + 1]) for i in range(m)]
        ncell = len(sizes)
        par = list(range(n + ncell))

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for i in range(n):
            par[f(i)] = f(n + fc[i])
        for i, j in edges:
            par[f(i)] = f(j)
        if len({f(x) for x in range(n + ncell)}) == 1:
            cyc = (n + len(edges)) - (n + ncell) + 1  # |E(Gamma)| - |V(Gamma)| + 1
            return fc, edges, cyc


def hom_count(p, s, fc, edges):
    n = len(fc)
    partner = [-1] * n
    for i, j in edges:
        partner[i], partner[j] = j, i
    order, how, seen = [0], [None], {0}
    k = 0
    while k < len(order):  # BFS order: each node forced (partner) or a member of a known cell
        i = order[k]
        k += 1
        j = partner[i]
        if j >= 0 and j not in seen:
            seen.add(j); order.append(j); how.append(('partner', i))
        for j in range(n):
            if fc[j] == fc[i] and j not in seen:
                seen.add(j); order.append(j); how.append(('member', i))
    pos = {v: t for t, v in enumerate(order)}
    checks = [[] for _ in range(n)]  # constraints verified when the later node is placed
    for i, j in edges:
        checks[max(pos[i], pos[j])].append(('pair', i, j))
    for i in range(n):
        for j in range(i):
            if fc[i] == fc[j]:
                checks[max(pos[i], pos[j])].append(('cell', i, j))
    phi = [None] * n

    def ok(t):
        for kind, i, j in checks[t]:
            if kind == 'pair' and p[phi[i]] != phi[j]:
                return False
            if kind == 'cell' and phi[i] // s != phi[j] // s:
                return False
        return True

    def rec(t):
        if t == n:
            return 1
        v = order[t]
        kind, i = how[t]
        if kind == 'partner':
            phi[v] = p[phi[i]]
            return rec(t + 1) if ok(t) else 0
        tot, c = 0, phi[i] // s
        for x in range(c * s, c * s + s):
            phi[v] = x
            if ok(t):
                tot += rec(t + 1)
        return tot

    total = 0
    for x in range(len(p)):
        phi[order[0]] = x
        total += rec(1)
    return total


def check_surgery(s, h, k, r0, seed, npat=0):
    rng = random.Random(seed)
    D = k // 2
    p = uniform_pairing(h * s, rng)
    q, star, R, comps, chunks = surgery(p, s, h, k, rng, r0)
    star_q = short_cycle_cells(q, s, h, D)
    same = star_q == star and region(p, s, star, D) == region(q, s, star, D)
    tp, tq = traces(quotient(p, s, h), D + 2), traces(quotient(q, s, h), D + 2)
    big = max(len(c) for c in components(q, s, range(h))) * s
    bigp = max(len(c) for c in components(p, s, range(h))) * s
    bound = s * max(len(c) for c, _ in chunks)
    print(f"  s={s} k={k} N={h*s}: |S*|={len(star)}, |R|={len(R)} cells in "
          f"{len(comps)} R-components; {len(chunks)} chunks")
    print(f"    R(B) = R(B1) with the same pairs and same short cycles: {same}")
    print(f"    tr A^j, j=1..{D+2}:  B  {tp}\n    {' ' * len(str(D+2))}"
          f"               B1 {tq}   (equal for j <= D: {tp[:D] == tq[:D]})")
    print(f"    largest component: B {bigp}, B1 {big} vertices (chunk bound {bound})")
    good = same and tp[:D] == tq[:D] and big <= bound
    if npat:
        f0 = filler(s, h, k, rng, r0)
        eq = cyc = diff0 = 0
        for _ in range(npat):
            fc, edges, c = random_pattern(rng.randint(2, k), s, rng)
            a, b, z = hom_count(p, s, fc, edges), hom_count(q, s, fc, edges), \
                hom_count(f0, s, fc, edges)
            eq += a == b
            cyc += c > 0
            diff0 += a != z
        print(f"    hom(F, B) = hom(F, B1) for {eq}/{npat} random connected patterns with "
              f"<= {k} vertices ({cyc} cyclic); a cycle-free filler differs on {diff0}")
        good &= eq == npat
    return good


def ball(p, s, c, D):
    cells = set(multi_bfs(p, s, [c], D))
    pairs = frozenset((x, p[x]) for b in cells for x in range(b * s, b * s + s)
                      if p[x] // s in cells)
    return frozenset(cells), pairs


def check_balls(s, h, k, r0, seed):
    """Lemma 2' hypothesis, literally: equal radius-D balls near S*, tree balls elsewhere."""
    rng = random.Random(seed)
    D = k // 2
    p = uniform_pairing(h * s, rng)
    q, star, R, comps, chunks = surgery(p, s, h, k, rng, r0, mode="ball")
    near = set(multi_bfs(p, s, list(star), D))
    near_q = set(multi_bfs(q, s, list(star), D))
    same = near == near_q and all(ball(p, s, c, D) == ball(q, s, c, D) for c in near)

    def tree(X, c):
        cells, pairs = ball(X, s, c, D)
        return sum(1 for (x, y) in pairs if x <= y) == len(cells) - 1
    trees = all(tree(p, c) for c in range(h) if c not in near) and \
        all(tree(q, c) for c in range(h) if c not in near_q)
    tp, tq = traces(quotient(p, s, h), 2 * D + 2), traces(quotient(q, s, h), 2 * D + 2)
    big = max(len(c) for c in components(q, s, range(h))) * s
    print(f"  ball mode s={s} k={k} N={h*s}: |R|={len(R)}; near balls equal: {same}; "
          f"other balls trees: {trees}; tr A^j equal for j <= 2D+1: {tp[:-1] == tq[:-1]} "
          f"(j=2D+2: {tp[-1]} vs {tq[-1]}); largest component {big}")
    return same and trees and tp[:-1] == tq[:-1]


def excess_profile(s, h, k, samples, seed):
    """Mean number of R-components containing >= 2 independent cycles."""
    rng = random.Random(seed)
    D = k // 2
    tot = 0
    for _ in range(samples):
        p = uniform_pairing(h * s, rng)
        star = short_cycle_cells(p, s, h, D)
        R = set(multi_bfs(p, s, list(star), D))
        for part in components(p, s, R):
            ps = set(part)
            e = sum(1 for c in part for x in range(c * s, c * s + s)
                    if p[x] // s in ps and p[x] >= x)
            if e - len(part) + 1 >= 2:
                tot += 1
    return tot / samples


# ---------------------------------------------------------------- Section 3
def bip_connected_realisation(a, c):
    """a, c: positive degree lists with equal sum E >= len(a)+len(c)-1.  Returns a list of
    (i, j) edges (a bipartite multigraph) with these degrees which is connected."""
    E = sum(a)
    assert E == sum(c) and E >= len(a) + len(c) - 1 and min(a + c) >= 1
    n = len(a) + len(c) - 1
    ta, tc = [1] * len(a), [1] * len(c)  # tree degrees
    for t, d in ((ta, a), (tc, c)):
        i = 0
        while sum(t) < n:
            if t[i] < d[i]:
                t[i] += 1
            else:
                i += 1
    # bipartite tree with degrees ta, tc (Pruefer-like peeling)
    A = [[ta[i], i] for i in range(len(a))]
    C = [[tc[j], j] for j in range(len(c))]
    edges = []
    while len(A) + len(C) > 2:
        side, other = (A, C) if any(x[0] == 1 for x in A) and len(A) > 1 else (C, A)
        if not any(x[0] == 1 for x in side) or len(side) == 1:
            side, other = other, side
        leaf = next(x for x in side if x[0] == 1)
        hub = max((x for x in other if x[0] >= 2), key=lambda x: x[0], default=None)
        if hub is None:
            hub = other[0]
        edges.append((leaf[1], hub[1]) if side is A else (hub[1], leaf[1]))
        side.remove(leaf)
        hub[0] -= 1
    edges.append((A[0][1], C[0][1]))
    ra = [a[i] - ta[i] for i in range(len(a))]
    rc = [c[j] - tc[j] for j in range(len(c))]
    sa = [i for i in range(len(a)) for _ in range(ra[i])]
    sc = [j for j in range(len(c)) for _ in range(rc[j])]
    edges += list(zip(sa, sc))
    return edges


def connected_bip(edges, na, nc):
    par = list(range(na + nc))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for i, j in edges:
        par[f(i)] = f(na + j)
    return len({f(x) for x in range(na + nc)}) == 1


def brute_bip(maxn, maxd):
    ok = 0
    for na in range(1, maxn + 1):
        for nc in range(1, maxn + 1):
            for a in itertools.product(range(1, maxd + 1), repeat=na):
                for c in itertools.product(range(1, maxd + 1), repeat=nc):
                    if sum(a) != sum(c) or sum(a) < na + nc - 1:
                        continue
                    ed = bip_connected_realisation(list(a), list(c))
                    da, dc = Counter(i for i, _ in ed), Counter(j for _, j in ed)
                    assert all(da[i] == a[i] for i in range(na))
                    assert all(dc[j] == c[j] for j in range(nc))
                    assert connected_bip(ed, na, nc)
                    ok += 1
    return ok


def bounded_cycles_matching(m, rng, lens):
    """A matching b on V = 2m points (M = {2i, 2i+1}) with no common edge with M such that
    M u b is a disjoint union of alternating cycles with lens[] M-edges each."""
    order = list(range(m))
    rng.shuffle(order)
    b = [None] * (2 * m)
    i = 0
    while i < m:
        L = rng.choice(lens)
        if m - i < 2 * L:
            L = m - i
        grp = order[i:i + L]
        i += L
        for t in range(L):  # exit of M-edge grp[t] -> entrance of grp[t+1]
            x, y = 2 * grp[t] + 1, 2 * grp[(t + 1) % L]
            b[x], b[y] = y, x
    return b


def m_cycles(b, m):
    seen, cyc = [False] * m, []
    for e0 in range(m):
        if seen[e0]:
            continue
        cur, x, part = e0, 2 * e0, []
        while not seen[cur]:
            seen[cur] = True
            part.append(cur)
            y = x ^ 1
            z = b[y]
            cur, x = z // 2, z
        cyc.append(part)
    return cyc


def aut_m_connect(m, seed):
    rng = random.Random(seed)
    b1 = bounded_cycles_matching(m, rng, [2, 3, 4, 5])
    b2 = bounded_cycles_matching(m, rng, [2, 3, 4, 5, 6])
    C1, C2 = m_cycles(b1, m), m_cycles(b2, m)
    ed = bip_connected_realisation([len(x) for x in C1], [len(x) for x in C2])
    left = [list(x) for x in C1]
    right = [list(x) for x in C2]
    phi = {}
    for i, j in ed:  # M-edge of b1-cycle i  ->  M-edge of b2-cycle j
        phi[left[i].pop()] = right[j].pop()
    g = [None] * (2 * m)  # g in Aut(M): edge e -> phi(e), orientation kept
    for e, f in phi.items():
        g[2 * e], g[2 * e + 1] = 2 * f, 2 * f + 1
    gb1 = [None] * (2 * m)
    for x in range(2 * m):
        gb1[g[x]] = g[b1[x]]
    def comps(edges_of):
        par = list(range(2 * m))

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for x in range(2 * m):
            for y in edges_of(x):
                par[f(x)] = f(y)
        return [f(x) for x in range(2 * m)]
    lab = comps(lambda x: (x ^ 1, gb1[x], b2[x]))
    ncomp = len(set(lab))  # components of M u g(b1) u b2
    before = sorted(sorted(c) for c in m_cycles(gb1, m))
    flips = 0
    while True:  # Aut(M) flips merging cycles of g(b1) u b2 (images only)
        lab = comps(lambda x: (gb1[x], b2[x]))
        e = next((e for e in range(m) if lab[2 * e] != lab[2 * e + 1]), None)
        if e is None:
            break
        x, y = 2 * e, 2 * e + 1
        u, v = gb1[x], gb1[y]
        gb1[x], gb1[v], gb1[y], gb1[u] = v, x, u, y
        flips += 1
    after = sorted(sorted(c) for c in m_cycles(gb1, m))
    nimg = len(set(lab))
    big1 = max(len(x) for x in m_cycles(gb1, m)) * 2
    assert before == after  # flips keep the M-cycle structure, so stay in the orbit
    return len(C1), len(C2), ncomp, big1, flips, nimg


if __name__ == "__main__":
    print("Section 1: pattern-preserving surgery (D = k/2)")
    ok = check_surgery(s=3, h=3000, k=6, r0=150, seed=1, npat=40)
    ok &= check_surgery(s=4, h=2000, k=6, r0=200, seed=2, npat=25)
    ok &= check_surgery(s=3, h=40000, k=8, r0=400, seed=3)
    ok &= check_surgery(s=5, h=40000, k=6, r0=400, seed=5)
    ok &= check_surgery(s=2, h=20000, k=8, r0=40, seed=4)
    ok &= check_balls(s=3, h=6000, k=4, r0=120, seed=6)
    ok &= check_balls(s=3, h=40000, k=6, r0=900, seed=7)
    print("  largest component of H u B1 as N grows (s=3, k=6, r0=150):")
    for h in (10000, 40000, 160000):
        rng = random.Random(h)
        p = uniform_pairing(3 * h, rng)
        q = surgery(p, 3, h, 6, rng, 150)[0]
        print(f"    N={3*h:6d}: {3 * max(len(c) for c in components(q, 3, range(h)))}")
    print("  all checks passed:", ok)

    print("Section 2: mean number of R-components with >= 2 cycles (s=3, k=6)")
    for h in (2000, 8000, 32000, 128000):
        print(f"  h={h:6d}: {excess_profile(3, h, 6, 30, 10 + h):.3f}")

    print("Section 3: an Aut(M)-invariant image plus any other image is connected")
    print("  bipartite connected realisations checked:", brute_bip(4, 4))
    for m in (500, 5000):
        n1, n2, nc, big1, fl, ni = aut_m_connect(m, m)
        print(f"  N={2*m}: M u b1 has {n1} cycles, M u b2 has {n2} cycles; "
              f"M u g(b1) u b2 has {nc} component(s); after {fl} flips g(b1) u b2 "
              f"alone has {ni} component(s), with M u g(b1) cycles still <= {big1} vertices")
