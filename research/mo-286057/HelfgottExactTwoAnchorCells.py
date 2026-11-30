#!/usr/bin/env python3
"""Toy checker for HelfgottExactTwoAnchorCells.html (MO 286057(b), exact block-anchor law).

Pure Python, no third-party packages; about 1 minute.  Exact integer arithmetic throughout.
It checks the two structural lemmas of the note at toy size (cell size s, radius D small)
and the arithmetic of the coarsening and of the tree-trace lower bound.  It does not and
cannot check the asymptotic statements (bad-event exponent, rational bounds in N).

[1] E-replacement identity (Lemma 4).  X is a closed configuration on one exceptional cell
    E (size e) and cells of size s.  Y = all cells within cell-distance 2D of E with all
    pairs among them.  XY is any other closed configuration containing Y literally (outside
    re-drawn, different number of outside cells, no new pair inside Y).  Z is an E-free
    gadget of s-cells with e ports, glued where E was, the same way in both.  Then
        n(X) - n(X[E->Z]) == n(XY) - n(XY[E->Z])
    where n(.) is the multiset of rooted D-ball types (E marked).  "Teeth": keeping only
    radius 2D-1 makes the identity fail, and n(X) != n(XY) in general.
[2] Span stabilization (Lemma 3 input).  For E-free closed configurations of s-cells, the
    span of ball-count vectors over configurations with <= M cells, as M grows (sampled).
[3] Arithmetic: 52*102 = 51*104 = 5304, the leftover bound, and P(102) = 102^2*101^24.
"""
import random
import itertools
from collections import Counter, deque
from fractions import Fraction


# ------------------------------------------------------------------ configurations
class Config:
    """sizes[c] = number of half-edges of cell c; half-edges numbered consecutively;
    pair[x] = partner half-edge.  Cell 0 may be the exceptional cell (flag isE)."""

    def __init__(self, sizes, pair, isE):
        self.sizes = sizes
        self.pair = pair
        self.isE = isE
        self.start = [0]
        for z in sizes:
            self.start.append(self.start[-1] + z)
        self.cell_of = []
        for c, z in enumerate(sizes):
            self.cell_of += [c] * z

    def nbr_half(self, c):
        return range(self.start[c], self.start[c + 1])

    def dist_from(self, c0, limit):
        dist = {c0: 0}
        dq = deque([c0])
        while dq:
            c = dq.popleft()
            if dist[c] >= limit:
                continue
            for x in self.nbr_half(c):
                d = self.cell_of[self.pair[x]]
                if d not in dist:
                    dist[d] = dist[c] + 1
                    dq.append(d)
        return dist


def random_pairing(halfs, rng):
    halfs = list(halfs)
    rng.shuffle(halfs)
    out = {}
    for i in range(0, len(halfs), 2):
        a, b = halfs[i], halfs[i + 1]
        out[a], out[b] = b, a
    return out


def random_config(e, s, c, rng):
    sizes = ([e] if e else []) + [s] * c
    total = sum(sizes)
    assert total % 2 == 0
    p = random_pairing(range(total), rng)
    return Config(sizes, [p[i] for i in range(total)], isE=[True] + [False] * c if e else [False] * c)


# ------------------------------------------------------------------ ball types
def ball_type(X, root, D):
    dist = X.dist_from(root, D)
    cells = list(dist)
    idx = {c: i for i, c in enumerate(cells)}
    n = len(cells)
    A = [[0] * n for _ in range(n)]
    for c in cells:
        for x in X.nbr_half(c):
            y = X.pair[x]
            d = X.cell_of[y]
            if d in idx and x < y:
                i, j = idx[c], idx[d]
                if i == j:
                    A[i][i] += 1
                else:
                    A[i][j] += 1
                    A[j][i] += 1
    attr = [(dist[c], X.isE[c], X.sizes[c]) for c in cells]
    return canon(attr, A)


_COLOURS = {}


def _intern(v):
    """Graph-independent compact colour names (same tuple -> same int in every graph)."""
    return _COLOURS.setdefault(v, len(_COLOURS))


def canon(attr, A):
    n = len(attr)
    # colour refinement with graph-independent colour values, then brute force in classes
    full = [attr[i] + (A[i][i], sum(A[i])) for i in range(n)]
    full = [_intern(v) for v in full]
    for _ in range(n):
        full = [_intern((full[i], tuple(sorted((full[j], A[i][j]) for j in range(n)
                                               if j != i and A[i][j])))) for i in range(n)]
    classes = {}
    for i in range(n):
        classes.setdefault(full[i], []).append(i)
    keys = sorted(classes)
    best = None
    sizes = [len(classes[k]) for k in keys]
    count = 1
    for z in sizes:
        for t in range(2, z + 1):
            count *= t
    if count > 200000:
        raise RuntimeError("ball too symmetric for brute force")
    for perms in itertools.product(*[itertools.permutations(classes[k]) for k in keys]):
        order = [i for p in perms for i in p]
        mat = tuple(A[i][j] for i in order for j in order)
        if best is None or mat < best:
            best = mat
    return (tuple(keys), tuple(sizes), best)


def ball_counts(X, D):
    return Counter(ball_type(X, c, D) for c in range(len(X.sizes)))


def diff(c1, c2):
    out = Counter(c1)
    out.subtract(c2)
    return {k: v for k, v in out.items() if v}


# ------------------------------------------------------------------ surgery pieces
def keep_region_redraw_outside(X, radius, c_out, s, rng):
    """New closed config: cells within `radius` of E (cell 0) with all pairs among them kept
    literally; c_out fresh s-cells; remaining half-edges re-paired at random with no new pair
    joining two kept cells."""
    dist = X.dist_from(0, radius)
    keep = sorted(dist)
    sizes = [X.sizes[c] for c in keep] + [s] * c_out
    isE = [X.isE[c] for c in keep] + [False] * c_out
    Y = Config(sizes, [None] * sum(sizes), isE)
    pos = {c: i for i, c in enumerate(keep)}
    old2new = {}
    for c in keep:
        for t, x in enumerate(X.nbr_half(c)):
            old2new[x] = Y.start[pos[c]] + t
    pair = {}
    dangling = []
    for c in keep:
        for x in X.nbr_half(c):
            y = X.pair[x]
            if X.cell_of[y] in pos:
                pair[old2new[x]] = old2new[y]
            else:
                dangling.append(old2new[x])
    outside = list(range(Y.start[len(keep)], Y.start[-1]))
    if (len(dangling) + len(outside)) % 2 or len(outside) < len(dangling):
        return None
    rng.shuffle(outside)
    for a in dangling:                      # each dangling half-edge to an outside one
        b = outside.pop()
        pair[a], pair[b] = b, a
    pair.update(random_pairing(outside, rng))
    Y.pair = [pair[i] for i in range(sum(sizes))]
    return Y


def replace_E(X, zsizes, zpair, ports):
    """Replace cell 0 (= E, size e) by gadget Z: cells zsizes, internal pairs zpair (on Z
    half-edge indices), and E's half-edge t replaced by Z half-edge ports[t]."""
    e = X.sizes[0]
    rest = list(range(1, len(X.sizes)))
    sizes = [X.sizes[c] for c in rest] + zsizes
    isE = [False] * len(sizes)
    Y = Config(sizes, [None] * sum(sizes), isE)
    off_rest = {}
    for i, c in enumerate(rest):
        for t, x in enumerate(X.nbr_half(c)):
            off_rest[x] = Y.start[i] + t
    zbase = Y.start[len(rest)]
    newE = {X.start[0] + t: zbase + ports[t] for t in range(e)}
    m = dict(off_rest)
    m.update(newE)
    pair = {}
    for x in range(len(X.pair)):
        pair[m[x]] = m[X.pair[x]]
    for a, b in zpair.items():
        pair[zbase + a] = zbase + b
    Y.pair = [pair[i] for i in range(sum(sizes))]
    return Y


def random_gadget(e, s, rng):
    z = max(1, -(-e // s)) + rng.randint(0, 3)
    while (z * s - e) % 2:
        z += 1
    halfs = list(range(z * s))
    rng.shuffle(halfs)
    ports = halfs[:e]
    zpair = random_pairing(halfs[e:], rng)
    return [s] * z, zpair, ports


# ------------------------------------------------------------------ [1]
def check_replacement(D, s, e, trials, rng):
    ok = teeth_fail = ny_differs = 0
    tried = 0
    while tried < trials:
        c = rng.randint(14, 30)
        if (e + s * c) % 2:
            c += 1
        X = random_config(e, s, c, rng)
        XY = keep_region_redraw_outside(X, 2 * D, rng.randint(c, c + 12), s, rng)
        XYbad = keep_region_redraw_outside(X, 2 * D - 1, rng.randint(c, c + 12), s, rng)
        if XY is None or XYbad is None:
            continue
        tried += 1
        zs, zp, ports = random_gadget(e, s, rng)
        lhs = diff(ball_counts(X, D), ball_counts(replace_E(X, zs, zp, ports), D))
        rhs = diff(ball_counts(XY, D), ball_counts(replace_E(XY, zs, zp, ports), D))
        rbad = diff(ball_counts(XYbad, D), ball_counts(replace_E(XYbad, zs, zp, ports), D))
        ok += lhs == rhs
        teeth_fail += lhs != rbad
        ny_differs += ball_counts(X, D) != ball_counts(XY, D)
    print(f"[1] D={D} s={s} e={e}: identity holds {ok}/{trials}; with radius 2D-1 it fails "
          f"{teeth_fail}/{trials}; n(X) != n(XY) in {ny_differs}/{trials}")
    assert ok == trials


# ------------------------------------------------------------------ [2]
def rank_q(rows):
    rows = [list(map(Fraction, r)) for r in rows]
    r = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def check_span(D, s, Ms, samples, rng):
    vecs = []
    seen_types = {}
    dims = []
    for M in Ms:
        c = M
        if (s * c) % 2:
            continue
        for _ in range(samples):
            X = random_config(0, s, c, rng)
            n = ball_counts(X, D)
            for t in n:
                seen_types.setdefault(t, len(seen_types))
            vecs.append(n)
        rows = [[v.get(t, 0) for t in seen_types] for v in vecs]
        # deduplicate rows before exact elimination
        rows = [list(r) for r in {tuple(r) for r in rows}]
        dims.append((M, len(seen_types), rank_q(rows)))
    print(f"[2] D={D} s={s}: (max cells M, ball types seen, span dimension) = {dims}")


# ------------------------------------------------------------------ [3]
def check_arith():
    assert 52 * 102 == 51 * 104 == 5304
    lead = 51 * 102 + 50 * 104 + 100
    P = 102 ** 2 * 101 ** 24
    print(f"[3] S = 52*102 = 51*104 = 5304; leftover cell e <= 51*102+50*104+100 = {lead}; "
          f"P(102) = 102^2*101^24 = {P:.3e}")


if __name__ == "__main__":
    rng = random.Random(286057)
    check_replacement(D=1, s=3, e=4, trials=60, rng=rng)
    check_replacement(D=1, s=4, e=2, trials=60, rng=rng)
    check_replacement(D=2, s=3, e=4, trials=25, rng=rng)
    check_span(D=1, s=3, Ms=[2, 4, 6, 8, 10, 12, 16, 20], samples=250, rng=rng)
    check_span(D=1, s=4, Ms=[1, 2, 3, 4, 5, 6, 8, 10], samples=250, rng=rng)
    check_arith()
