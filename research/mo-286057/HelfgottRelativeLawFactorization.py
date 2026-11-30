#!/usr/bin/env python3
"""Helfgott 286057(b): anchored (stabilizer-invariant) factors never give a
giant-free product.  Exact checker for HelfgottRelativeLawFactorization.html.

Lemma (Hamiltonian triangle).  For partitions p, q of m with
len(p)+len(q) <= m+1 there are perfect matchings X0, X, Y on 2m points with
profile(X0,X)=p, profile(X0,Y)=q and X u Y a single 2m-cycle.  Conversely
len(p)+len(q) <= m+1 is necessary (Euler bound for 3-edge-coloured graphs).

Model ("Z-model"): the Hamiltonian X u Y is a fixed alternating cycle Z on
x-nodes (X-edges) and y-nodes (Y-edges); points = edges of Z; X0 = a perfect
matching ("chords") on the edges of Z.  Chords induce 2-regular multigraphs on
x-nodes (cycle type p) and on y-nodes (cycle type q).

Run:  python3 HelfgottRelativeLawFactorization.py          (default checks)
      python3 HelfgottRelativeLawFactorization.py --brute 8 (exhaustive m<=8)
"""
import sys, random, itertools
from fractions import Fraction
from collections import Counter, defaultdict
sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- Z-model
class Real:
    """A realization: Z-edges with ends (xnode, ynode); chord partner map."""
    def __init__(self):
        self.ends = {}      # edge id -> (xnode, ynode)
        self.chord = {}     # edge id -> partner edge id
        self.nid = 0; self.eid = 0
    def node(self, kind):
        self.nid += 1; return (kind, self.nid)
    def edge(self, x, y):
        self.eid += 1; self.ends[self.eid] = (x, y); return self.eid
    def pair(self, a, b):
        assert a != b
        self.chord[a] = b; self.chord[b] = a
    def subdivide(self, e):
        """Replace Z-edge e=(x,y) by the path y - x' - y' - x.  Returns E1,E2,E3
        with E1={y,x'}, E2={x',y'}, E3={y',x}; e is deleted (chord left dangling)."""
        x, y = self.ends.pop(e)
        xp, yp = self.node('x'), self.node('y')
        return self.edge(xp, y), self.edge(xp, yp), self.edge(x, yp)
    # ---- moves (each keeps X u Y Hamiltonian by construction)
    def move(self, kind, e):
        f = self.chord.pop(e)
        E1, E2, E3 = self.subdivide(e)
        if kind == 'a':   # grow x-cycle(e), new y-loop
            self.pair(E1, f); self.pair(E2, E3)
        elif kind == 'b': # grow y-cycle(e), new x-loop
            self.pair(E3, f); self.pair(E1, E2)
        elif kind == 'c': # grow both
            self.pair(E2, f); self.pair(E1, E3)
        return E1, E2, E3
    def moveK(self, e):
        """At chord {e,f}: add a new 2-cycle to both p and q, adjacent at E2."""
        f = self.chord.pop(e); self.chord.pop(f)
        E1, E2, E3 = self.subdivide(e)
        F1, F2, F3 = self.subdivide(f)
        self.pair(E3, F3); self.pair(E1, F1); self.pair(E2, F2)
        return E2
    # ---- invariants
    def cycles(self, idx):
        """cycle type of chord-induced multigraph on x-nodes (idx 0) or y (1),
        plus map node -> cycle size."""
        par = {}
        def f(a):
            par.setdefault(a, a)
            while par[a] != a: par[a] = par[par[a]]; a = par[a]
            return a
        for e, g in self.chord.items():
            par[f(self.ends[e][idx])] = f(self.ends[g][idx])
        cnt = Counter(f(v) for v in {en[idx] for en in self.ends.values()})
        size = {v: cnt[f(v)] for v in {en[idx] for en in self.ends.values()}}
        return tuple(sorted(cnt.values(), reverse=True)), size
    def adjacency(self, e):
        _, sx = self.cycles(0); _, sy = self.cycles(1)
        return sx[self.ends[e][0]], sy[self.ends[e][1]]

def remove_part(p, k):
    l = list(p); l.remove(k); return tuple(sorted(l, reverse=True))
def replace_part(p, k, new):
    l = list(p); l.remove(k); l += [new]; return tuple(sorted(l, reverse=True))

def base1():
    R = Real(); x, y = R.node('x'), R.node('y')
    a, b = R.edge(x, y), R.edge(x, y); R.pair(a, b); return R, a
def base22():
    R = Real(); x1, y1, x2, y2 = R.node('x'), R.node('y'), R.node('x'), R.node('y')
    A, B, C, D = R.edge(x1, y1), R.edge(x2, y1), R.edge(x2, y2), R.edge(x1, y2)
    R.pair(A, C); R.pair(B, D); return R, A

def build(p, q, s=None, t=None):
    """Realization of (p,q); if s,t given ((s,t)!=(1,1) unless m=1) also return
    an edge whose x-cycle has size s and y-cycle size t."""
    p = tuple(sorted(p, reverse=True)); q = tuple(sorted(q, reverse=True))
    m = sum(p); assert sum(q) == m and len(p) + len(q) <= m + 1
    if s is None:
        if m == 1: return base1()
        cands = [(a, b) for a in set(p) for b in set(q) if (a, b) != (1, 1)]
        s, t = cands[0]
    assert s in p and t in q
    if m == 1: return base1()
    if p == q == (2,) and (s, t) == (2, 2): return base22()
    assert (s, t) != (1, 1)
    if s == 1:                      # case 1: (b) creates the loop
        R, _ = build(remove_part(p, 1), replace_part(q, t, t - 1))
        _, sy = R.cycles(1)
        e = next(e for e, (x, y) in R.ends.items() if sy[y] == t - 1)
        E1, _, _ = R.move('b', e); return R, E1
    if t == 1:                      # case 2: mirror, (a)
        R, _ = build(replace_part(p, s, s - 1), remove_part(q, 1))
        _, sx = R.cycles(0)
        e = next(e for e, (x, y) in R.ends.items() if sx[x] == s - 1)
        _, E2, _ = R.move('a', e); return R, E2
    if 1 in p:                      # case 3
        R, e = build(remove_part(p, 1), replace_part(q, t, t - 1), s, t - 1)
        _, _, E3 = R.move('b', e); return R, E3
    if 1 in q:                      # case 4
        R, e = build(replace_part(p, s, s - 1), remove_part(q, 1), s - 1, t)
        E1, _, _ = R.move('a', e); return R, E1
    if (s, t) != (2, 2):            # case 5a
        R, e = build(replace_part(p, s, s - 1), replace_part(q, t, t - 1), s - 1, t - 1)
        _, E2, _ = R.move('c', e); return R, E2
    R, e = build(remove_part(p, 2), remove_part(q, 2))   # case 5b
    return R, R.moveK(e)

# ------------------------------------------------- explicit matchings + check
def to_matchings(R):
    """Points = Z-edges.  X pairs the two Z-edges at each x-node, Y at each
    y-node, X0 = chords."""
    byx, byy = defaultdict(list), defaultdict(list)
    for e, (x, y) in R.ends.items(): byx[x].append(e); byy[y].append(e)
    X = [tuple(v) for v in byx.values()]; Y = [tuple(v) for v in byy.values()]
    X0 = list({tuple(sorted((a, b))) for a, b in R.chord.items()})
    return X0, X, Y

def overlay_profile(M1, M2):
    """Cycle type (in pairs of M1) of the union of two perfect matchings."""
    a1, a2 = {}, {}
    for u, v in M1: a1[u] = v; a1[v] = u
    for u, v in M2: a2[u] = v; a2[v] = u
    seen, prof = set(), []
    for s in a1:
        if s in seen: continue
        k, u = 0, s
        while True:
            seen.add(u); w = a1[u]; seen.add(w); k += 1; u = a2[w]
            if u == s: break
        prof.append(k)
    return tuple(sorted(prof, reverse=True))

def certify(p, q):
    R, _ = build(p, q)
    X0, X, Y = to_matchings(R)
    assert all(len(M) == sum(p) for M in (X0, X, Y))
    ok = (overlay_profile(X0, X) == tuple(sorted(p, reverse=True)) and
          overlay_profile(X0, Y) == tuple(sorted(q, reverse=True)) and
          overlay_profile(X, Y) == (sum(p),))
    return ok, (X0, X, Y)

def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k): yield (k,) + r

def random_partition(n, maxlen, rng):
    while True:
        k = rng.randint(1, maxlen)
        cuts = sorted(rng.sample(range(1, n), k - 1)) if k > 1 else []
        parts = [b - a for a, b in zip([0] + cuts, cuts + [n])]
        if len(parts) <= maxlen: return tuple(sorted(parts, reverse=True))

# ------------------------------------------------------ brute-force necessity
def brute(n):
    """All chord matchings on a 2n-gon Z: realizable pairs and adjacencies."""
    xn = lambda v: v // 2 if v % 2 == 0 else (v // 2 + 1) % n
    yn = lambda v: v // 2
    def matchings(items):
        if not items: yield []; return
        a = items[0]
        for i in range(1, len(items)):
            for r in matchings(items[1:i] + items[i + 1:]): yield [(a, items[i])] + r
    def cyc(edges):
        par = list(range(n))
        def f(a):
            while par[a] != a: par[a] = par[par[a]]; a = par[a]
            return a
        for a, b in edges: par[f(a)] = f(b)
        c = Counter(f(i) for i in range(n))
        return tuple(sorted(c.values(), reverse=True)), [c[f(i)] for i in range(n)]
    real, adj = set(), set()
    for M in matchings(list(range(2 * n))):
        p, sx = cyc([(xn(a), xn(b)) for a, b in M]); q, sy = cyc([(yn(a), yn(b)) for a, b in M])
        real.add((p, q))
        for v in range(2 * n): adj.add((p, q, sx[xn(v)], sy[yn(v)]))
    P = list(partitions(n))
    assert all(((p, q) in real) == (len(p) + len(q) <= n + 1) for p in P for q in P)
    miss = [(p, q, s, t) for p in P for q in P if len(p) + len(q) <= n + 1
            for s in set(p) for t in set(q) if (p, q, s, t) not in adj]
    assert all(x[2:] == (1, 1) for x in miss)
    assert n == 1 or all((p, q, 1, 1) not in adj for p in P for q in P)
    return len(real)

# --------------------------------------------- exact admissibility arithmetic
def two_edge_bound(m, eps):
    """(1+eps) * E_unif binom(C1,2), C1 = shared edges with a fixed matching."""
    return (1 + eps) * Fraction(m * (m - 1), 2) / ((2 * m - 1) * (2 * m - 3))

def main():
    args = sys.argv[1:]
    if '--brute' in args:
        top = int(args[args.index('--brute') + 1])
        for n in range(1, top + 1):
            print(f'brute m={n}: realizable pairs {brute(n)}; '
                  'iff len(p)+len(q)<=m+1; all adjacencies except (1,1) occur')
        return
    for n in range(1, 7): brute(n)
    print('exhaustive necessity/adjacency check m<=6: ok')
    cnt = 0
    for n in range(1, 15):
        P = list(partitions(n))
        for p in P:
            for q in P:
                if len(p) + len(q) > n + 1: continue
                R, _ = build(p, q)
                ok, _ = certify(p, q); assert ok, (p, q)
                for s in set(p):
                    for t in set(q):
                        if (s, t) == (1, 1) and n > 1: continue
                        R, e = build(p, q, s, t); assert R.adjacency(e) == (s, t)
                cnt += 1
    print(f'constructive lemma verified for all {cnt} pairs with m<=14 '
          '(profiles, Hamiltonicity, every non-(1,1) adjacency)')
    rng = random.Random(286057)
    m = 106; L = (m + 1) // 2
    for trial in range(300):
        p = random_partition(m, L, rng); q = random_partition(m, m + 1 - len(p), rng)
        ok, _ = certify(p, q); assert ok
    for p, q in [((m,), (m,)), ((1,) * 53 + (53,), (1,) * 53 + (53,)),
                 ((2,) * 53, (2,) * 53), ((2,) * 53, (1,) * 54 + (52,))]:
        if len(p) + len(q) <= m + 1: assert certify(p, q)[0]
    print(f'm={m}: 300 random pairs with len(p),len(q) and len sum <= {m+1}, '
          'plus extremal pairs: explicit Hamiltonian triples verified')
    for mm in (2, 3, 103, 104, 105, 106, 107, 108, 109):
        b = two_edge_bound(mm, Fraction(1, 16))
        assert b < 1
    print('m=106, eps=1/16: P(len >= 54) <= (17/16) E binom(C1,2) =',
          two_edge_bound(106, Fraction(1, 16)), '=', float(two_edge_bound(106, Fraction(1, 16))))
    print('sup over m>=2 of E_unif binom(C1,2) is 1/3 (m=2); bound < 1 for every eps < 2')

if __name__ == '__main__':
    main()
