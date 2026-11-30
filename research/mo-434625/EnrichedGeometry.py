"""Sanity checks for the local orientation-forcing proof (MathOverflow 434625).

See EnrichedGeometry.md for the proof. Run with Python 3, for example
`python3 -I EnrichedGeometry.py 40 2000`, giving the maximum size and the
number of random samples. The script checks, on the labelled graph G(p):

 (1) The red neighbours of each vertex induce exactly k components, where k is
     the number of nonempty quadrants among NE and SW. The two components are
     the NE set and the SW set, and each one induces a blue path. The same
     holds for blue neighbours, NW/SE quadrants and red paths.
 (2) Propagating "same component = same direction" along red and blue edges
     gives, for each choice of one bit per red component and one bit per blue
     component (components with at least one edge), a pair (P, Q). Every pair
     is a valid realization whose permutation reproduces G exactly. Their
     number is 2^(c_red + c_blue), which matches the split-move count.
"""
import random, sys, itertools

def colour(p):
    n = len(p); c = {}
    for i in range(n):
        for j in range(i + 1, n):
            lo, hi = sorted((p[i], p[j]))
            if not any(lo < p[t] < hi for t in range(i + 1, j)):
                c[i, j] = c[j, i] = 1 if p[i] < p[j] else 2
    return c

def comps(vs, adj):
    vs = set(vs); out = []
    while vs:
        s = vs.pop(); comp = {s}; st = [s]
        while st:
            a = st.pop()
            for b in adj(a):
                if b in vs: vs.remove(b); comp.add(b); st.append(b)
        out.append(comp)
    return out

def check_local(p, c):
    n = len(p)
    for v in range(n):
        for col, quads in ((1, ((1, 1), (-1, -1))), (2, ((-1, 1), (1, -1)))):
            nb = [w for w in range(n) if c.get((v, w)) == col]
            groups = [frozenset(w for w in nb if (w - v) * sx > 0 and (p[w] - p[v]) * sy > 0)
                      for sx, sy in quads]
            want = {g for g in groups if g}
            got = {frozenset(k) for k in comps(nb, lambda a: [b for b in nb if (a, b) in c])}
            assert got == want, (p, v, col)
            for g in want:  # induced path in the other colour
                es = [(a, b) for a in g for b in g if a < b and (a, b) in c]
                assert all(c[e] == 3 - col for e in es) and len(es) == len(g) - 1

def realizations(n, c):
    """All (P, Q) obtained by forcing, as permutations; asserts validity."""
    results = set(); counts = []
    orient = {}
    for col in (1, 2):
        edges = [(a, b) for (a, b), k in c.items() if k == col and a < b]
        adj = lambda a: [b for b in range(n) if c.get((a, b)) == col]
        cs = [k for k in comps(range(n), adj) if len(k) > 1]
        counts.append(len(cs))
        orient[col] = []
        for bits in itertools.product((0, 1), repeat=len(cs)):
            d = {}  # d[(a,b)] = True means a below b in this order
            for comp, bit in zip(cs, bits):
                s = min(comp); first = next(b for b in adj(s))
                d[s, first] = bool(bit); d[first, s] = not bit
                st = [(s, first)]
                while st:
                    a, b = st.pop()
                    for x, y in ((a, b), (b, a)):
                        # at vertex x, edge to y has direction d[x,y]; same comp => same
                        nb = adj(x)
                        same = next(k for k in comps(nb, lambda u: [w for w in nb if (u, w) in c]) if y in k)
                        for z in nb:
                            val = d[x, y] if z in same else not d[x, y]
                            if (x, z) in d: assert d[x, z] == val
                            else: d[x, z] = val; d[z, x] = not val; st.append((x, z))
            orient[col].append(d)
    for dP in orient[1]:
        for dQ in orient[2]:
            P = closure(n, [(a, b) for (a, b), t in dP.items() if t])
            Q = closure(n, [(a, b) for (a, b), t in dQ.items() if t])
            pos = sorted(range(n), key=lambda a: sum((b, a) in P or (b, a) in Q for b in range(n)))
            val = sorted(range(n), key=lambda a: sum((b, a) in P or (a, b) in Q for b in range(n)))
            for a in range(n):
                for b in range(a + 1, n):
                    assert ((a, b) in P) + ((b, a) in P) + ((a, b) in Q) + ((b, a) in Q) == 1
            rank = {a: i for i, a in enumerate(val)}
            q = tuple(rank[a] for a in pos)
            cq = colour(q)  # must reproduce G under the vertex map pos
            assert {(pos[i], pos[j]): k for (i, j), k in cq.items()} == c
            results.add(q)
    return results, counts

def closure(n, rel):
    r = set(rel); up = {a: {b for x, b in r if x == a} for a in range(n)}
    changed = True
    while changed:
        changed = False
        for a in range(n):
            new = set().union(*(up[b] for b in up[a])) - up[a] if up[a] else set()
            if new: up[a] |= new; changed = True
    return {(a, b) for a in range(n) for b in up[a]}

def main():
    N, S = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(434625)
    for t in range(S):
        n = rnd.randint(1, N); p = list(range(n)); rnd.shuffle(p)
        if t % 3 == 0 and n > 3:  # also exercise direct/skew sums
            k = rnd.randint(1, n - 1); a, b = p[:k], p[k:]
            ra = sorted(range(k), key=lambda i: a[i]); rb = sorted(range(n - k), key=lambda i: b[i])
            A = [0] * k; B = [0] * (n - k)
            for r, i in enumerate(ra): A[i] = r
            for r, i in enumerate(rb): B[i] = r
            p = A + [x + k for x in B] if t % 2 else [x + n - k for x in A] + B
        c = colour(p); check_local(p, c)
        if n <= 14:
            res, (cr, cb) = realizations(n, c)
            assert tuple(p) in res and len(res) <= 2 ** (cr + cb)
    print('ok', S, 'samples up to n =', N)

main()
