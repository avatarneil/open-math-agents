"""Checker for HelfgottAdaptiveOrientationSupport.html (MO 286057(b)).

Run:  python3 HelfgottAdaptiveOrientationSupport.py      (about a minute; needs numpy, scipy)

Parts
 1. Flip cube of A under anchor H  ==  fibre of the H-fold;  size 2^(m - c1 - c2).
 2. Colour-swapping involutions:  the structural generator agrees with brute force,
    the minimal flip weight is m - c(A u A'), and there are prod_{l>=2} l minimal ones.
 3. Constant Christoffel function on V_d (pins of <= d edges), so that
    ||f||_inf <= sqrt(dim V_d) ||f||_2.
 4. Random samples of matchings: the uniform moment vector lies in the relative
    interior of their convex hull (positive weights on every sample point) by LP.
 5. Triple fibres: frequency with which three random matchings share some H-fibre.
 6. No parity invariant: one H-pair reversal changes the cycle count by -1, 0 or +1.
"""
import itertools, math, random, sys
import numpy as np

def matchings(n):
    def rec(free):
        if not free:
            yield []
            return
        a = free[0]
        for i in range(1, len(free)):
            b = free[i]
            rest = free[1:i] + free[i + 1:]
            for m in rec(rest):
                yield [(a, b)] + m
    for m in rec(list(range(n))):
        p = [0] * n
        for a, b in m:
            p[a] = b; p[b] = a
        yield tuple(p)

def involutions(n):
    """all involutions of range(n) as partner tuples (fixed points map to self)"""
    def rec(free, cur):
        if not free:
            yield tuple(cur)
            return
        a = free[0]
        rest = free[1:]
        cur[a] = a
        yield from rec(rest, cur)
        for i, b in enumerate(rest):
            cur[a] = b; cur[b] = a
            yield from rec(rest[:i] + rest[i + 1:], cur)
            cur[b] = b
        cur[a] = a
    yield from rec(list(range(n)), list(range(n)))

def conj(s, a):
    return tuple(s[a[s[u]]] for u in range(len(a)))

def cycles(a, b):
    """alternating cycles of a u b as vertex sequences v0..v_{2l-1};
    (v_{2i},v_{2i+1}) in a, (v_{2i+1},v_{2i+2}) in b"""
    n = len(a); seen = [False] * n; out = []
    for v in range(n):
        if seen[v]:
            continue
        seq = []; u = v
        while True:
            seq.append(u); seen[u] = True
            w = a[u]; seq.append(w); seen[w] = True
            u = b[w]
            if u == v:
                break
        out.append(seq)
    return out

def colour_swaps(a, b):
    """all involutions s with s a s = b, generated from the cycle structure"""
    cyc = cycles(a, b)
    n = len(a)
    res = []
    def rec(idx_left, s):
        if not idx_left:
            res.append(tuple(s)); return
        i = idx_left[0]; C = cyc[i]; L = len(C); l = L // 2
        rest = idx_left[1:]
        # self-mapped: v_j -> v_{k-j}, k even (reflections); v_j -> v_{j+l}, l odd (half turn)
        maps = [lambda j, k=k: (k - j) % L for k in range(0, L, 2)]
        if l % 2 == 1:
            maps.append(lambda j: (j + l) % L)
        for f in maps:
            for j in range(L):
                s[C[j]] = C[f(j)]
            rec(rest, s)
        # paired with another cycle of the same length
        for t, i2 in enumerate(rest):
            D = cyc[i2]
            if len(D) != L:
                continue
            rest2 = rest[:t] + rest[t + 1:]
            fs = [lambda j, k=k: (k + j) % L for k in range(1, L, 2)] + \
                 [lambda j, k=k: (k - j) % L for k in range(0, L, 2)]
            for f in fs:
                for j in range(L):
                    s[C[j]] = D[f(j)]; s[D[f(j)]] = C[j]
                rec(rest2, s)
        for v in C:
            s[v] = v
    rec(list(range(len(cyc))), list(range(n)))
    return res

def transpositions(s):
    return frozenset((u, s[u]) for u in range(len(s)) if u < s[u])

def fold(a, H):
    """multiset of H-pair pairs joined by a-edges"""
    pid = {}
    for i, (x, y) in enumerate(H):
        pid[x] = i; pid[y] = i
    return tuple(sorted(tuple(sorted((pid[u], pid[a[u]]))) for u in range(len(a)) if u < a[u]))

def part1():
    for n in (6, 8, 10):
        m = n // 2
        H = [(2 * i, 2 * i + 1) for i in range(m)]
        allm = list(matchings(n))
        byfold = {}
        for a in allm:
            byfold.setdefault(fold(a, H), set()).add(a)
        for a in allm:
            cube = set()
            for x in itertools.product((0, 1), repeat=m):
                s = list(range(n))
                for i, bit in enumerate(x):
                    if bit:
                        s[2 * i], s[2 * i + 1] = 2 * i + 1, 2 * i
                cube.add(conj(tuple(s), a))
            assert cube == byfold[fold(a, H)]
            hcode = tuple(h for i in range(m) for h in (2 * i + 1, 2 * i))
            ls = [len(C) // 2 for C in cycles(a, hcode)]
            c1 = ls.count(1); c2 = ls.count(2)
            assert len(cube) == 2 ** (m - c1 - c2)
        print(f"part1 n={n}: flip cube = fold fibre and |cube| = 2^(m-c1-c2) for all {len(allm)} matchings")

def part2():
    for n in (6, 8, 10):
        m = n // 2
        a0 = tuple(u ^ 1 for u in range(n))
        brute = {}
        for s in involutions(n):
            brute.setdefault(conj(s, a0), set()).add(s)
        for a1, S in brute.items():
            gen = set(colour_swaps(a0, a1))
            assert gen == S, (a1,)
            cyc = cycles(a0, a1); c = len(cyc)
            w = min(len(transpositions(s)) for s in S)
            assert w == m - c
            cnt = sum(1 for s in S if len(transpositions(s)) == w)
            assert cnt == math.prod(len(C) // 2 for C in cyc if len(C) >= 4)
        print(f"part2 n={n}: generator = brute force on all {len(brute)} targets; "
              f"min weight m-c and prod l minimal reflections confirmed")

def pins(n, d):
    edges = list(itertools.combinations(range(n), 2))
    out = [()]
    for k in range(1, d + 1):
        for P in itertools.combinations(edges, k):
            pts = [v for e in P for v in e]
            if len(set(pts)) == 2 * k:
                out.append(P)
    return out

def features(allm, P):
    X = np.zeros((len(allm), len(P)))
    for i, a in enumerate(allm):
        for j, p in enumerate(P):
            X[i, j] = all(a[u] == v for u, v in p)
    return X

def part3():
    for n, d in ((8, 1), (8, 2), (10, 1), (10, 2)):
        allm = list(matchings(n))
        X = features(allm, pins(n, d))
        U, sv, _ = np.linalg.svd(X / math.sqrt(len(allm)), full_matrices=False)
        D = int((sv > 1e-9 * sv[0]).sum())
        Q = U[:, :D] * math.sqrt(len(allm))  # orthonormal in L2(uniform)
        lam = (Q ** 2).sum(axis=1)
        assert np.allclose(lam, D), (lam.min(), lam.max(), D)
        print(f"part3 n={n} d={d}: dim V_d = {D}, Christoffel sum = {lam.min():.6f}..{lam.max():.6f}")

def part4():
    from scipy.optimize import linprog
    rng = random.Random(286057)
    for n, d, Ms in ((10, 1, (60, 120, 240)), (10, 2, (600, 1500, 3000))):
        allm = list(matchings(n))
        X = features(allm, pins(n, d))
        v = X.mean(axis=0)
        for M in Ms:
            ok = 0; trials = 6
            for _ in range(trials):
                idx = [rng.randrange(len(allm)) for _ in range(M)]
                Y = X[idx]
                # maximise t subject to w_i >= t, sum w = 1, Y^T w = v
                k = len(idx)
                c = np.zeros(k + 1); c[-1] = -1
                A_eq = np.zeros((Y.shape[1], k + 1)); A_eq[:, :k] = Y.T
                A_ub = np.zeros((k, k + 1)); A_ub[:, :k] = -np.eye(k); A_ub[:, -1] = 1
                r = linprog(c, A_ub=A_ub, b_ub=np.zeros(k), A_eq=A_eq, b_eq=v,
                            bounds=[(0, None)] * k + [(None, None)], method="highs")
                if r.status == 0 and -r.fun > 1e-12:
                    ok += 1
            print(f"part4 n={n} d={d} sample M={M}: exact law with every sample point positive in {ok}/{trials}")

def triple_share(a0, a1, a2):
    T1 = [transpositions(s) for s in colour_swaps(a0, a1)]
    T2 = [transpositions(s) for s in colour_swaps(a0, a2)]
    for t1 in T1:
        pts1 = {u for e in t1 for u in e}
        for t2 in T2:
            ok = True
            for e in t2:
                if e not in t1 and (e[0] in pts1 or e[1] in pts1):
                    ok = False; break
            if ok:
                return True
    return False

def rand_matching(n, rng):
    p = list(range(n)); rng.shuffle(p)
    a = [0] * n
    for i in range(0, n, 2):
        a[p[i]] = p[i + 1]; a[p[i + 1]] = p[i]
    return tuple(a)

def part5():
    # exhaustive validation of triple_share against brute force at n = 8
    n = 8; m = 4
    allm = list(matchings(n))
    a0 = allm[0]
    inv = list(involutions(n))
    # brute: triples (a0,a1,a2) sharing an H-fibre, H ranging over all perfect matchings
    shared = set()
    for H in allm:
        Hp = [(u, H[u]) for u in range(n) if u < H[u]]
        cube = set()
        for x in itertools.product((0, 1), repeat=m):
            s = list(range(n))
            for bit, (u, w) in zip(x, Hp):
                if bit:
                    s[u], s[w] = w, u
            cube.add(conj(tuple(s), a0))
        for a1 in cube:
            for a2 in cube:
                shared.add((a1, a2))
    for a1 in allm:
        for a2 in allm:
            assert ((a1, a2) in shared) == triple_share(a0, a1, a2)
    print(f"part5 n=8: triple-fibre test matches brute force over all H ({len(shared)} sharing pairs)")
    rng = random.Random(7)
    for n in (12, 16, 20, 28, 40):
        T = 3000; hit = 0
        for _ in range(T):
            a0, a1, a2 = (rand_matching(n, rng) for _ in range(3))
            if len({a0, a1, a2}) == 3 and triple_share(a0, a1, a2):
                hit += 1
        print(f"part5 n={n}: three random matchings share an H-fibre in {hit}/{T} trials")

def part6():
    n = 10; m = 5
    seen = set()
    allm = list(matchings(n))
    for a in allm:
        for b in allm[:60]:
            c0 = len(cycles(a, b))
            for i in range(m):
                s = list(range(n)); s[2 * i], s[2 * i + 1] = 2 * i + 1, 2 * i
                seen.add(len(cycles(conj(tuple(s), a), b)) - c0)
    assert seen == {-1, 0, 1}
    print("part6 n=10: single H-pair reversal changes the component count by", sorted(seen))

if __name__ == "__main__":
    part1(); part2(); part3(); part4(); part5(); part6()
    print("all checks passed")
