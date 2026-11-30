"""Checks for HelfgottSymmetricGeneralJoins.html.

Setting: N = 2m labels, a fixed perfect matching H = {(2i, 2i+1)}, and partitions
P, Q of the labels with no singleton blocks (component partitions of images of
graphs without isolated vertices).  Stab(H) acts on P by relabelling.

Theorem 1 (exact criterion): some h in Stab(H) gives P^h v Q = one block iff
    l_H(P) + l_H(Q) <= m + 1,
where l_H(P) is the number of blocks of H v P.

Checks:
  1. The inductive construction from the proof (loop case / contraction lift /
     peeling of a block equal to an H-pair), run as an algorithm with every lift
     asserted, on random multigraph pairs including many tight instances.
  2. Exhaustive orbit check of the criterion for N = 4, 6, 8 (N = 10 is in the
     companion C program HelfgottSymmetricGeneralJoins.c).
  3. The N = 10 example where no product of H-transpositions (flips) connects,
     although 1024 of the 3840 elements of Stab(H) do.
  4. The singleton example showing the no-isolate hypothesis is needed.
  5. The arithmetic of the F bound and the uniform-matching sharpness formula.
"""
import itertools
import math
import random
import sys
from fractions import Fraction

sys.setrecursionlimit(10000)


# ---------- generic helpers -------------------------------------------------
def components(vertices, edges):
    par = {v: v for v in vertices}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for a, b in edges:
        par[find(a)] = find(b)
    return find, len({find(v) for v in vertices})


def verts(E):
    return {v for e in E.values() for v in e}


def ncomp(E):
    return components(verts(E), list(E.values()))[1]


# ---------- 1. the inductive construction ------------------------------------
# A multigraph is a dict edge_id -> (u, v); loops allowed; every vertex has
# degree >= 2.  A gluing maps each P-edge id to (Q-edge id, orientation bit).
def gamma_connected(EP, EQ, glue):
    V = {('P', v) for v in verts(EP)} | {('Q', v) for v in verts(EQ)}
    E = []
    for i, (j, o) in glue.items():
        a, b = EP[i]
        c, d = EQ[j]
        if o:
            c, d = d, c
        E += [(('P', a), ('Q', c)), (('P', b), ('Q', d))]
    return components(V, E)[1] == 1


def all_loops(E):
    return all(a == b for a, b in E.values())


def realize_loops(EP, EQ):
    """EP consists of loops only: distribute the Q-edges over the P-vertices
    (vertex a receives as many Q-edges as it has loops) so that the bipartite
    incidence P-vertices / Q-components is connected (endpoint exchange on a
    cycle edge, as in HelfgottRadialProfileSwitch)."""
    slots = [(a, i) for i, (a, _) in EP.items()]
    fQ, _ = components(verts(EQ), list(EQ.values()))
    qedges = list(EQ)
    assign = dict(zip(qedges, slots))
    while True:
        El = [(j, ('P', assign[j][0]), ('C', fQ(EQ[j][0]))) for j in qedges]
        V = {x for _, u, w in El for x in (u, w)}
        f, c = components(V, [(u, w) for _, u, w in El])
        if c == 1:
            break
        moved = False
        for j0, u0, _ in El:
            if components(V, [(u, w) for j, u, w in El if j != j0])[1] > c:
                continue  # bridge
            for j1, u1, _ in El:
                if f(u1) != f(u0):
                    assign[j0], assign[j1] = assign[j1], assign[j0]
                    moved = True
                    break
            if moved:
                break
        assert moved, "a component with a cycle must exist"
    return {assign[j][1]: (j, 0) for j in qedges}


def contract(E, e):
    a, b = E[e]
    return {i: (a if x == b else x, a if y == b else y)
            for i, (x, y) in E.items() if i != e}


def single_loop_component(E):
    deg = {}
    for a, b in E.values():
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
    for i, (a, b) in E.items():
        if a == b and deg[a] == 2:
            return i
    return None


def solve(EP, EQ, stats):
    m = len(EP)
    assert len(EQ) == m
    if all_loops(EP):
        g = realize_loops(EP, EQ)
    elif all_loops(EQ):
        g = {j: (i, o) for i, (j, o) in realize_loops(EQ, EP).items()}
    else:
        eP = next(i for i, (a, b) in EP.items() if a != b)
        eQ = next(i for i, (a, b) in EQ.items() if a != b)
        if ncomp(EP) + ncomp(EQ) <= m:
            g = solve(contract(EP, eP), contract(EQ, eQ), stats)
            for o in (0, 1):
                g[eP] = (eQ, o)
                if gamma_connected(EP, EQ, g):
                    break
            else:
                raise AssertionError("contraction lift failed")
            stats['lift'] += 1
        else:
            stats['tight'] += 1
            k = single_loop_component(EP)
            if k is not None:
                rest = {i: v for i, v in EP.items() if i != k}
                g = solve(rest, contract(EQ, eQ), stats)
                g[k] = (eQ, 0)
            else:
                k = single_loop_component(EQ)
                assert k is not None, "tight case without a block equal to an H-pair"
                rest = {i: v for i, v in EQ.items() if i != k}
                g = solve(contract(EP, eP), rest, stats)
                g[eP] = (k, 0)
    assert gamma_connected(EP, EQ, g)
    return g


def random_multigraph(m, rng):
    E, vid, eid, left = {}, 0, 0, m
    while left > 0:
        k = min(left, rng.choice([1, 1, 1, 2, 2, 3, rng.randint(1, left)]))
        left -= k
        r = rng.randint(1, k)
        vs = list(range(vid, vid + r))
        vid += r
        for i in range(r):
            E[eid] = (vs[i], vs[(i + 1) % r]); eid += 1
        for _ in range(k - r):
            E[eid] = (rng.choice(vs), rng.choice(vs)); eid += 1
    ids = list(E)
    rng.shuffle(ids)
    return {n: E[i] for n, i in enumerate(ids)}


def check_induction(trials=6000, mmax=12, seed=1):
    rng = random.Random(seed)
    stats = {'lift': 0, 'tight': 0}
    done = tight_inst = 0
    for _ in range(trials):
        m = rng.randint(1, mmax)
        EP, EQ = random_multigraph(m, rng), random_multigraph(m, rng)
        s = ncomp(EP) + ncomp(EQ)
        if s > m + 1:
            continue
        tight_inst += (s == m + 1)
        solve(EP, EQ, stats)
        done += 1
    print(f"induction: {done} instances solved ({tight_inst} tight), "
          f"{stats['lift']} contraction lifts, {stats['tight']} peelings, all asserted")


# ---------- 2. exhaustive orbit check -----------------------------------------
def set_partitions(s):
    if not s:
        yield []
        return
    a, rest = s[0], s[1:]
    for k in range(len(rest) + 1):
        for c in itertools.combinations(rest, k):
            r = [x for x in rest if x not in c]
            for p in set_partitions(r):
                yield [(a,) + c] + p


def canon(P):
    return tuple(sorted(tuple(sorted(b)) for b in P))


def stabilizer(m):
    out = []
    for perm in itertools.permutations(range(m)):
        for flips in itertools.product((0, 1), repeat=m):
            h = [0] * (2 * m)
            for i in range(m):
                a, b = 2 * perm[i], 2 * perm[i] + 1
                if flips[i]:
                    a, b = b, a
                h[2 * i], h[2 * i + 1] = a, b
            out.append(h)
    return out


def join_blocks(N, *parts):
    par = list(range(N))

    def f(x):
        while par[x] != x:
            x = par[x]
        return x

    for P in parts:
        for b in P:
            for x in b[1:]:
                par[f(x)] = f(b[0])
    return len({f(x) for x in range(N)})


def check_exhaustive(N):
    m = N // 2
    H = canon([(2 * i, 2 * i + 1) for i in range(m)])
    stab = stabilizer(m)
    allP = [canon(p) for p in set_partitions(list(range(N))) if min(map(len, p)) >= 2]
    act = lambda P, h: canon([[h[x] for x in b] for b in P])
    seen, reps = set(), []
    for P in allP:
        if P not in seen:
            orb = {act(P, h) for h in stab}
            seen |= orb
            reps.append((P, orb))
    pairs = 0
    for Q, _ in reps:
        for P, orb in reps:
            crit = join_blocks(N, P, H) + join_blocks(N, Q, H) <= m + 1
            conn = any(join_blocks(N, R, Q) == 1 for R in orb)
            assert crit == conn, (P, Q)
            pairs += 1
    print(f"exhaustive N={N}: {len(allP)} partitions, {len(reps)} orbits, "
          f"{pairs} orbit pairs, criterion exact")


# ---------- 3. flips alone can fail ------------------------------------------
def check_flip_example():
    # labels u=0 v=1 a1=2 a2=3 b1=4 b2=5 c1=6 c2=7 d1=8 d2=9; H pairs (2i,2i+1)
    P = [(0, 2, 3), (4, 5), (1, 6, 7), (8, 9)]
    Q = [(2, 3), (0, 4, 5), (6, 7), (1, 8, 9)]
    N, m = 10, 5
    H = [(2 * i, 2 * i + 1) for i in range(m)]
    assert join_blocks(N, P, Q, H) == 1 and join_blocks(N, P, Q) == 2
    flips = 0
    for fl in itertools.product((0, 1), repeat=m):
        h = list(range(N))
        for i in range(m):
            if fl[i]:
                h[2 * i], h[2 * i + 1] = 2 * i + 1, 2 * i
        flips += join_blocks(N, [[h[x] for x in b] for b in P], Q) == 1
    full = sum(join_blocks(N, [[h[x] for x in b] for b in P], Q) == 1
               for h in stabilizer(m))
    assert flips == 0 and full == 1024
    print(f"flip example: 0/32 flip products connect, {full}/3840 of Stab(H) do")


# ---------- 4. singleton blocks break the criterion --------------------------
def check_singleton_example():
    N, m = 6, 3
    P = [(0, 1, 2, 3), (4,), (5,)]
    Q = [(0, 1), (2, 4), (3,), (5,)]
    H = [(0, 1), (2, 3), (4, 5)]
    assert join_blocks(N, P, H) + join_blocks(N, Q, H) <= m + 1
    assert not any(join_blocks(N, [[h[x] for x in b] for b in P], Q) == 1
                   for h in stabilizer(m))
    print("singleton example: criterion holds yet no h connects (hypothesis needed)")


# ---------- 5. arithmetic -----------------------------------------------------
def check_arithmetic():
    for m in range(2, 400):
        assert 2 * (2 * m - 1) * (2 * m - 3) - 3 * m * (m - 1) == (m - 2) * (5 * m - 3)
        assert Fraction(m * (m - 1), 2) / ((2 * m - 1) * (2 * m - 3)) <= Fraction(1, 3)
    # uniform matchings: Pr(M1 u M2 Hamiltonian) = 2^(m-1)(m-1)!/(2m-1)!!
    def all_matchings(vs):
        if not vs:
            yield ()
            return
        a, rest = vs[0], vs[1:]
        for i, b in enumerate(rest):
            for t in all_matchings(rest[:i] + rest[i + 1:]):
                yield ((a, b),) + t
    for m in range(1, 6):
        M1 = [(2 * i, 2 * i + 1) for i in range(m)]
        ms = list(all_matchings(list(range(2 * m))))
        ham = sum(join_blocks(2 * m, M1, M2) == 1 for M2 in ms)
        assert ham == 2 ** (m - 1) * math.factorial(m - 1), m
    m = 10 ** 5
    lg = (m - 1) * math.log(2) + math.lgamma(m) - (math.lgamma(2 * m + 1) - m * math.log(2) - math.lgamma(m + 1))
    print(f"arithmetic ok; uniform Hamiltonian probability at m=1e5: "
          f"{math.exp(lg):.6e} vs sqrt(pi/(4m)) = {math.sqrt(math.pi / (4 * m)):.6e}")


if __name__ == "__main__":
    check_induction()
    check_induction(trials=800, mmax=40, seed=2)
    for N in (4, 6, 8):
        check_exhaustive(N)
    check_flip_example()
    check_singleton_example()
    check_arithmetic()
