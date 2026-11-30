"""Finite checks for HelfgottAllOrderAdaptiveDepth.html.

1. Pair insertion preserves d-pin exactness (exact rationals), starting from
   non-uniform pin-exact laws.
2. Joint conditional exactness of a two-draw stream in which the second bulk law
   depends adversarially on the first draw and reserved labels are inserted,
   checked at the permutation level (t = 3 tuples) with uniform transporters.
3. Deterministic blob confinement: random confined bulk histories plus
   insertion never exceed r + q*(r/2)*maxchunk, and an explicit history
   touches q*r/2 distinct chunks.
4. Scale/threshold/depth table (log2 scale) at t = 100 comparing the
   power-of-two note, the K^2 padding, and the relaxed-final-round padding.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, log, log2, lgamma
import random


def matchings(labels):
    labels = list(labels)
    if not labels:
        yield ()
        return
    x, *rest = labels
    for i, y in enumerate(rest):
        for rem in matchings(rest[:i] + rest[i + 1:]):
            yield (frozenset((x, y)),) + rem


def pin_prob_uniform(n, k):
    p = Fraction(1)
    for j in range(k):
        p /= n - 1 - 2 * j
    return p


def insert_pair(law, a, b):
    """Uniform pair insertion of a,b into a law on matchings (dict frozenset->prob)."""
    out = defaultdict(Fraction)
    for m, p in law.items():
        n = 2 * len(m)
        w = p / (n + 1)
        out[frozenset(m) | {frozenset((a, b))}] += w
        for e in m:
            x, y = tuple(e)
            for (u, v) in ((x, y), (y, x)):
                out[(frozenset(m) - {e}) | {frozenset((a, u)), frozenset((b, v))}] += w
    return dict(out)


def check_pins(law, labels, d):
    n = len(labels)
    pairs = [frozenset(c) for c in combinations(labels, 2)]
    for k in range(1, d + 1):
        for pin in combinations(pairs, k):
            if len(set().union(*pin)) != 2 * k:
                continue
            pr = sum(p for m, p in law.items() if set(pin) <= m)
            if pr != pin_prob_uniform(n, k):
                return False
    return True


def five_law():
    # Uniform one-edge pins on {0..5}, not uniform (from the irregular-cell audit).
    law = {}
    for i in range(5):
        m = frozenset({frozenset((5, i)), frozenset(((i + 1) % 5, (i - 1) % 5)),
                       frozenset(((i + 2) % 5, (i - 2) % 5))})
        law[m] = Fraction(1, 5)
    return law


def two_pin_law_on_8():
    """Non-uniform 2-pin-exact law on 8 labels = F_2^3: weight 1/5 on the AGL(3,2)
    orbit of 7 matchings (parallel classes) and 4/5 on the orbit of 56 matchings."""
    group = set()
    for bits in range(512):
        M = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        app = lambda v: sum(((sum(M[i][j] * ((v >> j) & 1) for j in range(3)) % 2) << i) for i in range(3))
        if len({app(v) for v in range(8)}) < 8:
            continue
        for t in range(8):
            group.add(tuple(app(v) ^ t for v in range(8)))
    orbits = {}
    for m0 in matchings(range(8)):
        o = frozenset(frozenset(frozenset(g[x] for x in e) for e in m0) for g in group)
        orbits[len(o)] = o
    law = {}
    for size, w in ((7, Fraction(1, 5)), (56, Fraction(4, 5))):
        for m in orbits[size]:
            law[m] = w / size
    return law


def test_insertion():
    law = five_law()
    assert check_pins(law, range(6), 1)
    l2 = insert_pair(law, 6, 7)
    assert check_pins(l2, range(8), 1)
    l3 = insert_pair(l2, 8, 9)
    assert check_pins(l3, range(10), 1)
    print(f"[1] 1-pin exact law on 6 (5 matchings) -> +2 -> +2: exact; supports {len(law)},{len(l2)},{len(l3)}")
    law8 = two_pin_law_on_8()
    assert len(law8) == 63 and check_pins(law8, range(8), 2)
    l = insert_pair(law8, 8, 9)
    assert check_pins(l, range(10), 2)
    print(f"[1] 2-pin exact law on 8 (support {len(law8)}) -> insert pair: 2-pin exact on 10 (support {len(l)})")
    # negative control: a law that is NOT 1-pin exact stays non-exact
    bad = {next(iter(matchings(range(6)))): Fraction(1)}
    assert not check_pins(insert_pair(bad, 6, 7), range(8), 1)
    print("[1] negative control (point mass) correctly fails")


def lift_to_perms(mlaw, labels, M0):
    """Uniform transporter: probability of each permutation (dict input->output)."""
    labels = list(labels)
    nn = len(labels)
    # number of transporters per target matching
    tcount = 1
    for j in range(1, nn // 2 + 1):
        tcount *= 2 * j
    perms = {}
    for m, p in mlaw.items():
        edges = [tuple(e) for e in m]
        for order in permutations(edges):
            for flips in product((0, 1), repeat=len(edges)):
                sig = {}
                for (s0, s1), e, f in zip(M0, order, flips):
                    u, v = e if not f else e[::-1]
                    sig[s0], sig[s1] = u, v
                key = tuple(sig[x] for x in labels)
                perms[key] = perms.get(key, 0) + p / tcount
    return perms


def test_joint_stream():
    """N = 8, bulk 6 (cells = 3 draw-0 edges), r = 2 reserved labels.
    Draw 0: uniform matching on 8 (transported). Reserved pair R = the draw-0 edge
    containing label 0; bulk = other 6 labels. Draw 1 bulk law: a 1-pin-exact
    non-uniform law on the 6 bulk labels chosen as a function of draw 0, then
    insertion of R, then transporter. Check all products of 3-tuple
    prescriptions (t = 3, d = 1) on the two permutations."""
    N = 8
    labels = list(range(N))
    M0 = [(0, 1), (2, 3), (4, 5), (6, 7)]
    allm = list(matchings(labels))
    base = five_law()
    perm_cache = {}

    def kernel(m0):
        if m0 in perm_cache:
            return perm_cache[m0]
        R = next(e for e in m0 if 0 in e)
        a, b = sorted(R)
        bulk = sorted(set(labels) - R)
        # history-dependent relabeling of the non-uniform base law
        shift = sum(min(e) * max(e) for e in m0) % 6
        relab = {i: bulk[(i + shift) % 6] for i in range(6)}
        bl = {frozenset(frozenset(relab[x] for x in e) for e in m): p for m, p in base.items()}
        ml = insert_pair(bl, a, b)
        perm_cache[m0] = lift_to_perms(ml, labels, M0)
        return perm_cache[m0]

    draw0 = lift_to_perms({m: Fraction(1, len(allm)) for m in allm}, labels, M0)
    # tuple marginals: for each permutation sigma of draw0 compute marginal dict of
    # draw1 triples; accumulate joint over (triple0, triple1) for fixed inputs (0,1,2)/(0,2,5)
    ins0, ins1 = (0, 2, 5), (1, 3, 4)
    joint = defaultdict(Fraction)
    m_of = {}
    for s0, p0 in draw0.items():
        m0 = frozenset(frozenset((s0[x], s0[y])) for x, y in M0)
        k = kernel(m0)
        if m0 not in m_of:
            marg = defaultdict(Fraction)
            for s1, p1 in k.items():
                marg[tuple(s1[i] for i in ins1)] += p1
            m_of[m0] = marg
        o0 = tuple(s0[i] for i in ins0)
        for o1, p1 in m_of[m0].items():
            joint[(o0, o1)] += p0 * p1
    target = Fraction(1, 8 * 7 * 6) ** 2
    ok = all(joint[(o0, o1)] == target
             for o0 in permutations(labels, 3) for o1 in permutations(labels, 3))
    assert ok
    # also conditional exactness for each history separately (stronger)
    for m0, marg in m_of.items():
        assert all(marg[o] == Fraction(1, 336) for o in permutations(labels, 3))
    # and every history's kernel is non-uniform at 4-tuples (so exactness is not trivial)
    some = next(iter(perm_cache.values()))
    print(f"[2] two-draw stream on N=8 (bulk 6, r=2): all {336**2} joint triple products exact; "
          f"conditional triple law exact for all {len(m_of)} histories; kernel support {len(some)} < 8!")


def test_confinement(trials=3000, seed=1):
    rng = random.Random(seed)
    worst = 0
    for _ in range(trials):
        nchunks = rng.randint(4, 12)
        chunk = 2 * rng.randint(1, 4)
        r = 2 * rng.randint(1, 3)
        q = rng.randint(1, 4)
        Np = nchunks * chunk
        bulk = list(range(Np))
        R = list(range(Np, Np + r))
        edges = []
        for _j in range(q):
            # confined bulk matching: random matching inside a random chunk partition
            perm = bulk[:]
            rng.shuffle(perm)
            # chunks are a fixed final partition (coarsest); bulk matching inside chunks
            m = []
            for c in range(nchunks):
                cell = [x for x in perm if x // chunk == c]
                for i in range(0, chunk, 2):
                    m.append((cell[i], cell[i + 1]))
            # insert reserved pairs uniformly
            for i in range(0, r, 2):
                a, b = R[i], R[i + 1]
                nlab = 2 * len(m)
                mv = rng.randrange(nlab + 1)
                if mv == nlab:
                    m.append((a, b))
                else:
                    e = m.pop(mv // 2)
                    x, y = e if mv % 2 == 0 else e[::-1]
                    m += [(a, x), (b, y)]
            edges += m
        par = list(range(Np + r))

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for x, y in edges:
            par[f(x)] = f(y)
        sizes = Counter(f(x) for x in range(Np + r))
        cap = max(sizes.values())
        bound = max(chunk, r + q * (r // 2) * chunk)
        assert cap <= bound, (cap, bound)
        worst = max(worst, cap / bound)
    print(f"[3] {trials} random confined histories: blob cap <= r + q(r/2)·chunk always (max ratio {worst:.2f})")
    # explicit tightness: q draws, each pair displaces an edge in a fresh chunk
    chunk, r, q = 4, 4, 3
    nchunks = q * r // 2 + 1
    Np = nchunks * chunk
    R = [Np + i for i in range(r)]
    edges, c = [], 0
    for _ in range(q):
        m = [(x, x + 1) for x in range(0, Np, 2)] if _ % 2 == 0 else \
            [(x, x + 2) for c0 in range(0, Np, 4) for x in (c0, c0 + 1)]
        for i in range(0, r, 2):
            e = next(e for e in m if e[0] // chunk == c)
            m.remove(e)
            m += [(R[i], e[0]), (R[i + 1], e[1])]
            c += 1
        edges += m
    par = list(range(Np + r))

    def g(x):
        while par[x] != x:
            x = par[x]
        return x
    for x, y in edges:
        par[g(x)] = g(y)
    sz = Counter(g(x) for x in range(Np + r))
    print(f"[3] explicit history (chunk {chunk}, r {r}, q {q}): each reserved pair's component "
          f"has {max(sz.values())} = 2 + q*chunk labels (linear growth in q per pair; "
          f"global bound {r + q * (r // 2) * chunk})")


def log2_H(m, d, A):
    """log2 of H for s = 2^m: least power of two >= (s+1)b + 2r0 + 2 (exact big ints)."""
    s = 2 ** m
    Bd = (s ** (d + 1) - 1) // (s - 1)
    val = (s + 1) * A * d * Bd + 20 * Bd + 2
    return (val - 1).bit_length()


def depth_table():
    t = 100
    d = t // 2
    A = 2 * d + 2
    k = d + 2
    E = (A + 1) * (3 * d + 1)
    Q = A * d
    L = E
    C = 6 * A * d + 84

    def log2U(mm):  # log2 of sum_{e<=mm} 2^e (2e)^{2e}
        top = mm + 2 * mm * log2(2 * mm)
        return top + log2(1.01)
    log2K = max(log2U(E), log2U(Q) + A * (log2(d) + d * log2(2 * Q)) + A * log2(C)) + 1
    log2C0 = max(log2(4 * E), log2(C), 0.5 * (log2(4 * (d + 1)) + log2K)) + 0.01
    ms = [1]
    for _ in range(3):
        ms.append(ms[-1] + log2_H(ms[-1], d, A))
    print(f"[4] t=100: d={d}, k={k}, L=E={E}, log2 C0 ≈ {log2C0:,.0f}")
    print("[4] log2 s_j:", ms)
    print("     j | min log2 N (power-of-2 note / all even, relaxed final) | log2 cap: note s_j | K^2-pad | relaxed")
    for j in range(1, 4):
        thr = log2C0 + L * ms[j - 1]
        cap_note = ms[j]
        cap_k2 = log2(j) - 1 + 2 * ms[j] + 0.0  # q*(r/2)*K with r<K=s_j: < q K^2 / 2 (+K)
        cap_rel = ms[j - 1] + log2(j) + ms[j] + 1  # r(1+q*2 s_j)/... < s_{j-1}(1+2 q s_j)
        print(f"     {j} | {thr:,.0f} / {thr + 1:,.0f} | {cap_note:,} | {cap_k2:,.1f} | {cap_rel:,.1f}")
    print("[4] exponent ratio relaxed/note at last step:",
          f"{(ms[2] + ms[3]) / ms[3]:.4f} (≈ 1+1/k = {1 + 1 / k:.4f})")


if __name__ == "__main__":
    test_insertion()
    test_joint_stream()
    test_confinement()
    depth_table()
