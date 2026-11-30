"""Finite checks for the audit of HelfgottConditionalImageThreshold.html.

1. Fisher-Yates insertion keeps exact t-tuple laws exact at the same strength,
   for non-uniform exact base laws (sharply 2- and 3-transitive groups), and
   does not raise the strength.
2. Conditional exactness survives insertion along a history, and the extended
   permutation determines the bulk permutation and the insertion choices.
3. Odd- and even-residual sources: each insertion swap changes at most four
   edges, and the full union obeys the cap [1 + (q+1)(4r+1)] K.
4. The log bound ln s_j <= B 37^j for s_{j+1} = 16384 s_j^37, s_0 = 2.
5. The strength-100 constant lambda_26 and the +2 image count.
6. Joint density pinched in [a, b] against a product law gives conditional
   ratios at most b/a (the limited-dependence corollary in the audit).
Run: python3 -I HelfgottConditionalThresholdAudit.py
"""
from fractions import Fraction
from itertools import permutations, product
from math import log, ceil
import random


def falling(n, t):
    r = 1
    for i in range(t):
        r *= n - i
    return r


def compose(p, q):  # (p o q)(x) = p[q[x]]
    return tuple(p[x] for x in q)


def agl(p):
    return [tuple((a * x + b) % p for x in range(p)) for a in range(1, p) for b in range(p)]


def pgl2(p):
    inf = p
    seen = set()
    out = []
    for a, b, c, d in product(range(p), repeat=4):
        if (a * d - b * c) % p == 0:
            continue
        img = []
        for x in range(p + 1):
            if x == inf:
                num, den = a, c
            else:
                num, den = (a * x + b) % p, (c * x + d) % p
            img.append(inf if den == 0 else num * pow(den, p - 2, p) % p)
        t = tuple(img)
        if t not in seen:
            seen.add(t)
            out.append(t)
    return out


def insert(law, n, r):
    """law: dict perm(on range(n)) -> prob. Insert labels n..n+r-1 by Fisher-Yates."""
    cur, m = law, n
    for _ in range(r):
        z = m
        nxt = {}
        for p, w in cur.items():
            ext = p + (z,)
            for J in range(m + 1):
                tau = list(range(m + 1))
                tau[z], tau[J] = J, z
                q = compose(tuple(tau), ext)
                nxt[q] = nxt.get(q, 0) + w * Fraction(1, m + 1)
        cur, m = nxt, m + 1
    return cur


def tuple_exact(law, N, t):
    target = Fraction(1, falling(N, t))
    for xs in permutations(range(N), t):
        counts = {}
        for p, w in law.items():
            key = tuple(p[x] for x in xs)
            counts[key] = counts.get(key, 0) + w
        if len(counts) != falling(N, t) or any(v != target for v in counts.values()):
            return False
    return True


def check_insertion():
    G = agl(5)
    law = {g: Fraction(1, len(G)) for g in G}
    assert tuple_exact(law, 5, 2) and not tuple_exact(law, 5, 3)
    ext = insert(law, 5, 2)
    assert abs(sum(ext.values()) - 1) == 0
    assert tuple_exact(ext, 7, 1) and tuple_exact(ext, 7, 2)
    assert not tuple_exact(ext, 7, 3)
    H = pgl2(5)
    assert len(H) == 120
    law = {g: Fraction(1, 120) for g in H}
    assert tuple_exact(law, 6, 3) and not tuple_exact(law, 6, 4)
    ext = insert(law, 6, 1)
    assert tuple_exact(ext, 7, 3) and not tuple_exact(ext, 7, 4)
    print("1. insertion preserves exact strength 2 (AGL(1,5), +2 labels) and 3 (PGL(2,5), +1 label), and not more")


def check_history():
    # sigma_1 uniform on AGL(1,5); sigma_2 = h(sigma_1) o g with g uniform on AGL(1,5).
    G = agl(5)
    rng = random.Random(7)
    allp = list(permutations(range(5)))
    hmap = {g: rng.choice(allp) for g in G}
    r = 2
    # joint law of extended (pi_1, pi_2) with independent insertion randomness
    ext1 = insert({g: Fraction(1, len(G)) for g in G}, 5, r)
    # recoverability: pi determines bulk sigma and the J's
    def undo(pi, n, r):
        pi = list(pi)
        Js = []
        for k in range(r - 1, -1, -1):
            z = n + k
            J = pi[z]
            Js.append(J)
            tau = list(range(n + k + 1)); tau[z], tau[J] = J, z
            pi = [tau[y] for y in pi[: n + k + 1]]
            assert pi[z] == z
            pi = pi[:z]
        return tuple(pi), tuple(reversed(Js))
    seen = {}
    for pi in ext1:
        key = undo(pi, 5, r)
        assert key not in seen
        seen[key] = pi
    assert len(ext1) == len(G) * 6 * 7
    for pi1, w1 in ext1.items():
        s1, _ = undo(pi1, 5, r)
        h = hmap[s1]
        cond = insert({compose(h, g): Fraction(1, len(G)) for g in G}, 5, r)
        assert tuple_exact(cond, 7, 2)
    print("2. extended pi determines (sigma, J's); conditional strength-2 exactness holds for all", len(ext1), "supported pasts")


def components(N, edges):
    par = list(range(N))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for a, b in edges:
        par[f(a)] = f(b)
    sizes = {}
    for x in range(N):
        sizes[f(x)] = sizes.get(f(x), 0) + 1
    return max(sizes.values())


def check_cap(trials=400):
    rng = random.Random(11)
    worst = 0.0
    for _ in range(trials):
        K = rng.choice([2, 4, 8])
        h = rng.randint(1, 6)
        n = K * h
        r = rng.randint(0, K - 1)
        N = n + r
        q1 = rng.randint(1, 4)  # number of images q+1
        M = [(2 * i, 2 * i + 1) for i in range(n // 2)]
        res = list(range(n, N))
        src = M + [(res[2 * i], res[2 * i + 1]) for i in range(r // 2)]
        if r % 2:
            src.append((res[-1], 0))
        deg = [0] * N
        for a, b in src:
            deg[a] += 1; deg[b] += 1
        assert min(deg) >= 1 and max(deg) <= 2
        cells = list(range(n)); rng.shuffle(cells)
        cells = [cells[i * K:(i + 1) * K] for i in range(h)]
        union = []
        for _ in range(q1):
            # a bulk permutation whose matching image lies inside the cells
            sigma = [None] * n
            pairs = []
            for c in cells:
                c = c[:]; rng.shuffle(c)
                pairs += [(c[2 * i], c[2 * i + 1]) for i in range(K // 2)]
            rng.shuffle(pairs)
            for (a, b), (x, y) in zip(M, pairs):
                if rng.random() < .5:
                    x, y = y, x
                sigma[a], sigma[b] = x, y
            pi = sigma + list(range(n, N))
            img = {frozenset((pi[a], pi[b])) for a, b in src}
            for k in range(r):
                z = n + k
                J = rng.randrange(n + k + 1)
                tau = list(range(N)); tau[z], tau[J] = J, z
                new = {frozenset(tau[x] for x in e) for e in img}
                assert len(new - img) <= 4
                img = new
                pi = [tau[y] for y in pi]
            assert img == {frozenset((pi[a], pi[b])) for a, b in src}
            union += [tuple(e) for e in img]
        cap = (1 + q1 * (4 * r + 1)) * K
        big = components(N, union)
        assert big <= cap, (big, cap)
        worst = max(worst, big / cap)
    print(f"3. {trials} random odd/even instances: <=4 edges change per swap; largest/cap ratio max {worst:.3f}")


def check_B():
    B = log(2) + log(16384) / 36
    ls = log(2)
    for j in range(8):
        assert ls <= B * 37 ** j * (1 + 1e-12), j
        ls = log(16384) + 37 * ls
    # minimal N with q >= 1 at delta = 1/20000
    print(f"4. ln s_j <= B 37^j holds; B = {B:.6f}; q >= 1 needs ln N >= 37 B/delta = {37 * B * 20000:.3e}")


def check_lambda():
    a = 26
    P = lambda u: u * u * (u - 1) ** (a - 2)
    u1 = 102; u2 = P(u1) // 2; u3 = P(u2) // 2
    from math import log as ln
    lu3 = ln(u3)  # Python handles big ints
    lam = (lu3 - ln(2) / 25) / a ** 2
    err = (24 / (u3 - 1) + 4 / P(u3)) / (25 * a * a)
    assert abs(lam - 4.58815) < 1e-4
    for L in [10.0, 1e3, 1e6, 1e12, 1e30]:
        j = ceil(log(L, 26) - 1e-12)
        assert a ** j * lam - L >= L * (lam - 1) * 0.999
    print(f"5. lambda_26 = {lam:.6f} (+/- {err:.1e}); d = ceil(log26 L) gives margin >= (lambda-1)L, so ceil(log26 ln N)+2 images")


def check_density(trials=200):
    rng = random.Random(3)
    worst = 0.0
    for _ in range(trials):
        sizes = [3, 4, 3]
        marg = [[rng.random() + .1 for _ in range(s)] for s in sizes]
        marg = [[x / sum(m) for x in m] for m in marg]
        a, b = 0.7, 1.3
        cells = list(product(*[range(s) for s in sizes]))
        prodw = {c: marg[0][c[0]] * marg[1][c[1]] * marg[2][c[2]] for c in cells}
        f = {c: rng.uniform(a, b) for c in cells}
        Z = sum(f[c] * prodw[c] for c in cells)
        f = {c: f[c] / Z for c in cells}  # renormalize; ratio range shrinks or scales
        lo, hi = min(f.values()), max(f.values())
        mu = {c: f[c] * prodw[c] for c in cells}
        # conditional of coordinate 2 given (x0, x1) vs its own marginal under mu
        m2 = [sum(mu[c] for c in cells if c[2] == z) for z in range(sizes[2])]
        # mu marginal of coord 2 differs from marg[2]; compare to product marginal marg[2]
        for x0, x1 in product(range(sizes[0]), range(sizes[1])):
            tot = sum(mu[(x0, x1, z)] for z in range(sizes[2]))
            for z in range(sizes[2]):
                ratio = mu[(x0, x1, z)] / tot / marg[2][z]
                worst = max(worst, ratio / (hi / lo))
                assert ratio <= hi / lo + 1e-12
    print(f"6. pinched joint density: conditional/product ratio <= hi/lo in {trials} trials (max fraction {worst:.3f})")


if __name__ == "__main__":
    check_insertion()
    check_history()
    check_cap()
    check_B()
    check_lambda()
    check_density()
    print("all checks passed")
