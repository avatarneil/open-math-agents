"""Checks for the many-centers note (HelfgottManyCenters.html).

Exact parts use Fractions.  The last section is a Monte Carlo experiment and is
reported as such.  Run:  python3 -I HelfgottManyCenters.py
"""

from collections import deque
from fractions import Fraction
from itertools import combinations
from math import comb, exp, factorial, lgamma, log
import random

S = 50  # edges controlled by 100-label tuple marginals


# ---------------------------------------------------------------- matchings
def partition(*matchings):
    classes = [-1] * len(matchings[0])
    count = 0
    for root in range(len(classes)):
        if classes[root] >= 0:
            continue
        classes[root] = count
        todo = [root]
        while todo:
            v = todo.pop()
            for mt in matchings:
                w = mt[v]
                if classes[w] < 0:
                    classes[w] = count
                    todo.append(w)
        count += 1
    return classes


def switch(mt, u, v):
    a, b = mt[u], mt[v]
    if a == v:
        return mt
    res = list(mt)
    res[u], res[b] = b, u
    res[v], res[a] = a, v
    return tuple(res)


def all_matchings(n):
    if n == 0:
        yield ()
        return
    def rec(free):
        if not free:
            yield {}
            return
        a = free[0]
        for i in range(1, len(free)):
            b = free[i]
            rest = free[1:i] + free[i + 1:]
            for d in rec(rest):
                d = dict(d)
                d[a] = b
                d[b] = a
                yield d
    for d in rec(list(range(n))):
        yield tuple(d[i] for i in range(n))


# ------------------------------------------------- 1. shared-edge inequality
def check_shared_edges(m):
    """dist(B,X) = m - cyc and |B cap X| >= m - 2 dist, all X on 2m labels."""
    base = tuple(i ^ 1 for i in range(2 * m))
    dist = {base: 0}
    q = deque([base])
    while q:
        x = q.popleft()
        for u, v in combinations(range(2 * m), 2):
            y = switch(x, u, v)
            if y not in dist:
                dist[y] = dist[x] + 1
                q.append(y)
    for x, d in dist.items():
        cyc = len(set(partition(x, base)))
        assert d == m - cyc
        shared = sum(1 for i in range(0, 2 * m, 2) if x[i] == i + 1)
        assert shared >= m - 2 * d
    return len(dist)


# --------------------------------------------- 2. ball mass and center count
def u_edges(m, s):
    """Uniform probability that s prescribed disjoint edges are present."""
    p = Fraction(1)
    for i in range(s):
        p /= 2 * m - 2 * i - 1
    return p


def ball_mass_bound(m, rho, s=S, eps=Fraction(0)):
    """Upper bound on Pr(dist(X,B) <= rho) for relative error eps at s edges."""
    q = m - 2 * rho
    if q < s:
        return Fraction(1)
    return min(Fraction(1), (1 + eps) * comb(m, s) * u_edges(m, s) / comb(q, s))


def critical_C():
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(80):
        mid = (lo + hi) / 2
        if 10 * mid**51 < 1:
            lo = mid
        else:
            hi = mid
    a = (lo + hi) / 2
    return float((1 - a) / (2 * (1 - a**50)))


def check_ball_counts():
    C = critical_C()
    rows = []
    previous = 0
    for m in (10**3, 10**4, 10**5, 10**6):
        rho = int(C * m)
        b = ball_mass_bound(m, rho)
        # log10 of the minimum number of centers 1/b
        lg = -log(b.numerator) / log(10) + log(b.denominator) / log(10)
        asym = S * log(2 * (m - 2 * rho)) / log(10)
        assert lg > previous
        previous = lg
        rows.append((m, rho, round(lg, 3), round(asym, 3)))
        assert lg > 0
    return rows


# ------------------------------------- 3. exact cycle-count law (uniform pair)
def check_cycle_law(m):
    """Cycle count of B u U, U uniform, equals sum of Bernoulli(1/(2i-1))."""
    base = tuple(i ^ 1 for i in range(2 * m))
    counts = {}
    total = 0
    for x in all_matchings(2 * m):
        c = len(set(partition(x, base)))
        counts[c] = counts.get(c, 0) + 1
        total += 1
    poly = [Fraction(1)]
    for i in range(1, m + 1):
        p = Fraction(1, 2 * i - 1)
        new = [Fraction(0)] * (len(poly) + 1)
        for k, a in enumerate(poly):
            new[k] += a * (1 - p)
            new[k + 1] += a * p
        poly = new
    for k, a in enumerate(poly):
        assert Fraction(counts.get(k, 0), total) == a
    return total


def log_tail_cycles(m, L):
    """log Pr(sum_{i<=m} Bernoulli(1/(2i-1)) >= L), Chernoff bound."""
    H = sum(1.0 / (2 * i - 1) for i in range(1, m + 1))
    lam = log(L / H)
    logmgf = sum(log(1 + (exp(lam) - 1) / (2 * i - 1)) for i in range(1, m + 1))
    return -lam * L + logmgf


def generic_center_threshold(m, W, theta):
    """Smallest K with log|Omega| + K log p < 0 (no common partner, union bound)."""
    L = int(theta * m / W) + 1          # cycles needed for theta*m tokens in widths <= W
    logp = log_tail_cycles(m, L)
    logomega = lgamma(2 * m + 1) - m * log(2) - lgamma(m + 1)
    K = int(-logomega / logp) + 1
    return K, logp


# --------------------------- 4. refresh kernel: equivariance and exact moments
def refresh_kernel(y):
    """One switch: pick two distinct y-edges (tokens) and one endpoint of each,
    transpose those endpoints.  Returns dict outcome -> probability."""
    n = len(y)
    edges = [(a, y[a]) for a in range(n) if a < y[a]]
    out = {}
    pairs = list(combinations(range(len(edges)), 2))
    w = Fraction(1, 4 * len(pairs))
    for i, j in pairs:
        for ei in edges[i]:
            for ej in edges[j]:
                z = switch(y, ei, ej)
                out[z] = out.get(z, 0) + w
    return out


def relabel(sigma, y):
    res = [0] * len(y)
    for a in range(len(y)):
        res[sigma[a]] = sigma[y[a]]
    return tuple(res)


def check_refresh(n=8):
    mats = list(all_matchings(n))
    gens = [tuple([1, 0] + list(range(2, n))), tuple(list(range(1, n)) + [0])]
    for y in mats:
        k = refresh_kernel(y)
        for g in gens:
            kg = refresh_kernel(relabel(g, y))
            assert kg == {relabel(g, z): p for z, p in k.items()}
    # an exactly 1-edge-uniform sparse law: translation matchings of F_2^3
    law = {}
    for v in range(1, n):
        x = tuple(a ^ v for a in range(n))
        law[x] = Fraction(1, n - 1)
    def edge_marginals(lw):
        mg = {}
        for x, p in lw.items():
            for a in range(n):
                if a < x[a]:
                    mg[(a, x[a])] = mg.get((a, x[a]), 0) + p
        return mg
    target = Fraction(1, n - 1)
    assert all(v == target for v in edge_marginals(law).values())
    for _ in range(3):
        new = {}
        for x, p in law.items():
            for z, q in refresh_kernel(x).items():
                new[z] = new.get(z, 0) + p * q
        law = new
        mg = edge_marginals(law)
        assert len(mg) == comb(n, 2) and all(v == target for v in mg.values())
    # 2-edge marginals are NOT uniform for this law; the kernel cannot create them
    return len(law)


# ----------------------------------- 5. robust-defeat width W(rho, eta) table
def giant_lower(z, W):
    """Token giant fraction lower bound 1 - x^W, x solving x = 1 - z + z x^(W-1)."""
    x = 0.0
    for _ in range(100000):
        nx = 1 - z + z * x ** (W - 1)
        if abs(nx - x) < 1e-15:
            break
        x = nx
    return 1 - x**W


def width_for(rho, eta):
    """Smallest W such that big-cycle mass 0.9+eta, after selecting z = 2 rho'
    tokens (rho' = 0.99 rho) of which a fraction >= 0.9+eta pair inside big
    blocks, has auxiliary giant above 0.9 + eta/2."""
    z = 2 * 0.99 * rho * (0.9 + eta)
    for W in range(51, 10**6):
        if (0.9 + eta) * giant_lower(z, W) > 0.9 + eta / 2:
            return W
    return None


# ----------------------------- 6. Monte Carlo: cutoff law versus far centers
class DSU:
    def __init__(self, n):
        self.p = list(range(n))
        self.s = [1] * n
    def find(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a
    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            if self.s[a] < self.s[b]:
                a, b = b, a
            self.p[b] = a
            self.s[a] += self.s[b]


def cutoff_red(m, rng, width=51):
    """Red matching whose overlay with B = {2i,2i+1} is all width-51 cycles,
    blocks uniform on tokens, each block a uniform alternating cycle."""
    assert m % width == 0
    tokens = list(range(m))
    rng.shuffle(tokens)
    red = [0] * (2 * m)
    for b in range(0, m, width):
        blk = tokens[b:b + width]
        ends = []
        for t in blk:
            o = rng.randrange(2)
            ends.append((2 * t + o, 2 * t + 1 - o))  # (in, out)
        for i in range(width):
            out = ends[i][1]
            inn = ends[(i + 1) % width][0]
            red[out] = inn
            red[inn] = out
    return red


def hamiltonian_partner(m, rng):
    """Uniform X with B u X a single alternating cycle."""
    tokens = list(range(m))
    rng.shuffle(tokens)
    x = [0] * (2 * m)
    ends = []
    for t in tokens:
        o = rng.randrange(2)
        ends.append((2 * t + o, 2 * t + 1 - o))
    for i in range(m):
        out = ends[i][1]
        inn = ends[(i + 1) % m][0]
        x[out] = inn
        x[inn] = out
    return x


def uniform_matching(n, rng):
    lab = list(range(n))
    rng.shuffle(lab)
    x = [0] * n
    for i in range(0, n, 2):
        x[lab[i]] = lab[i + 1]
        x[lab[i + 1]] = lab[i]
    return x


def overlay_stats(r, x, W=510):
    n = len(r)
    d = DSU(n)
    for a in range(n):
        d.union(a, r[a])
        d.union(a, x[a])
    sizes = {}
    for a in range(n):
        ra = d.find(a)
        sizes[ra] = sizes.get(ra, 0) + 1
    largest = max(sizes.values())
    bounded = sum(s for s in sizes.values() if s <= 2 * W)
    return largest / n, bounded / n


def monte_carlo(m=51 * 120, trials=200, seed=20261130):
    rng = random.Random(seed)
    res = {}
    for name, gen in (("uniform second center", lambda: uniform_matching(2 * m, rng)),
                      ("Hamiltonian second center", lambda: hamiltonian_partner(m, rng)),
                      ("independent cutoff, other center", None)):
        giants = 0
        bmass = 0.0
        for _ in range(trials):
            r = cutoff_red(m, rng)
            if gen is None:
                # second law: cutoff around an independent uniform center B'
                sigma = list(range(2 * m))
                rng.shuffle(sigma)
                y = cutoff_red(m, rng)
                x = [0] * (2 * m)
                for a in range(2 * m):
                    x[sigma[a]] = sigma[y[a]]
            else:
                x = gen()
            lg, bm = overlay_stats(r, x)
            giants += lg > 0.9
            bmass += bm
        res[name] = (giants / trials, bmass / trials)
    return res


if __name__ == "__main__":
    print("shared-edge inequality and switch distance, matchings checked:",
          [check_shared_edges(m) for m in range(1, 6)])
    print("cycle-count law Bernoulli(1/(2i-1)) exact, matchings checked:",
          [check_cycle_law(m) for m in range(1, 6)])
    print("refresh kernel equivariant on 8 labels; 1-edge exactness preserved; final support",
          check_refresh())
    print("C =", critical_C())
    print("ball counts (m, radius, log10 min #centers, log10 (2(m-2rho))^50):")
    for row in check_ball_counts():
        print("   ", row)
    print("generic centers: K needed to kill all common partners (W=51, theta=0.1)")
    for m in (10**4, 10**5, 10**6, 10**7):
        K, lp = generic_center_threshold(m, 51, 0.1)
        print(f"    m={m:>8}: K={K}, log p={lp:.4g}, W/theta={51/0.1:.0f}")
    print("W(rho, eta) for robust defeat necessity:")
    for rho in (0.005, 0.01, 0.0246):
        print("   ", rho, [width_for(rho, e) for e in (0.05, 0.02, 0.01)])
    print("Monte Carlo (cutoff red law around B, m = 6120, 200 trials):")
    for k, (g, b) in monte_carlo().items():
        print(f"    {k:34s} giant freq {g:.3f}, mean token mass in components <= 1020 labels {b:.4f}")
