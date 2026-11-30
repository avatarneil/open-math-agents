"""Checks for HelfgottAffineGrowth.html (MO 286057(b), affine class, generic-walk exploration).

Labels V = F_2^n as ints (XOR), N = 2^n, m = N/2, G = AGL(n,2).  For a perfect matching X:
a_d(X) = #edges {x, x+d}, lam(X) = sum_d a_d^2 / m  (= 1 + 2 par(X)/m).

Walk from x_0 in A u B^g (B^g = g B g^-1): y_i = A x_i, x_{i+1} = B^g y_i.
Points p_0 = x_0, p_1 = y_0, p_2 = x_1, p_3 = y_1, ...   G_T = "p_0..p_T affinely independent".
If the component of x_0 has width <= w then G_{2w} fails.

Theorem E (proved on the page):
  Pr_{x_0,g}(not G_T) <= sum_{t=2}^{T} [2^{t-2} + 2(2^{t-2}-1) lam_{X(t)} N/(N-2^{t-2})] / (N-2^{t-2}),
  X(t) = A for odd t, B for even t.  (Bound(T) below.)
Occupancy lemma (used in the proof):
  E[1_{G_s} sum_{d in L_s, d != 0} a_d(A)] <= (2^s - 1) lam_A N/(N - 2^s), L_s = direction space of P_s.

1. Exact over all 322,560 elements of AGL(4,2) and all x_0: Pr(not G_T) for T = 2,3,4,
   Pr(width <= 1, 2), and the occupancy lemma for s = 1, 2 (exact rationals).
2. Sampled, n = 8..16: Pr(not G_{2w}) and Pr(width <= w) against Bound(2w), w up to ~n/2,
   for random, sqrt(m)-spike, sqrt(7m)-spike (lam ~ 8) and coset-block (lam ~ m/15) matchings;
   translation pair as the excluded case.  Each sample uses a fresh g.
3. Post-saturation illustration: share in width <= w for w up to 2n, largest-component share,
   frequency of a > 0.9N component, random pairs (no claim is proved here).
4. Comparison with Theorem A of FourthTupleSeed (2 R_K (lam_A lam_B)^(K-1)) vs Theorem E.
Run: python3 -I HelfgottAffineGrowth.py      (standard library only, about 1 minute)
"""
from fractions import Fraction as Fr
from math import factorial, log2
import random


# ---------------------------------------------------------------- basics
def gl_elements(n):
    N = 1 << n
    out = []

    def rec(cols, span):
        if len(cols) == n:
            out.append(tuple(cols))
            return
        for v in range(1, N):
            if v not in span:
                rec(cols + [v], span | {s ^ v for s in span})

    rec([], {0})
    return out


def lin_table(cols, n):
    N = 1 << n
    tab = [0] * N
    for x in range(1, N):
        low = (x & -x).bit_length() - 1
        tab[x] = tab[x & (x - 1)] ^ cols[low]
    return tab


def random_gl(n, rng):
    while True:
        cols, basis = [], []
        ok = True
        for _ in range(n):
            v = rng.randrange(1, 1 << n)
            w = v
            for b in basis:
                w = min(w, w ^ b)
            if not w:
                ok = False
                break
            basis.append(w)
            cols.append(v)
        if ok:
            return cols


def random_affine(n, rng):
    lt = lin_table(random_gl(n, rng), n)
    t = rng.randrange(1 << n)
    g = [v ^ t for v in lt]
    ginv = [0] * len(g)
    for x, y in enumerate(g):
        ginv[y] = x
    return g, ginv


def lam(X):
    N = len(X)
    a = [0] * N
    for x in range(N):
        if x < X[x]:
            a[x ^ X[x]] += 1
    return Fr(sum(v * v for v in a), N // 2), a


def random_matching(N, rng):
    p = list(range(N))
    rng.shuffle(p)
    X = [0] * N
    for i in range(0, N, 2):
        X[p[i]], X[p[i + 1]] = p[i + 1], p[i]
    return X


def spike_matching(N, rng, k=None):
    """about k = sqrt(m) edges share one difference d0, the rest random."""
    m = N // 2
    k = k or max(1, int(m ** 0.5))
    d0 = rng.randrange(1, N)
    X = [-1] * N
    pts = list(range(N))
    rng.shuffle(pts)
    used = 0
    for x in pts:
        if used >= k:
            break
        if X[x] < 0 and X[x ^ d0] < 0:
            X[x], X[x ^ d0] = x ^ d0, x
            used += 1
    rest = [x for x in range(N) if X[x] < 0]
    rng.shuffle(rest)
    for i in range(0, len(rest), 2):
        X[rest[i]], X[rest[i + 1]] = rest[i + 1], rest[i]
    return X


def blocky_matching(N, rng, s=4):
    """translation edges inside cosets of random s-dim subspaces? simpler: each block of 2^s
    consecutive labels (a coset of <e_0..e_{s-1}>) is matched by a translation chosen per block;
    gives lam about 2^(s-1)."""
    X = [0] * N
    B = 1 << s
    for base in range(0, N, B):
        d = rng.randrange(1, B)
        for x in range(base, base + B):
            X[x] = x ^ d
    return X


def translation(N, d):
    return [x ^ d for x in range(N)]


def add_point(basis, v):
    for b in basis:
        v = min(v, v ^ b)
    if v:
        basis.append(v)
        return True
    return False


def walk_generic_depth(A, Bg, x0, Tmax):
    """largest T <= Tmax with p_0..p_T affinely independent."""
    basis = []
    p = x0
    pts = [x0]
    t = 0
    while t < Tmax:
        nxt = A[p] if t % 2 == 0 else Bg[p]
        if not add_point(basis, nxt ^ x0):
            return t
        t += 1
        p = nxt
    return t


def widths(A, Bg):
    N = len(A)
    seen = [False] * N
    out = [0] * N  # width of the component of each label
    for s in range(N):
        if seen[s]:
            continue
        comp = []
        x = s
        w = 0
        while True:
            y = A[x]
            seen[x] = seen[y] = True
            comp += [x, y]
            w += 1
            x = Bg[y]
            if x == s:
                break
        for v in comp:
            out[v] = w
    return out


def bound_T(T, N, lamA, lamB):
    tot = Fr(0)
    for t in range(2, T + 1):
        P = 1 << (t - 2)
        lmb = lamA if t % 2 == 1 else lamB
        tot += (P + 2 * (P - 1) * lmb * Fr(N, N - P)) / (N - P)
    return tot


# ---------------------------------------------------------------- check 1
def check_exact_n4():
    n, N = 4, 16
    rng = random.Random(4)
    GL = gl_elements(n)
    assert len(GL) == 20160
    tabs = [lin_table(c, n) for c in GL]
    pairs = [
        ("random/random", random_matching(N, rng), random_matching(N, rng)),
        ("blocky s=2/blocky s=2", blocky_matching(N, rng, 2), blocky_matching(N, rng, 2)),
    ]
    for name, A, B in pairs:
        lA, aA = lam(A)
        lB, _ = lam(B)
        notG = {2: 0, 3: 0, 4: 0}
        wle = {1: 0, 2: 0}
        occ = {1: Fr(0), 2: Fr(0)}  # E[1_{G_s} sum_{L_s\0} a_d(A)]
        total = 0
        for lt in tabs:
            for tr in range(N):
                g = [v ^ tr for v in lt]
                gi = [0] * N
                for x, y in enumerate(g):
                    gi[y] = x
                Bg = [g[B[gi[y]]] for y in range(N)]
                W = widths(A, Bg)
                for x0 in range(N):
                    total += 1
                    # walk points
                    p = [x0]
                    for t in range(4):
                        p.append(A[p[-1]] if t % 2 == 0 else Bg[p[-1]])
                    basis = []
                    depth = 0
                    for t in range(1, 5):
                        if add_point(basis, p[t] ^ x0):
                            depth = t
                        else:
                            break
                    for T in (2, 3, 4):
                        if depth < T:
                            notG[T] += 1
                    for w in (1, 2):
                        if W[x0] <= w:
                            wle[w] += 1
                    for s in (1, 2):
                        if depth >= s:
                            span = {0}
                            for t in range(1, s + 1):
                                d = p[t] ^ x0
                                span |= {u ^ d for u in span}
                            occ[s] += sum(aA[d] for d in span if d)
        print(f"1. N=16 exact, {name}: lam_A={float(lA):.3f}, lam_B={float(lB):.3f}")
        for T in (2, 3, 4):
            pr = Fr(notG[T], total)
            bd = bound_T(T, N, lA, lB)
            assert pr <= bd, (name, T, pr, bd)
            print(f"   Pr(not G_{T}) = {float(pr):.4f} <= bound {float(bd):.4f}")
        for w in (1, 2):
            pr = Fr(wle[w], total)
            assert pr <= Fr(notG[2 * w], total)
            print(f"   Pr(width <= {w}) = {float(pr):.4f} <= Pr(not G_{2*w})")
        for s in (1, 2):
            e = occ[s] / total
            bd = (2 ** s - 1) * lA * Fr(N, N - 2 ** s)
            assert e <= bd, (name, s, e, bd)
            print(f"   occupancy s={s}: {float(e):.4f} <= {float(bd):.4f}")


# ---------------------------------------------------------------- check 2
def random_affine_lazy(n, rng):
    cols = random_gl(n, rng)
    t = rng.randrange(1 << n)
    # inverse: solve via Gaussian elimination on the column images
    N = 1 << n
    inv_cols = [0] * n
    # build inverse by tracking combinations: rows = (image, preimage)
    rows = [(cols[i], 1 << i) for i in range(n)]
    piv = []
    for img, pre in rows:
        for (pi, pp, bit) in piv:
            if img >> bit & 1:
                img ^= pi
                pre ^= pp
        bit = img.bit_length() - 1
        new = []
        for (pi, pp, b2) in piv:
            if pi >> bit & 1:
                pi ^= img
                pp ^= pre
            new.append((pi, pp, b2))
        piv = new + [(img, pre, bit)]
    for pi, pp, bit in piv:
        assert pi == 1 << bit
        inv_cols[bit] = pp

    def app(c, x):
        y = 0
        i = 0
        while x:
            if x & 1:
                y ^= c[i]
            x >>= 1
            i += 1
        return y

    g = lambda x: app(cols, x) ^ t
    gi = lambda y: app(inv_cols, y ^ t)
    return g, gi


def check_sampled():
    rng = random.Random(2026)
    for n in (8, 10, 12, 14, 16):
        N = 1 << n
        m = N // 2
        samples = 20000
        mats = [
            ("random", random_matching(N, rng), random_matching(N, rng)),
            ("spike sqrt(m)", spike_matching(N, rng), spike_matching(N, rng)),
            ("spike sqrt(7m)", spike_matching(N, rng, int((7 * m) ** 0.5)), random_matching(N, rng)),
            ("coset blocks", blocky_matching(N, rng, 4), random_matching(N, rng)),
        ]
        wmax = n // 2
        for name, A, B in mats:
            lA, _ = lam(A)
            lB, _ = lam(B)
            cnt = [0] * (2 * wmax + 2)
            wcnt = [0] * (wmax + 2)
            for _ in range(samples):
                g, gi = random_affine_lazy(n, rng)
                x0 = rng.randrange(N)
                basis = []
                p = x0
                dep = 2 * wmax
                closed = None
                for t in range(1, 2 * wmax + 1):
                    p = A[p] if t % 2 == 1 else g(B[gi(p)])
                    if t % 2 == 0 and p == x0 and closed is None:
                        closed = t // 2
                    if dep == 2 * wmax and not add_point(basis, p ^ x0):
                        dep = t - 1
                    if closed is not None and dep < 2 * wmax:
                        break
                for T in range(2, 2 * wmax + 1):
                    if dep < T:
                        cnt[T] += 1
                if closed is not None:
                    for w in range(closed, wmax + 1):
                        wcnt[w] += 1
            row = []
            for w in range(1, wmax + 1):
                T = 2 * w
                pr = cnt[T] / samples
                bd = float(bound_T(T, N, lA, lB))
                se = max(pr * (1 - pr), 1 / samples) ** 0.5 / samples ** 0.5
                assert pr <= bd + 4 * se, (n, name, w, pr, bd)
                assert wcnt[w] <= cnt[T]
                row.append(f"w={w}: {pr:.4f}/{bd:.4f} [{wcnt[w]/samples:.4f}]")
            print(f"2. n={n} {name} (lam {float(lA):.2f},{float(lB):.2f}): Pr(not G_2w)/bound [Pr(width<=w)]")
            print("   " + "; ".join(row))
        A, B = translation(N, 1), translation(N, 2)
        g, gi = random_affine(n, rng)
        Bg = [g[B[gi[y]]] for y in range(N)]
        assert max(widths(A, Bg)) <= 2
        print(f"   translation pair: lam = m = {m}, every width <= 2 (bound vacuous)")


# ---------------------------------------------------------------- check 3
def check_post_saturation():
    rng = random.Random(7)
    for n in (10, 12, 14):
        N = 1 << n
        A, B = random_matching(N, rng), random_matching(N, rng)
        reps = 200
        big = 0
        share = {w: 0.0 for w in (n // 2, n, 2 * n)}
        lmax = 0.0
        for _ in range(reps):
            g, gi = random_affine(n, rng)
            Bg = [g[B[gi[y]]] for y in range(N)]
            W = widths(A, Bg)
            mx = 2 * max(W)
            lmax += mx / N
            if mx > 0.9 * N:
                big += 1
            for w in share:
                share[w] += sum(1 for v in W if v <= w) / N
        s = ", ".join(f"w<={w}: {share[w]/reps:.4f}" for w in share)
        print(f"3. n={n} random pair, {reps} g: mean share {s}; mean largest {lmax/reps:.3f}; "
              f"Pr(>0.9N) ~ {big/reps:.2f}")


# ---------------------------------------------------------------- check 4
def check_comparison():
    def c_w(w):
        return 3 ** (w - 1) * 4 ** ((w - 1) ** 2)

    def R(K):
        return sum(w * (2 * w - 1) * 2 ** (2 * w - 1) * factorial(w) * factorial(w - 1) * c_w(w) ** 2
                   for w in range(1, K + 1))

    lamv = 1.5  # E lam under exact 4-wise laws, limit 1 + 1/2
    out = []
    for K in (2, 3, 4, 6, 8, 10):
        A_bd = 2 * R(K) * (lamv * lamv) ** (K - 1)
        E_bd = 4 ** K * (1 + 4 * lamv) / 2  # Theorem E, N -> infinity, expected labels
        out.append(f"K={K}: log2 ThmA {log2(A_bd):.1f} vs log2 ThmE {log2(E_bd):.1f}")
    print("4. expected labels in width<=K (lam=1.5): " + "; ".join(out))
    # width reached: largest K with expected labels in width <= K below N/10 (exact arithmetic)
    lq = Fr(3, 2)
    for n in (20, 40, 64, 128, 256):
        N = 2 ** n
        KA = max([K for K in range(1, 40)
                  if 2 * R(K) * (lq * lq) ** (K - 1) < Fr(N, 10) and 2 ** (2 * K - 1) <= N] or [0])
        KE = max(K for K in range(1, n // 2 + 1)
                 if 4 ** K * (1 + 4 * lq) / 2 / (1 - Fr(4 ** (K - 1), N)) ** 2 < Fr(N, 10))
        print(f"   n={n}: width certified for 90% of labels (in expectation): Thm A K={KA}, Thm E K={KE}")


if __name__ == "__main__":
    check_exact_n4()
    check_sampled()
    check_post_saturation()
    check_comparison()
    print("all checks passed")
