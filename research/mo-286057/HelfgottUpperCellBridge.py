"""Upper-only cell bridges for MO 286057(b): individual versus relative caps.

Run:  python3 -I HelfgottUpperCellBridge.py      (exact rationals, a few seconds)

Two regimes, both with U = 17/16 on injective prescriptions of <= 100 labels.

  INDIVIDUAL  sigma_1, sigma_2 independent, each capped by U.  Then every
              cylinder {pi x = y} of pi = sigma_1^{-1} sigma_2 has density in
              [L, U] with L = 1 - (U-1)^2 = 255/256  (product lemma, part 1).
  RELATIVE    only the law of pi is capped by U; no lower bound at all.

Cells are subsets of source components (sizes in [b, 2b)), marked stub
fractions rho_L, rho_R.  The script certifies, for each regime, the liminf of
the probability of a component > 0.9 N, as a function of rho, by chaining

  core failure delta  ->  SharedCellCore split bound  ->  CoreExterior charge.

INDIVIDUAL uses the per-pair LargeCellBridge second moment with the asymmetric
pair (L, U).  RELATIVE uses the averaged walk bound (part 3 below) with
phi = (1 - kappa)^100 / U, kappa = (U^(1/100) - 1)(1 - rho)/rho.
"""
from fractions import Fraction as Q
from math import comb
import random

EPS = Q(1, 16)
U = 1 + EPS
L_IND = 1 - EPS**2            # 255/256


# ---------------------------------------------------------------- part 1
def product_lemma_check(trials=2000, size=5, seed=1):
    """1+E[FG] in [1-eps^2, 1+eps] for mean-zero F,G with values in [-1,eps];
    both ends attained.  F,G are the centred densities of sigma_2 x and
    sigma_1 y on the (N)_t possible image tuples."""
    rng = random.Random(seed)
    def rand_centred():
        # random density in [0, 17/16] with mean exactly 1: put mass 17/16 on a
        # random set, 0 elsewhere, and one balancing value in [0, 17/16]
        while True:
            w = [Q(rng.randint(0, 17), 16) for _ in range(size - 1)]
            last = size - sum(w)
            if 0 <= last <= U:
                return [x - 1 for x in w + [last]]
    lo, hi = Q(10), Q(-10)
    for _ in range(trials):
        F, G = rand_centred(), rand_centred()
        val = 1 + sum(f * g for f, g in zip(F, G)) / size
        assert L_IND <= val <= U, val
        lo, hi = min(lo, val), max(hi, val)
    # extremal pairs on a 17-point space: values -1 (once) and 1/16 (16 times)
    n = 17
    F = [Q(-1)] + [EPS] * 16
    G_same = F[:]
    G_disj = [EPS] + [Q(-1)] + [EPS] * 15
    up = 1 + sum(f * g for f, g in zip(F, G_same)) / n
    low = 1 + sum(f * g for f, g in zip(F, G_disj)) / n
    assert up == U and low == L_IND, (up, low)
    return lo, hi


# ---------------------------------------------------------------- shared tools
def joined_core_split(q, v):
    """SharedCellCore t=0 bound: P(B=0) <= ((sqrt v + sqrt(v+4q))/2)^2,
    certified as an upper root of (f-q)^2 >= f v, f >= q, by bisection."""
    lo, hi = q, Q(1)
    if (hi - q) ** 2 < hi * v:
        return Q(1)
    for _ in range(80):
        mid = (lo + hi) / 2
        if (mid - q) ** 2 >= mid * v:
            hi = mid
        else:
            lo = mid
    return hi


def exterior(rho, visits, delta, t, upper):
    """CoreExterior charge: E F <= upper * E(1 - Z/t)^+ + delta * mu / t,
    Z ~ Bin(visits, rho), mu = visits * rho.  Upper-only form of T."""
    loss = sum(Q(t - i, t) * comb(visits, i) * rho**i * (1 - rho)**(visits - i)
               for i in range(t))
    return min(Q(1), upper * loss) + delta * visits * rho / t


def best_exterior(rho, visits, delta, upper):
    return min(exterior(rho, visits, delta, t, upper) for t in range(1, visits + 1))


# ---------------------------------------------------------------- part 2/3
_ROOTS = {}
def root_excess(m=100):
    """Rational x0 >= U^(1/m) - 1, certified by (1+x0)^m >= U."""
    if m not in _ROOTS:
        x0 = Q(round((float(U) ** (1 / m) - 1) * 10**9) + 1, 10**9)
        assert (1 + x0) ** m >= U
        _ROOTS[m] = x0
    return _ROOTS[m]


def kappa(rho_target):
    """Averaged-traffic loss when the partner shore has marked mass rho_target.
    rho_target = 1 (partner shore with no isolated labels, pair/triple cells)
    gives kappa = 0: then T = |S_L| pointwise."""
    rho_target = Q(rho_target)
    return root_excess() * (1 - rho_target) / rho_target


def delta(route, rho_partner):
    """Expected marked-stub fraction outside the best core on a shore."""
    if route == "pair":                          # needs a lower factor: individual only
        return 1 - L_IND**2 / U
    k = kappa(rho_partner)                       # averaged, upper caps only
    return 1 - (1 - k) ** 100 / U


def chain(rho, d, cores, v=None):
    """liminf P(component > 0.9N) lower bound; cores = 1 (left core only,
    51 marked left visits) or 2 (both cores, 101 visits, SharedCellCore split)."""
    if cores == 1:
        return 1 - 10 * best_exterior(rho, 51, d, U)
    split = joined_core_split(2 * d, v)
    return 1 - split - 10 * best_exterior(rho, 101, d, U)


def fchain(rho, d, cores, v=None):
    """Float mirror for threshold search."""
    from math import comb as C
    Uf = float(U)
    visits = 51 if cores == 1 else 101
    pmf = [C(visits, i) * rho**i * (1 - rho)**(visits - i) for i in range(visits + 1)]
    ext = min(min(1.0, Uf * sum((t - i) / t * pmf[i] for i in range(t))) + d * visits * rho / t
              for t in range(1, visits + 1))
    split = 0.0 if cores == 1 else min(1.0, ((v**.5 + (v + 8 * d)**.5) / 2)**2)
    return 1 - split - 10 * ext


SCENARIOS = {
    # name: (description, routes allowed, partner mass as function of rho, v function or None)
}


def scenario_delta(regime, both_large, rho, rho_small):
    partner = rho if both_large else rho_small
    routes = ["avg"] + (["pair"] if regime == "individual" else [])
    return min(delta(r, partner) for r in routes)


def scenario_v(regime, rho):
    lz = L_IND if regime == "individual" else 1 - kappa(rho)
    return U - 2 * lz + 1


def threshold(fun, lo=0.001, hi=0.999, steps=40):
    if fun(hi) <= 0:
        return None
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if fun(mid) > 0 else (mid, hi)
    return hi


def main():
    lo, hi = product_lemma_check()
    print(f"[1] product lemma: random range [{float(lo):.6f}, {float(hi):.6f}] "
          f"inside [255/256, 17/16]; both extremes attained.")
    print(f"    per-pair failure 1 - L^2/U = {float(delta('pair', 1)):.6f}"
          f"   (old two-sided 1/256 law: {float(1 - (1-Q(1,256))**2/(1+Q(1,256))):.6f})")
    print(f"    U^(1/100) - 1 <= {float(root_excess()):.9f}")
    for r in (Q(1), Q(1, 2), Q(1, 5), Q(1, 10), Q(3, 100)):
        print(f"    partner mass {float(r):5.3f}: kappa={float(kappa(r)):.6f}, "
              f"averaged delta <= {float(delta('avg', r)):.5f}")
    print()
    rows = []
    for regime in ("individual", "relative"):
        for both, rs, label in ((True, None, "both shores large, b>>N^(1/51)"),
                                (False, 1.0, "one large shore, partner without isolates, b>>N^(1/26)"),
                                (False, 0.5, "one large shore, partner cell mass 1/2, b>>N^(1/26)")):
            for cores in ((1, 2) if both else (1,)):
                def fun(r, regime=regime, both=both, rs=rs, cores=cores):
                    d = float(scenario_delta(regime, both, Q(r).limit_denominator(10**6), Q(rs) if rs else None))
                    v = float(scenario_v(regime, Q(r).limit_denominator(10**6))) if cores == 2 else None
                    return fchain(r, d, cores, v)
                t = threshold(fun)
                rows.append((regime, label, cores, t))
                ttxt = f"rho >= {t:.4f}" if t else "none"
                print(f"[2] {regime:10s} | {label:55s} | cores={cores} | {ttxt}")
    print()
    # exact certificates slightly above each threshold
    certs = [("individual", True, None, 1, Q(35, 100)), ("individual", True, None, 2, Q(83, 100)),
             ("relative", True, None, 1, Q(70, 100)), ("relative", True, None, 2, Q(87, 100)),
             ("individual", False, Q(1), 1, Q(26, 100)), ("relative", False, Q(1), 1, Q(26, 100)),
             ("individual", False, Q(1, 2), 1, Q(35, 100))]
    for regime, both, rs, cores, rho in certs:
        d = scenario_delta(regime, both, rho, rs)
        v = scenario_v(regime, rho) if cores == 2 else None
        val = chain(rho, d, cores, v)
        assert val > 0, (regime, both, rs, cores, rho, float(val))
        print(f"    exact: {regime}, both={both}, partner={rs}, cores={cores}, rho={rho}: "
              f"delta={float(d):.5f}, liminf P > {float(val):.5f}")
    # target-fixed pools, one matching image: edges cost 2 labels, so walks of
    # 25 edges, complement moment of order 50, exponent 1/26
    x50 = float(U) ** (1 / 50) - 1
    print()
    for th in (0.03, 0.1, 0.3, 0.5):
        k = x50 * (1 - th) / th
        print(f"[4] pools theta={th:4.2f}: averaged pool-pair mass >= {(1-k)**50/float(U):.4f} at b>>N^(1/26);"
              f"  UpperFragmentedPools E(1-a) <= {1/(16*49*th):.4f} at b>>N^(1/2)")
    print("All assertions passed.")


if __name__ == "__main__":
    main()
