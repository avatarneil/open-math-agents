"""Rational certificates for two independent relabelings and a single upper-capped relative law."""
from fractions import Fraction as Q
from functools import lru_cache


U = Q(17, 16)


def root_up(x, degree):
    scale = 10**9
    lo, hi = 0, 2 * scale
    while Q(hi, scale)**degree < x:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Q(mid, scale)**degree >= x:
            hi = mid
        else:
            lo = mid
    return Q(hi, scale)


@lru_cache(None)
def excess(width):
    return root_up(U, 100 // width) - 1


def split_cost(weight):
    assert weight >= 2
    return weight**2 / (2 * (weight - 1))


def product_floor(p, C, two_sided):
    q = 1 - p
    k = Q(1, 16) if two_sided else Q(1)
    z = Q(3, 1000) if two_sided else Q(3, 100)
    missing = (1 + k / 16) * q**101
    cap = p
    options = [(Q(1), Q(0))]
    for i in range(1, 101):
        if i <= 50:
            mean = q**i
            rare = min(mean, 1 - mean)
            variance = k * excess(2*i) + 2 * excess(i)**2
            cutoff = root_up(variance / (4*z), 2)
            options.append((mean + rare*cutoff, rare*variance / (4*cutoff)))
        cap_i, loss_i = min(options, key=lambda pair: z*pair[0] + pair[1])
        cap += p * cap_i
        missing += p * loss_i
    mean_floor = C**51 * p**49
    path_lower = 1 - excess(50)**2
    disconnected = 1 - path_lower**2 / (1 + k*excess(100) + path_lower/mean_floor)
    traffic = k * excess(2) + 2 * excess(1)**2
    return 1 - 10*missing - 2*split_cost(5*cap)*disconnected - traffic


def relative_floor(p):
    q = 1 - p
    gap_cut = Q(102, 100)
    cap = p
    missing = U * q**26
    for j in range(1, 26):
        cap += p * (q*gap_cut)**j
        r = 100 // j
        missing += U*p*q**j*(1-Q(1,r))**(r-1)/(r*gap_cut**(j*(r-1)))
    cell_limit, traffic_floor = Q(5, 4), Q(1, 2)
    complement_limit = 1 + (1 - traffic_floor)*p/q
    assert 5*cap >= cell_limit/traffic_floor
    tail = U * Q(99, 100)**99 / 100
    split_error = tail*(q/p/complement_limit**99 + 2/cell_limit**99)/traffic_floor
    base = 1 - excess(1)*q/p
    assert base > 0
    disconnected = 1 - base**100/U
    return 1 - 10*missing - 2*split_cost(5*cap)*disconnected - split_error


if __name__ == "__main__":
    for p, C, two_sided, floor in [
        (".035", 32, False, ".0014"), (".04", 27, False, ".1265"),
        (".06", 19, False, ".3410"), (".10", 12, False, ".4621"),
        (".02321", 52, True, ".00084"), (".02325", 50, True, ".00467"),
        (".03", 40, True, ".4711"), (".10", 12, True, ".9503"),
    ]:
        result = product_floor(Q(p), C, two_sided)
        assert result > Q(floor), (p, result)
        print(f"independent  p={p} C={C} two-sided={two_sided}: {float(result):.9f}")
    for p, floor in [(".365", ".0061"), (".40", ".0909"), (".60", ".3892")]:
        result = relative_floor(Q(p))
        assert result > Q(floor), (p, result)
        print(f"relative upper cap  p={p}: {float(result):.9f}")
