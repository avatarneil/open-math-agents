"""Independent rational verification of the first-split bounds."""
from fractions import Fraction as Q
from math import comb, prod

K = Q(17, 16)
N0 = 583 * 10**21
P = 102**2 * 101**24


def rank(k):
    return 400 * sum(
        comb(2*k + leaves - 1, branches - 1)
        * prod(range(1, 2*(branches + leaves + k), 2))
        * comb(100, branches + leaves + k)
        * (2*k + leaves + 1)**(2*k + leaves + 1)
        for leaves in range(3)
        for branches in range(1, 2*k + leaves + 1)
    )


def bell(n):
    row = [1]
    for _ in range(n):
        next_row = [row[-1]]
        for entry in row:
            next_row.append(next_row[-1] + entry)
        row = next_row
    return row[0]


RANK = [rank(k) for k in range(6)]
BELL = bell(100)


def higher(n):
    return sum(Q(RANK[k], n**k) for k in range(1, 6)) + Q(BELL, n**6)


def lap_sum(kind):
    def tail(k):
        if not k:
            return Q(202, 203) if kind in {"three", "improved"} else Q(1)
        seam = Q(1) if kind == "prior" else Q(1, 2) if k % 2 else (
            Q(201, 202) if kind in {"three", "improved"} else Q(1)
        )
        return seam / (102 * 101**((k - 1)//2))

    result = Q(0)
    for a in range(50):
        for b in range(50 - a):
            d = 100 - 2*(a + b)
            for p in range(2, d + 1, 2):
                if d % p or (p == d and kind in {"three", "later"}):
                    continue
                power = (d - p)//2 - (kind == "later")
                result += tail(a) * tail(b) / 101**power
    return result


def factor(n):
    return K / (1 - Q(4950, n))


def local_margin(n, constant):
    def score(t):
        return ((1 - 26*t)/(1 - t))**2
    return (1 - Q(10**19, n)) * (
        score(Q(33000, n)) + score(Q(1, 10303))
    ) - Q(n, P) - factor(n)*(constant + higher(n))


def deep_terms(n, cap, depth):
    nodes = cap * sum(101**j for j in range(depth))
    failure = K * Q(cap*nodes + 204*comb(nodes, 2), n - 4*depth + 1)
    baseline = (1 - Q(26*cap, n))**2
    short = Q(4*cap, n)
    other = max(short, Q(1, 1 + 102*101**(depth - 1)))
    disconnected = (1 - 26*short)**2 + (1 - 26*other)**2
    return failure, baseline, disconnected


def deep_margin(lo, hi, cap, depth, constant):
    bad, baseline, disconnected = deep_terms(lo, cap, depth)
    upper = Q(hi, P) + factor(lo)*(constant + higher(lo))
    return 1 - bad - (upper - baseline)/(disconnected - baseline)


def main():
    correction = lap_sum("three")
    assert Q("2.47511e-48") < correction < Q("2.47513e-48")
    constant = 1 + correction
    replay = K*8*(33000 + 8*203)*(3333000 + comb(3333000, 2))
    assert replay*N0 < 10**19 * (N0 - 7)
    for cyclic, endpoint in (
        (lap_sum("improved"), 12041978037642310595766906798611707125272288399277920),
        (constant, 12320636808923625245100660999421093423448011916265417),
    ):
        assert local_margin(N0, cyclic) > 0
        assert local_margin(endpoint, cyclic) > 0 >= local_margin(endpoint + 1, cyclic)
    assert local_margin(118*10**50, constant) > Q("0.0394113")
    for lo, hi, depth, floor in (
        (N0, 10**40, 3, "0.8395"),
        (10**40, 10**50, 5, "0.8392"),
        (10**50, 118*10**50, 8, "0.03994"),
        (10**50, 120*10**50, 8, "0.02627"),
    ):
        startup = 1 - K*Q(100*303*lo, (lo - 99)*330001)
        assert startup > 0
        bound = startup*deep_margin(lo, hi, 330000, depth, constant)
        assert bound > Q(floor)
        print(f"Depth {depth}, interval [{lo:.3g}, {hi:.3g}], probability {float(bound):.12f}")
    for cyclic, endpoint in (
        (lap_sum("prior"), 11823235218756700495872838995632599574135601056418349),
        (constant, 12384674327935282742651643888419214967846158266441071),
    ):
        assert deep_margin(10**50, endpoint, 33000, 8, cyclic) > 0
        assert deep_margin(10**50, endpoint + 1, 33000, 8, cyclic) <= 0

    later = lap_sum("later")
    identical = 3*Q(3, 101)**24*(RANK[0] + 40000)
    assert later < Q("2.525e-46")
    assert later + identical < Q("2.985e-24")

    n = 10**100
    overhead = factor(n)*(constant + higher(n))/(1 - Q(10**19, n)) + Q(26*33000, 10303)
    threshold = P//2
    weight_density = (1 + Q(1, threshold - 1))*(Q(1, P) + overhead/n)
    weight_density += overhead/(n*101*(1 - Q(threshold - 1, P)))
    seed = P - 10**7
    assert weight_density <= Q(1, seed)
    eps = (later + identical)/seed
    assert 2 - factor(n)*(1 + eps + higher(n) + Q(122*10**1353, seed**26)) > Q("0.006515")
    assert 2 - factor(n)*(1 + eps + higher(n) + Q(10**1355, seed**26)) > Q("0.174397")


if __name__ == "__main__":
    main()
