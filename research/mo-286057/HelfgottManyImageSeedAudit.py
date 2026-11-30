"""Exact finite bounds for the four-image marked certificate."""
from fractions import Fraction as Q
from math import comb

N_MIN = 10**1355
RHO_MIN = Q(1, 10**1294)
KAPPA = Q(17, 16)
U_START = 102
U = U_START**2 * (U_START - 1)**24 // 2
M_START = 33_000
H = 100
M = (3 * H + 1) * U


def check():
    n = N_MIN
    rho = RHO_MIN
    s_min = n * rho
    assert U**10 < n and s_min >= U
    # Startup and short-neighborhood replay (ShortComponentConfidence).
    startup_mean = KAPPA * n * (
        Q(300, n - 99) + comb(100, 2) * Q(303, n - 99)**2
    )
    assert startup_mean < 319
    addresses = (U_START - 1) * M_START
    replay = KAPPA * Q(
        8 * (M_START + 8 * 203) * (addresses + comb(addresses, 2)), n - 7
    )
    # Single-lap mass <= 1. Sum the two relaxed tails over all lengths.
    tail_sum = 1 + Q(2 * 101, 102 * 100)
    repeated = tail_sum**2 * sum(
        (Q(1, 101**p - 1) for p in range(1, 26)), Q(0)
    )
    ratio = Q(200**15, n)
    higher = 200**24 * ratio / (1 - ratio)
    distinct = KAPPA * (1 + repeated + higher) / (1 - Q(4950, n))
    assert distinct < Q(11, 10)
    q_star = Q(1, 10303)
    assert (1 - 26 * q_star)**2 - Q(1, 2) > Q(1, 3)
    # If the original seed is smaller, the first pair supplies a 50-fold launch.
    launch_loss = 1275 * KAPPA * (rho * Q(n, n - 100) + Q(30_300, n - 100))
    retained = (1 - Q(319, M_START) - launch_loss) * (1 - replay - distinct / H)

    # Substitute N_MIN and RHO_MIN into the decreasing envelopes.
    inflation = Q(n, n - 100)
    collision = Q(100 * 2 * U * 51, n - 100)
    eta = 26 * M / s_min
    moment = KAPPA * (
        inflation**2 + inflation / (rho * (U - 1)**25)
        + 101 * inflation * collision / rho
    )
    threshold = (1 - eta)**2 / Q(9, 10) - 1
    assert eta < 1 and threshold > 0
    conditional = 1 - (moment - 1 + 2 * eta) / threshold
    assert retained > Q(97, 100)
    assert retained * conditional > Q(12, 100)
    print(f"Retention > {float(retained):.8f}")
    print(f"Conditional marked success > {float(conditional):.8f}")
    print(f"Four-image success > {float(retained * conditional):.8f}")


if __name__ == "__main__":
    check()
