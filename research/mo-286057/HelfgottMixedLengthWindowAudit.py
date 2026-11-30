"""Independent mixed-length bounds with stem savings and a replay-free giant test."""

from fractions import Fraction as Q

from HelfgottSingleLapAudit import higher

CAP = Q(17, 16)
START = 10**50
CAP_SHORT = 33_000
ORIGINAL = 12508521071214635570078160327303407117524619848468722
OLD_SCALES = {length: 102**2 * 101**(length//2 - 1)
              for length in range(2, 51, 2)}
SCALES = {0: 102, **OLD_SCALES}
TOTAL = sum(SCALES.values())


def tail(length, sharpen):
    if not length:
        return Q(202, 203) if sharpen else Q(1)
    return Q(1, 102 * 101**((length - 1)//2))


def cycle_tail(length, sharpen):
    factor = tail(length, sharpen)
    if sharpen and length:
        factor *= Q(1, 2) if length % 2 else Q(201, 202)
    return factor


def lap_weights(core, allow_one):
    largest = core if allow_one else core//2
    return sum(Q(1, 101**((core - lap)//2))
               for lap in range(2, largest + 1, 2) if core % lap == 0)


REPEAT = {d: lap_weights(d, False) for d in range(2, 101, 2)}
ALL_LAPS = {d: lap_weights(d, True) for d in range(2, 51, 2)}


def repeat_sum(sharpen):
    return sum(Q(scale_left * scale_right, TOTAL**2)
               * cycle_tail(a, sharpen) * cycle_tail(b, sharpen)
               * REPEAT[left + right - 2*(a+b)]
               for left, scale_left in SCALES.items()
               for right, scale_right in SCALES.items()
               for a in range(min(left, right))
               for b in range(min(left, right) - a))


def stem_factor(a, b, h):
    if h == 0:
        return Q(202, 203) if a == b == 0 else Q(1)

    # Count internal old vertices by distance from the join.
    internal_old = (h - 1 + a % 2)//2
    attachment_factor = Q(1, 2) if (a+h) % 2 else Q(201, 202)
    if a % 2:
        join_factor = Q(1)
    elif a and b:
        join_factor = Q(1, 101)
    else:
        join_factor = Q(1, 102)
    return attachment_factor * join_factor / 101**internal_old


def empty_sum(sharpen):
    return sum(Q(2 * SCALES[short] * SCALES[long], TOTAL**2)
               * tail(a, False) * tail(short-a, False)
               * (stem_factor(a, short-a, h) if sharpen else 1)
               * ALL_LAPS[long-short-2*h]
               for short in SCALES
               for long in SCALES if long > short
               for a in range(short+1)
               for h in range((long-short)//2))


def upper_const(n, correction):
    return CAP * Q(n, n-4950) * (1 + correction + higher(n))


def connectivity_threshold(n, depth, correction):
    m = CAP_SHORT
    count = m * sum(101**i for i in range(depth))
    delta = CAP * Q(m*count + 102*count*(count-1), n-4*depth+1)
    baseline = (1 - Q(26*m, n))**2
    h = Q(1, 1+102*101**(depth-1))
    q = Q(4*m, n)
    disconnected = (1-26*q)**2 + (1-26*max(q, h))**2
    assert 0 < delta < 1 and disconnected > baseline > 0
    return TOTAL * ((1-delta)*disconnected + delta*baseline
                    - upper_const(n, correction))


def giant_threshold(n, correction):
    mean_survival = 1 - Q(130*CAP_SHORT, n)
    assert mean_survival > 0
    return TOTAL * (2*mean_survival**2 - upper_const(n, correction))


def last_integer(threshold):
    n = (threshold.numerator - 1)//threshold.denominator
    assert n < threshold <= n + 1
    return n


def main():
    repeat, empty = repeat_sum(False), empty_sum(False)
    assert Q("2.62859e-48") < repeat < Q("2.62860e-48")
    assert Q("4.47635e-47") < empty < Q("4.47636e-47")
    assert last_integer(connectivity_threshold(START, 8, repeat+empty)) == ORIGINAL

    improved_repeat, improved_empty = repeat_sum(True), empty_sum(True)
    assert 0 < improved_repeat < repeat and 0 < improved_empty < empty
    correction = improved_repeat + improved_empty
    stem_window = last_integer(connectivity_threshold(START, 8, correction))
    connectivity = last_integer(connectivity_threshold(ORIGINAL, 8, correction))
    giant = last_integer(giant_threshold(ORIGINAL, correction))
    assert CAP * Q(30300*START, (START-99)*(CAP_SHORT+1)) < 1
    assert ORIGINAL < stem_window < connectivity < giant

    print(f"Sharper repeated correction {float(improved_repeat):.12g}")
    print(f"Sharper empty-core correction {float(improved_empty):.12g}")
    print(f"Same-window connectivity {stem_window} (+{stem_window-ORIGINAL})")
    print(f"Refrozen connectivity {connectivity} (+{connectivity-ORIGINAL})")
    print(f"Replay-free strict giant {giant} (+{giant-ORIGINAL})")


if __name__ == "__main__":
    main()
