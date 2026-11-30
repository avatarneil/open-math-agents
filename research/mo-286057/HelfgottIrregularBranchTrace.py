"""Exact bounds for the nonbacktracking trace of two independently relabeled partitions."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod


@lru_cache(None)
def extra_laps(length, minimum):
    def tail(n):
        return F(1, minimum * (minimum-1)**(n-1)) if n else F(1)

    total = F(0)
    for period in range(2, length+1, 2):
        for core in range(2*period, 2*length+1, period):
            tails = length-core//2
            total += sum(tail(a)*tail(tails-a) for a in range(tails+1)) / (
                minimum-1)**(core-period)
    return total


def uniform_remainder(n, length, minimum, maximum):
    """Uniform estimates for distinct paths; sum the rank classes separately."""
    slots = 2*length
    assert n >= slots and 2 <= minimum <= maximum
    injection_loss = F(n**slots, prod(range(n-slots+1, n+1)))
    cyclic = injection_loss * (1 + extra_laps(length, minimum))
    hits = [min(F(1), F((maximum-1)*(i//2), n-i+1)) for i in range(1,slots+1)]
    # Multiply the collision probabilities by N before taking a sum. The
    # version without capping the hit bounds decreases everywhere in N.
    higher = F(n, 2*minimum)*(sum(hits)**2 - sum(p*p for p in hits))
    return cyclic, higher


def scale(length, minimum):
    return minimum**2 * (minimum-1)**(length-1)


def interval_probability(lo, hi, length, minimum=3, maximum=5, cap=F(257,256)):
    assert lo <= hi and 2*length <= 100 and length%2 == 0
    assert (maximum-1)*length <= lo-2*length+1  # raw hit bounds are <= 1
    cyclic, higher = uniform_remainder(lo, length, minimum, maximum)
    return 2 - F(hi,scale(length, minimum)) - cap*(cyclic+higher)


def main():
    bands = ((10**6, 2*10**6, 20), (2*10**6,10**7,22),
             (10**7,10**8,26), (10**8,10**10,32),
             (10**10,10**13,42), (10**13,5*10**15,50))
    for lo, hi, length in bands:
        bound = interval_probability(lo,hi,length)
        print(f"N={lo}..{hi}: d={length}, probability >= {int(bound*10**9)}/10^9")
        assert bound > 0
    assert all(a[1]==b[0] for a,b in zip(bands,bands[1:]))


if __name__ == "__main__":
    main()
