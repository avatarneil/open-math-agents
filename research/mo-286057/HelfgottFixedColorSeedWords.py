"""Check the fixed-color word counts and certify the probability floors."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb

U = Fraction(17, 16)
EPS = U - 1


def counts_by_length(visits):
    states = {(0, 0, 0, 0): 1}
    for _ in range(2 * visits):
        following = defaultdict(int)
        for (ones, twos, last, zeros), count in states.items():
            for color in (1, 2):
                if (ones, twos)[color - 1] == visits:
                    continue
                insertions = (1,) if last == color else (0, 1)
                for insertion in insertions:
                    key = (ones + (color == 1), twos + (color == 2),
                           color, zeros + insertion)
                    following[key] += count
        states = following
    result = defaultdict(int)
    for (_, _, _, zeros), count in states.items():
        result[2 * visits + zeros + 1] += count
    return dict(result)


def count_by_runs(visits, length):
    zeros = length - 2 * visits
    total = 0
    for runs in range(2, 2 * visits + 1):
        ones_runs = (runs + 1) // 2
        twos_runs = runs // 2
        optional_zeros = zeros - (2 * visits - runs + 1)
        if 0 <= optional_zeros <= runs:
            total += (2 * comb(visits - 1, ones_runs - 1)
                      * comb(visits - 1, twos_runs - 1)
                      * comb(runs, optional_zeros))
    return total


def check_small_words(visits):
    families = defaultdict(list)
    for length in range(2 * visits + 1, 4 * visits + 2):
        for word in product(range(3), repeat=length - 1):
            word += (0,)
            if word.count(1) != visits or word.count(2) != visits:
                continue
            if all(a != b for a, b in zip(word, word[1:])):
                families[length].append(word)
    assert counts_by_length(visits) == {
        length: len(words) for length, words in families.items()
    }
    for words in families.values():
        for index, first in enumerate(words):
            for second in words[index + 1:]:
                fork = next(i for i, (a, b) in enumerate(zip(first, second)) if a != b)
                assert {1, 2} <= set(first[fork:]) | set(second[fork:])


def floor(share, words, factor, bridge_defect=0):
    variance = factor - 1 + (1 / share - factor) / words
    return 1 - 9 * variance - 10 * bridge_defect


def main():
    check_small_words(2)
    counts = counts_by_length(25)
    assert all(count == count_by_runs(25, length) for length, count in counts.items())
    length = max(counts, key=counts.get)
    words = counts[length]
    assert (length, words) == (84, 17_958_330_518_897_452_882_200)
    print(f"Optimal fixed length {length}, dictionary size {words:,}")
    for upper_only, bridge, share, lower in [
        (True, False, Fraction(1, 10**19), "0.43248"),
        (True, False, Fraction(2, 10**21), "0.18691"),
        (False, False, Fraction(1, 10**21), "0.46368"),
        (True, True, Fraction(1, 10**19), "0.12784"),
        (False, True, Fraction(1, 10**21), "0.43796"),
    ]:
        # a bounds U^(1/3)-1 from above. Square the lower success bound.
        a = Fraction("0.020414")
        assert (1 + a) ** 3 > U
        defect = Fraction("0.030464") if upper_only else Fraction("0.002572")
        bridge_upper = U if upper_only else 1 + EPS**2
        assert (1 - defect) ** 2 * bridge_upper < (1 - a**2) ** 3
        factor = U if upper_only else 1 + EPS**2
        bound = floor(share, words, factor, defect if bridge else 0)
        assert bound > Fraction(lower)
        print(f"upper_only={upper_only} bridge={bridge} share={float(share):.1e} "
              f"floor > {float(bound):.8f}")
    for factor in (U, 1 + EPS**2):
        cutoff = 1 / (words * (Fraction(1, 9) - factor + 1) + factor)
        print(f"Single-seed cutoff with factor {factor}: {float(cutoff):.10e}")


if __name__ == "__main__":
    main()
