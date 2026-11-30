"""Count proper periods in cyclic cores of equal-length reduced words."""

from collections import Counter
from fractions import Fraction
from itertools import product


def proper_periods(half_length):
    return [d for d in range(2, half_length + 1) if 2 * half_length % d == 0]


def boundary_count(length):
    if length == 0:
        return 1
    if length == 1:
        return 2
    return (length + 3) * 2 ** (length - 2)


def period_pair_count(length):
    """Ordered pair count with multiplicity over all proper period divisors.

    Split a cyclic core as reverse(X) + Y. At either seam the two colors
    differ, so an adjoining common prefix or suffix must use the third color.
    A nonempty boundary of size k consequently has 2**(k-1) extensions.
    The period block count is the trace of the dth power of the adjacency
    matrix of the triangle, with eigenvalues 2, -1, -1.
    """
    return sum(
        boundary_count(length - half_length)
        * sum(2**d + 2 * (-1)**d for d in proper_periods(half_length))
        for half_length in range(1, length + 1)
    )


def period_row_bound(length):
    """Maximum total multiplicity in one row, even on a restricted codebook."""
    return sum(
        (length - half_length + 1) * len(proper_periods(half_length))
        for half_length in range(1, length + 1)
    )


def codebook_sizes(maximum_length, caps):
    """Exact counts with caps on colors 0, 1, 2. None means unrestricted."""
    states = Counter({(-1, (0, 0, 0)): 1})
    sizes = [1]
    for _ in range(maximum_length):
        next_states = Counter()
        for (last, counts), multiplicity in states.items():
            for color, cap in enumerate(caps):
                if color == last or (cap is not None and counts[color] == cap):
                    continue
                next_counts = list(counts)
                if cap is not None:
                    next_counts[color] += 1
                next_states[color, tuple(next_counts)] += multiplicity
        states = next_states
        sizes.append(sum(states.values()))
    return sizes


def brute_force(length, caps):
    words = [
        word for word in product(range(3), repeat=length)
        if all(a != b for a, b in zip(word, word[1:]))
        and all(cap is None or word.count(color) <= cap
                for color, cap in enumerate(caps))
    ]
    pair_count = 0
    maximum_row = 0
    for first in words:
        row = 0
        for second in words:
            mismatches = [i for i in range(length) if first[i] != second[i]]
            if not mismatches:
                continue
            start, end = mismatches[0], mismatches[-1] + 1
            core = first[start:end][::-1] + second[start:end]
            row += sum(core == core[:d] * (len(core) // d)
                       for d in proper_periods(end - start))
        pair_count += row
        maximum_row = max(maximum_row, row)
    return len(words), pair_count, maximum_row


def main():
    for length in range(1, 8):
        for caps in ((None, None, None), (2, 2, 2), (2, 2, None)):
            size, pairs, max_row = brute_force(length, caps)
            assert size == codebook_sizes(length, caps)[length]
            assert max_row <= period_row_bound(length)
            if caps == (None, None, None):
                assert pairs == period_pair_count(length)

    for length, upper in ((20, Fraction(1, 20_000)), (50, Fraction(1, 10**12))):
        size = 3 * 2**(length - 1)
        expectation = Fraction(period_pair_count(length), size * (size - 1))
        assert expectation < upper
        print(f"L={length}, distinct unrestricted period mean={float(expectation):.8g}")

    optima = (
        ((25, 25, 25), 74, 2670589835662902744864),
        ((25, 25, None), 82, 69535044184318364531424),
    )
    for caps, optimal_length, optimal_size in optima:
        sizes = codebook_sizes(102, caps)
        length = max(range(len(sizes)), key=sizes.__getitem__)
        assert sizes[-1] == 0
        assert (length, sizes[length]) == (optimal_length, optimal_size)
        assert sizes.count(optimal_size) == 1
        print(f"caps={caps}, maximum at L={length}, M={sizes[length]}, "
              f"D={period_row_bound(length)}")
        for length in (50, 60, 64, 65, 67, 70, 72, 75, 80, 90, 94):
            if sizes[length]:
                print(f"  L={length:2} M={sizes[length]:24} "
                      f"D/(M-1)={period_row_bound(length)/(sizes[length]-1):.8g}")


if __name__ == "__main__":
    main()
