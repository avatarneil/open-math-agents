"""Check the cubic run-moment perturbation in the distributed-seed proof."""
from collections import Counter
from fractions import Fraction as F

LOW, HIGH = F(9768, 10000), F(9776, 10000)
Y_LOW, Y_HIGH = (r / (1 - r) for r in (LOW, HIGH))


def x(length: int) -> F:
    return F(max(0, length - 1), 100) ** 3


def max_abs(a: F, b: F, c: F) -> F:
    points = [Y_LOW, Y_HIGH]
    if c:
        vertex = -b / (2 * c)
        if Y_LOW < vertex < Y_HIGH:
            points.append(vertex)
    return max(abs(a + b * y + c * y * y) for y in points)


def segment_counts(paths, cycle_labels=0):
    """Enumerate directed nonempty segments by length, first color and cut flags."""
    counts = Counter()
    for length, first in paths:
        for step, initial in ((1, first), (-1, (first + length - 1) % 2)):
            for start in range(length):
                color = (initial + step * start) % 2
                for size in range(1, min(length - start, 101) + 1):
                    left = start == 0
                    right = start + size == length
                    for a in range(1 + left):
                        for b in range(1 + right):
                            if size + a + b <= 101:
                                counts[size, color, a, b] += 1
    for size in range(1, 102):
        for color in range(2):
            counts[size, color, 0, 0] += cycle_labels
    return +counts


def check_profile_moves() -> None:
    # Pool contributions here count only the unmarked segments.
    for length in (102, 103, 144):
        for first in range(2):
            assert segment_counts([(length, first)]) == segment_counts(
                [(length - 2, first)], cycle_labels=2
            )
    assert segment_counts([(101, 0), (101, 1)]) == segment_counts(
        [(100, 0), (100, 1)], cycle_labels=2
    )


def check() -> None:
    bound = F(7, 8)
    assert bound < F(16, 17) ** 2
    for length in range(1, 101):
        a, b = x(length), x(length + 1)
        assert max_abs(a, a - b, F(0)) <= bound * length / 100
    for length in range(100):
        a, b, c = (x(length + offset) for offset in range(3))
        assert max_abs(a, 2 * (a - b), a - 2 * b + c) <= bound * (length + 1) / 100
    assert LOW**101 < F(1, 10) / F(17, 16)
    assert HIGH**101 > F(1, 10)
    check_profile_moves()
    print("Rational run-moment bounds and representative profile moves passed.")


if __name__ == "__main__":
    check()
