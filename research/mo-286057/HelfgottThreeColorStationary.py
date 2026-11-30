"""Exact arithmetic for the stationary three-color giant bound."""

from fractions import Fraction
from functools import cache
from itertools import product

WIDTH = 100
VISITS = 25
ERROR = Fraction(1, 16)
MARKED_COLOR = 0


@cache
def count_words(remaining: tuple[int, ...], last: int) -> int:
    """Count allowed completions ending in the marked color."""
    if not any(remaining):
        return int(last == MARKED_COLOR)
    return sum(
        count_words(
            tuple(count - int(index == color) for index, count in enumerate(remaining)),
            color,
        )
        for color, available in enumerate(remaining)
        if available and color != last
    )


def brute_word_count(visits: int) -> int:
    return sum(
        word[-1] == MARKED_COLOR
        and all(word.count(color) == visits for color in range(3))
        and all(left != right for left, right in zip(word, word[1:]))
        for word in product(range(3), repeat=3 * visits)
    )


def success_floor(density: Fraction, words: int, bridge_failure: Fraction) -> Fraction:
    walk_variance = 3 * ERROR**2 + ERROR**3 + (1 / density - 1) / words
    return 1 - 10 * bridge_failure - 9 * walk_variance


def main() -> None:
    assert all(count_words((k,) * 3, -1) == brute_word_count(k) for k in (1, 2, 3))
    assert 2 * 2 * VISITS == WIDTH
    words = count_words((VISITS,) * 3, -1)
    assert words == 608_695_337_916_084_784_736

    direct_failure = 1 - (1 - ERROR**2)**2 / (1 + ERROR**2)
    # The borrowed length-32 bridge has a = (17/16)^(1/3) - 1.
    # Verify an upper bound for a and then for its bridge failure,
    # squaring positive sides to avoid numerical roots.
    a_upper = Fraction(20_413_776, 10**9)
    assert (1 + a_upper)**3 > 1 + ERROR
    # The upper transfer is evaluated at the third moment's width, 96.
    moment_width = 3 * 32
    assert WIDTH // moment_width == 1
    moment_upper = 1 + ERROR**2
    short_scale_failure = Fraction(2_571_224, 10**9)
    assert ((1 - a_upper**2)**3 / moment_upper
            > (1 - short_scale_failure)**2)

    print(f"Allowed words: {words:,}")
    print("Donor share     Direct bridge    Borrowed length-32 bridge")
    for exponent, direct_milli, short_scale_milli in (
        (18, 76_096, 85_183),
        (19, 62_789, 71_876),
    ):
        density = Fraction(1, 10**exponent)
        direct = success_floor(density, words, direct_failure)
        short_scale = success_floor(density, words, short_scale_failure)
        assert direct > Fraction(direct_milli, 100_000)
        assert short_scale > Fraction(short_scale_milli, 100_000)
        print(f"1e-{exponent:<2}           {float(direct):.6%}        {float(short_scale):.6%}")


if __name__ == "__main__":
    main()
