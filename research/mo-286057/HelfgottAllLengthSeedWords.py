"""Exact checks for stationary words with one fixed color and two capped colors."""
from fractions import Fraction as F
from functools import cache
from math import comb


@cache
def count(a, b, last):
    # Stopping after 0 is disallowed. The sentinel 3 permits the empty word.
    ways = int(last != 0)
    if last != 0:
        ways += count(a, b, 0)
    if a and last != 1:
        ways += count(a - 1, b, 1)
    if b and last != 2:
        ways += count(a, b - 1, 2)
    return ways


def explicit_dictionary(t):
    words = {()}
    def visit(prefix, a, b):
        for letter in (0, 1, 2):
            if prefix and letter == prefix[-1]:
                continue
            if letter == 1 and a == t or letter == 2 and b == t:
                continue
            word = (*prefix, letter)
            if letter:
                words.add(word)
            visit(word, a + (letter == 1), b + (letter == 2))
    visit((), 0, 0)
    return words


def geodesic_colors(left, right):
    i = 0
    while i < min(len(left), len(right)) and left[i] == right[i]:
        i += 1
    return set(left[i:]) | set(right[i:])


def probability_floor(t, rho, two_sided):
    size = count(t, t, 3)
    upper = F(17, 16)
    main = 1 + F(1, 256) if two_sided else upper
    # For each omitted random color, choose the split and the alternating tail.
    exceptional = 2 * (4*t + 2) * (2 * (4*t + 1) + 1)
    second = (1 - F(1, size)) * main + 1 / (rho * size)
    second += F(exceptional, size) * (upper - main)
    return 1 - 9 * (second - 1)


if __name__ == "__main__":
    for t in (1, 2, 3):
        words = explicit_dictionary(t)
        assert len(words) == count(t, t, 3)
        assert max(map(len, words)) <= 4*t + 1
        for w in words:
            exceptional = 0
            for v in words:
                if w == v:
                    continue
                colors = geodesic_colors(w, v)
                assert colors & {1, 2}
                exceptional += not {1, 2}.issubset(colors)
            assert exceptional <= 2*(4*t+2)*(2*(4*t+1)+1)
    for t in range(1, 26):
        even_runs = sum(2*4**r*comb(t-1,r-1)**2 for r in range(1,t+1))
        assert count(t, t, 3) >= even_runs >= F(8 * 9**(t-1), t)
    assert count(25, 25, 3) == 334977761601783084811949
    for rho, two_sided, lower in [
        (F(1,10**22), False, F(16882,100000)),
        (F(7,10**23), False, F(5367,100000)),
        (F(1,10**22), True, F(69616,100000)),
        (F(3,10**23), True, F(6926,100000)),
    ]:
        result = probability_floor(25, rho, two_sided)
        assert result > lower
        print(f"Seed fraction {rho}, two-sided {two_sided}: "
              f"liminf exceeds {float(lower):.3%}")
