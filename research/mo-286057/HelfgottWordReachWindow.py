"""Count every budgeted word and check the arithmetic of the seed-reach bound."""

from fractions import Fraction
from math import comb

from HelfgottAllLengthSeedWords import count, explicit_dictionary, probability_floor


def dictionary_size(t):
    return sum(
        4**j * (comb(t, j) + 2 * comb(t, j + 1))**2
        for j in range(t + 1)
    )


def fourier_constant_term(t):
    # Constant term of (2+z+z^-1)(1+2z)^t(1+2/z)^t.
    coefficients = [2**j * comb(t, j) for j in range(t + 1)]
    same = sum(value**2 for value in coefficients)
    adjacent = sum(a*b for a, b in zip(coefficients, coefficients[1:]))
    return 2 * (same + adjacent)


if __name__ == "__main__":
    for t in range(71):
        size = dictionary_size(t)
        assert size == fourier_constant_term(t) - 1
        assert size == count(t, t, 3)
        if t <= 3:
            assert size == len(explicit_dictionary(t))
    size = dictionary_size(25)
    assert size == 334_977_761_601_783_084_811_949
    cutoff = Fraction(9, 10 * size)
    assert Fraction(26867, 10**28) < cutoff < Fraction(26868, 10**28)
    rho = Fraction(1, 10**22)
    assert probability_floor(25, rho, False) > Fraction(16882, 100000)
    assert probability_floor(25, rho, True) > Fraction(69616, 100000)
    assert Fraction(7, 16) - Fraction(9, 48) == Fraction(1, 4)
    assert Fraction(247, 256) - Fraction(9, 48) == Fraction(199, 256)
    print("Verified 71 exact dictionary counts, the constant term and both probability bounds.")
