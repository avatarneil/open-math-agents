"""Exact rational checks for the mixed matching corner exponents."""

from fractions import Fraction as Q


def log_interval(x, terms=32):
    """Enclose ln(x) using the atanh expansion and its geometric tail."""
    assert x > 0
    z = (x - 1) / (x + 1)
    total = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    error = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return total - error, total + error


def entropy_lower(x):
    return -x * log_interval(x)[1] - (1 - x) * log_interval(1 - x)[1]


def four_cell_lower(x):
    return entropy_lower(x) + x * log_interval(Q(3))[0]


def main():
    ratio = Q("2.043380001")
    beta = Q(".48938")
    floor_loss = Q(".005")
    band_width = Q(".1")
    column_width = Q(".045")
    assert beta * ratio < 1
    ln2_upper = log_interval(Q(2))[1]

    band_pin_fraction = (beta - band_width) / (1 - band_width)
    band_atom = (beta - band_width - floor_loss) / (2 * (1 - band_width))
    column_atom = (beta - column_width - floor_loss) / (2 * (1 - column_width))
    assert 0 < band_pin_fraction < Q(1, 2)
    assert 0 < band_atom < column_atom < Q(1, 4)

    band_blue = (2 - 2 * beta) * ln2_upper - entropy_lower(band_pin_fraction)
    band_red = (1 - band_width) * (ln2_upper - four_cell_lower(band_atom))
    column_blue = (1 - 2 * beta + column_width) * ln2_upper
    column_red = (1 - column_width) * (ln2_upper - four_cell_lower(column_atom))

    checks = (
        ("band, blue", band_blue, Q(".024")),
        ("band, red", band_red, Q("-.054")),
        ("column/hook, blue", column_blue, Q(".046")),
        ("column/hook, red", column_red, Q("-.094")),
        ("band, mixed", (band_red + band_blue) / 2, Q("-.015")),
        ("column/hook, mixed", (column_red + column_blue) / 2, Q("-.024")),
    )
    for label, upper, claimed in checks:
        assert upper < claimed, (label, upper, claimed)
        print(f"{label:22s} certified < {float(claimed):+.3f} nats/m")


if __name__ == "__main__":
    main()
