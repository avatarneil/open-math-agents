from fractions import Fraction

CAP = Fraction(17, 16)
FAILURE_PENALTY = Fraction(10, 9)


def success_floor(
    density, mark_multiplier, depths, first_choice_includes_root=False, mix_lengths=False
):
    moment = CAP
    for depth in depths:
        choices = (102 if first_choice_includes_root else 101) * 101 ** (depth - 1)
        if mix_lengths:
            choices = 1 + sum(
                (102 if first_choice_includes_root else 101) * 101 ** (length - 1)
                for length in range(1, depth + 1)
            )
        moment *= 1 + 1 / (mark_multiplier * density * choices)
    startup_loss = 1275 * CAP * density / (51 - mark_multiplier)
    return 1 - startup_loss - (moment - 1) / (FAILURE_PENALTY ** len(depths) - 1)


if __name__ == "__main__":
    cases = [
        ("3.32e-51", 50.9, (25,), True, "0.05794"),
        ("3.5e-51", 50, (25,), False, "1.14122"),
        ("3.5e-51", 50.9, (25,), True, "2.30496"),
        ("1e-50", 50, (25,), False, "28.83692"),
        ("1e-50", 50.9, (25,), True, "29.24423"),
        ("1e-22", 50, (12, 12), False, "73.19445"),
        ("1e-22", 50, (12, 13), False, "73.27407"),
        ("1e-22", 50.9, (12, 13), True, "73.27628"),
    ]
    for density, multiplier, depths, includes_root, claimed_percent in cases:
        assert 4 * sum(depths) <= 100
        percent = 100 * success_floor(
            Fraction(density), Fraction(str(multiplier)), depths, includes_root
        )
        assert percent > Fraction(claimed_percent)
        print(density, multiplier, depths, f"{float(percent):.10f}%")

    mixed_cases = [
        ("3.29e-51", (25,), "0.09607"),
        ("3.5e-51", (25,), "2.71531"),
        ("1e-50", (25,), "29.38786"),
        ("1e-22", (12, 13), "73.27707"),
    ]
    for density, depths, claimed_percent in mixed_cases:
        assert 4 * sum(depths) <= 100
        percent = 100 * success_floor(
            Fraction(density), Fraction("50.9"), depths,
            first_choice_includes_root=True, mix_lengths=True,
        )
        assert percent > Fraction(claimed_percent)
        print(density, depths, f"{float(percent):.10f}% with mixed lengths")
