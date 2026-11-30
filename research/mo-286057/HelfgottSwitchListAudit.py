"""Numerical checks for the strict fixed-list threshold audit."""

from math import log


WIDTH = 51
ALPHA = 0.1 ** (1 / WIDTH)
THRESHOLD = (1 - ALPHA) / (2 * (1 - ALPHA ** (WIDTH - 1)))


def finite_tree_certificate(rate: float) -> tuple[int, float]:
    """Return the first recursion depth with a strict 10% certificate."""
    value = 0.0
    depth = 0
    while value <= ALPHA:
        next_value = 1 - 2 * rate * (1 - value ** (WIDTH - 1))
        assert next_value > value
        value = next_value
        depth += 1
    return depth, value**WIDTH


def giant_fraction(rate: float) -> float:
    """Compute the all-width-51 lower bound on the graph giant."""
    lower, upper = 0.0, ALPHA
    for _ in range(60):
        value = (lower + upper) / 2
        if 1 - 2 * rate * (1 - value ** (WIDTH - 1)) > value:
            lower = value
        else:
            upper = value
    return 1 - upper**WIDTH


def main() -> None:
    assert ALPHA ** (WIDTH - 1) < 0.25
    assert 1 / (2 * (WIDTH - 1)) < THRESHOLD < log(10) / (102 * 0.9)
    print(f"Fixed-list threshold: {THRESHOLD:.12f}")
    print(f"IID walk threshold:   {log(10) / (102 * 0.9):.12f}")
    for gap in (1e-3, 1e-5, 1e-7):
        depth, certificate = finite_tree_certificate(THRESHOLD - gap)
        giant = giant_fraction(THRESHOLD + gap)
        assert certificate > 0.1 and giant > 0.9
        print(f"gap={gap:g}: depth={depth}, certified={certificate:.10f}, giant={giant:.10f}")


if __name__ == "__main__":
    main()
