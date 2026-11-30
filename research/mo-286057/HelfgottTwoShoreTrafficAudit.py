"""Independent rational arithmetic for the two-shore first-hit audit."""
from fractions import Fraction as F
from functools import lru_cache

U = F(17, 16)
EPS = U - 1


def upper_root(value, degree):
    scale = 10**9
    left, right = 0, scale
    while F(right, scale)**degree < value:
        right *= 2
    while right - left > 1:
        middle = (right + left) // 2
        if F(middle, scale)**degree < value:
            left = middle
        else:
            right = middle
    return F(right, scale)


@lru_cache(None)
def excess(width):
    return upper_root(U, 100 // width) - 1


def hinge_multiplier(power, threshold):
    return F(1, power) * F(power - 1, power)**(power - 1) / threshold**(power - 1)


def success(miss, cap, disconnected, traffic):
    weight = 5 * cap
    assert weight >= 2
    return 1 - 10 * miss - weight**2 / (weight - 1) * disconnected - traffic


def independent(p, size_constant, two_sided):
    q = 1 - p
    low_side = EPS if two_sided else F(1)
    price = F(3, 1000 if two_sided else 100)
    moment_cap = 1 + low_side * EPS
    cap, miss = F(0), moment_cap * q**101
    choices = [(F(1), F(0))]
    for length in range(101):
        if 1 <= length <= 50:
            mean = q**length
            scale = min(mean, 1 - mean)
            variance = low_side * excess(2 * length) + 2 * excess(length)**2
            shift = upper_root(variance / (4 * price), 2)
            choices.append((mean + scale * shift, scale * variance / (4 * shift)))
        charge, loss = min(choices, key=lambda terms: price * terms[0] + terms[1])
        cap += p * charge
        miss += p * loss
    first = 1 - excess(50)**2
    uniform_mean = size_constant**51 * p**49
    disconnected = 1 - first**2 / (moment_cap + first / uniform_mean)
    traffic = low_side * excess(2) + 2 * excess(1)**2
    return success(miss, cap, disconnected, traffic)


def relative(p, depth, multiplier, tau, a=None):
    q = 1 - p
    cap = p * sum((q * multiplier)**j for j in range(depth + 1))
    miss = U * q**(depth + 1)
    for j in range(1, depth + 1):
        power = 100 // j
        miss += U * p * q**j * hinge_multiplier(power, multiplier**j)
    if a is None:
        a = 5 * cap * tau
    assert a <= 5 * cap * tau
    y = 1 + (1 - tau) * p / q
    traffic = U * (q / p * hinge_multiplier(100, y) + 2 * hinge_multiplier(100, a)) / tau
    first = 1 - excess(1) * q / p
    assert first > 0
    return success(miss, cap, 1 - first**100 / U, traffic)


if __name__ == "__main__":
    for p, size, two_sided, floor in [
        (".035", 32, False, ".0014"), (".04", 27, False, ".1265"),
        (".06", 19, False, ".3410"), (".10", 12, False, ".4621"),
        (".02321", 52, True, ".00084"), (".02325", 50, True, ".00467"),
        (".03", 40, True, ".4711"), (".10", 12, True, ".9503"),
        (".02323", 50, True, ".00276"), (".02335", 50, True, ".01419"),
    ]:
        result = independent(F(p), size, two_sided)
        assert result > F(floor)
        print(f"independent {p}, C={size}, two-sided={two_sided}: {float(result):.9f}")
    for p, floor in [(".365", ".0061"), (".40", ".0909"), (".60", ".3892")]:
        result = relative(F(p), 25, F("1.02"), F(".5"), F("1.25"))
        assert result > F(floor)
        print(f"relative {p}, J=25: {float(result):.9f}")
    result = relative(F(".365"), 50, F("1.017"), F(".35"))
    assert result > F(".006741")
    print(f"relative .365, J=50: {float(result):.9f}")
