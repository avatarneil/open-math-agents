"""Exact finite intervals and fixed-depth limit constants for component growth."""

from fractions import Fraction as Q


CAP = Q(17, 16)
BAD = Q(41, 50)


def probability(survival, trace):
    return (max(0, survival)**2 / trace - BAD) / (1 - BAD)


def kernel_terms(a, b, lower_n):
    """Loss, fresh trace, known trace per label. All upper bounds on N >= lower_n."""
    max_a, max_b = 2*a - 1, 2*b - 1
    width = max(max_a, max_b)
    pool, pair_pool = lower_n - 26*width, lower_n - 52*width
    rank_sum = 650 * (max_a - 1) * (max_b - 1)
    loss_count = 25 + 625*(width - 2)
    assert pair_pool > 0 and 0 <= rank_sum < pool
    loss = CAP * Q(loss_count, pool)
    fresh_trace = CAP * Q(lower_n, pair_pool)
    known_per_label = CAP * Q(pool, pool - rank_sum) / (a-1)**26 / (b-1)**25
    return loss, fresh_trace, known_per_label


def three_image_band(a, b, d, low, high, lower_probability):
    t = 11 * (a-1)**26 * (b-1)**25 // 5000
    assert low <= high and t >= 2
    loss, fresh, known = kernel_terms(a, b, low)
    bad_mass = 2*loss + t*(fresh/low + known)
    last_loss, last_fresh, last_known = kernel_terms(t, d, low)
    result = probability(1 - 26*bad_mass - last_loss, last_fresh + high*last_known)
    assert result > lower_probability
    print(f"Orders {a},{b},{d} through 10^{len(str(high))-1}: lower bound {float(result):.6f} (rounded)")


def critical_limit(images, factor):
    bad_mass = Q(0)
    for _ in range(images-2):
        bad_mass = 52*bad_mass + CAP / factor**50
    return probability(1 - 26*bad_mass, CAP*(1 + Q(1, factor**51)))


if __name__ == "__main__":
    assert sum((j+1)//2 for j in range(51)) == 650
    assert sum(j//2 for j in range(1, 51)) == 625
    first_endpoint = 583 * 10**21
    three_image_band(3, 2, 2, first_endpoint, 10**132, Q(3, 100))
    three_image_band(3, 3, 3, first_endpoint, 10**335, Q(4, 100))
    three_image_band(4, 4, 4, 10**335, 10**573, Q(4, 100))
    three_image_band(5, 5, 5, 10**573, 10**742, Q(3, 100))
    exponent = 1
    for images in range(2, 11):
        exponent = 26*exponent + 25
        assert exponent == 2*26**(images-1) - 1
        bound = critical_limit(images, 2)
        assert bound > (Q("0.6732") if images <= 7 else Q("0.4"))
        print(f"{images} images, critical denominator {exponent}, lower limit {float(bound):.10f}")
