"""Exact constants and driver for the uniform matching certificate."""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

CAP = 84
HI = 14
D = F(4201, 25)
MIN_M = 10**8
EPS_PRODUCT = F(1, 1024)
MARK_MIN = F(1, 40000)
MARK_MAX = 2 * MARK_MIN
VISIBLE = F(49993, 100000)
STRENGTH = F(49999, 100000)
SCALE = 10**8


def ceil(x):
    return -(-x.numerator // x.denominator)


def sqrt_bounds(x):
    scaled = x * SCALE**2
    root = isqrt(scaled.numerator // scaled.denominator)
    return root, root + 1


def constants():
    # Sum of 1/(2*j) over integer lengths in ((i-1)m/D, i*m/D].
    # Both endpoint integral errors combined are at most 2D/m.
    for i in range(2, CAP+1):
        y = F(1, 2*i-1)
        partial = sum(y**(2*j+1)/(2*j+1) for j in range(16))
        tail = y**33 / (33*(1-y*y))
        error = 2*D/MIN_M
        yield (int(SCALE*(partial-error)), ceil(SCALE*(partial+tail+error)))
    for w in range(CAP+1):
        lo, _ = sqrt_bounds((1-EPS_PRODUCT)**2 / (1-w/D + F(1, MIN_M)))
        _, hi = sqrt_bounds((1+EPS_PRODUCT)**2 / (1-w/D-MARK_MAX))
        yield lo, hi


def small_cycle_tail():
    # Moments of small-cycle mass in units m/D. A repeated single-cycle factor
    # contributes at most 1/(2r), by the right-endpoint sum or its error.
    p = [F(1)]
    order = 8
    for r in range(1, order+1):
        p.append(sum(comb(r-1, j-1)*p[r-j]*(F(1, 2*j)+D/(2*MIN_M))
                     for j in range(1, r+1)))
    # At total weight at most 8/D+MARK_MAX the moment ratio, including
    # the relative error, is less than 103/100.
    assert (1+EPS_PRODUCT)**2 < F(103,100)**2*(1-8/D-MARK_MAX)
    # One dust cycle (the mark) has already been fixed and removed.
    return F(103,100)*p[order]/(D/10-HI-MARK_MAX*D)**order


def main():
    assert CAP/D < VISIBLE
    assert CAP/D + MARK_MAX < STRENGTH
    assert VISIBLE + MARK_MAX < STRENGTH
    assert MARK_MIN > 1-2*STRENGTH
    source = Path(__file__).with_suffix(".cpp")
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "check")
        run(["c++", "-std=c++17", "-O3", str(source), "-o", binary], check=True)
        data = "\n".join(f"{lo} {hi}" for lo, hi in constants())
        result = run([binary], input=data, text=True, stdout=PIPE, check=True)
    lower = F(int(result.stdout), SCALE)
    dust = small_cycle_tail()
    # Each visible tail cycle uses at least CAP*m/D vertices in pair units.
    # The factors 3/2 and 2 bound, respectively, the relative moment ratio
    # and the reciprocal of twice the smallest normalized cycle length.
    assert (1+EPS_PRODUCT)**2 < F(3,2)**2*(1-STRENGTH)
    assert CAP/D > F(1,4)
    tail = 3 * (VISIBLE-CAP/D+F(1, MIN_M))
    max_bad_marks = (1-2*VISIBLE)//MARK_MIN
    bad = max_bad_marks * 3 * (STRENGTH-VISIBLE+F(1, MIN_M))
    # Harmonic intensity of marks > 1/3: in the limit it is log(2)/2,
    # and the first two atanh terms give a rational lower bound even
    # after endpoint error.
    mark_intensity = F(1,3)+F(1,81)-2/(MARK_MIN*MIN_M)
    assert mark_intensity > F(1,3)
    assert lower > F(15,1000)
    assert lower > dust + tail
    marked_good = mark_intensity*(lower-dust-tail)-bad
    assert marked_good > F(1,1000)
    # The mark count has second moment < 1 from the first two factorial
    # moments. Its uncorrected intensity is at most 1/2+endpoint error.
    mark_upper = F(1,2)+2/(MARK_MIN*MIN_M)
    assert F(103,100)*(mark_upper+mark_upper**2) < 1
    print(f"rounded minorant >= {float(lower):.9f}")
    print(f"dust <= {float(dust):.9f}, tail <= {float(tail):.9f}")
    print(f"expected successful marks > {float(marked_good):.9f}")
    print("success probability > 1/1,000,000")


if __name__ == "__main__":
    main()
