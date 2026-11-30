"""Verify the strict probability margins and the overlap exponents of the thin entrance."""
from fractions import Fraction as F
from HelfgottFragmentedSeedCapture import a


def success(kappa, claimed):
    def low(h):
        return 1-a(h)**2
    def high(h):
        return 1+kappa*a(h)
    bad = high(3)-low(51)**2/high(99)
    variance = high(6)-low(3)**2
    x = (1-claimed)/10
    assert low(3)*x > bad
    assert (low(3)*x-bad)**2 > variance*x*(1-x)
    print(f"Limiting success > {float(claimed):.8f}")


def run_exponents(gamma, beta):
    # Encoding all connected shared-edge runs suffices by additivity over runs.
    length = 48
    for start in range(length):
        for stop in range(start+1,length+1):
            ends = int(start==0)+int(stop==length)
            interiors = list(range(2,length,2))
            touched = sum(start<=x<=stop for x in interiors)
            double = sum(start<x<stop for x in interiors)
            exponent = ends-1-(ends+double)*beta+touched*gamma
            assert exponent < 0, (start,stop,exponent)


if __name__ == "__main__":
    success(F(1),F(14780496,10**8))
    success(F(1,16),F(86419007,10**8))
    run_exponents(F(1,125),F(1,20))
    run_exponents(F(1,5),F(1,4))
    print("All 1,176 connected overlap positions passed for both polynomial profiles.")
