"""Rational certificates for the two-moving-seed audit."""
from fractions import Fraction as Q

U = Q(17, 16)
L = 1 - (U - 1)**2
C = Q(100061, 100000)
N = 10**6


def loose_cycles(rho, k):
    return ((1 - rho)**(2*k + 1) + Q(k, N)) / (1 - Q(2*k, N))**(2*k)


def sharp_cycles(rho):
    r = 1 - rho
    h = r*r*(1 + Q(1, N - 99))
    return r*h**50 + sum(h**j for j in range(1, 51))/N


def normalized_poisson_moment(t, mean):
    stirling = [1]
    for _ in range(t):
        stirling = [0] + [
            (j*stirling[j] if j < len(stirling) else 0) + stirling[j-1]
            for j in range(1, len(stirling) + 1)
        ]
    return sum(stirling[j]/mean**(t-j) for j in range(1, t+1))


def main():
    assert C**100 >= U
    rho = Q(238, 10000)
    assert 10*rho*(L/10 - U*loose_cycles(rho, 49)) > Q(17, 100000)

    rho = Q(24, 1000)
    ell = (1 - 99/(N*rho))*(1 - C*(1-rho))/rho
    assert 10*rho*(ell/10 - U*loose_cycles(rho, 49)) > Q(5, 100000)

    rho = Q(227, 10000)
    assert 1 - 10*loose_cycles(rho, 50) - 1/(N*rho**2) > Q(4, 1000)

    for rho, floor in [(Q(2329, 100000), Q(14, 100000)),
                       (Q(233, 10000), Q(11, 10000))]:
        improved_overlap = 1 - 2*(U - 1)*(99/(N*rho) + C - 1)
        moment = normalized_poisson_moment(9, N*rho*rho)
        assert (10*U*sharp_cycles(rho) + floor)**8 * U * moment < improved_overlap**9

    # The limiting t=100 bound is positive at 2.3134%.
    rho = Q(23134, 10**6)
    asymptotic_overlap = 1 - 2*(U - 1)*(C - 1)
    assert (10*U*(1-rho)**101)**99 * U < asymptotic_overlap**100
    print("Original and improved bounds certified by rational arithmetic.")


if __name__ == "__main__":
    main()
