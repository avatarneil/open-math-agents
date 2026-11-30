"""A two-image giant criterion for Helfgott, MathOverflow 286057(b).

Let G,H have the same N >= 2 vertices. Fix one connected m-vertex
component of G. Choose q >= 1 components of H with sizes s_i and total
WN. Independently relabel G and H. For j = 1,2 assume that each ordered
injective j-tuple prescription has probability between (1-e)/(N)_j and
(1+e)/(N)_j for each relabeling, where 0 <= e < 1. Write delta=e^2.
Then the expected fraction L of vertices in the largest component is at
least

  max(0, 1-(1+delta)(1-W))^2 / ((1+delta)(W+q/m)).

For e <= 1/16, if W >= 93/100 and m*s_i >= 40N for every selected
component, E L >= 566487601/627162240 > .903. The probability of a
component strictly larger than .9N is consequently greater than .032.
For W >= .95 the same argument gives E L > .9228. These assertions
hold at every N satisfying the size hypotheses, for arbitrary supports.

Proof. In the coordinates of the second graph the seed is relabeled
by rho = pi_H^{-1} pi_G. For a prescription a -> b of j distinct
entries, its probability is the dot product of the distributions of
pi_G(a) and pi_H(b). On a space of D=(N)_j tuples, write the two
probability vectors as (1+u_z)/D and (1+v_z)/D. Both deviations
sum to zero and |u_z|,|v_z| <= e, so the relative error of the dot
product is |sum_z u_z v_z / D| <= delta. This uses independence.

Let X_i count points of the seed in selected block i, and put
X=sum_i X_i, Y=sum_i X_i^2/s_i, U=sum_i s_i 1[X_i>0]. All U vertices
lie in one component with the seed. The expected number of seed points
outside the selected blocks is at most (1+delta)m(1-W) by the one-point
upper bound. Thus E X >= m max(0, 1-(1+delta)(1-W)).

For fixed i write lambda_i=m*s_i/N. Summing the ordered two-point
tests bounds E[X_i(X_i-1)] by (1+delta)(m)_2(s_i)_2/(N)_2, at most
(1+delta)lambda_i^2 since m,s_i <= N. Adding the one-point bound
gives E Y <= (1+delta)(m^2 W/N + q m/N). Cauchy-Schwarz over the hit
blocks gives X <= sqrt(U Y), including when X=0. A second application
over the draws gives (E X)^2 <= E U * E Y. Combining proves the bound.
The same proof applies to one fixed graph H and one random image of G
with delta in place of the upper one- and two-tuple relative error.

For the numerical corollaries q/m <= W/40. The lower bound becomes
W(1+delta-delta/W)^2 / ((1+delta)(1+1/40)) when the bracket is
positive. It increases with W there and decreases with delta. Finally
E L <= .9 + .1 Pr(L>.9).

For a concrete infinite family, take an integer t >= 21 and
N=100*t*2^t. Make one path on m=100*2^t vertices, 19*2^(t-3)
paths on 40t vertices each, and pair the remaining (5t-100)*2^t
vertices. The 40t-paths contain exactly 95 percent of the vertices and
m*(40t)=40N. Thus the success probability exceeds .228. The largest
single-image component has N/t vertices. For this family the minimum
number of images is exactly two, while every component is o(N) and
linearly many vertices belong to isolated pairs. A source consisting
only of pairs falls outside this large-seed argument.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial


def coverage(m, n, sizes, delta):
    w = F(sum(sizes), n)
    return max(0, 1 - (1 + delta) * (1 - w)) ** 2 / (
        (1 + delta) * (w + F(len(sizes), m)))


def scaled_bound(w, delta):
    return max(0, 1 - (1 + delta) * (1 - w)) ** 2 / (
        (1 + delta) * w * F(41, 40))


def check_laws(n):
    # Independent biased laws on even permutations. Uniform A_n is
    # two-transitive for n >= 4. The bias depends on a coordinate.
    e = F(1, 16)
    even = [p for p in permutations(range(n))
            if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
    assert len(even) == factorial(n) // 2
    def law(position, sign):
        return [(p, (1 + sign*e*((p[position] < n//2) - F(n//2, n))) / len(even))
                for p in even]
    left, right = law(0, 1), law(1, -1)
    assert sum(w for _, w in left) == sum(w for _, w in right) == 1
    for m in range(1, n+1):
        seeds = {}
        for p, w in left:
            t = frozenset(p[:m])
            seeds[t] = seeds.get(t, 0) + w
        # Pull seeds back from the shared label set to the frame of H.
        pulled = {}
        for p, w in right:
            for t, v in seeds.items():
                r = frozenset(i for i,x in enumerate(p) if x in t)
                pulled[r] = pulled.get(r, 0) + w*v
        for split in range(1, n):
            parts = (set(range(split)), set(range(split, n)))
            for selected in (parts[:1], parts[1:], parts):
                actual = sum(w * sum(len(b) for b in selected if b & seed)
                             for seed,w in pulled.items()) / n
                assert actual >= coverage(m, n, [len(b) for b in selected], e*e)


if __name__ == "__main__":
    threshold = scaled_bound(F(93, 100), F(1, 256))
    assert threshold == F(566487601, 627162240)
    assert 10 * threshold - 9 > F(32, 1000)
    assert scaled_bound(F(95, 100), F(1, 256)) > F(9228, 10000)
    for t in range(21, 101):
        n, m, q, size = 100*t*2**t, 100*2**t, 19*2**(t-3), 40*t
        assert m*size == 40*n and F(q*size, n) == F(95, 100)
        assert n-m-q*size == (5*t-100)*2**t and m >= size
    for n in [4, 5, 6]:
        check_laws(n)
    print(f"Two-image expected giant fraction at least {threshold}. "
          "All finite law and threshold checks passed.")
