"""Two independent weak relabelings and a sparse collection of medium components.

For each N consider any graph without isolated vertices. Suppose at least 3%
of its labels are in components of size >= s_N, where s_N / N^(1/10) tends
to infinity. Two independent permutation images, each with pointwise relative
error <=1/16 on ordered 100-tuples, have a component larger than 0.9N with
liminf probability >= 0.01915729. This includes graphs with 97% of the
vertices in isolated pairs and largest component O(N^(1/9)).

Proof. Fix a red anchor among the components of size >= s_N. In red
coordinates the blue-to-red bijection has relative tuple error delta<=1/256
by the centered dot-product identity in HelfgottAlternatingSeed.py. Widths up
to 100 follow by summing over injective extensions.

From a fixed red label x, run the alternating exploration in that file with
NO pin, stopping on any component of size >=s_N. At each step on a live
uniform branch, all exposed stubs lie outside those components, and a fresh
uniform answer lands in one with probability at least .03. A fixed-point-free
successor in the same component collides with an old stub with probability
at most (j-1)/(N-j+1) at step j. Thus for the uniform bijection the disjoint
success leaves of depth <=80 have total probability >=1-.97^80-O(1/N).
This holds also if x starts in a selected block. Each leaf T is specified by
its partial bijection. All stubs and layers below are chosen deterministically
after fixing T. We never assume conditional tuple-uniformity for the actual law.

It suffices to connect the terminal component U to the fixed red anchor A.
If U=A on the red side we are done. Otherwise use L=10 edges when U is red
and L=9 when U is blue. There are n=N-|T| unused stubs per side. Write
d=floor(min(N^(1/5), sqrt(s_N N^(1/10)))); then d=o(N), d=o(s_N), and
d/N^(1/10) -> infinity. Reserve d unused stubs in each of U and A (disjoint
when on the same side). On each side, split the remaining unused stubs of
each selected component into disjoint d-stub cells, dropping the remainder.
At most N d/s_N + 2d + 80 = o(N) selected labels per side are lost. Hence
we can give each of the L-1 intermediate layers q = floor(.001 N/d)
disjoint cells. The layers alternate sides. Stubs in different layers on the
same side are disjoint, including endpoint layers. Several cells of a single
graph component are allowed. Connectivity within each cell uses the original
component; its connecting paths need not stay in the cell.

A template chooses one stub in each endpoint layer; in each internal layer
it chooses one cell and two different stubs in order. Adjacent layers thus
prescribe a matching equation, and all L equations together are injective.
Any realized template joins U to A in the actual graph union. Under the
uniform residual bijection, let X be the number realized. Its mean is
M/(n)_L, where M=d^2 [q d(d-1)]^(L-1).

The normalized second moment is bounded by overlap_bound below. Fix the
first template and draw a second uniformly from all templates. If they are
incompatible, their joint realization probability is zero. If they share
exactly j edges and are compatible, it is 1/(n)_(2L-j). Edges can agree
only in identical positions because the stub layers are disjoint on each
side. For an upper bound sum over subsets J of the L edge positions and
count all second templates agreeing at least on J. An endpoint touched by J
costs a factor 1/d. An internal layer touched once costs 1/(qd); touched
twice it costs 1/(qd(d-1)). These factors multiply by independent choices
in the layers. The term is multiplied by (n)_L^2/(n)_(2L-|J|).

The empty J contributes 1+O(1/N). For fixed L the multiplier for a nonempty
J is O(N^|J|). Split J into maximal runs. A run of a edges touching neither
endpoint then contributes O(1/(N d^(a-1))) after allocating N^a to it.
A run touching just one endpoint contributes O(d^(-a)). A run touching
both endpoints contributes O(N/d^(L+1)). Different runs use disjoint
layers. Since L>=9 and d^10/N -> infinity, all nonempty terms are o(1).
Consequently E[X^2]/(EX)^2 <= 1+o(1), uniformly in x and T.

For the actual law let p be the unconditional uniform mass of the leaf.
Every first-moment term is a cylinder of width <=80+L, and every nonzero
second-moment term a cylinder of width <=80+2L<=100. Thus
E_actual[1_T X]>=(1-delta)p E_uniform[X|T] and
E_actual[1_T X^2]<=(1+delta)p E_uniform[X^2|T]. Cauchy--Schwarz gives
P_actual(T and X>0) >= p (1-delta)^2/(1+delta) (1-o(1)). Immediate
success U=A contributes at least (1-delta)p. Summing disjoint leaves shows
each x belongs to the red anchor component with probability at least
(1-.97^80)(1-delta)^2/(1+delta)-o(1). Averaging over x gives the same
lower bound on its expected vertex fraction Z. Since Z<=.9+.1*1[Z>.9],
the asserted probability follows. All error estimates are uniform over
the graphs, choices of x and laws once N and s_N are specified.

Example. For N=100(2t)^9 take 3(2t)^8 paths on 2t vertices and put the
remaining 97(2t)^9 vertices into isolated pairs. As t tends to infinity
the hypothesis holds. One relabeling can never give the desired component,
so the least sufficient number for this family is exactly two eventually.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def overlap_bound(n, length, q, d):
    assert n >= 2 * length and q >= 1 and d >= 2
    result = F(0)
    for mask in range(1 << length):
        touched = [(mask >> i) & 1 for i in range(length)]
        denominator = d ** (touched[0] + touched[-1])
        for left, right in zip(touched, touched[1:]):
            if left + right:
                denominator *= q * d * ((d - 1) if left and right else 1)
        result += F(falling(n, length)**2,
                    denominator * falling(n, 2 * length - sum(touched)))
    return result


def small_check(length, q, d):
    # Enumerate actual bijections independently of the subset-overlap formula.
    sizes = [0, 0]
    layers = []
    for i in range(length + 1):
        side = i % 2
        choices = []
        for _ in range(1 if i in (0, length) else q):
            stubs = range(sizes[side], sizes[side] + d)
            sizes[side] += d
            if i in (0, length):
                choices.extend((s, s) for s in stubs)
            else:
                choices.extend(permutations(stubs, 2))
        layers.append(choices)
    n = max(*sizes, 2 * length)
    # Each template is completed directly, so this tabulates X for every permutation.
    counts = {}
    for choice in product(*layers):
        edges = {}
        for i in range(length):
            u, v = choice[i][1], choice[i + 1][0]
            if i % 2:
                u, v = v, u
            edges[u] = v
        assert len(edges) == len(set(edges.values())) == length
        left = sorted(set(range(n)) - edges.keys())
        right = sorted(set(range(n)) - set(edges.values()))
        for extension in permutations(right):
            complete = edges | dict(zip(left, extension))
            key = tuple(complete[i] for i in range(n))
            counts[key] = counts.get(key, 0) + 1
    mean = F(sum(counts.values()), factorial(n))
    second = F(sum(count**2 for count in counts.values()), factorial(n))
    assert mean == F(d**2 * (q * d * (d-1))**(length-1), falling(n, length))
    assert 1 <= second / mean**2 <= overlap_bound(n, length, q, d)
    assert F(len(counts), factorial(n)) >= mean**2 / second


if __name__ == "__main__":
    for case in [(1, 1, 2), (2, 1, 3), (2, 2, 2), (3, 2, 2), (4, 1, 2)]:
        small_check(*case)
    delta = F(1, 256)
    z = (1 - F(97, 100)**80) * (1 - delta)**2 / (1 + delta)
    assert 10 * z - 9 > F(1915729, 100000000)
    n, d = 10**200, 10**25
    for length in (9, 10):
        assert overlap_bound(n, length, n // (1000*d), d) < F(100001, 100000)
    print(f"Layered moments checked. Asymptotic probability floor {float(10*z-9):.10f}.")
