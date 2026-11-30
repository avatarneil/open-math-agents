"""Two weakly random images can join a graph made almost entirely of pairs.

Let a graph on N labels have no isolated vertices. Select components of size
at least s, of total mass bN, including a distinguished component A of size m.
Overlay two independent permutation images. Assume relative error at most
epsilon_i on every injective ordered tuple through width k in image i. Put
delta = epsilon_1 epsilon_2 < 1. All expectations below use the relative
bijection rho from blue labels to red labels, and Z denotes the fraction of
labels in the component of the red copy of A. We prove the finite bound in
giant_bound below. It applies when h+3 <= min(k,N), m,s > h+1, with h >= 1.

1. The relative law has tuple error delta. For fixed source and target tuples
of width t, sum over the common ambient image. Its probability is the scalar
product of two probability vectors with entries (1+a_i)/D and (1+b_i)/D,
D=(N)_t. Both error vectors sum to zero, so the relative deviation is
sum a_i b_i / D, of magnitude at most delta. This applies to mixed forward
and inverse queries because each realized transcript fixes one partial
bijection. Relabeling the overlay so red is fixed preserves component sizes.

2. Mark any particular pin rho(v)=w with v,w in the respective copies of A.
Conditional on this pin under a UNIFORM bijection, explore from one fixed red
label x. If its component is selected, stop with success. Otherwise ask for
its blue preimage. If the answer is selected, stop with success. If it is
unselected, take its successor in a fixed cyclic order of that component,
then query the successor's red image. Continue alternating. Stop as a failure
on trying an already exposed stub or on exhausting h queries without a hit.
These operations all stay in the overlay component of x. Existence of a path
inside a component suffices to take the successor; every cycle of successors
has length at least two.

Before query j on a continuing branch there are j used stubs per side
(including the pin), and only the pin is selected on either side. The next
uniform answer is fresh, with chance at least (bN-1)/N to hit. For a collision
the new unselected answer's successor must be among the j previously used
stubs on that side: it cannot equal the new answer, and the successor map is
injective. Thus the conditional collision chance is at most j/(N-j).
Induction bounds the probability of surviving h queries without a hit or
collision by (1-b+1/N)^h. Adding the collision bounds gives success at least
H = max(0, 1-(1-b+1/N)^h-h(h+1)/(2(N-h))). This also holds for a time-zero
success. Each leaf, including all its stopping decisions, is one cylinder T.
Every completion of its partial bijection follows exactly the same queries.

3. A success ends in a selected block U on one side. In the unused stubs of U
and the opposite anchor A, let Y count matched pairs. For a leaf of width q
(including the pin), let u and v be the two unused sizes, n=N-q, p the
UNCONDITIONAL uniform probability of T. Uniformly conditional on T,
EY=l=uv/n and E[Y(Y-1)]=u(u-1)v(v-1)/(n(n-1)) <= l^2. The inequality
follows, for example, from (v-1)/(n-1) <= v/n and u-1 <= u.
Under the actual relative law, sums of cylinder indicators give
E[1_T Y] >= (1-delta)p l and E[1_T Y^2] <= (1+delta)p(l+l^2):
they use at most q+2 <= h+3 tuple entries. Cauchy--Schwarz therefore gives
P(T and Y>0) >= p (1-delta)^2/(1+delta) l/(1+l). Here l is at least
L=(s-h-1)(m-h-1)/N. Such an intersection connects x to the opposite anchor,
and the pin connects the two anchors. The disjoint successful leaves have
total uniform mass at least H/N for each pin and each x.

4. Let X count intersections between the two anchors and l0=m^2/N. Sum
over the m^2 pins and average over all x. With F=(1-delta)^2/(1+delta)
times L/(1+L), this gives E[X Z] >= l0 H F. Directly on anchor pairs,
EX <= (1+delta)l0 and E[X^2] <= (1+delta)(l0+l0^2) by the same two moment
estimates. Since X Z <= 0.9 X + 0.1 X 1[Z>0.9], another Cauchy--Schwarz
gives giant_bound. If only the anchor is selected, a successful hit on either
side connects x immediately. Then use F=1-delta directly on the leaves,
and h+1 <= min(k,N) suffices. All arguments are finite.

Consequences for strengths 100 and errors <=1/16 on each law.
* For N>=10^6, b>=3/100, s,m>98, (s-98)(m-98)>=100N, and m>=s,
  the probability exceeds 3.7%. It suffices for at least 3% of the labels
  to belong to components of size at least 98+10 sqrt(N), taking the
  largest as anchor. A single starting component can occupy a vanishing
  fraction. For integer t>=1 take N=4,000,000 t^2, use 3t paths of size
  40,000t each and put the remaining 97% in isolated pairs. One image has
  largest fraction 1/(100t), so the least sufficient number is exactly two
  for every member of this family.
* A single component of size at least N/40 suffices with probability above
  0.4% for N>=10^6, irrespective of the other component sizes (all >=2).
The numeric estimates below use the worst allowed constants, with exact
rationals. Neither result assumes stabilizer symmetry or support density.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial


def hit_floor(n, b, h):
    assert 1 <= h < n and 1 <= b * n <= n
    collision = F(h * (h + 1), 2 * (n - h))
    return max(F(0), 1 - (1 - b + F(1, n)) ** h - collision)


def giant_bound(hit, factor, delta, anchor_mean):
    gap = max(F(0), hit * factor - F(9, 10) * (1 + delta))
    return 100 * gap**2 / ((1 + delta) * (1 + 1 / anchor_mean))


def numerical_bounds():
    n, delta = 10**6, F(1, 256)
    # H increases with N and b, the intersection factor increases with L,
    # and the size-bias estimate increases with the anchor mean.
    factor = (1 - delta) ** 2 / (1 + delta) * F(100, 101)
    distributed = giant_bound(hit_floor(n, F(3, 100), 97), factor, delta, F(100))
    single = giant_bound(hit_floor(n, F(1, 40), 99), 1 - delta, delta, F(625))
    assert distributed > F(37, 1000) and single > F(4, 1000)
    return distributed, single


def blocks(sizes):
    result = []
    for size in sizes:
        start = len(result)
        members = tuple(range(start, start + size))
        result.extend([members] * size)
    return result


def walk(rho, inverse, partitions, good, pin, x, h):
    # 0=blue (domain), 1=red (range); pin is (blue,red).
    used = [{pin[0]}, {pin[1]}]
    edges = [pin]
    side = 1
    while True:
        block = partitions[side][x]
        if block in good[side]:
            return tuple(sorted(edges)), side, block
        if x in used[side] or len(edges) == h + 1:
            return tuple(sorted(edges)), -1, ()
        y = (rho if side == 0 else inverse)[x]
        assert y not in used[1 - side]
        used[side].add(x)
        used[1 - side].add(y)
        edges.append((x, y) if side == 0 else (y, x))
        side = 1 - side
        block = partitions[side][y]
        x = y if block in good[side] else block[(block.index(y) + 1) % len(block)]


def reachable(rho, partitions, anchor):
    # Independently compute the overlay component by union closure in red labels.
    red_blocks = set(partitions[1])
    blue_blocks = {tuple(rho[y] for y in block) for block in set(partitions[0])}
    labels = set(anchor)
    while True:
        expanded = labels.union(*(b for b in red_blocks | blue_blocks if labels.intersection(b)))
        if expanded == labels:
            return labels
        labels = expanded


def verify_case(blue_sizes, red_sizes, h):
    n = sum(blue_sizes)
    assert n == sum(red_sizes)
    part = [blocks(blue_sizes), blocks(red_sizes)]
    good = [{block for block in p if len(block) >= 3} for p in part]
    b = F(min(sum(map(len, side)) for side in good), n)
    anchors = [p[0] for p in part]
    assert all(a in s for a, s in zip(anchors, good))
    pin = (anchors[0][-1], anchors[1][0])
    counts, connections = Counter(), Counter()
    hits = defaultdict(int)
    for rho in permutations(range(n)):
        if rho[pin[0]] != pin[1]:
            continue
        inverse = [0] * n
        for u, v in enumerate(rho):
            inverse[v] = u
        reached = reachable(rho, part, anchors[1])
        for x in range(n):
            edges, side, block = walk(rho, inverse, part, good, pin, x, h)
            key = x, edges, side, block
            counts[key] += 1
            if side < 0:
                continue
            hits[x] += 1
            blue, red = (block, anchors[1]) if side == 0 else (anchors[0], block)
            used = dict(edges)
            if any(u not in used and rho[u] in red for u in blue):
                connections[key] += 1
                assert x in reached

    for (x, edges, side, block), count in counts.items():
        rest = n - len(edges)
        assert count == factorial(rest), (edges, count, rest)
        if side < 0:
            continue
        blue, red = (block, anchors[1]) if side == 0 else (anchors[0], block)
        u = len(set(blue) - {a for a, _ in edges})
        v = len(set(red) - {z for _, z in edges})
        exact = 1 - F(comb(rest - v, u), comb(rest, u))
        assert F(connections[x, edges, side, block], count) == exact
        if rest:
            mean = F(u * v, rest)
            assert exact >= mean / (1 + mean)
    assert all(F(hits[x], factorial(n - 1)) >= hit_floor(n, b, h) for x in range(n))
    return len(counts)


if __name__ == "__main__":
    count = sum(verify_case(a, b, h) for a, b in (
        ((4, 2), (4, 2)), ((3, 2, 2), (3, 2, 2)), ((3, 3, 2), (4, 2, 2))
    ) for h in (1, 2, 3))
    p, q = numerical_bounds()
    print(f"{count} transcript checks; probability floors {float(p):.10f}, {float(q):.10f}")
