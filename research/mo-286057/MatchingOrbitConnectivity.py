"""Exactly when two matching orbits contain a connected pair.

Fix a matching R on 2m vertices. The red automorphism orbit of B is
determined by the partition lambda of m into half-lengths of R union B.
Write r,s for the part counts of lambda, mu. For m>0, there are B,C of
these types with B union C connected if and only if r+s <= m+1.

To see necessity, form the bipartite incidence multigraph. Its nodes on
each side are the components of R union B and R union C respectively;
each red edge joins its two component nodes. A path in B union C cannot
leave an incidence component. A connected graph on r+s nodes needs at
least r+s-1 red edges.

For sufficiency first build a connected bipartite multigraph with these
two degree sequences. Trim each side to positive tree degrees totalling
r+s-1. Repeatedly join a leaf to a nonleaf on the opposite side and
finish with the last edge. Pair the surplus degree slots arbitrarily.
Label the m incidence edges with the m red pairs. Cyclically match their
ends around each left and right node to obtain B and C. These have
the prescribed types, and R union B union C is connected.

If B union C is disconnected, some red edge crosses its components.
Conjugate C by the swap of the two ends of this red edge. This preserves
its red type and even the sets of red edges in each R union C component.
It cuts one C-edge in each of two alternating cycles and joins the
resulting paths into one cycle. For a cycle of length two the remaining
path is its B-edge. Repeating produces the required connected pair.

Consequence for the independent-image question. Suppose each of two
independent blue laws has expected number of common edges with R below
one, and the support of the second image is closed under automorphisms
of R. Each law charges a type without singleton parts, hence with at
most floor(m/2) parts. Choose a positive-mass representative of the
first type. A simultaneous red-preserving relabelling of a connected
pair puts its first member at that representative and leaves its
second member in a positive-mass orbit. Independence gives positive
probability to the resulting pair. Exact pairwise
uniform permutation images satisfy the expectation hypothesis for m>1:
each fixed red edge is in the random matching with probability 1/(2m-1),
so the expectation is m/(2m-1). A relative error epsilon < 1-1/m
also suffices. More generally, the criterion applies whenever the laws
charge types with r+s <= m+1 and the second image support is closed.
Part (b) allows arbitrary image supports.
"""

from itertools import chain, repeat

from MatchingDesignCheck import alternating_cycles, cycle_type, perfect_matchings


def tree_degrees(degrees, total):
    extra = total - len(degrees)
    result = []
    for degree in degrees:
        used = min(degree - 1, extra)
        result.append(1 + used)
        extra -= used
    assert extra == 0
    return result


def connected_incidence(left, right):
    count = len(left) + len(right) - 1
    a, b = tree_degrees(left, count), tree_degrees(right, count)
    surplus_a = chain.from_iterable(repeat(i, d - t) for i, (d, t) in enumerate(zip(left, a)))
    surplus_b = chain.from_iterable(repeat(i, d - t) for i, (d, t) in enumerate(zip(right, b)))
    # Materialize surplus before reducing the tree degrees.
    spare = list(zip(surplus_a, surplus_b))
    assert len(spare) == sum(left) - count == sum(right) - count
    edges = []
    for _ in range(count):
        i = max(range(len(a)), key=a.__getitem__)
        j = max(range(len(b)), key=b.__getitem__)
        if a[i] > 1 and 1 in b:
            j = b.index(1)
        else:
            i = a.index(1)
        edges.append((i, j))
        a[i] -= 1
        b[j] -= 1
    return edges + spare


def around_nodes(blocks, m):
    partner = [-1] * (2*m)
    for block in blocks:
        for i, j in zip(block, block[1:] + block[:1]):
            u, v = 2*i + 1, 2*j
            partner[u], partner[v] = v, u
    return partner


def components(b, c):
    labels = [-1] * len(b)
    count = 0
    for start in range(len(b)):
        if labels[start] >= 0:
            continue
        stack = [start]
        while stack:
            x = stack.pop()
            if labels[x] < 0:
                labels[x] = count
                stack.extend((b[x], c[x]))
        count += 1
    return count, labels


def connected_pair(left, right):
    if min((*left, *right), default=0) < 1 or not left or not right or sum(left) != sum(right):
        raise ValueError("expected two positive partitions of the same positive integer")
    m = sum(left)
    if len(left) + len(right) > m + 1:
        return None
    left_blocks, right_blocks = [[] for _ in left], [[] for _ in right]
    for e, (i, j) in enumerate(connected_incidence(left, right)):
        left_blocks[i].append(e)
        right_blocks[j].append(e)
    b = around_nodes(left_blocks, m)
    c = around_nodes(right_blocks, m)
    count, labels = components(b, c)
    while count > 1:
        a = next(i for i in range(0, 2*m, 2) if labels[i] != labels[i+1])
        x, y = c[a], c[a+1]
        c[a], c[a+1], c[x], c[y] = y, x, a+1, a
        new_count, labels = components(b, c)
        assert new_count == count - 1
        count = new_count
    assert cycle_type(alternating_cycles(b)) == tuple(sorted(left))
    assert cycle_type(alternating_cycles(c)) == tuple(sorted(right))
    return b, c


def check(m):
    matchings = list(perfect_matchings(2*m))
    types = [cycle_type(alternating_cycles(b)) for b in matchings]
    representatives = dict(zip(types, matchings))
    pairs = 0
    for left, b in representatives.items():
        seen = {t for t, c in zip(types, matchings) if components(b, c)[0] == 1}
        for right in representatives:
            assert (connected_pair(left, right) is not None) == (right in seen)
            pairs += 1
    return pairs


if __name__ == "__main__":
    for m in range(1, 7):
        print(f"{2*m} vertices, {check(m)} ordered pairs of types verified", flush=True)
    b, c = connected_pair([2]*250, [2]*250)
    print(f"{len(b)} vertices, both red overlays have cap 4, union has {components(b,c)[0]} component")
