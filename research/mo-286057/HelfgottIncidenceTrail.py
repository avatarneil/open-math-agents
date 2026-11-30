"""Two independent images in Helfgott 286057(b) with block-closed support.

Theorem. Let G be a finite undirected simple graph on N >= 150 vertices
with no isolated vertices. Let two independent permutation laws each
give positive probability to every ordered 100-tuple prescription.
Suppose the support of the second graph image is invariant under every
relabeling that preserves the blocks of a partition into at most 100
nonempty blocks. Then the union of the two images is connected with
positive probability. Closure of the second permutation support under
left composition by block-preserving permutations also suffices.

Proof.
1. Give each vertex the color of its block. Choose one vertex per block.
   If the resulting number is odd, append one unused vertex. This is
   possible since N > 100, and the resulting list has even length L
   with 2 <= L <= 100. In each source component of size s >= 2, pair
   distinct vertices arbitrarily to obtain floor(s/2) disjoint pairs of
   vertices lying in that component. Since floor(s/2) >= s/3, there
   are at least 50 pairs in total. These pairs may be joined by paths.

2. Choose an image A in the first support in which consecutive target
   pairs (v1,v2), (v3,v4), ... lie in common components. Choose an
   image B in the second support to accomplish the same for the pairs
   (v2,v3), (v4,v5), ..., (vL,v1). For each choice, map the vertices of
   L/2 disjoint source pairs to the displayed target vertices in order.
   There are L distinct entries in each tuple. If L < 100, extend each
   tuple separately by distinct unused vertices, and use positivity at
   100 to obtain the prescribed image.

3. Form a bipartite multigraph with the components of A on the left
   and of B on the right. Each original vertex v labels one edge
   joining its two component nodes. Two such edges are in the same
   incidence component exactly when their labels are connected in
   A union B. Indeed, sharing an endpoint gives a path in one image,
   and each edge of either image gives such a shared endpoint.
   All incidence nodes have edges. Their degrees are the corresponding
   component sizes, at least two. The edges v1,...,vL are a closed
   trail starting on the right, alternating the shared endpoint side
   and returning to its start. Its labels are distinct. For L = 2
   the two labels are parallel edges. This trail contains every color.

4. If there is another incidence component, it contains a cycle.
   To see this, walk without immediately reusing the edge just
   traversed until a node first repeats, which is possible by minimum
   degree two. The portion between the repeated visits is a cycle,
   including length two when the consecutive edges are parallel.
   Choose an edge b of that cycle and a same-color edge a of the
   protected trail. Relabel B by the transposition (a b). Identify
   each old right node with its relabeled component. The switch
   exchanges the right endpoints of a and b, with all other endpoints
   and all edge labels fixed.

   Orient each old closed trail so that its chosen edge runs right to
   left. Removing a and b gives trails P_a from left(a) to right(a)
   and P_b from left(b) to right(b), using the old endpoints. The new
   closed trail traverses P_a, the switched b, P_b, and the switched a,
   in that order. Its labels are exactly the disjoint union of the
   original trails' labels, and hence are distinct and include every
   color. Each deleted edge had an alternate route between its old
   endpoints along its old trail, so its deletion preserves its old
   component's connectivity, including vertices off the trails.
   The switched edges therefore merge exactly the two components.

5. Iterate until the incidence graph is connected. Each switch
   preserves membership in the second support, and A stays fixed.
   Both resulting images have positive individual probabilities
   because the probability spaces are finite. Independence gives
   positive probability to this pair of images.

The executable checks below exercise the construction. The proof
above justifies all input sizes and all laws satisfying the hypotheses.
"""

from collections import defaultdict
from random import Random


def incidence_edges(left, right):
    assert len(left) == len(right)
    return [((0, a), (1, b)) for a, b in zip(left, right)]


def adjacency(edges):
    incident = defaultdict(list)
    for label, (left, right) in enumerate(edges):
        incident[left].append((label, right))
        incident[right].append((label, left))
    return incident


def reachable(incident, start):
    seen = {start}
    pending = [start]
    while pending:
        for _, neighbor in incident[pending.pop()]:
            if neighbor not in seen:
                seen.add(neighbor)
                pending.append(neighbor)
    return seen


def outside_cycle(incident, start):
    """Return the labels of a cycle and the side of its starting node."""
    node = start
    visits = {}
    labels = []
    previous = None
    while node not in visits:
        visits[node] = len(labels)
        previous, node = next((e, v) for e, v in incident[node] if e != previous)
        labels.append(previous)
    return labels[visits[node]:], node[0]


def check_trail(edges, labels, side):
    assert len(labels) == len(set(labels)) and len(labels) >= 2
    node = start = edges[labels[0]][side]
    for label in labels:
        assert edges[label][side] == node
        side = 1 - side
        node = edges[label][side]
    assert node == start


def cut_trail(labels, side, cut):
    """List the remaining edges of the trail oriented left to right."""
    rotated = labels[cut + 1:] + labels[:cut]
    return rotated if (side + cut) % 2 == 1 else rotated[::-1]


def connect_incidence(left, right, colors, protected):
    """Switch the right partition and return the trail and transpositions."""
    right = list(right)
    switches = []
    check_trail(incidence_edges(left, right), protected, 1)
    by_color = {colors[label]: label for label in protected}
    assert by_color.keys() == set(colors)
    while True:
        edges = incidence_edges(left, right)
        incident = adjacency(edges)
        protected_component = reachable(incident, edges[protected[0]][1])
        outside = incident.keys() - protected_component
        if not outside:
            return right, protected, switches

        cycle, side = outside_cycle(incident, min(outside))
        check_trail(edges, cycle, side)
        b = cycle[0]
        a = by_color[colors[b]]
        other_component = reachable(incident, edges[b][1])

        protected = cut_trail(protected, 1, protected.index(a)) + [b] + cut_trail(
            cycle, side, 0
        ) + [a]
        right[a], right[b] = right[b], right[a]
        switches.append((a, b))

        switched_edges = incidence_edges(left, right)
        check_trail(switched_edges, protected, 0)
        protected = protected[1:] + protected[:1]
        check_trail(switched_edges, protected, 1)
        assert reachable(adjacency(switched_edges), edges[a][0]) == (
            protected_component | other_component
        )


def seeded_partitions(source, colors, rng):
    """Realize the two tuple prescriptions, then complete them to permutations."""
    by_component = defaultdict(list)
    for vertex, component in enumerate(source):
        by_component[component].append(vertex)
    pairs = []
    for vertices in by_component.values():
        pairs.extend(zip(vertices[::2], vertices[1::2]))

    labels = list({color: v for v, color in enumerate(colors)}.values())
    if len(labels) % 2:
        labels.append(min(set(range(len(source))) - set(labels)))

    def image(targets):
        sources = [v for pair in pairs[:len(labels) // 2] for v in pair]
        used_sources = set(sources)
        used_targets = set(targets)
        remaining = [v for v in range(len(source)) if v not in used_sources]
        unused_targets = [v for v in range(len(source)) if v not in used_targets]
        rng.shuffle(remaining)
        assert len(sources) == len(targets) and len(remaining) == len(unused_targets)
        permutation = dict(zip(sources, targets))
        permutation.update(zip(remaining, unused_targets))
        return permutation

    return labels, image(labels), image(labels[1:] + labels[:1])


def component_count(n, graph_edges):
    neighbors = defaultdict(list)
    for u, v in graph_edges:
        neighbors[u].append((None, v))
        neighbors[v].append((None, u))
    unseen = set(range(n))
    count = 0
    while unseen:
        unseen -= reachable(neighbors, min(unseen))
        count += 1
    return count


def verify():
    # Digons connected by a bridge in an outside component. The switch
    # must bring in the whole component, including the bridge.
    left = [0, 0, 1, 1, 2, 2, 1]
    right = [0, 0, 1, 1, 2, 2, 2]
    _, trail, switches = connect_incidence(left, right, [0] * 7, [0, 1])
    assert len(switches) == 1 and len(trail) == 4 and 6 not in trail

    # The protected trail revisits an incidence node. The second
    # switched component is a square rather than a digon.
    left = [0, 0, 0, 0, 1, 1, 2, 2]
    right = [0, 1, 1, 0, 2, 3, 3, 2]
    colors = [0, 1, 0, 1, 1, 0, 1, 0]
    _, trail, switches = connect_incidence(left, right, colors, [0, 1, 2, 3])
    assert switches == [(3, 4)] and len(trail) == 8

    rng = Random(286057)
    cases = 0
    for sizes in ([3] * 50, [2] * 75, [2, 3, 4, 7] * 10, [151]):
        n = sum(sizes)
        source = [c for c, size in enumerate(sizes) for _ in range(size)]
        graph_edges = [(v - 1, v) for v in range(1, n) if source[v - 1] == source[v]]
        for blocks in (1, 2, 3, 98, 99, 100):
            for _ in range(10):
                colors = list(range(blocks)) + rng.choices(range(blocks), k=n - blocks)
                rng.shuffle(colors)
                labels, first, second = seeded_partitions(source, colors, rng)
                left = [None] * n
                right = [None] * n
                for v in range(n):
                    left[first[v]] = source[v]
                    right[second[v]] = source[v]
                final_right, _, switches = connect_incidence(left, right, colors, labels)
                inverse_second = {target: v for v, target in second.items()}
                image_a = [(first[u], first[v]) for u, v in graph_edges]
                image_b = [(second[u], second[v]) for u, v in graph_edges]
                before = component_count(n, image_a + image_b)
                assert len(switches) == before - 1
                for a, b in switches:
                    assert colors[a] == colors[b]
                    inverse_second[a], inverse_second[b] = inverse_second[b], inverse_second[a]
                assert final_right == [source[inverse_second[v]] for v in range(n)]
                second = {v: target for target, v in inverse_second.items()}
                assert component_count(
                    n, image_a + [(second[u], second[v]) for u, v in graph_edges]
                ) == 1
                cases += 1
    print(f"Verified 2 targeted incidence examples and {cases} seeded graph cases.")


if __name__ == "__main__":
    verify()
