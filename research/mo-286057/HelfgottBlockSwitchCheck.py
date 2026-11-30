"""Check a positive case of Helfgott's independent matching image question.

Let a nonempty finite set of even cardinality be partitioned into r blocks.
Let B and C be perfect matchings. The orbit of C under within-block
permutations contains C' with B union C' connected exactly when the images
of the edges of B and C connect the quotient set of blocks.

Necessity follows by projecting paths. For sufficiency, take a C' minimizing
the number of components in that orbit. If a block contains vertices a,b
from distinct components, conjugate C' by their transposition. Each old
component is an alternating cycle (with two parallel edges when B and C'
agree). Removing the C'-edge at the chosen vertex leaves a spanning path in
each. The two new cross-edges join those paths into one alternating cycle.
The swap stays within its block, contradicting minimality. Therefore each
block lies in one component. Projected connectivity forces a single component.

In particular take two independent images of a perfect matching under
permutation laws giving positive probability to each ordered prescription
on at most k vertices. Assume the second matching-image support is closed
under all within-block permutations. If r <= 2 floor(k/2) + 1, a connected
union has positive probability. Choose a representative from every block
and prescribe the edges of the path through those representatives alternately
in the two images. Each color prescribes at most floor(k/2) disjoint edges.
Map endpoints of distinct source edges to these endpoints. Their simultaneous
occurrence in each respective image has positive probability by hypothesis.
Independence allows both choices together. Apply the criterion, then use
closure of the second support and independence to realize the connected pair.
This includes singleton blocks and different laws in the two draws.

The following exhaustive test uses orbit enumeration, independently of the
switching argument. It checks every partition up to relabeling and every
pair of matching orbits through eight vertices. For fixed B and partition,
two blue matchings belong to the same within-block orbit exactly when their
multisets of block-edge types coincide: match up edges of the same type, then
match endpoints respecting their blocks.
"""

from itertools import chain


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for i, other in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1 :]):
            yield ((first, other),) + tail


def partitions(total, least=1):
    if not total:
        yield ()
    for part in range(least, total + 1):
        for tail in partitions(total - part, part):
            yield (part,) + tail


def connected(size, edges):
    neighbors = [set() for _ in range(size)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    seen = {0}
    todo = [0]
    while todo:
        new = neighbors[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    return len(seen) == size


def check(n):
    all_matchings = list(matchings(list(range(n))))
    count = 0
    for sizes in partitions(n):
        block = [j for j, size in enumerate(sizes) for _ in range(size)]
        orbits = {}
        for matching in all_matchings:
            key = tuple(sorted(tuple(sorted((block[a], block[b]))) for a, b in matching))
            orbits.setdefault(key, []).append(matching)
        for red_key, (red, *_) in orbits.items():
            for blue_key, choices in orbits.items():
                possible = any(connected(n, chain(red, blue)) for blue in choices)
                expected = connected(len(sizes), chain(red_key, blue_key))
                assert possible == expected, (sizes, red_key, blue_key)
                count += 1
    return count


if __name__ == "__main__":
    for size in (2, 4, 6, 8):
        print(f"{size} vertices: {check(size)} pairs of orbits checked")
