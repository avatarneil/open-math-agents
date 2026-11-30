"""Exhaustive port permutations for the cubic bridge example."""
from itertools import permutations, product

CELLS = [tuple(cell.split()) for cell in
         "a0 a5 b0|a1 a2 a3|a4 a6 a7|b1 b2 b3|b4 b5 b6|b7 b8 b9".split("|")]
P = [tuple(block.split()) for block in
     "a0 a1|a5 a4|a2 a3|a6 a7|b0 b4|b1 b7|b2 b3|b5 b6|b8 b9".split("|")]
Q = [tuple(block.split()) for block in
     "a0 a5|a1 a2 a3|a4 a6 a7|b0 b1 b2 b3|b4 b5 b6|b7 b8 b9".split("|")]


def components(blocks):
    parent = {x: x for cell in CELLS for x in cell}

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for block in blocks:
        for x in block[1:]:
            parent[root(x)] = root(block[0])
    return len({root(x) for x in parent})


def relabel(partition, labels):
    return [tuple(labels.get(x, x) for x in block) for block in partition]


def main():
    assert components(P + Q) == 2
    assert components(P + Q + CELLS) == 1
    assert (components(P + CELLS), components(Q + CELLS)) == (2, 5)
    best = len(CELLS) * 3
    for images in product(*(permutations(cell) for cell in CELLS)):
        labels = {x: y for cell, image in zip(CELLS, images)
                  for x, y in zip(cell, image)}
        best = min(best, components(relabel(P, labels) + Q))
    assert best == 2
    print(f"Minimum component count among {6**len(CELLS):,} fixed-cell gluings: {best}")
    swap = dict(zip(CELLS[1], CELLS[0]))
    swap.update({target: source for source, target in list(swap.items())})
    assert components(relabel(P, swap) + Q) == 1
    print("Whole-cell exchange connects.")


if __name__ == "__main__":
    main()
