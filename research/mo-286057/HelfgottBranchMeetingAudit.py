"""Exhaustively check the deterministic parts of the stopped-transcript proof."""

from collections import Counter
from itertools import permutations, product
from math import factorial


def audit_search(matching, blocks, roots, budget):
    inverse = tuple(matching.index(port) for port in range(len(matching)))
    partners = (matching, inverse)
    cells = tuple(
        {port: block for block in shore for port in block} for shore in blocks
    )
    transcript = []
    frozen = set()
    first_discovered = set()
    preferred = None

    for search, root in enumerate(roots):
        live = {(0, port) for port in cells[0][root]}
        discovered = set(live)
        if search and live & first_discovered:
            return tuple(transcript), True
        collisions = compatible = 0
        require_compatible = False

        for step in range(budget):
            if not live:
                break
            source = min(live, key=lambda port: (port[0] != preferred, port))
            shore, port = source
            target = (1 - shore, partners[shore][port])
            transcript.append((search, source, target))
            if search:
                if require_compatible:
                    assert shore == preferred
                compatible += shore == preferred
            if target in frozen:
                return tuple(transcript), True

            live.remove(source)
            if target in discovered:
                collisions += 1
                live.remove(target)
                fresh = False
            else:
                new_ports = {(target[0], p) for p in cells[target[0]][target[1]]}
                live.update(new_ports - {target})
                discovered.update(new_ports)
                fresh = True
            require_compatible = bool(search and shore != preferred and fresh)

        if not search:
            if not live:
                return tuple(transcript), False
            frozen = live
            first_discovered = discovered
            left_count = sum(shore == 0 for shore, _ in frozen)
            preferred = int(2 * left_count >= len(frozen))
        else:
            queries = sum(which == 1 for which, _, _ in transcript)
            assert queries - compatible <= compatible + collisions + 1

    return tuple(transcript), False


def connected(matching, blocks, roots):
    left, right = (
        {port: block for block in shore for port in block} for shore in blocks
    )
    inverse = tuple(matching.index(port) for port in range(len(matching)))
    seen = {roots[0]}
    pending = [roots[0]]
    while pending:
        port = pending.pop()
        neighbors = set(left[port]) | {inverse[p] for p in right[matching[port]]}
        for neighbor in neighbors - seen:
            seen.add(neighbor)
            pending.append(neighbor)
    return roots[1] in seen


def main():
    pairs = ((0, 1), (2, 3), (4, 5))
    triples = ((0, 1, 2), (3, 4, 5))
    checked = hits = extinguished_first = 0
    for blocks in product((pairs, triples), repeat=2):
        for roots in product(range(6), repeat=2):
            for budget in (1, 2, 3):
                leaves = Counter()
                for matching in permutations(range(6)):
                    transcript, hit = audit_search(matching, blocks, roots, budget)
                    assert len(transcript) <= 2 * budget
                    assert not hit or connected(matching, blocks, roots)
                    leaves[transcript, hit] += 1
                    hits += hit
                    extinguished_first += (
                        not hit and len(transcript) < budget
                    )
                    checked += 1
                for (transcript, _), count in leaves.items():
                    # A transcript with t distinct pins must be an entire cylinder.
                    assert count == factorial(6 - len(transcript))
    assert hits and extinguished_first
    print(f"Checked {checked:,} runs and {hits:,} certified hits.")


if __name__ == "__main__":
    main()
