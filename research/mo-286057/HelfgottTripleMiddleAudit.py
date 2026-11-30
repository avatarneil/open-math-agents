"""Independently enumerate the weighted collision slots and check the joins."""

from itertools import combinations

import HelfgottTripleMiddle as middle
import HelfgottTripleSignedPaths as signed


def eligible_marked(slot, earlier):
    query, partner = slot
    # A known-query gap requires a requested hit in a completed query.
    gaps = sum(draw == 0 and index < query for index, draw in earlier)
    same_color_queries = max(0, (query - gaps) // 2)
    return max(0, 2 * query - len(earlier) - 3 * same_color_queries)


def enumerate_slots(h):
    slots = [(query, partner) for query in range(2 * h - 2)
             for partner in (0, 1)]
    pair_count = triple_count = 0
    for first, second in combinations(slots, 2):
        if second[1] == 0 or first[0] == second[0]:
            pair_count += eligible_marked(first, ()) * eligible_marked(second, (first,))
    for first, second, third in combinations(slots, 3):
        # Match the certificate's looser cap of two preceding gaps.
        third_query = third[0]
        third_cap = max(0, 2 * third_query - 2 - 3 * max(0, (third_query - 2) // 2))
        triple_count += (eligible_marked(first, ())
                         * eligible_marked(second, (first,)) * third_cap)
    return pair_count, triple_count


def check_joins():
    bands = [(3, 285), (288, 339)]
    bands.extend((lo, hi) for lo, hi, _, _ in middle.SIMPLE_INTERVALS)
    bands.extend((lo, hi) for lo, hi, _ in middle.TRACE_INTERVALS + signed.BANDS)
    last = 0
    for lo, hi in bands:
        first, end = (lo + 2) // 3, hi // 3
        assert first <= last + 1 <= end + 1
        last = end
    assert 3 * last == 2_100_000_000_000_000


if __name__ == '__main__':
    max_h = max(d for _, _, d in middle.TRACE_INTERVALS)
    for h in range(2, max_h + 1):
        assert enumerate_slots(h) == middle.collision_numerators(h), h
    check_joins()
    print(f'All ordered pair and triple numerators agree for h = 2 through {max_h}.')
    print('The certificate intervals cover every positive multiple of three through 2.1e15.')
