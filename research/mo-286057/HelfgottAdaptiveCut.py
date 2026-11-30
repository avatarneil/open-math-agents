"""Fixed-cut estimate from upper-relative permutation marginals.

Let C have size t in [n], and let m=min(k,t), with 0<=k<=n. Split
every source graph component into pairs and triples, possible for every
size >=2 (take one triple for odd size). Closure of C under graph edges
implies it is a union of images of these blocks. The blocks need only
lie in their respective components.

Fix orders of C and of the vertices in each block. At a block boundary,
query the preimage of the first unused vertex of C. The returned source
vertex is in an entirely untouched block, since previously started blocks
were fully exposed. Query the remaining images of that block in order,
rejecting on the first image outside C. Also reject if the pending
block members cannot fit in the remaining cut. Otherwise accept as soon
as exactly m equations have been exposed, even if the last block is
incomplete. When k>=t, acceptance is equivalent to block closure.
Every permutation whose graph image closes C is accepted.

The transcript with answers (x_i,y_i) is exactly the cylinder given by
g(x_i)=y_i for all i: induction shows that every permutation satisfying
these equations gets the same queries and stops in the same way. This
applies to inverse queries too, since a permutation is injective.
The cylinders of distinct accepting transcripts are disjoint. If the
upper-relative law is given only for exactly k equations, extend each
m-cylinder on fixed unused sources, summing over all injective completions
of the target tuple. Thus the law of acceptance is at most (1+eps) times
the uniform law of acceptance, with no per-query cost.

Under uniformity, a prefix with r equations has (n-r)! completions.
A forward query from a previously unused source therefore succeeds
with conditional probability q(r)=(t-r)/(n-r) on a surviving prefix.
An inverse query never rejects. Every inverse query except possibly the
last is followed by at least one forward query before the next inverse
query. Thus every accepted path makes d=floor(m/2) or more forward tests.
The jth forward test (j starts at 1) has r>=j-1+ceil(j/2), since each
inverse query initiates at most two forward tests. For t<=n, q decreases.
The mass reaching a jth forward test is at most the mass surviving the
(j-1)st, since the finite tree branches without increasing mass. Hence
the uniform probability is at most the product of q(j-1+ceil(j/2))
over 1<=j<=d, itself at most (t/n)^d for n>0.

The sharp bound for this particular algorithm over pair/triple splits
can also be computed without enumerating permutations. At a block
boundary with r images exposed and a pairs and b triples remaining, the
next block has size s with probability s*count_s/(n-r). Reject if
s>t-r. Otherwise its next
min(s,m-r)-1 images have success factors q(r+1), q(r+2) in order as
applicable. Multiply by the recursive suffix probability when the block
ends before m, and sum over the two possible sizes. This recurrence is
exact since the fresh preimage is uniform on the remaining sources.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial, prod


def transcript_leaves(blocks, cut, k):
    """Enumerate accepting and rejecting leaves as ordered equation tuples."""
    n = sum(map(len, blocks))
    block_of = {x: block for block in blocks for x in block}
    budget = min(k, len(cut))

    def visit(equations, pending, unused_sources, unused_targets):
        if len(pending) > len(cut) - len(equations):
            yield False, equations
            return
        if len(equations) == budget:
            yield True, equations
            return
        if pending:
            source, *rest = pending
            for target in sorted(unused_targets):
                extended = equations + ((source, target),)
                if target not in cut:
                    yield False, extended
                else:
                    yield from visit(extended, rest, unused_sources - {source},
                                     unused_targets - {target})
        else:
            target = min(cut & unused_targets)
            for source in sorted(unused_sources):
                rest = tuple(x for x in block_of[source] if x != source)
                yield from visit(equations + ((source, target),), rest,
                                 unused_sources - {source}, unused_targets - {target})

    return visit((), (), set(range(n)), set(range(n)))


def uniform_acceptance(pairs, triples, t, k):
    """Exact uniform mass from the block-size recurrence."""
    n = 2 * pairs + 3 * triples
    budget = min(k, t)

    @lru_cache(maxsize=None)
    def suffix(a, b):
        remaining = 2 * a + 3 * b
        r = n - remaining
        if r >= budget:
            return Fraction(1)
        answer = Fraction(0)
        for size, count, next_a, next_b in ((2, a, a - 1, b), (3, b, a, b - 1)):
            if count == 0 or size > t - r:
                continue
            used = min(size, budget - r)
            mass = Fraction(size * count, remaining)
            for i in range(1, used):
                mass *= Fraction(t - r - i, remaining - i)
            if r + used < budget:
                mass *= suffix(next_a, next_b)
            answer += mass
        return answer

    return suffix(pairs, triples)


def verify():
    """Check each leaf's cylinder size, partition, closure and exact mass."""
    cases = 0
    for a in range(5):
        for b in range(3):
            n = 2 * a + 3 * b
            if not 2 <= n <= 8:
                continue
            blocks = []
            start = 0
            for size in [2] * a + [3] * b:
                blocks.append(tuple(range(start, start + size)))
                start += size
            for t in range(n // 2 + 1):
                # Target relabeling makes a single representative sufficient.
                cut = set(range(t))
                for k in range(n + 1):
                    leaves = dict((equations, success) for success, equations
                                  in transcript_leaves(blocks, cut, k))
                    counts = Counter()
                    m = min(t, k)
                    for perm in permutations(range(n)):
                        # Reconstruct the path directly from this permutation.
                        equations = ()
                        used_targets = set()
                        pending = []
                        inverse = {target: source for source, target in enumerate(perm)}
                        while len(equations) < m:
                            if pending:
                                source = pending.pop(0)
                                target = perm[source]
                            else:
                                target = min(cut - used_targets)
                                source = inverse[target]
                                block = next(block for block in blocks if source in block)
                                pending = [x for x in block if x != source]
                            equations += ((source, target),)
                            used_targets.add(target)
                            if target not in cut:
                                break
                            if len(pending) > t - len(equations):
                                break
                        assert equations in leaves
                        counts[equations] += 1
                        closes = all(len({perm[x] in cut for x in block}) == 1
                                     for block in blocks)
                        assert not closes or leaves[equations]
                        if k >= t:
                            assert closes == leaves[equations]
                    assert counts == {eq: factorial(n - len(eq)) for eq in leaves}
                    accepted = Fraction(sum(counts[eq] for eq in leaves if leaves[eq]),
                                        factorial(n))
                    product = prod(Fraction(t - r, n - r)
                                   for j in range(1, m // 2 + 1)
                                   for r in [j - 1 + (j + 1) // 2])
                    assert accepted == uniform_acceptance(a, b, t, k)
                    assert accepted <= product <= Fraction(t, n) ** (m // 2)
                    cases += 1
    print(f"Verified {cases} exact transcript partitions through n=8.")


if __name__ == "__main__":
    verify()
