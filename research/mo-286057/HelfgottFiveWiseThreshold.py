"""An exactly five-wise uniform permutation law requiring three matching images.

For every r >= 2 let N = 2*4^r. There is a rational probability law on
permutations of N vertices, exactly uniform on ordered tuples of up to
five distinct vertices, with the following properties. Given a fixed
perfect matching R and independent copies of this law, every union of
two images of R has largest component at most (1/2 + 2^(-r))*N.
Three images have positive probability of a connected union. Thus the
minimum number for a component larger than .9N is exactly three for
this law. This addresses the strength-five variant of Helfgott's
MathOverflow 286057(b). The question also asks about strength 100.
The construction builds on the affine-orbit mixture and quadratic
invariant test from this project's HelfgottAlgebraicImages research.

The law. View the vertices as V=F_2 x F_4^r. Write w for a generator
of F_4^*, A(x)=w*x. The seed S pairs (0,x) with (1,Ax). With
probability 1/(N-3) choose a uniform nonzero translation matching
x <-> x+v on V. Otherwise choose a uniform affine conjugate of S
under AGL(2r+1,2). Call the resulting matching B. Given B choose
uniformly from all permutations carrying the reference R to B.

Five-tuple marginals. Both matching laws are invariant under AGL.
Every edge occurs with probability 1/(N-1). Two disjoint prescribed
edges belong to one of two affine orbits: the two differences are
equal, or the four points are affinely independent. The seed has
pairwise distinct differences (1,(I+A)x); I+A is invertible. In the
equal-difference case only the translation can supply both edges,
giving 1/((N-3)(N-1)), exactly the uniform matching probability.
For the second orbit the probability also equals the uniform value:
the total number of ordered pairs of disjoint matching edges is the
same in every perfect matching, and the first orbit already agrees.
On at most five marked labels, inclusion-exclusion for the induced
matching uses only single edges and pairs of disjoint edges. Products
of incompatible edge indicators vanish. Thus every induced pattern
has the uniform matching probability. For an ordered tuple map a->b,
the conditional probability under the uniform transporter R->B is
zero unless the internal pair patterns agree. When they agree it is
1/(2^j*(N/2)_j), where j is the number of distinct R-edges meeting a
and (m)_j is the falling factorial. This follows by choosing the images
of those j edges and their orientations. Averaging over B gives the
uniform-permutation probability for every such map.

The invariant space. Boolean functions on V of algebraic degree <= 2
form a vector space of dimension D=1+(2r+1)+binom(2r+1,2)
=2r^2+3r+2; the squarefree monomials form a basis. Pullback by an
affine bijection preserves this space. The following functions are
constant on the edges of S:

* Every Hermitian form H(x)=sum_i h_i*x_i^3
  +sum_{i<j} Tr(c_ij*x_i*x_j^2), h_i in F_2, c_ij in F_4.
  They are Boolean quadratics (squaring is F_2-linear), unchanged
  under x->wx since w^3=1. They give r^2 independent functions
  modulo affine-linear functions of x. Indeed, if H is affine-linear
  it vanishes at zero, and restricting to each coordinate axis gives
  h_i=0: the norm x^3, one at all three nonzero points, is nonlinear.
  A linear function vanishing on the axes is zero. Each remaining
  c_ij then vanishes by setting x_j=1 and varying x_i, since the
  trace pairing on F_4 is nondegenerate.
* For every F_2-linear L on F_4^r take
  L(x)+y*(L(A^-1 x)+L(x)), with y the first (binary) coordinate.
  On (0,x) and (1,Ax) this has the same value L(x).
  These 2r independent quadratics restrict to all linear functions
  on the lower layer. The constant contributes one more dimension.

Hence each affine image fixes an invariant space of dimension at least
I=r^2+2r+1. Each translation has at least this many invariants:
all degree-at-most-two functions on the 2r-dimensional quotient by
its direction already provide 1+2r+binom(2r,2) >= I.
For any two supported matchings the common invariant space therefore
has dimension >=2I-D=r, including the constant. On a connected
component of their union every common invariant is constant.

Every nonconstant Boolean quadratic has both fibers of size >=N/4.
Indeed choose a direction with nonzero finite difference. The
difference is nonzero affine-linear, with weight at least N/2, and
its weight is at most twice the weight of the function. Apply this
also to its complement. To use all the invariants choose t=r-1
independent common functions modulo constants. The indicator of any
joint fiber over F_2^t is 2^-t times a signed sum of their 2^t
characters. The constant contributes one in expectation and each
other character has absolute mean <=1/2 by the two fiber bounds.
The fiber fraction is at most 1/2+2^(-t-1), as claimed.

Three connected images. Express the second coordinate as K^2 for
K=F_(2^r). After an F_2-linear choice of basis the matrix of A over
K is [[0,1],[1,1]]: it satisfies A^2+A+I=0 and defines the required
F_4 vector space of dimension r over F_4. Choose a field generator
a of K over F_2, nonzero, and G=[[1,a],[0,1]]. All three matchings
given by the maps from lower to upper layer

    u -> Au,     u -> G A G^-1 u,     u -> Au+A b,  b=(1,0)

are affine conjugates of S. Use the linear map (y,u)->(y,Gu) for
the second and the shear (y,u)->(y,u+y*A b) for the third. Relative
to the first matching, two-edge walks on the lower layer realize
T=A^-1 G A G^-1 and translation by b. Direct multiplication gives

    T = [[a+1,a^2],[a,a^2+a+1]],  det T=1,  tr T=a^2.

The reachable translations contain the F_2-span of T^i b for all
integer i, by conjugation. This span is preserved by T+T^-1=a^2 I
(Cayley-Hamilton), hence by all K-scalars since F_2[a^2]=K. The
vectors b,Tb are K-independent because the second coordinate of Tb
is a. Thus every lower vertex is reachable, and the original matching
reaches every upper vertex. The three particular images have positive
joint probability. All formulas include r=2.

Strength boundary. Each image has a nonzero binary linear functional
equal to one on all its edge differences (also true of translations).
Three disjoint prescribed edges whose differences sum to zero cannot
occur. Such triples exist: in a 5-dimensional coordinate space take
edges (0,1), (4,6), (8,11), with addition given by bitwise XOR. This
particular law fails a six-point test.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations


def gf2_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            bit = x.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return len(pivots)


def quadratic_vector(x, m):
    result = x
    for bit, (i, j) in enumerate(combinations(range(m), 2), start=m):
        if (x >> i) & (x >> j) & 1:
            result |= 1 << bit
    return result


def poly_rem(x, modulus):
    while x.bit_length() >= modulus.bit_length():
        x ^= modulus << (x.bit_length() - modulus.bit_length())
    return x


def field_modulus(r):
    # The first irreducible monic binary polynomial of degree r.
    for p in range((1 << r) + 1, 1 << (r+1), 2):
        if all(poly_rem(p, q) for d in range(1, r//2+1)
               for q in range(1 << d, 1 << (d+1))):
            return p
    raise AssertionError(r)


def check_dimensions_and_connectivity(r):
    k = 1 << r
    layer = k*k
    n = 2*layer
    poly = field_modulus(r)
    def A(x):
        u, v = divmod(x, k)
        return v*k + (u ^ v)
    def G(x):
        u, v = divmod(x, k)
        return (u ^ poly_rem(v << 1, poly))*k + v
    maps = [[A(x) for x in range(layer)],
            [G(A(G(x))) for x in range(layer)],
            [A(x) ^ A(k) for x in range(layer)]]
    assert all(len(set(f)) == layer for f in maps)
    assert len({x ^ y for x, y in enumerate(maps[0])}) == layer
    variables = 2*r+1
    dim = 1+variables+variables*(variables-1)//2
    evaluation = [quadratic_vector(x, variables) for x in range(n)]
    rows = [[evaluation[x] ^ evaluation[layer+y] for x, y in enumerate(f)]
            for f in maps]
    assert all(dim - gf2_rank(block) >= r*r+2*r+1 for block in rows)
    for i, j in combinations(range(3), 2):
        assert dim-gf2_rank(rows[i]+rows[j]) >= r
    parent = list(range(n))
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def join(f):
        for x, y in enumerate(f):
            parent[root(x)] = root(layer+y)
    for i, j in combinations(range(3), 2):
        parent[:] = range(n)
        join(maps[i])
        join(maps[j])
        assert max(Counter(root(x) for x in range(n)).values()) <= n//2 + n//k
    join(maps[0])
    join(maps[1])
    join(maps[2])
    assert len({root(x) for x in range(n)}) == 1


def check_small_tuple_law():
    # Exact induced-pattern probabilities on EVERY five-set, N=8. The
    # mixture applies in this size too; the pair obstruction needs r>=2.
    n = 8
    seed = [(0,4), (1,6), (2,7), (3,5)]
    def matching(edges):
        return tuple(sorted(tuple(sorted(edge)) for edge in edges))
    affine = Counter()
    for a, b, c in permutations(range(1,n), 3):
        if c == a^b:
            continue
        linear = [0,a,b,a^b,c,c^a,c^b,c^a^b]
        for d in range(n):
            affine[matching((linear[x]^d,linear[y]^d) for x,y in seed)] += 1
    assert sum(affine.values()) == 1344
    law = Counter({s:Fraction(v*4,1344*5) for s,v in affine.items()})
    for v in range(1,n):
        law[matching((x,x^v) for x in range(n) if x<(x^v))] += Fraction(1,35)
    def all_matchings(points):
        if not points:
            yield ()
            return
        x, *rest = sorted(points)
        for y in rest:
            for tail in all_matchings(points-{x,y}):
                yield ((x,y),)+tail
    all_b = list(all_matchings(set(range(n))))
    assert len(all_b) == 105 and sum(law.values()) == 1
    for labels in combinations(range(n), 5):
        def pattern(b):
            return tuple(edge for edge in b if all(x in labels for x in edge))
        expected = Counter(map(pattern, all_b))
        masses = Counter()
        for b, p in law.items():
            masses[pattern(b)] += p
        assert masses == {s:Fraction(count,105) for s,count in expected.items()}


if __name__ == "__main__":
    check_small_tuple_law()
    for r in range(2, 7):
        check_dimensions_and_connectivity(r)
    print("All 56 five-set pattern laws at N=8 agree exactly. "
          "Ranks, pair caps and connected triples checked at N=32,128,512,2048,8192.")
