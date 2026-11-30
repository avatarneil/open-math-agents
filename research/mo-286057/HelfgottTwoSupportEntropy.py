"""The sharp exponential support-density threshold for two matching images.

Let N=2m and let Omega be all perfect matchings on N labels. Fix 1/2<c<1.
Let M_N(c) be the maximum of alpha*beta over two families A,B in Omega for
which EVERY red-blue pair in A x B has largest component <=cN. Here alpha
and beta are fractions of Omega. Then, with natural logarithms,

    log M_N(c) = -N H(1-c) + O_c(log N),   H(x)=-x log x-(1-x)log(1-x).

For c=.9 the exponential rate is .325082973391... . In particular two
independent matching laws whose supports have a larger product than this
extremal value have a positive chance of a giant. A convenient sufficient
condition is that their total Shannon entropy deficit from uniform is at
most (H(1-c)-eta)N, for any fixed eta>0 and all large N. The result applies
also to permutation supports of those densities acting on any graph all of
whose components have even order: pair vertices within each component.
These auxiliary pairs may be joined by paths in the original graph.
Pushing permutation supports to matching supports can only increase their
uniform densities, since all fibers have the same size. The same works with
densities of graph-image supports by pulling them back to permutations.
The lower example below is a matching. Its support fixes a cut, so the
sharpness asserted here is for arbitrary supports.

1. A giant-supported averaging operator. Take r=ceil((1-c)m)-1 and
j=m-r. For two matchings R,B let s=m minus the half-length of their
largest alternating cycle. Put h(i)=4^(-i) binom(2i,i). Set

    K(R,B) = [2j h(j) h(r-s) / |Omega|] 1[s<=r].

The kernel is symmetric and permutation equivariant, and its support has
largest component >=2j>cN. Each row is a probability distribution that
agrees with uniform on the inclusion of any <=r prescribed matching edges.
Here are the details of this last property. For a cycle profile a on short
widths i<=r let u=sum i*a_i, W(a)=prod (1/(2i))^a_i/a_i!. A uniform full
profile p has probability W(p)/h(m), by ordering and orienting cycles of
red pairs. Its binomial moment of index a is W(a)h(m-u)/h(m).

To reproduce all these moments for u<=r, form the polynomial
sum_{|a|<=r} W(a) h(m-|a|)/h(m) prod (z_i-1)^a_i with |a|=sum i*a_i.
Its coefficients are the short-profile probabilities; translation z -> z+1
recovers the moments. The coefficient of z^a equals
W(a)/h(m) sum_{v<=r-u} b_v h(m-u-v), where b_v=[z^v](1-z)^(1/2):
indeed the signed product of the remaining powers has generating function
exp(-sum z^i/(2i)), through degree r. With h(-1)=0, b_v=h(v)-h(v-1).
The recurrence h(v+1)/h(v)=(2v+1)/(2v+2) gives, by telescoping,
sum_{v<=q} b_v h(n-v)=(n-q)h(q)h(n-q)/n for q<n (including q=0).
Add one cycle of width m-u to each short profile and choose its orbit
uniformly. Its uniform profile mass is W(a)/(2(m-u)h(m)), so the
density ratio is exactly 2j h(j) h(r-u). In particular all probabilities
are nonnegative and |Omega|K(R,B)<=D=2j h(j)<=2m.

For clarity, the passage from profile moments to edge probabilities uses
the colored graph of the two partner involutions. For a connected pattern
on v labels its homomorphism count is affine in short-cycle counts C_i,
i<=v/2, when N is fixed. In an alternating cycle of length >v each rooted
homomorphism lifts to the alternating line: its image misses a vertex of
the cycle, so cut there to lift, choosing the root's specified lift.
Uniqueness follows by propagating along source edges. The per-root answer
in the line is independent of the vertex by color-preserving reflections
and even shifts. The contributed long-cycle mass is consequently linear
in N-sum_{2i<=v}2i C_i. For a disconnected source multiply the connected
counts. This gives a polynomial of weighted degree <=v/2 (weight i on C_i).
To enforce injectivity, apply inclusion-exclusion to equal source labels;
to prescribe absent edges, apply inclusion-exclusion to those relations.
All resulting patterns still have <=v labels. Their moments thus agree for
v<=2r. For any fixed tuple of such labels, its stabilizer-of-R orbit is
determined by the red pairs internal to the tuple: any pattern-preserving
bijection of the marked labels extends by adjoining missing red partners
and then mapping the remaining pairs. Averaging the corresponding tuple
counts over this orbit gives the same probabilities as uniform, since K
is invariant under the stabilizer of R. In particular, every fixed set of
<=r disjoint prescribed blue edges has the uniform inclusion probability.
This argument is also recorded in MatchingHomPolynomial.lean,
MatchingProfileLaw.lean and HelfgottGiantDesign.html.

2. Spectral bound. On complex functions on Omega, every S_N-irreducible
constituent is a Specht module with all row lengths even, with multiplicity
one (the perfect matching association scheme). Thus its first column has
length <=N/2. The trivial eigenspace consists of the constants. The kernel
annihilates every other constituent of first row >=N-2r. Indeed, fix 2r
marked labels; invariants of the subgroup that permutes the unmarked
labels are functions of the internal partial matching on the marked ones.
Indicators of its exact values are linear combinations of edge-inclusion
indicators of degree <=r by inclusion-exclusion; overlapping edge products
vanish. Hence K acts as uniform averaging on all these invariants. The
Young branching rule supplies an invariant vector in each constituent of
first row >=N-2r, by removing boxes down to a single row of length N-2r.
Its translates span the constituent. Let d_* be the least dimension among
the remaining nontrivial constituents (when empty, K is uniform). Since
the rows have mass one and entries <=D/|Omega|, tr(K^2)<=D. Each surviving
eigenvalue occurs at least d_* times, so the nonconstant operator norm
satisfies ||K-J||^2 <= (D-1)/d_*, with J uniform averaging.

3. Size of a surviving module. For ANY diagram of size N with longest
row and column <=N-q, 0<=q<=N/2, its dimension is at least

    binom(N,q) / [exp(144) (N+1)^144].

Here is a hook-length proof sufficient uniformly in q. From the current
diagram of size n>N-q remove its longest row or column of length L,
transposing if necessary. If L>N/12, removing the first row gives a
dimension ratio of binom(n,L) times
prod_{i=1}^L (L-i+1)/(L-i+1+c_i), where c_i counts boxes below that cell.
Since c_i decreases while 1/(L-i+1) increases, their scalar product
is at most (n-L) H_L/L, by the reversed Chebyshev sum inequality;
H_L here denotes the harmonic sum. Taking logarithms, the dimension
ratio is at least binom(n,L) exp(-12(1+log N)). There are at most
12 such removals. If L<=N/12 and n>N-q>=N/2, the mean hook length
is at most L: the sums of all arm lengths and leg lengths are each at
most n(L-1)/2. By AM-GM and n!>=(n/e)^n the residual dimension is
at least (n/(eL))^n >= (6/e)^n >= 2^n.

The binomials from successive removals multiply to a multinomial. If the
remainder has size <=N-q use its dimension >=1. Otherwise the 2^n bound
pays for splitting that last piece into two nearly equal integers, both
<=N-q. Every peeled piece is also <=N-q. Among integer parts of total N
with this cap the product of factorials is at most (N-q)!q!: transferring
one unit from a smaller nonzero part to a larger unsaturated one increases
the product. Thus the multinomial is >=binom(N,q), proving the claim.
Use q=2r. Both axis bounds hold for every surviving even-row diagram.

4. Crossing the supports. Use the uniform-probability inner product.
If A x B has no giant, <1_A,K1_B>=0. Center both indicators and use
Cauchy--Schwarz to get
    alpha*beta <= ||K-J||^2 (1-alpha)(1-beta) <= (D-1)/d_* .
This yields log(alpha*beta)<=-N H(1-c)+O_c(log N) by Stirling. Conversely
take both families to preserve a fixed even cut of size 2ceil((1-c)m).
For all sufficiently large m both sides have size at most cN. The fraction
of matching space preserving it is binom(m,ceil((1-c)m)) /
binom(2m,2ceil((1-c)m)). Squaring and applying Stirling gives the matching
lower exponent. For independent draws any supported giant pair has positive
probability. Shannon entropy is at most the log of support size.

5. A finer comparison at c=.9. Write s=ceil(m/10), q=2s, r=s-1 and
j=m-r. Then the first possible nontrivial surviving diagram has tail size
q, by parity. For all large N its dimension minimum over the surviving
row cutoff is binom(N,q)-binom(N,q-1). Indeed for tail size k from q to
N/5, use the first-row labels from any standard tableau of two-row shape
(N-k,k); fill the remaining diagram in one fixed standard-tableau order
with the tail labels in increasing order. The ballot condition ensures
the entry below the first row in column i occurs after top-row entry i.
This injection gives the two-row dimension binom(N,k)-binom(N,k-1),
increasing throughout this range for large N by the binomial ratio.
For larger k both axes are <= 4N/5, and step 3 with floor(N/5) gives
a dimension exponentially larger. The shape (N-q,q) has even rows.

At total remainder l<=r the uniform profile probability is
h(l)/(2(m-l)h(m)); sum the short profile weights of mass l. Thus the
exact trace is D^2/(2h(m)) sum_{u=0}^r h(r-u)h(u)^2/(j+u).
The binomial recurrence gives h(n)=Theta((n+1)^(-1/2)). In the half
u<=r/2 the trace summand including the prefactor is O(1/(u+1));
in the other half it is O(1/sqrt(m(r-u+1))). Hence the trace is
O(log N). Step 4 with trace-1 instead of D-1 bounds M_N(.9) by
O(log N/binom(N,q)); its ratio to the squared cut density is at most
O(sqrt(N) log N) by Stirling. See HelfgottSupportThresholdAudit.py
for the independent finite checks.

Sources for the representation facts:
M. K. Srinivasan, The perfect matching association scheme, eq. (2),
https://doi.org/10.5802/alco.104 .
Y. Zhao, Young Tableaux and the Representations of the Symmetric Group,
https://web.mit.edu/yufeiz/www/papers/youngtab.pdf (branching, hook lengths).
Original question: https://mathoverflow.net/questions/286057/ .
"""

from fractions import Fraction
from math import comb, prod

from HelfgottGiantDesign import cutoff_density
from MatchingAssociationBounds import hook_dim, verify, zonal_spherical


def check_kernel(m):
    parts, omega = zonal_spherical(m)
    class_size = verify(m, parts, omega)
    total = prod(range(1, 2 * m, 2))
    for r in range((m - 1) // 2 + 1):
        mass = {p: cutoff_density(m, r, m - p[0]) * class_size[p] / total
                for p in parts}
        assert sum(mass.values()) == 1
        assert all(mass[p] == 0 for p in parts if p[0] < m - r)
        dimension = {v: hook_dim(tuple(2 * i for i in v)) for v in parts}
        eigen = {v: sum(mass[p] * omega[v][p] for p in parts) for v in parts}
        assert eigen[(m,)] == 1
        assert all(eigen[v] == 0 for v in parts if 0 < m - v[0] <= r)
        trace = sum(dimension[v] * eigen[v]**2 for v in parts)
        assert trace == sum(total * mass[p]**2 / class_size[p] for p in parts)
        bound = max(total * mass[p] / class_size[p] for p in parts)
        assert trace <= bound
        for v in parts:
            if m - v[0] > r:
                assert dimension[v] * eigen[v]**2 <= bound - 1
        # Common-cut family must avoid the kernel if both sides are smaller
        # than the kernel's minimum supported giant of m-r red edges.
        side = r + 1
        if side < m - r:
            density = Fraction(comb(m, side), comb(2*m, 2*side))
            norm = max(abs(eigen[v]) for v in parts if v != (m,))
            assert density <= norm * (1-density)
    return (m - 1) // 2 + 1


if __name__ == "__main__":
    count = sum(check_kernel(m) for m in range(2, 10))
    print(f"Verified exact masses, eigenvalues, trace and crossing bounds for {count} kernels.")
