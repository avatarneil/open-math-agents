"""Three graph images and a support threshold on the N log N scale.

For all sufficiently large N, let G on N vertices have no isolates. Draw
three independent labelled images. One draw comes from a permutation law
with relative ordered-tuple error <= 0.01 through size four. If each of
the OTHER TWO image supports has uniform orbit density >= N^(-N/1000),
then a triple with a component on more than 0.9N vertices has positive
probability. The single weak law may have arbitrarily sparse support.
All logs below are natural. The result concerns the existence of an outcome.

1. A single supported image simultaneously tests all unions of q atoms.
Choose m>=N/3 disjoint ordered pairs from within the components of G by
pairing vertices arbitrarily in each component. For an arbitrary partition
of the target into q<=N^(1/5) atoms, let X_ij count images of those pairs
with endpoint colors (i,j). Under uniform relabeling, mu_ij=m P_ij where
P_ij is the color-pair distribution of sampling two distinct vertices.
Set R=N(N-1)/((N-2)(N-3)). Conditional on the first pair's images, the
number of still possible favorable ordered pairs for a second pair is at
most the original favorable count. Only the sampling denominator changes.
Thus E_U[X_ij(X_ij-1)] <= R mu_ij^2, and Var_U X_ij <= mu_ij+(R-1)mu_ij^2.

The first and second raw moments of X_ij are nonnegative sums of tuple
tests on at most four vertices. For the weak law this gives
  E[(X_ij-mu_ij)^2] <= (1+eps) Var_U X_ij + 3 eps mu_ij^2.
Sum the square roots of these bounds, using sum mu_ij=m and
sum sqrt(mu_ij)<=q sqrt(m). If p_i are the atom proportions, then
  E TV(X/m, p x p) <= 1/N +
      [q sqrt((1+eps)/m) + sqrt(3 eps + (1+eps)(R-1))]/2.
The 1/N accounts for sampling vertices with and without replacement.
Here TV is half the sum of absolute differences. Uniformly for the
allowed q and eps this is <0.09 for all sufficiently large N. Some
supported image achieves TV <=0.09.

Every eligible cut D (size from N/10 through N/2) closed by that image
has prediction error >=0.01 relative to the atoms: every union S of atoms
differs from D on at least 0.01N vertices. Otherwise |S|/N lies between
0.09 and 0.51, so the fraction of pairs crossing S is at least
2(0.09)(0.91)-0.09 > 0.03 by the table estimate. Since D is closed,
each crossing must use a vertex of the symmetric difference. Disjointness
of the chosen pairs bounds the crossing fraction by 0.01N/m<=0.03.
Binary entropy obeys H(x)>=2 log(2) min(x,1-x). Consequently the new
bit of membership in D adds >=0.02 log(2) conditional entropy to the
atom label of a uniformly chosen vertex.

2. Refining a slice of one dense support. Suppose every triple fails.
Write a,b for the two orbit densities. Set r=ceil(N/500). Given ANY
fixed image from the weak law, the uniform fraction of second images
for which their union has >=2r components is <=48^N/r!, as proved in
HelfgottDenseSupports.py by counting ordered disjoint common unions.
For clarity, if there are >=2r components, at least r have size <=N/r.
For a fixed list of r such sizes of total t, the number of ordered
disjoint unions in each partition is <=2^N r^(t/2) (select the blocks,
then allocate each of the <=t/2 selected blocks to a slot). Relabeling
gives uniform ordered disjoint subsets with denominator (N)_t/prod s_i!.
Using prod s_i! <= (N/r)^t and (N)_t >= N^t exp(-N) bounds their expected
number per size list by (4e)^N. There are <=2^N lists, and each successful
event produces >=r! orders. This proves the displayed tail bound.
Its log divided by N log N tends to -1/500, so it is smaller than b.
There is therefore a second image in the b-support giving fewer than
2r components with the chosen weak-law image.

Every third image from the a-support must close some eligible cut of
that pair. Indeed either a component of the triple or its complement
is eligible, or components of size <N/10 can be pooled until reaching
N/10. There are at most 2^(2r) unions of components of the chosen pair.
Retain all third images closing a most frequent eligible cut. This costs
a factor of at most 2^(2r) in the uniform mass of the retained slice.

Start with one atom and the whole a-support. Perform this step
L=floor(log_2(N)/5) times. At every round choose the weak-law image by
step 1 for the atoms cut out by all earlier retained cuts, then choose
the second image from the b-support as above. The cuts selected at this
round are closed by the new weak-law image, regardless of earlier rounds.
The number of atoms never exceeds 2^L<=N^(1/5). Their final entropy
H_final is at least 0.02 L log(2) by the chain rule.

3. Counting the final slice. For Q final nonempty atoms with proportions
p_i, a uniform image refines their partition with probability at most
(N+1)^Q exp(-N H_final/2). To see this, upper bound the number of ways to
assign original components to the named atoms by exp(N H_final/2): in
the generating polynomial product_components (sum_i z_i^size), evaluate
at z_i=sqrt(p_i). Each factor is <=1 since size>=2. Divide by the number
of named partitions of the prescribed sizes, which is at least
exp(N H_final)/(N+1)^Q by successive binomial mode bounds.

It follows that
  log a <= 2r L log(2) + N^(1/5) log(N+1) - 0.01 N L log(2)
        <= (-0.0012+o(1)) N log N.
This contradicts a >= N^(-N/1000). Together with independence and finite
support this proves the theorem. The density assumption on the two other
draws is additional to Helfgott's hypotheses. Many sparse laws are outside it.
"""

from fractions import Fraction
from itertools import permutations
from math import factorial


def check_second_moments(colors):
    n = len(colors)
    pairs = n // 2
    ratio = Fraction(n*(n-1), (n-2)*(n-3))
    first, second = {}, {}
    for perm in permutations(range(n)):
        counts = {}
        for j in range(pairs):
            ij = (colors[perm[2*j]], colors[perm[2*j+1]])
            counts[ij] = counts.get(ij, 0) + 1
        for ij, x in counts.items():
            first[ij] = first.get(ij, 0) + x
            second[ij] = second.get(ij, 0) + x*(x-1)
    for ij, total in first.items():
        mean = Fraction(total, factorial(n))
        assert Fraction(second[ij], factorial(n)) <= ratio*mean**2


if __name__ == "__main__":
    for colors in [(0,1,1,1), (0,0,1,1,2,2), (0,0,0,1,2,3,4), (0,0,0,0,1,2,3,4)]:
        check_second_moments(colors)
    assert 2*Fraction(9,100)*Fraction(91,100)-Fraction(9,100) > Fraction(3,100)
    assert (Fraction(1,100)-2*Fraction(1,500))/5 == Fraction(12,10000)
    print("All table moment checks and crossing and exponent constants passed.")
