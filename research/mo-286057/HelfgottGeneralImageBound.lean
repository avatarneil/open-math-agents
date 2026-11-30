import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One image per scale for arbitrary graphs

For every graph Γ on N ≥ 2 vertices without isolated vertices, and every
sequence of independent permutations with possibly different laws, suppose each
law has relative error at most 1/16 on ordered tuples of distinct vertices of
length min(100,N). Then some outcome of positive probability has a component
strictly larger than 0.9N after at most log₍₂₆₎(ln N) + O(1) images. The additive
constant is absolute. The hypothesis implies the same bounds at all shorter
lengths by summing over extensions. Sparse supports are allowed.

The O(log log N) order is stated in MathOverflow 286057. The matching trace
argument in MatchingIndependentSupport gives base 26 for perfect matchings.
MatchingPartialTrace already obtains base 26 for arbitrary graphs using a
partial matching and states ε ≤ 1/256. Its displayed estimates also work at
1/16: its loss bound uses 1+ε ≤ 2 and the contraction needs only
(2/3)(15/16)(63/4096) > 4/2000 + 16(9/16)^32. The alternative below uses a
permutation on every label and an incidence graph count for overlapping arcs.
It yields the same base and does not determine the optimum or settle the
constant-image question. Lean checks propagation of an inverse assignment
along prescribed arcs and the indicated arithmetic steps.

## A representative permutation and tuple certificates

In each original component, partition the vertices into pairs and, if its
order is odd, one triple. Take τ to be the permutation cycling each group.
It has no fixed points. Every link in σ = πτπ⁻¹ joins vertices in the same
component of πΓ, so all connectivity deduced using σ holds in πΓ.

For prescribed directed arcs on q distinct labels, form the graph of arc
constraints by ignoring arc orientations. Write d for its number of connected
components. Specifying the π⁻¹ image of one label per component determines
the π⁻¹ images of its other labels by propagation along τ or τ⁻¹. Hence
there are at most N^d permitted ordered inverse tuples (and possibly zero).
These tuple events are disjoint and each has probability at most
(17/16)/(N)_q for q ≤ 100. For N ≥ 200, the arc event has probability at
most (17/16)2^q N^(d−q). This applies to repeated arcs, reciprocal arcs
and complete directed triangles. For a single specified arc x → y with
x ≠ y there are exactly N allowed inverse tuples, giving probability
at least a/(N−1), where a = 15/16.

## Trace bound at one scale

Fix the previous union H. For integer s let G consist of vertices in
components of H of size at least s. Assume the bad fraction β is at most
1/64. Partition each good component into cells of sizes in [s,2s), by
grouping s vertices at a time and adding any remainder to the last cell.
There are at most N/s cells. Write D_XY for the number of σ arcs from cell
X to cell Y and let A = (D+Dᵀ)/2. Each connected block of A is contained
in a component of H ∪ πΓ. Its row sum at X is |X|−b_X, where b_X is the
average of the outgoing and incoming counts from X to the bad set
(counting incoming arcs from the bad set). Call a block sound when its
average row sum is at least s/2. The all-ones Rayleigh quotient and
nonnegativity of even powers of all real eigenvalues give at most
W/(s/2)^50 sound blocks, where W = tr A^50.

Expand W over individual directed arcs, each traversed either along or
against its arrow and each with weight 1/2. A pattern specifies all
equalities among the 100 endpoint slots, as well as traversal orientations.
There are at most 100^100 · 2^50 such patterns (assign each slot the
index of its first occurrence), and the weights 2^(-50) cancel the
orientation factor in the resulting upper bound. Use only patterns
with distinct labels at each arc's two endpoints.

There are q distinct label slots in a pattern and d components of the
directed-arc constraints with orientations ignored. Impose the cell
equalities between the end of each step and the start of its successor,
including the last-to-first equality. Their closure partitions the q slots
into p classes. Construct a bipartite incidence multigraph with the d arc
components on one side and the p cell classes on the other side. Each
label slot supplies a separate edge from its arc component to its cell
class. Traversing a step of the trace gives two consecutive incidence
edges, via the step's arc component. The entire trace is thus a closed
incidence walk of length 100 that uses every edge, so the incidence
multigraph is connected. Distinct cell classes are allowed to have the
same actual cell when realizing the pattern.

There are at most (N/s)^p (2s)^q vertex assignments. With the probability
bound above, a pattern contributes at most its weight times
(17/16)4^q N^(p+d−q) s^(q−p). In the tree case q = p+d−1. At every arc
component visited by the walk, a traversal uses two distinct incidence
edges because the step's endpoint labels differ. Every tree edge used by
a closed walk is used at least twice (cross the cut in both directions),
so 2q ≤ 100. Every arc component contains at least two labels, so 2d ≤ q
and d ≤ 25. Equivalently every arc component takes at least two trace
steps. The variable part of the bound is N s^(d−1) ≤ N s^24.

Otherwise q ≥ p+d (parallel edges count towards this inequality), and
the variable part becomes s^d (s/N)^(q−p−d) ≤ s^50 since d ≤ 50 and
1 ≤ s ≤ N. These cases explicitly allow different steps to reuse labels
or arcs. In particular a triangle whose traversal yields a cycle in the
incidence graph is counted in the second case. The tree limit d = 25
can occur for a perfect matching: place 25 disjoint pairs across
successive cells in a path and walk out and back. This pattern uses
50 labels and 26 cell classes, so it gives the tree exponent 24 in
the count above. With
B = (17/16)100^100 · 4^100, we have

    E W ≤ B (N s^24 + s^50).

## Bad fraction at the next scale

A leaky cell has b_X ≥ s/4. In an unsound block the b_X average exceeds
s/2, so more than one eighth of its cells are leaky, using b_X < 2s.
Its mass is at most 16s times the number of its leaky cells. A leaky cell
has either at least s/4 outgoing bad endpoints or at least s/4 incoming
bad endpoints. For either count Y take its falling factorial of order
j = 16. An ordered choice of j vertices of X and j distinct bad vertices
uses 2j distinct labels. For the j ordered prescribed arcs the uniform
numerator is at most (N)_j (choose the distinct source preimages of the
arcs); thus the probability bound is (17/16)/(N−j)_j. For N ≥ 200 all
denominator factors are at least N/2, and

    E (Y)_j ≤ (17/16)(2s)^j(2β)^j.

If s ≥ 8j, then (Y)_j ≥ (s/8)^j on Y ≥ s/4. The probability of that event
is at most (17/16)(32β)^j ≤ (17/16)2^(-j). The same argument applies to
either orientation. For the mass g₂ of unsound blocks this yields
E g₂/N ≤ 34·2^(-16).

For integer r ≥ 1 let g₁ be the mass of sound blocks with fewer than r
cells. By the trace estimate and the spectrally certified block count,
with K = 2^51 B we have E g₁ ≤ K r (N/s^25 + s). Set η = 1/400 and take

    r = floor(min(η s^25/K, ηN/(Ks))),   s' = rs.

Whenever r ≥ 1 this gives E g₁ ≤ 2ηN. A previously good vertex still in
a component below s' lies in a block with fewer than r cells. Any old
bad vertex v whose outgoing σ-partner is good but still below s' can
be charged injectively to that partner, because σ is a permutation.
The probability of a good outgoing partner is at least a(1−β) by the
single-arc lower bound. The expected new bad fraction therefore satisfies

    E β' ≤ β(1−a(1−β)) + 4η + 68·2^(-16) < 1/64.

The strict inequality uses monotonicity of β(1−a(1−β)) on [0,1/64]
and the checked numerical inequality below. Select a positive-probability
outcome with bad fraction at most 1/64 at scale s'.

## Startup, iteration and finishing

Put C₀ = 2K/η, c = 1/C₀ and
s₀ = max(128, ceil(exp(1) C₀^(1/25))). First assume
N ≥ max(200, 2s₀, 1/c²). While the component of a vertex v has size
less than s₀, its outgoing σ-partner in the next image is outside the
component with probability at least a/2. In this event the component
gains at least one vertex. The expected decrement of its deficit
max(s₀−|component(v)|,0), conditional on past images, is therefore at
least a/2 times the indicator of positive deficit. Sum the decrements
over T₀ = ceil(128s₀/a) images. Monotonicity of component size shows
the chance of positive final deficit is at most 2s₀/(aT₀) ≤ 1/64.
Consequently one can fix a startup outcome with bad fraction at most 1/64.

Stop the scale iteration once s ≥ cN. For s < cN both arguments of
the floor defining r are at least 2, by s ≥ s₀ and the formula for c.
If s^26 ≤ N, then s' ≥ s^26/C₀, and u = ln s − ln C₀/25
grows by a factor at least 26. It starts at least 1 and before any
such step it is at most ln N/26. There are therefore at most
ceil(log₍₂₆₎(ln N)) such steps. If s^26 > N and s < cN,
the second argument of the floor gives s' ≥ cN in one step.

At least 63N/64 vertices now lie in components of size at least cN.
Fix one such component S. For any other such component U, let Z count
new σ arcs from S to U, and set μ = |S||U|/N ≥ c²N ≥ 1. The
single-arc bounds give aμ ≤ E Z ≤ 2μ (using N ≥ 200 for the upper
bound). Two distinct arcs with a shared endpoint cannot occur together,
since S and U are disjoint and σ is a permutation. For each pair
with four distinct labels the certificate bound is (17/16)·16/N².
Thus E Z² ≤ 2μ + 17μ² ≤ 19μ², giving P(Z>0) ≥ a²/19 by
Cauchy–Schwarz. Take ceil((19/a²) ln 100) further independent images.
For each U, its chance of a direct connection to S in their union is
at least 99/100, so the expected mass in S and the directly joined
components exceeds 0.9N.

Every bound conditional on earlier images uses independence only to retain
the original law of a fresh image. The selection at each stage can be
made by fixing entire earlier permutation outcomes of positive probability.
The finishing images are independent under that fixed past, and no
conditioning on any event of a fresh image is used to assert independence
of its arcs. This proves a positive probability under the actual product
law, regardless of its supports.

For N below the absolute cutoff, choose one representative from each
of the h current components of sizes t_i. The expected number of
representatives with an outgoing σ arc to another component is at least
a Σ_i(N−t_i)/(N−1) = aN(h−1)/(N−1). The quotient components
containing those old components each have size at least two.
Each merged group with f ≥ 2 old components lowers the component count
by f−1 ≥ f/2. Hence the expected excess over one contracts by at least
the factor 1−a/2 each image. With a bounded number of images it falls
below one, which yields positive probability of connectivity. For
N < 100 some nonvacuous tuple hypothesis is needed, as in the stated
min(100,N) convention.
-/

namespace HelfgottGeneralImageBound

theorem inverse_assignment_propagates {V U : Type*} (τ : Equiv.Perm U)
    (arc : V → V → Prop) (f g : V → U)
    (hf : ∀ x y, arc x y → f y = τ (f x))
    (hg : ∀ x y, arc x y → g y = τ (g x))
    {root y : V} (hroot : f root = g root)
    (hwalk : Relation.ReflTransGen (fun x z => arc x z ∨ arc z x) root y) :
    f y = g y := by
  induction hwalk with
  | refl => exact hroot
  | @tail x z _ hstep ih =>
    rcases hstep with h | h
    · rw [hf x z h, hg x z h, ih]
    · apply τ.injective
      rw [← hf z x h, ← hg z x h, ih]

theorem tree_component_bound (d q p : ℕ) (htree : q + 1 = p + d)
    (htreeWalk : 2 * q ≤ 100) (hdegree : 2 * d ≤ q) :
    d ≤ 25 ∧ p + d = q + 1 := by
  omega

theorem bad_mass_budget {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 64) :
    β * (1 - (15 / 16) * (1 - β)) + 4 / 400 + 68 / (2 : ℝ)^16 < 1 / 64 := by
  have hprod : 0 ≤ (1 / 64 - β) * (1 / 64 + β) :=
    mul_nonneg (sub_nonneg.mpr hβ) (by linarith)
  nlinarith

theorem previous_partial_matching_budget :
    (4 / 2000 : ℝ) + 16 * (9 / 16 : ℝ)^32 < (2 / 3) * (15 / 16) * (63 / 4096) := by
  norm_num

end HelfgottGeneralImageBound
