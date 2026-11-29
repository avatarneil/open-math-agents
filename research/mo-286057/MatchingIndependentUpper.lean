import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# An upper bound for unions of independent random graph images

Part (b) asks for the least number of independent images whose union has a
component larger than 90% of the vertices with positive probability.
The argument below gives `O_ε(log log N)` copies for every
graph on `N ≥ 2` vertices without isolated vertices. The laws may differ
between copies. Each law must satisfy the stated relative error bound on
ordered tuples of four distinct vertices, with a common `0 ≤ ε < 1`.
The author states an upper bound of this order. [MathOverflow 286057](https://mathoverflow.net/questions/286057)

This module comment contains the graph and probability proof. The two
arithmetic lemmas after it verify the bad-mass contraction and the scale
recurrence in Lean.

## A partial matching inside the components

Put `a = 1 − ε > 0`. In each component of the original graph `Γ`, pair
all but at most one of its vertices arbitrarily. The resulting partial
matching `M` has `m ≥ N/3` edges because `⌊r/2⌋ ≥ r/3` for `r ≥ 2`.
The endpoints of each pair are connected in `Γ`, so for each image
`πΓ` we can use the edges of `Q = πM` to infer connectivity.

Marginalization gives the same relative error for ordered two-tuples.
For any specified target edge, its probability of lying in `Q` lies
within a factor `1 ± ε` of
`t = 2m/[N(N−1)]`. For two prescribed disjoint target edges, their
joint inclusion probability is within the same factors of
`(2m)(2m−2)/[N(N−1)(N−2)(N−3)]`. To see this, order the target edges
and their endpoints. Inclusion is the disjoint union over ordered,
oriented choices of the corresponding distinct edges of `M`.
The permutations mapping the chosen endpoints to the prescribed
endpoints have the claimed two- or four-tuple marginal bound.
On two or three vertices a graph without isolated vertices is connected
already, so the remainder of the argument assumes `N ≥ 4`.

## A logarithmic bound from ordered two-tuples

Start with the edgeless graph on all `N` vertices. Given the graph
formed by the images already drawn, write its component sizes as
`r₁,…,r_h`. Fix a representative `v_i` in each component. The
probability that the new `Q` sends `v_i` to another component is at
least `a t (N − r_i)`, since its possible partners are disjoint events.
In the quotient graph on these `h` components, call a vertex active if
some edge of `Q` joins it to another vertex. The expected number of
active vertices is at least `a t N(h − 1)`. Each connected component
with `j ≥ 2` quotient vertices reduces the count by `j − 1 ≥ j/2`.
Adding the new copy of `Γ` has at least this effect. Thus

```text
E[h_next − 1 | past] ≤ (1 − a/3)(h − 1).
```

Any number `ℓ` with `(N − 1)(1 − a/3)^ℓ < 1` gives positive
probability of connectivity, since the component count is integer.
This also handles the finitely many small sizes for fixed `a`.

## A second-moment estimate

Fix disjoint vertex sets `C,B` and let `X` count edges of `Q` between
them. Its mean under a uniform permutation is `μ = t |C||B|`.
For `N ≥ 20` and `μ ≥ 1` the first- and second-moment bounds yield

```text
a μ ≤ E X ≤ 2 μ,
E[X(X − 1)] ≤ (1 + ε) [N(N − 1)/((N − 2)(N − 3))] μ² ≤ 4 μ²,
E X² ≤ 6 μ².
```

Pairs of edges meeting at an endpoint cannot both lie in `Q`.
For disjoint edges, the ratio of their uniform joint probability to
`t²` has the additional factor `(2m−2)/(2m) ≤ 1`.
With `E[X 1_{X ≥ aμ/2}] ≥ aμ/2`, Cauchy–Schwarz now gives

```text
P[X ≥ a μ/2] ≥ a²/24.
```

## Growth at one scale

Use the following parameters, where logarithms without a subscript are
natural.

```text
s₀ = ⌈100/a⌉,               s* = ⌊a² √N/200⌋,
c  = a⁵/4,000,000,           p  = a²/48,
T₀ = ⌈200 s₀/a⌉,            T  = ⌈log(1000/a)/p⌉,
N₀ = ⌈max(20, 4s₀, [400(s₀+1)/a²]², 2/c²)⌉.
```

Assume `N ≥ N₀`. For an integer scale `s₀ ≤ s ≤ s*`, call a
vertex good if its current component has at least `s` vertices,
and assume at least `0.98N` vertices are good. Divide each good
component into cells with sizes between `s` and `2s − 1`. This is
possible by taking ordinary groups of size `s` and adding any
leftover to the last. Vertices of a cell are already connected in
the current union.

Fix a good cell `C`, and take `B` to be the union of all other good
cells. Then `|B| ≥ 0.9N`, and `μ = t|C||B| ≥ s/3 ≥ 1`.
By the preceding estimate, `P[X ≥ a s/6] ≥ a²/24`.

Let `Y` count unordered pairs of edges of `Q` from `C` to `B`
that hit the same good cell. There are at most
`|C|² ∑_D |D|² ≤ 8s³N` possible ordered pairs, where the sum
runs over the good cells in `B`. The probability for each disjoint
pair is at most
`(1 + ε)/[(N−1)(N−3)] ≤ 4/N²`, using `2m ≤ N`.
Hence `E Y ≤ 32s³/N` and

```text
P[Y > a s/12] ≤ 384 s²/(a N) ≤ (384/40000) a³ ≤ a²/48.
```

At least `X − Y` different cells are hit, since a cell hit `j` times
contributes `j` to `X` and `j(j−1)/2 ≥ j−1` to `Y`.
With probability at least `p = a²/48`, both favorable inequalities
hold, giving at least `a s/12` hit cells and a resulting component
containing `C` of size at least `a s²/12`.

Now draw a block of `T` new independent copies. Keep the cells from
the start of the block fixed. Call a cell failed if it did not meet
the two favorable inequalities for any one copy. Each cell fails
with probability at most `(1 − p)^T ≤ a/1000`, since the tests
use independent copies and each law has the same moment bounds.
The expected total mass `F` in failed cells is at most `aN/1000`.

A previously bad vertex has its partner in a good cell in the
first copy with probability at least `a t · 0.98N > 0.65a`.
For each realization, the number of such vertices attached to
failed cells is at most `F`. The first copy uses a partial
matching, so distinct bad vertices counted this way have distinct
partners. Every other vertex attached to a good cell reaches a
component of size at least `⌊a s²/12⌋` if the cell succeeds in
any copy in the block. The previously good vertices missed by
this growth are also bounded by `F`. Thus if the old bad fraction
is `b ≤ 0.02`, the expected new bad fraction is at most
`2a/1000 + (1 − 0.65a)b < 0.02`. In particular, some outcome
of positive probability keeps at least 98% of the vertices above
the new threshold.

## Starting, iterating, and finishing

For startup, draw `T₀` copies. While the component of a vertex
`v` has size less than `s₀`, the next matching pairs `v` to a
vertex outside this component with probability at least `a/2`.
In this case its size grows by at least one. For the nonnegative
integer `D_i(v) = (s₀ − |component_i(v)|)_+`, the expected
one-step decrement conditional on the past is at least `a/2`
whenever the component is below `s₀`. Sizes are nondecreasing.
Summing the decrements shows that the probability of still being
below `s₀` at time `T₀` is at most `2s₀/(aT₀) ≤ 0.01`.
The expected bad fraction is at most 0.01, so we can select a
positive-probability startup outcome with bad fraction at most 0.02.

Now iterate `s ↦ min(s*, ⌊a s²/12⌋)`. For `s ≥ s₀`, the
uncapped value is at least `a s²/13`. Thus the quantity
`a s/13 > 1` at least squares at each uncapped step. The cap is
reached after at most
`j = ⌈log₂(log(a s*/13)/log(a s₀/13))⌉` growth blocks.
One further block at `s = s*` gives at least 98% of the vertices in
components of size at least `⌊a(s*)²/12⌋ ≥ cN`. The last
inequality uses `s* ≥ a² √N/400` and `N ≥ 2/c²`.

Fix one of these large components, called `S`. For each other
large component `C`, a new matching has `μ = t|S||C| ≥
c²N/2 ≥ 1` and so has an edge from `S` to `C` with
probability at least `a²/24`. In a final block of `T`
independent copies the probability of missing any fixed such
`C` is at most `a/1000`. The expected total mass directly
joined to `S`, including `S` itself, is at least
`(1 − a/1000)0.98N > 0.9N`. Therefore some outcome gives a
component larger than `0.9N`.

Each block can be chosen after fixing a positive-probability
outcome of the preceding blocks. Independence leaves every future
law unchanged under that conditioning. The expectation bounds
then give a favorable event of positive conditional probability,
and the finite product of these probabilities is positive. This
justifies making adaptive choices in the proof while drawing the
copies independently, including for nonidentical laws. The large
size case uses at most `T₀ + (j+2)T` copies, which is
`O_ε(log log N)`. The component-count argument covers `N < N₀`
with a bound depending only on `ε`.

## One copy per scale at small relative error

When `ε ≤ 10⁻⁶`, the coefficient of `log₂ log N` in this bound
can be one. For `N ≥ 10²⁰), use `s₀ = 10⁴`,
`s* = ⌊√N/1000⌋`, and one copy per scale. Startup uses the same
argument with `T₀ = ⌈200s₀/(1 − ε)⌉`.

For the same `X` and `μ`, the two-edge moment now gives
`E[X(X − 1)] ≤ (1 + ε)(1 + 8/N) μ²`. Combining it with the bounds
on `E X` gives

```text
E[(X − μ)²] ≤ 2μ + (4ε + 16/N) μ²,
P[X < s/6] ≤ 24/s + 16ε + 64/N.
```

Here the probability follows by applying Markov's inequality to
`(X − μ)²` at `μ²/4), using `μ ≥ s/3`. The same collision
estimate gives `P[Y > s/12] ≤ 384s²/N`. Summing these two
probabilities gives less than 0.003 for `s₀ ≤ s ≤ s*`.
Each good cell therefore reaches size at least `s²/12` except
with probability less than 0.003. A previously bad vertex reaches
a good cell with probability greater than 0.65. Charging bad
vertices attached to failed good cells to their distinct partners
as before gives expected bad fraction at most
`2(0.003) + 0.35(0.02) < 0.02`.

Iterate the capped threshold `min(s*, ⌊s²/12⌋)` and then take one
further step at `s = s*`. The resulting threshold is at least
`N/10⁸`. For the final step fix one large component `S` and
compare it with each other large component. Each crossing count
has `μ ≥ N/(2 · 10¹⁶) ≥ 5000` and hence
`P[X = 0] ≤ 2/μ + 4ε + 16/N < 0.001`. The expected mass
directly joined to `S` exceeds `0.999 · 0.98N > 0.9N` in one
copy. By the same squaring argument with `a = 1`, the number
of copies in this version is at most `log₂ log N + O(1)`.
The additive constant is uniform for `0 ≤ ε ≤ 10⁻⁶`.
-/

namespace MatchingIndependentUpper

/-- The two sources of missed vertices plus the retained bad mass stay
strictly within the 2% budget. -/
theorem bad_mass_contracts {a bad missed : ℝ}
    (ha : 0 < a) (ha_le : a ≤ 1) (hbad : bad ≤ 1 / 50)
    (hmissed : missed ≤ a / 1000) :
    2 * missed + (1 - (13 / 20) * a) * bad < 1 / 50 := by
  have hcoefficient : 0 ≤ 1 - (13 / 20) * a := by linarith
  have hretained := mul_le_mul_of_nonneg_left hbad hcoefficient
  linarith

/-- Rescaling makes the component-size recurrence a squaring bound. -/
theorem scale_squares {a size next : ℝ} (ha : 0 ≤ a)
    (hnext : a * size ^ 2 / 13 ≤ next) :
    (a * size / 13) ^ 2 ≤ a * next / 13 := by
  have hgrowth := mul_le_mul_of_nonneg_left hnext ha
  nlinarith

end MatchingIndependentUpper
