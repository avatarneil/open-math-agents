import MatchingApproximateCopies

/-!
# The trace growth bound for arbitrary graphs without isolated vertices

Let `Γ` have `N ≥ 2` vertices and no isolated vertices. Let the permutations
`π₁, π₂, …` be independent, possibly with different laws, and assume every
prescribed mapping between ordered `t`-tuples of distinct vertices has
probability between `(1−ε)/(N)_t` and `(1+ε)/(N)_t`, for `t ≤ 100` and
`0 ≤ ε ≤ 1/256`. If only the 100-tuple hypothesis is given and `N ≥ 100`,
summing over extensions gives the lower tuple hypotheses. For `N < 100` we
use the hypothesis at available tuple sizes. Then the number of images of `Γ`
needed for a component of size strictly greater than `0.9N` with positive
probability is at most `log₂₆(ln N) + C` for an absolute constant `C`.

This comment gives the proof, including the partial-matching calculation.
The Lean theorems below check transfer of relative bounds to a partial-matching
pattern, transfer to disjoint certificates of varying sizes, and the loss
and contraction constants. The uniform matching exposure, trace estimate
and graph iteration are written arguments.

## A partial matching

In each component of `Γ`, pair all but at most one vertex arbitrarily. The
result is a partial matching `M` with `m ≥ N/3` edges since
`floor(n/2) ≥ n/3` for a component of size `n ≥ 2`. Any paired vertices are
connected in `Γ`. Consequently a connection obtained with edges of
`B = πM` also holds in the corresponding union of graph images. We regard
unmatched vertices as fixed points of the partial matching's partner map.

Under a uniform permutation, `B` is uniform over all partial matchings with
`m` edges. For any `e` prescribed disjoint pairs, its inclusion probability
is zero if `e > m`. Otherwise it is

```text
∏_{i=0}^{e−1} (2m−2i)/[(N−2i)(N−2i−1)]
    ≤ ∏_{i=0}^{e−1} 1/(N−2i−1).
```

Indeed each ordered, oriented choice of `e` source edges gives a disjoint
prescribed `2e`-tuple event, of uniform probability `1/(N)_{2e}`. Under the
actual law, the probability remains within the factor `1±ε` of the uniform
one whenever `2e ≤ 100`. In particular a single prescribed edge has
probability at least `a·2m/[N(N−1)]`, where `a = 1−ε`.

## Loss in a previously good cell

Fix the past union `H` and an integer scale `s`. Its good vertices `G` are
those in components of size at least `s`. Suppose `|V∖G| = βN` with
`β ≤ 1/64`. Partition each good component into cells of sizes in
`[s, 2s)` by grouping `s` vertices and adding any remainder to the last
cell. For a cell `X`, its losses `b_X` are vertices unmatched in `B` or
having a `B)-partner outside `G`. Call the cell leaky if
`b_X > 3|X|/4`.

Take `j = 32`, and fix any `j` distinct designated vertices in `X`. Under
the uniform law expose each designated vertex in order. A successful
exposure removes the current vertex alone when unmatched, or removes it
with its bad partner. This leaves a uniform partial matching with the
appropriate number of edges on the remaining vertices. To see this, the
uniform completions of the already prescribed unmatched vertices and
edges correspond bijectively to the partial matchings of that size on
the remainder. No later designated vertex is exposed on this successful
branch, since designated vertices lie in `G` and chosen partners lie
outside it.

When `R` vertices remain, let `u` be the remaining number unmatched and
`b` the number outside `G`. The next designated vertex is unmatched
with probability `u/R`. Conditional on being matched its partner is
uniform among the other `R−1` vertices, by symmetry. Thus the conditional
probability of a loss is at most `(u+b)/(R−1)`. Along these branches,
`u ≤ N/3`, `b ≤ βN` and `R−1 ≥ N−2j−1`. Multiplying the bounds after
conditioning on each successful history gives the uniform upper bound

```text
((1/3+β)/(1−(2j+1)/N))^j.
```

To transfer the all-loss event to the actual law, partition it by the set
of unmatched designated vertices and by the distinct, prescribed bad
partners of the other designated vertices. In each part the event tests
the inverse images of the ordered tuple consisting of all the designated
vertices followed by those bad partners in designated-vertex order.
The inverse images must be unmatched or paired in `M` exactly as prescribed.
There are at most `2j = 64` entries, all distinct. Each part is itself a
disjoint union over the permitted inverse-image tuples. The relative
upper bound therefore applies with a single factor `1+ε` to the whole
all-loss event. This is the transfer captured by
`mean_realizes_bounds` and `disjoint_pattern_bounds`.

Now suppose `n = |X| ≥ s ≥ 16j`. The expectation of `(b_X)_j` is at
most `(n)_j` times the preceding all-loss probability. On a leaky cell,
every factor of `(b_X)_j` is at least `11n/16`, since the
smallest is greater than `3n/4 − (j−1)`. By Markov and `(n)_j ≤ n^j`,

```text
P(X leaky) ≤ (1+ε) [(16/11)(1/3+β)/(1−65/N)]^32
           ≤ (1+ε)(9/16)^32      (N ≥ 1024).
```

## Trace bound and the next scale

Set `L = 25`. Write `A_{XY}` for the number of matched vertices of cell
`X` with partner in cell `Y`. This defines a symmetric nonnegative
matrix whose row sum at `X` is `|X|−b_X`. An edge within one cell
contributes twice to its diagonal entry. The connected blocks of the
cell matrix lie within components of the union of `H` and the next
image of `Γ`. Call a block sound if its average row sum is at least
`s/16`. A block with `h` cells and fewer than `h/2` leaky cells
has at least `h/2` row sums at least `s/4`, hence is sound.
Thus unsound blocks have mass at most `4s` times their number of leaky
cells. There are at most `N/s` cells. The unsound mass `g₂` satisfies
`E g₂ ≤ 4N(1+ε)(9/16)^32`.

The largest eigenvalue of each sound block is at least its
average row sum, by the all-ones Rayleigh quotient. All eigenvalues of
`A` are real, so `W = tr A^{2L}` bounds the number of sound blocks
times `(s/16)^{2L}`. To bound `E W`, expand each factor into the
oriented matched pairs it counts. A possible term uses `e ≤ 2L`
distinct edges that are pairwise disjoint as vertex pairs. Their
probability is at most `(1+ε)(2/N)^e` by the prescribed-edge bound,
since `N ≥ 1024 ≥ 8L`.

Encode a term by the edge index (in order of first appearance) and
orientation at each step, of which there are at most `(4L)^{2L}`
choices. For this pattern, identify endpoint slots required to be in
the same cell by the consecutive steps, including the final return.
On the resulting `v` classes, the `e` edge slots form a connected
multigraph and the closed walk uses every edge. There are at most
`(N/s)^v (2s)^{2e}` endpoint assignments, by choosing a cell per
class and then vertices for endpoint slots. This may include extra
assignments, which only increases the bound. Their contribution
before the factor `1+ε` is at most

```text
8^e N^{v−e} s^{2e−v}.
```

If the multigraph is a tree, then `v=e+1` and a closed walk uses each
edge at least twice, so `e≤L` and the contribution is at most
`8^L N s^{L−1}`. Otherwise `v≤e` and `s≤N` bounds the contribution
by `64^L s^{2L}`. Consequently

```text
E W ≤ (1+ε)(4L)^{2L}64^L(Ns^{L−1}+s^{2L}).
```

Put `K = 4(4L)^{2L}64^L 16^{2L}` and `η = 1/2000`. For an integer
`r≥1`, a block with fewer than `r` cells has mass below `2rs`. The
expected mass `g₁` of all small sound blocks is thus bounded by
`K r(Ns^{−L}+s)`. Set

```text
r = floor(min(η s^L/K, ηN/(Ks))),    s' = rs.
```

This gives `E g₁ ≤ 2ηN`. The scale iteration below ensures `r≥1`.
Every previously good vertex still in a component smaller than `s'`
belongs to a block of fewer than `r` cells. Any previously bad vertex
with a good partner that still fails at scale `s'` charges its partner
in such a block, injectively. For each previously bad vertex, the
event of a good partner is a disjoint union of the single-edge events,
so has probability at least `α(1−β)`, where `α = 2a/3).
If `β'` is the new bad fraction, then

```text
E β' ≤ β(1−α(1−β)) + 2(E g₁+E g₂)/N
     ≤ β(1−α(1−β)) + 4/2000 + 16(9/16)^32
     ≤ 1/64.
```

The last inequality is `bad_mass_contracts`. Hence some outcome
of positive probability keeps the bad fraction at most `1/64` at
the new scale.

## Startup, iteration and completion

Put `C₀=2K/η`, `c=1/C₀` and
`s₀=max(16j, ceil(exp(1) C₀^(1/L)))`. Assume first
`N ≥ max(1024, 4s₀, 2/c²)`. While a given vertex lies in a
component smaller than `s₀`, the next image pairs it out of that
component with probability at least `a/2` by the single-edge bound.
Its component then increases by at least one. For the nonnegative
deficit `(s₀−|component(v)|)_+`, sum its expected decrements over
`T₀=ceil(128s₀/a)` startup images. Because the deficit never
increases, the chance it is still positive at the end is at most
`2s₀/(aT₀) ≤ 1/64`. The same expected bound holds for the bad
fraction, so fix a startup outcome of positive probability meeting it.

If `s ≥ cN`, the iteration stops. Else both arguments of the floor
that defines `r` are at least 2. As long as `s^{L+1} ≤ N`, the
next scale is at least `s^{L+1}/C₀`. Thus
`u = ln s − ln C₀/L` grows by a factor at least `L+1` in each
such step. At `s₀` it is at least 1, and before every step of this
kind it is at most `ln N/(L+1)`. Accordingly there are at most
`ceil(log_{L+1}(ln N))` of these steps. If the process has yet to
stop, one saturated step (`s^{L+1}>N`) gives `s'≥cN` by the
second argument of the floor and the inequality `floor(x)≥x/2`
for `x≥2`.

Afterwards at least `63N/64` vertices are in components of size
at least `cN`. Fix one of them, `S`. For any other such component
`D`, the uniform expected number of edges of `B` between `S` and
`D` is `μ = 2m|S||D|/[N(N−1)] ≥ 1`. For the actual edge count
`Z` the two- and four-tuple bounds give `E Z≥a μ` and
`E Z²≤6μ²`. For the second claim the uniform two-edge probability
divided by the squared single-edge probability is at most
`N(N−1)/[(N−2)(N−3)] ≤ 2`, and overlapping pairs of edges
contribute zero to the factorial second moment. Cauchy–Schwarz on
`Z≥aμ/2` gives probability at least `a²/24` there. With
`ceil((24/a²) ln(100))` further independent images the probability
of missing any fixed such `D` is at most `1/100`. The expected
total mass connected to `S`, including `S`, is at least
`(99/100)(63/64)N > 0.9N`, so the desired event has positive
probability.

Every favorable choice is made after fixing a positive-probability
outcome of the preceding copies. Independence gives each next copy
its original law under this conditioning. Since the state space
is finite, one may fix a favorable outcome at each stage, and the
product of its conditional probabilities is positive.

For smaller `N), start with `h=N` singleton components. For current
component sizes `r_i`, choose one representative from each. The
expected number of components incident to an outgoing matching
edge is at least `a·2m/[N(N−1)] ∑_i(N−r_i)`. The component
count decreases by at least half that number in each outcome, so
`E[h_next−1 | past] ≤ (1−a/3)(h−1)`. A number of copies bounded
in terms of the absolute cutoff for `N` suffices to make the
expected difference less than 1, giving positive probability of
full connectivity. This completes the bound for all orders,
including odd orders. The asymptotic improvement concerns the
coefficient of `ln ln N`; the number of images in this proof grows
with `N`.
-/

namespace MatchingPartialTrace

open scoped BigOperators Classical
open MatchingConfigurationLaw (Marked)
open MatchingApproximateCopies (RelativeAt uniform inverse_tuple_mean_bounds)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A marked pattern specifies partners of some vertices of a tuple.
Unmatched vertices are encoded by fixed points, so a self-prescription
in the pattern means that the vertex is unmatched. -/
def realizes {t : ℕ} {ι : Type*} (p : V → V) (source target : ι → Fin t)
    (y : Marked V t) : Prop :=
  ∀ i, p (y.embedding (source i)) = y.embedding (target i)

omit [Fintype V] [DecidableEq V] in
private theorem realizes_relabel {t : ℕ} {ι : Type*} (p : V → V) (g : Equiv.Perm V)
    (source target : ι → Fin t) (y : Marked V t) :
    realizes (g ∘ p ∘ g.symm) source target y ↔ realizes p source target (g⁻¹ • y) := by
  unfold realizes
  apply forall_congr'
  intro i
  exact g.eq_symm_apply.symm

/-- The probability of a prescribed partial-matching pattern, including
both prescribed partners and unmatched vertices, inherits the tuple error. -/
theorem mean_realizes_bounds {t : ℕ} {ι : Type*} (p : V → V)
    (source target : ι → Fin t) (y : Marked V t)
    {ε : ℝ} {w : Equiv.Perm V → ℝ} (hw : RelativeAt t ε w) :
    let u := ∑ g : Equiv.Perm V,
      if realizes (g ∘ p ∘ g.symm) source target y then uniform V ℝ g else 0
    let e := ∑ g : Equiv.Perm V,
      if realizes (g ∘ p ∘ g.symm) source target y then w g else 0
    (1 - ε) * u ≤ e ∧ e ≤ (1 + ε) * u := by
  classical
  let F (x : Marked V t) : ℝ := if realizes p source target x then 1 else 0
  have hF (x : Marked V t) : 0 ≤ F x := by
    by_cases hx : realizes p source target x <;> simp [F, hx]
  simpa only [F, realizes_relabel, mul_ite, mul_one, mul_zero]
    using inverse_tuple_mean_bounds hw y F hF

/-- Disjoint marked certificates of different sizes share a single
multiplicative error bound, provided each fits the tuple budget. -/
theorem disjoint_pattern_bounds {ι α : Type*} [Fintype α] {k : ℕ}
    (p : V → V) (t : α → ℕ) (source target : ∀ a, ι → Fin (t a))
    (y : ∀ a, Marked V (t a)) (E : Equiv.Perm V → Prop)
    {ε : ℝ} {w : Equiv.Perm V → ℝ}
    (hw : MatchingApproximateCopies.RelativeUpTo k ε w) (ht : ∀ a, t a ≤ k)
    (hcertificate : ∀ g, E g ↔ ∃ a,
      realizes (g ∘ p ∘ g.symm) (source a) (target a) (y a))
    (hdisjoint : ∀ (g : Equiv.Perm V) a b, realizes (g ∘ p ∘ g.symm) (source a) (target a) (y a) →
      realizes (g ∘ p ∘ g.symm) (source b) (target b) (y b) → a = b) :
    let u := ∑ g : Equiv.Perm V, if E g then uniform V ℝ g else 0
    let e := ∑ g : Equiv.Perm V, if E g then w g else 0
    (1 - ε) * u ≤ e ∧ e ≤ (1 + ε) * u := by
  classical
  have split (v : Equiv.Perm V → ℝ) (g : Equiv.Perm V) :
      (if E g then v g else 0) =
        ∑ a, if realizes (g ∘ p ∘ g.symm) (source a) (target a) (y a) then v g else 0 := by
    by_cases hg : E g
    · obtain ⟨a, ha⟩ := (hcertificate g).1 hg
      rw [if_pos hg, Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ hba
        exact if_neg fun hb => hba (hdisjoint g b a hb ha)
      · simp
    · have hnone (a : α) : ¬ realizes (g ∘ p ∘ g.symm) (source a) (target a) (y a) :=
        fun ha => hg ((hcertificate g).2 ⟨a, ha⟩)
      simp [hg, hnone]
  have grouped (v : Equiv.Perm V → ℝ) :
      (∑ g, if E g then v g else 0) =
        ∑ a, ∑ g : Equiv.Perm V,
          if realizes (g ∘ p ∘ g.symm) (source a) (target a) (y a) then v g else 0 := by
    simp_rw [split]
    rw [Finset.sum_comm]
  dsimp only
  simp_rw [grouped, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    simpa only [Finset.mul_sum]
      using (mean_realizes_bounds p (source a) (target a) (y a) (hw (t a) (ht a))).1
  · apply Finset.sum_le_sum
    intro a _
    simpa only [Finset.mul_sum]
      using (mean_realizes_bounds p (source a) (target a) (y a) (hw (t a) (ht a))).2

/-- Constants in the partial-matching loss estimate, at the smallest
admitted order and largest admitted bad fraction. -/
theorem loss_rate {β q : ℝ} (hβ : β ≤ 1 / 64) (hq : q ≤ 65 / 1024) :
    (16 / 11) * (1 / 3 + β) / (1 - q) ≤ 9 / 16 := by
  apply (div_le_iff₀ (by linarith : 0 < 1 - q)).2
  linarith

/-- The retained old bad fraction, expected small sound mass, and expected
unsound mass together stay below the maintained threshold. -/
theorem bad_mass_contracts {ε β : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 64) :
    β * (1 - (2 / 3 * (1 - ε)) * (1 - β)) +
      4 / 2000 + 16 * (9 / 16 : ℝ) ^ 32 ≤ 1 / 64 := by
  let a : ℝ := 2 / 3 * (1 - ε)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have hfactor : 1 - a * (1 - β) ≤ 1 - a * (1 - 1 / 64) := by
    have hm := mul_le_mul_of_nonneg_left (show 1 - 1 / 64 ≤ 1 - β by linarith) ha
    linarith
  have hfactor₀ : 0 ≤ 1 - a * (1 - 1 / 64) := by linarith
  have hpart := (mul_le_mul_of_nonneg_left hfactor hβ).trans
    (mul_le_mul_of_nonneg_right hβ' hfactor₀)
  have hbudget : (4 / 2000 : ℝ) + 16 * (9 / 16 : ℝ) ^ 32 ≤ 63 * a / 4096 := by
    dsimp [a]
    norm_num
    linarith
  change β * (1 - a * (1 - β)) + 4 / 2000 + 16 * (9 / 16 : ℝ) ^ 32 ≤ 1 / 64
  linarith

end MatchingPartialTrace
