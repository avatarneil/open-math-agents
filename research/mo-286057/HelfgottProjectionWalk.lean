import Mathlib

/-!
# Projection and trace methods for MO 286057(b): an exact limitation

Research note. Its sources are `MatchingIndependentSupport` and `MatchingPartialTrace`, read
in full. The prose gives complete written proofs of Theorems 1–3 and Proposition 5.
Lean checks the combinatorial inequality `certificate_useless` behind Theorem 3, the ball
and switching counts of Theorem 2, and the scale arithmetic of Corollary 4.
The covering argument and the greedy construction are written proofs, not formalized.
The numerical check is `HelfgottProjectionWalk.py`.

**Answer to the question asked.** It is not settled whether a constant number of images
gives a component of more than `0.9N` vertices with positive probability. The known
bounds stay at `2 ≤ ℓ ≤ log_{⌊k/4⌋+1} ln N + C(k,ε)`. What is proved here: every *positive*
trace, projection or moment certificate fails. These certificates are nonnegative
combinations of closed-walk counts, or more generally of homomorphism counts, in
`P_H, B_1, …, B_t`. No such certificate can certify a component larger than
`24(s+t)^{3m}` after one step, under any law. Inside the scale-iteration framework this
forces `ℓ ≥ log_{4k}((ln N)/5) − O(1)`. So, within that framework, the
`Θ(log log N / log k)` behaviour of the existing argument is optimal up to the constant
in the base of the logarithm, and a constant `ℓ` cannot be reached. Signed certificates are
not settled by this. Proposition 5 shows that, for a single step, they are *exactly* as
strong as the nonexistence of an admissible "bad" law for the next image adapted to `H`.
So any further limitation of the general method is the same as a construction.

## Setting

`|V| = N` is even. `H` is a fixed graph whose components, the *cells*, all have exactly
`s` vertices, so `s ∣ N` and there are `h = N/s` cells. The next images `B_1, …, B_t` are
perfect matchings. Every fixed-point-free involution has the form `πM`, so every `t`-tuple
of perfect matchings is a possible outcome. For `s = 1` the graph `H` is empty: this is
the one-shot case, which uses all `t = ℓ` images at once.

*Incidence graph.* `Γ(B)` has a vertex node for each `x ∈ V` and a cell node for each
cell. A membership edge joins `x` to its cell, and an `i`-coloured edge joins `x` to
`B_i x`. Every vertex node has one membership edge and one edge of each colour. Every
cell node has `s` membership edges. Parallel edges of two colours count as a cycle of
length 2, and an edge inside a cell gives a 3-cycle. Components of `Γ(B)` correspond to
components of `H ∪ B_1 ∪ ⋯ ∪ B_t`.

*Projections.* Let `P_H` average over cells and `P_i = (I + B_i)/2`. The common fixed
vectors of `P_H, P_1, …, P_t` are the functions that are constant on components of
`H ∪ B`. Every trace of a word in `P_H, B_1, …, B_t` is `s^{-#P}` times the number of
homomorphisms of a typed cycle pattern into `Γ(B)`. The pattern alternates membership
pairs (`x – C – y`) and coloured edges. A product of traces counts homomorphisms of a
disjoint union. So the trace of any polynomial with *nonnegative* coefficients in
`P_H, P_1, …, P_t, B_1, …, B_t` is a nonnegative combination of homomorphism counts
`hom(F, B)`. Examples are `tr (P_H P_1 ⋯ P_t ⋯ P_1 P_H)^j`, its products, and power series
with nonnegative coefficients in it. Another is the quotient walk count
`W = tr A^{2L}` of `MatchingIndependentSupport`: its pattern is a `6L`-cycle with
`2L` coloured edges. The moments `(b_X)^j` are a third example.

*Order.* For a pattern `F`, let `m(F)` be the largest number of coloured edges in one
connected component of `F`. A **positive certificate of order `m`** is
`Φ = c₀ + Σ_F c_F hom(F, ·)` with `c_F ≥ 0` and `m(F) ≤ m`. Here `c₀ ∈ ℝ` is arbitrary.

**Independence versus repetition of a letter.** Expand `hom(F, B)` as a sum over maps of
the nodes. Each term is `∏_i 1[B_i ⊇ Pᵢ]`, where `Pᵢ` is the set of pairs prescribed by
the colour-`i` edges. Because the images are independent, `E_D` of a term factorises over
`i`. The `i`-th factor prescribes at most `eᵢ(F)` disjoint pairs. Here `eᵢ(F)` is the
number of colour-`i` edges, which is the number of times the letter `B_i` occurs,
repetitions included. The tuple hypothesis therefore gives
`E_D hom(F, ·) ≤ (1+ε)^t E_U hom(F, ·)` exactly when `eᵢ(F) ≤ k/2` for every `i`.
Repeating one letter uses up that image's budget of `k/2`. Different letters have
separate budgets, so the total `m ≤ tk/2` may grow with `t`. Theorems 1–3 depend only on
the total `m`. This is why combining independent images costs as much as it gains
(Corollary 4).

## Theorem 1 (the cover floor)

Let `B°` be a configuration such that `Γ(B°)` has girth greater than `3m`. Then
`hom(F, B) ≥ hom(F, B°)` for every configuration `B` and every `F` with `m(F) ≤ m`.

*Proof.* Both sides multiply over the components of `F`, so we may take `F` connected.
A component that is one cell node gives `h` on both sides. Otherwise root `F` at a
vertex node `f₀`. Write `hom(F, B) = Σ_x hom_{f₀ ↦ x}(F, Γ(B))`.

Every component of every `Γ(B)` has the same local rules: one membership edge and one
edge of each colour at a vertex node, and `s` membership edges at a cell node. So every
component has the same universal cover, a tree `T`, and `T` looks the same from each of
its vertex nodes. Let `κ_F` be the number of rooted homomorphisms from `(F, f₀)` into `T`.

Fix `x` and a lift `x̃`. Composing with the covering map `p` sends rooted homomorphisms
into `(T, x̃)` injectively to rooted homomorphisms into `(Γ(B), x)`. Injectivity follows
because `p` is bijective on the edges at each node and `F` is connected, so lifts are
unique. Hence `hom(F, B) ≥ N κ_F`.

Now take `B°`. Let `ψ` be a rooted homomorphism of `F` into `Γ(B°)`. Its image is a
connected subgraph with at most `m` coloured edges. A simple cycle in `Γ` contains a
coloured edge, because vertex nodes have only one membership edge. It also uses at most
two membership edges between consecutive coloured edges. So a cycle with `j` coloured
edges has length at most `3j ≤ 3m`. The girth assumption rules such a cycle out, so the
image is a tree. A tree subgraph lifts isomorphically to `T`, so `ψ` lifts. Hence
`hom(F, B°) = N κ_F`. ∎

## Theorem 2 (filler; Erdős–Sachs style)

Let `t ≥ 1`, `Δ = max(s, t+1)` and `g ≥ 1`. Suppose `rs` is even and `rs > 10Δ^g`. Then
there are `t` perfect matchings on `r` cells of size `s` whose incidence graph has girth
greater than `g`.

*Proof.* Start with no coloured edges: `Γ` is then a disjoint union of stars, with no
cycles. Treat the colours one at a time and keep the invariant `girth > g`. Balls in `Γ`
have at most `Σ_{i≤g} Δ^i ≤ 2Δ^g` nodes (`ball_bound`). While colour `i` has unmatched
vertices (there are an even number of them), do one of the following.

(A) Suppose two unmatched vertices `u, v` satisfy `d(u, v) ≥ g`. Add the edge `uv`. Every
new cycle passes through `uv` and so has length at least `1 + g`.

(B) Otherwise every unmatched vertex lies in `Ball(u, g−1)`, so there are at most `2Δ^g`
of them. Pick distinct unmatched `u, v`. At least `rs − 2Δ^g > 8Δ^g` vertices are
`i`-matched. At most `8Δ^g` of them either lie in `Ball(u, g) ∪ Ball(v, g)` or have their
partner there (`switching_room`). So there is an `i`-edge `xy` with `x, y` outside both
balls. Delete `xy` and add `ux` and `vy`. Check the new cycles:

* A cycle through `ux` only has length at least `1 + d(u, x) ≥ g + 2`; the same holds for
  `vy`.
* A cycle through both, of the form `u x ⇝ y v ⇝ u`, has length at least
  `2 + d_{Γ−xy}(x, y) + 1`. The old girth gives `d_{Γ−xy}(x, y) ≥ g`.
* A cycle through both, of the form `u x ⇝ v y ⇝ u`, has length at least `2 + 2(g+1)`.

Each move adds one coloured edge, so the process ends with perfect matchings. ∎

## Theorem 3 (positive certificates certify nothing beyond `S* = 24(s+t)^{3m}`)

Let `N ≥ S*` and `S ≥ S*`. Let `β_S(B)` be the fraction of vertices whose component in
`H ∪ B` has at most `S` vertices. Let `Φ` be a positive certificate of order `m` with
`Φ ≥ β_S` pointwise, or with `Φ ≥ 1[H ∪ B has no component larger than S]` pointwise.
Then `Φ(B) ≥ 1` for every `B`, and hence `E_D Φ ≥ 1` for every law `D`, admissible or not.

*Proof.* Take `g = 3m` and `Δ ≤ s+t`. Let `r₀` be the least number with `r₀ s > 10Δ^g`
and `r₀ s` even; then `r₀ s ≤ 10Δ^g + 2s`. Split the `h` cells into groups of between `r₀`
and `2r₀` cells. When `s` is odd the groups should have an even number of cells, which is
possible because `h` is then even. Fill each group by Theorem 2. The resulting `B°` has
girth greater than `3m`. Each of its components lies in one group, so it has at most
`2r₀ s ≤ 24Δ^g ≤ S` vertices. Hence `β_S(B°) = 1`. By Theorem 1 and nonnegativity,
`Φ(B) ≥ Φ(B°) ≥ 1` (`certificate_useless`; `certificate_useless_mean` is the expectation
form). ∎

So for every fixed `s, t, m`, the certified scale is bounded independently of `N`. This
holds even for exactly uniform laws. For those laws `H ∪ B` is in fact connected with high
probability once `s ≥ 3`, by the standard connectivity of random regular multigraphs. That
fact is not used here; it only shows that the gap lies in the method. The existing
certificate `W` is positive: on such an `H` there are no bad vertices, so
`b_X = g₂ = 0`. It certifies `s ↦ s^{L+1}/K`, which is consistent with
`S* = s^{O(k)}`.

## Corollary 4 (scale iteration: `ℓ ≥ log_{4k}((ln S + 5)/5)`)

*Framework.* The state is a scale `s_j`, and the inductive information is "mass
`≥ 1 − β` in components of size `≥ s_j`". Step `j` uses `t_j ≥ 1` fresh images and a
positive certificate of order `m_j ≤ t_j k/2`. It must be valid for every `H` consistent
with the state. In particular it must be valid for `H` with all components of size exactly
`s_j`. We assume `s_j ∣ N`. This divisibility assumption is what our equal-cell theorem
needs; unequal cells would change the tree `T`, and that case is not treated here.

By Theorem 3, with `S = s_{j+1} − 1`, any certified next scale satisfies
`s_{j+1} ≤ 24(s_j + t_j)^{3m_j}`. Then `scale_step` gives
`ln s_{j+1} + 5 ≤ (4k)^{t_j} (ln s_j + 5)`. Starting from `s₀ = 1` and using
`chain_bound`, certifying scale `S` with `ℓ = Σ t_j` images requires
`(ln S + 5)/5 ≤ (4k)^ℓ` (`images_lower_bound`).

For `S ≈ 0.9N` this gives `ℓ ≥ log_{4k} ln N − O(1)`. The upper bound is
`log_{⌊k/4⌋+1} ln N + C`. For `k = 100` the two coefficients of `ln ln N` differ by the
factor `ln 400 / ln 26 ≈ 1.84`. Using `t` images jointly does not help, because
`log(4k)^t = t log 4k`.

## Proposition 5 (signed certificates are exactly the construction problem)

Fix `H` and consider one image. The tuple hypothesis is equivalent to the following
condition on the law `Q` of `B = πM`. For each exact pattern event `E_p`, meaning that `B`
restricted to a tuple `z` with `|z| ≤ k` equals `p`, we require
`Q(E_p) ∈ [(1−ε)u_p, (1+ε)u_p]`.

*Equivalence.* Lift `Q` by `π = στ`, where `σ M σ⁻¹ = B` and `τ` is uniform in the
centraliser of `M`. The centraliser acts transitively on tuples with a given `M`-pattern.
So `P(πu = z) = c(u) Q(E_{p(u), z})`, where `c(u)` does not depend on `Q`, and the same
identity holds for the uniform law.

A signed certificate of degree `≤ k/2` is `Φ = c₀ + Σ_p c_p 1_{E_p} ≥ 1_bad`. Its law-free
bound is `c₀ + Σ_p max((1−ε)c_p u_p, (1+ε)c_p u_p)`. This is a finite linear program. It
is feasible: `Φ ≡ 1` on the primal side and the uniform law on the dual side. Strong
duality gives

`inf_Φ bound(Φ) = sup { Q(bad) : Q admissible for the next image }`.

So the full signed method certifies `P(good) > 0` in one step if and only if no admissible
law for the next image, *adapted to `H`*, makes `H ∪ B` bad almost surely. Positive
certificates fail unconditionally (Theorem 3). A failure of signed ones would be
equivalent to such a relative construction, which is open here.

For `t` images taken jointly, the dual feasible set consists of joint laws whose mixed
moments, of degree at most `k/2` per colour, lie in the product box. These laws need not
be products, so the joint signed method is at most as strong as the nonexistence of a
"pseudo-independent" bad law. Spectral entropies and signed (for example Chebyshev)
filters of `T` fall under this proposition. Filters with nonnegative coefficients fall
under Theorem 3.
-/

namespace HelfgottProjectionWalk

open scoped BigOperators

/-- A nonnegative combination is minimised wherever every count is minimised. -/
theorem positive_certificate_floor {ι : Type*} (I : Finset ι) (c h h₀ : ι → ℝ) (c₀ : ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hh : ∀ i ∈ I, h₀ i ≤ h i) :
    c₀ + ∑ i ∈ I, c i * h₀ i ≤ c₀ + ∑ i ∈ I, c i * h i := by
  have := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (hc i hi)
  linarith

/-- Theorem 3, combinatorial core: a positive certificate that dominates a badness
function equal to `1` at the filler is at least `1` everywhere. -/
theorem certificate_useless {Ω ι : Type*} (I : Finset ι) (c : ι → ℝ) (c₀ : ℝ)
    (hom : ι → Ω → ℝ) (bad : Ω → ℝ) (filler : Ω)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hfloor : ∀ i ∈ I, ∀ ω, hom i filler ≤ hom i ω)
    (hcert : ∀ ω, bad ω ≤ c₀ + ∑ i ∈ I, c i * hom i ω) (hbad : bad filler = 1) (ω : Ω) :
    1 ≤ c₀ + ∑ i ∈ I, c i * hom i ω := by
  have h1 := hcert filler
  have h2 := positive_certificate_floor I c (fun i => hom i ω) (fun i => hom i filler) c₀ hc
    (fun i hi => hfloor i hi ω)
  rw [hbad] at h1
  exact h1.trans h2

/-- The expectation of such a certificate under any probability law is at least `1`. -/
theorem certificate_useless_mean {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (c : ι → ℝ)
    (c₀ : ℝ) (hom : ι → Ω → ℝ) (bad : Ω → ℝ) (filler : Ω)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hfloor : ∀ i ∈ I, ∀ ω, hom i filler ≤ hom i ω)
    (hcert : ∀ ω, bad ω ≤ c₀ + ∑ i ∈ I, c i * hom i ω) (hbad : bad filler = 1)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    1 ≤ ∑ ω, w ω * (c₀ + ∑ i ∈ I, c i * hom i ω) := by
  calc (1 : ℝ) = ∑ ω, w ω * 1 := by simp [hw1]
    _ ≤ ∑ ω, w ω * (c₀ + ∑ i ∈ I, c i * hom i ω) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (certificate_useless I c c₀ hom bad filler hc hfloor hcert hbad ω) (hw ω)

/-- Ball sizes in a graph of maximum degree `Δ ≥ 2`. -/
theorem ball_bound (Δ g : ℕ) (hΔ : 2 ≤ Δ) :
    ∑ i ∈ Finset.range (g + 1), Δ ^ i ≤ 2 * Δ ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ]
    have : 2 * Δ ^ g ≤ Δ ^ (g + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ hΔ |>.trans_eq' (by ring)
    calc _ ≤ 2 * Δ ^ g + Δ ^ (g + 1) := Nat.add_le_add_right ih _
      _ ≤ Δ ^ (g + 1) + Δ ^ (g + 1) := Nat.add_le_add_right this _
      _ = 2 * Δ ^ (g + 1) := by ring

/-- Room for the switching move: if at most `2D` vertices are unmatched and at most `8D`
matched vertices are excluded, a usable matched vertex remains once `n > 10D`. -/
theorem switching_room (n D unmatched excluded : ℕ) (hn : 10 * D < n)
    (hu : unmatched ≤ 2 * D) (he : excluded ≤ 8 * D) : excluded < n - unmatched := by
  omega

/-- `9/5 + 3t/2 + 3t²/8 ≤ 4^t` for `t ≥ 1`. -/
theorem poly_le_four_pow (t : ℕ) (ht : 1 ≤ t) :
    (9 / 5 + 3 / 2 * (t : ℝ) + 3 / 8 * (t : ℝ) ^ 2) ≤ 4 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : (4 : ℝ) ^ (n + 1) = 4 ^ n * 4 := pow_succ _ _
    push_cast
    rw [h4]
    nlinarith

theorem log_24_le_four : Real.log 24 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.add_one_le_exp (1 / 2 : ℝ)
  have h8 : Real.exp 4 = Real.exp (1 / 2) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  have : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith
  calc (24 : ℝ) ≤ (3 / 2) ^ 8 := by norm_num
    _ ≤ Real.exp (1 / 2) ^ 8 := pow_le_pow_left₀ (by norm_num) this 8

/-- Corollary 4, one step: `s' ≤ 24 (s+t)^{3m}` with `m ≤ tk/2` gives
`ln s' + 5 ≤ (4k)^t (ln s + 5)`. -/
theorem scale_step {k s s' : ℝ} {t m : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hs' : 0 < s') (hm : (m : ℝ) ≤ t * k / 2) (hstep : s' ≤ 24 * (s + t) ^ (3 * m)) :
    Real.log s' + 5 ≤ (4 * k) ^ t * (Real.log s + 5) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hst : 0 < s + t := by linarith
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs
  -- `ln s' ≤ ln 24 + 3m ln (s+t)`
  have h1 : Real.log s' ≤ Real.log 24 + (3 * m : ℕ) * Real.log (s + t) := by
    have := Real.log_le_log hs' hstep
    rwa [Real.log_mul (by norm_num) (pow_pos hst _).ne', Real.log_pow] at this
  -- `ln (s+t) ≤ ln s + t`
  have h2 : Real.log (s + t) ≤ Real.log s + t := by
    have hle : s + t ≤ s * (1 + t) := by nlinarith
    have := Real.log_le_log hst hle
    rw [Real.log_mul (by linarith) (by linarith)] at this
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith)
    linarith
  have hlst : 0 ≤ Real.log (s + t) := Real.log_nonneg (by linarith)
  have h3 : Real.log s' ≤ 4 + 3 / 2 * t * k * (Real.log s + t) := by
    have e1 : ((3 * m : ℕ) : ℝ) * Real.log (s + t) ≤ 3 * (t * k / 2) * Real.log (s + t) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hlst
    have e2 : 3 * (t * k / 2) * Real.log (s + t) ≤ 3 * (t * k / 2) * (Real.log s + t) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have := log_24_le_four
    nlinarith
  -- `(4k)^t ≥ 4^t k ≥ k (9/5 + 3t/2 + 3t²/8)`
  have h4 : k * (9 / 5 + 3 / 2 * (t : ℝ) + 3 / 8 * (t : ℝ) ^ 2) ≤ (4 * k) ^ t := by
    rw [mul_pow]
    have hkt : k ≤ k ^ t := le_self_pow₀ hk (by omega)
    have hp := poly_le_four_pow t ht
    have hp0 : 0 ≤ (9 / 5 + 3 / 2 * (t : ℝ) + 3 / 8 * (t : ℝ) ^ 2) := by positivity
    calc k * (9 / 5 + 3 / 2 * (t : ℝ) + 3 / 8 * (t : ℝ) ^ 2)
        ≤ k ^ t * 4 ^ t := mul_le_mul hkt hp hp0 (by positivity)
      _ = 4 ^ t * k ^ t := by ring
  have h5 : k * (9 / 5 + 3 / 2 * (t : ℝ) + 3 / 8 * (t : ℝ) ^ 2) * (Real.log s + 5) ≤
      (4 * k) ^ t * (Real.log s + 5) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hk0 : (0 : ℝ) ≤ k := by linarith
  nlinarith [mul_nonneg (mul_nonneg hk0 ht0) hls, mul_nonneg hk0 hls,
    mul_nonneg (mul_nonneg hk0 (mul_nonneg ht0 ht0)) hls, mul_nonneg hk0 ht0,
    mul_nonneg hk0 (mul_nonneg ht0 ht0)]

/-- Iterating the step bound. -/
theorem chain_bound (k : ℝ) (hk : 0 ≤ k) (t : ℕ → ℕ) (y : ℕ → ℝ) (J : ℕ)
    (hstep : ∀ j < J, y (j + 1) ≤ (4 * k) ^ t j * y j) :
    y J ≤ (4 * k) ^ (∑ j ∈ Finset.range J, t j) * y 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ih' := ih fun j hj => hstep j (by omega)
    rw [Finset.sum_range_succ, pow_add]
    calc y (J + 1) ≤ (4 * k) ^ t J * y J := hstep J (by omega)
      _ ≤ (4 * k) ^ t J * ((4 * k) ^ (∑ j ∈ Finset.range J, t j) * y 0) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
      _ = _ := by ring

/-- Certifying scale `S` from `s₀ = 1` with `ℓ` images forces `(ln S + 5)/5 ≤ (4k)^ℓ`. -/
theorem images_lower_bound (k : ℝ) (hk : 0 ≤ k) (t : ℕ → ℕ) (s : ℕ → ℝ) (J : ℕ)
    (hs0 : s 0 = 1)
    (hstep : ∀ j < J, Real.log (s (j + 1)) + 5 ≤ (4 * k) ^ t j * (Real.log (s j) + 5)) :
    (Real.log (s J) + 5) / 5 ≤ (4 * k) ^ (∑ j ∈ Finset.range J, t j) := by
  have := chain_bound k hk t (fun j => Real.log (s j) + 5) J hstep
  simp only [hs0, Real.log_one, zero_add] at this
  linarith

end HelfgottProjectionWalk
