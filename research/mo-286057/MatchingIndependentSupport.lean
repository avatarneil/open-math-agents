import Mathlib

/-!
# One image per scale, with exponent `⌊k/4⌋ + 1`, for unions of independent images

Research note for MathOverflow 286057, part (b). The prose below is a complete written
proof. The Lean theorems at the end check its three arithmetic steps; the walk
counting and the linear algebra are **not** formalized.

## Hypotheses

* `N` is even and `M` is a perfect matching on `V`, with `|V| = N`. The general
  graph without isolated vertices is discussed in the last section.
* `π₁, π₂, …` are independent random permutations of `V`. Their laws may differ.
* There are fixed `0 ≤ ε < 1` and `k ≥ 8` such that every law satisfies, for all
  `t ≤ k` and all ordered `t`-tuples `u, z` of distinct vertices,
  `(1−ε)/(N)_t ≤ P(π u = z) ≤ (1+ε)/(N)_t`, where `(N)_t` is the falling factorial.
* Write `a = 1 − ε`, `L = ⌊k/4⌋` and `j = ⌈log₂(12800/a)⌉`. We also assume `2j ≤ k`.
  For `k = 100` this holds whenever `a ≥ 2⁻³⁶`.

The question asks for the least `ℓ` such that `π₁M ∪ ⋯ ∪ πℓM` has a component with
more than `0.9N` vertices with positive probability. This is the best-case question.

## Result

For `N ≥ N₀(k, ε)`, the number `ℓ` of images needed satisfies

```text
ℓ ≤ log_{L+1} ln N + C(k, ε).
```

For `N < N₀`, the component-count argument of `MatchingIndependentUpper` gives a bound
depending only on `ε` and `N₀`. The bound above uses one image per scale for every
`ε < 1`. `MatchingIndependentUpper` uses blocks of `T ≈ 48 ln(1000/a)/a²` images
and the exponent 2. When `ε ≤ 10⁻⁶` it uses one image and the coefficient
`1/ln 2`. Here the coefficient of `ln ln N` is `1/ln(⌊k/4⌋+1)`. For `k = 100` this
is `1/ln 26`, about 4.7 times smaller than `1/ln 2`. The bound is still of order
`log log N` for fixed `k`. The order is improved only when `k` grows with `N`.

## The one-image step

Let `H` be the current union. Call a vertex good if its `H`-component has at least
`s` vertices, and let `G` be the set of good vertices. Assume `|V∖G| = βN` with
`β ≤ β_t := 1/64`. Partition each good component into cells with sizes in `[s, 2s)`,
and let `n'` be the number of cells, so `n' ≤ N/s`. Draw `B = πM` from the next law.

**Quotient matrix.** For cells `X, Y`, put `A_{XY} = #{x ∈ X : B x ∈ Y}`. Since `B`
is an involution, `A` is a symmetric nonnegative matrix. A `B`-edge inside one cell
counts twice on the diagonal. The row sum of `X` is `deg X = |X| − b_X ≥ s − b_X`,
where `b_X = #{x ∈ X : B x ∉ G}`. Cells in one connected block of `A` lie in one
component of `H ∪ B`.

**Spectral lower bound.** `A` is block diagonal over the blocks `C`. All its
eigenvalues are real, so `W := tr A^{2L} ≥ Σ_C λ_max(A_C)^{2L}`. By the Rayleigh
quotient with the all-ones vector, `λ_max(A_C) ≥` the average of `deg X` over
`X ∈ C`. Call a block *sound* if this average is at least `s/2`. Then the number
of sound blocks is at most `W/(s/2)^{2L}`.

**Walk count.** `W` counts the tuples `x ∈ G^{2L}` such that `B xᵢ` lies in the
cell of `xᵢ₊₁`, with indices taken cyclically. Expand every condition as a sum over
`yᵢ` in that cell of `1[B xᵢ = yᵢ]`. A nonzero term asks `B` to contain a set
`P` of `e ≤ 2L` disjoint pairs. These pairs cover `2e ≤ 4L ≤ k` vertices. Summing
the tuple bound over the ordered and oriented choices of `M`-edges gives at most
`(1+ε)` times the uniform probability `1/((N−1)(N−3)⋯(N−2e+1)) ≤ (2/N)^e`,
provided `N ≥ 8L`.

Encode a term by three pieces of data. First, the edge index of each step, in order
of first appearance. Second, its orientation. These two give at most `(4L)^{2L}`
patterns. Third, the `2e` endpoints. Each relation "`yᵢ` and `xᵢ₊₁` lie in the same
cell" identifies endpoint slots. Let the classes have number `v` and form the class
multigraph `F`, whose edges are the pairs in `P`. The closed walk makes `F`
connected and traverses every edge. Choose a cell for each class and then every
endpoint in its cell. This gives at most `n'^v (2s)^{2e}` assignments, and the term
is at most

```text
(N/s)^v (2s)^{2e} (2/N)^e = 8^e N^{v−e} s^{2e−v}.
```

If `F` is a tree, then `v = e+1`. A closed walk on a tree uses each edge at least
twice, so `e ≤ L` and the term is at most `8^L N s^{L−1}`. Otherwise `v ≤ e`, and
the term is `8^e s^e (s/N)^{e−v} ≤ 64^L s^{2L}`. Hence

```text
E W ≤ (1+ε) (4L)^{2L} 64^L (N s^{L−1} + s^{2L}).
```

**Small sound blocks.** A block with fewer than `r` cells has fewer than `2rs`
vertices. Let `g₁` be the mass of the small sound blocks and put
`K = 2(1+ε)(4096 L²)^L`. Combining the two previous bounds gives

```text
E g₁ ≤ 2rs · 4^L E W / s^{2L} ≤ K r (N s^{−L} + s).
```

Take `η = a/400` and `r = min(⌊η s^L/K⌋, ⌊ηN/(Ks)⌋)`. Then `E g₁ ≤ 2ηN`.

**Unsound blocks.** Suppose a block `C` is unsound, so the average of `b_X` exceeds
`s/2`. Each `b_X < 2s`, so more than `|C|/8` of its cells are *leaky*, meaning
`b_X ≥ s/4` (`leaky_pigeonhole`). The mass of `C` is therefore below `16s` times
its number of leaky cells. The `j`-th factorial moment of `b_X` sums over distinct
`x`'s in `X` and distinct targets outside `G`. Its events involve `2j ≤ k` vertices,
so it is at most `(1+ε)(2s)^j (2β)^j`. For `s ≥ 8j` we have `(⌈s/4⌉)_j ≥ (s/8)^j`,
which gives `P(X leaky) ≤ (1+ε)(32β)^j ≤ 2·2^{−j}`. Let `g₂` be the mass of the
unsound blocks. Since `n' ≤ N/s`, we get `E g₂ ≤ 32N·2^{−j}`.

**Bad mass contracts.** Put `s' = rs`. A good vertex in an `(H∪B)`-component with
fewer than `s'` vertices lies in a block with fewer than `r` cells. Now take an old
bad vertex whose partner is good. If its new component is smaller than `s'`, it is
charged to its partner. This partner lies in `g₁ + g₂`, and distinct bad vertices
have distinct partners. By the 2-tuple bound, `P(B v ∈ G) ≥ a(1−β)`. Writing `β'`
for the new fraction of vertices in components with fewer than `s'` vertices,

```text
E β' ≤ β(1 − a(1−β)) + 2(E g₁ + E g₂)/N ≤ β_t(1 − a(1−β_t)) + 4η + 64·2^{−j} ≤ β_t.
```

The last step holds because `4η + 64·2^{−j} ≤ a/100 + a/200 ≤ 63a/4096`
(`bad_mass_contracts`). So some outcome of positive probability has `β' ≤ β_t`.

## Iteration

The startup step of `MatchingIndependentUpper` uses only 2-tuples. With
`T₀ = ⌈128 s₀/a⌉` images it reaches scale `s₀` with expected bad fraction at most
`β_t/2`. Take

```text
s₀ = max(8j, ⌈e (2K/η)^{1/L}⌉).
```

While `s^{L+1} ≤ N`, we have `r ≥ η s^L/(2K)` and so `s' ≥ s^{L+1}/(2K/η)`. Put
`u = ln s − ln(2K/η)/L`. Then `u' ≥ (L+1)u` (`log_scale_powers`), and `u ≥ 1`
at `s₀`. Since `u ≤ ln N/(L+1)` on these steps, there are at most
`log_{L+1} ln N` of them. One more step reaches `s* = ηN/(2K) = cN`. At that point
at least `63N/64 ≥ 0.98N` vertices lie in components of size at least `cN`. The
final block of `MatchingIndependentUpper` then gives a component of size greater
than `0.9N` with `T = O_ε(1)` more images. This needs `N ≥ max(20, 1/c²)`, and it
uses only 4-tuples. Every block is chosen after fixing a positive-probability outcome
of the earlier blocks. Independence keeps the later laws unchanged, so the product
of the positive probabilities is positive.

Not proved here: the walk bound when `B` is a partial matching, for general `Γ`. The
cell degrees `|X ∩ π(V(M))|` are then random. Bounding their lower tail by factorial
moments, as for `b_X`, should work. It is not checked here, so the stated result is
for perfect matchings only.

## What this says about the gap

* The argument is a moment method on one image. It certifies at most about
  `s^{L+1}` growth because it sees only closed walks of length at most `k/2`, and
  those cannot detect expansion beyond radius `k/4` in the quotient. Using `t`
  images jointly gives `s ↦ s^{1+tL}`, which is worse per image. So
  `Θ(log log N / log k)` looks like the limit of local-moment arguments. This is a
  heuristic, not a theorem.
* Barrier for constructions: any lower-bound construction must keep every
  supported outcome below the iterated power growth above. In particular,
  bounded-size component constructions like part (a), or any construction with
  components of size `N^{o(1)}` after `log_{L+1} ln N + C(k, ε)` images, are
  impossible.
* No lower bound beyond the trivial `ℓ ≥ 2` for a matching is known to this note
  for `k ≥ 4`. For `k ≤ 3`, the AGL example in `MatchingIndependentBounds` gives
  `log₂ N − O(1)`. The unrestricted gap is therefore between `2` and
  `log_{⌊k/4⌋+1} ln N + O_{k,ε}(1)`.
-/

namespace MatchingIndependentSupport

open scoped BigOperators

/-- The retained bad mass plus both loss terms stays within the `1/64` budget. -/
theorem bad_mass_contracts {a β η q : ℝ}
    (ha : 0 < a) (ha_le : a ≤ 1) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 64)
    (hloss : 4 * η + q ≤ 63 * a / 4096) :
    β * (1 - a * (1 - β)) + 4 * η + q ≤ 1 / 64 := by
  have h1 : β * (1 - a * (1 - β)) ≤ (1 / 64) * (1 - a * (1 - 1 / 64)) := by
    nlinarith [mul_nonneg hβ0 ha.le, mul_nonneg (sub_nonneg.2 hβ) ha.le]
  nlinarith

/-- If the leaks of a block average more than `s/2` and each is below `2s`, more than
one eighth of its cells leak at least `s/4`. -/
theorem leaky_pigeonhole {ι : Type*} (C : Finset ι) (b : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (hb : ∀ X ∈ C, b X < 2 * s)
    (hsum : (C.card : ℝ) * s / 2 < ∑ X ∈ C, b X) :
    (C.card : ℝ) < 8 * ((C.filter fun X => s / 4 ≤ b X).card : ℝ) := by
  classical
  set P := C.filter fun X => s / 4 ≤ b X
  have hsplit := Finset.sum_filter_add_sum_filter_not C (fun X => s / 4 ≤ b X) b
  have hP : ∑ X ∈ P, b X ≤ ∑ X ∈ P, 2 * s :=
    Finset.sum_le_sum fun X hX => (hb X (Finset.mem_filter.1 hX).1).le
  have hQ : ∑ X ∈ C.filter (fun X => ¬ s / 4 ≤ b X), b X ≤
      ∑ X ∈ C.filter (fun X => ¬ s / 4 ≤ b X), s / 4 :=
    Finset.sum_le_sum fun X hX => (not_le.1 (Finset.mem_filter.1 hX).2).le
  have hcard := Finset.card_filter_add_card_filter_not (s := C) (p := fun X => s / 4 ≤ b X)
  simp only [Finset.sum_const, nsmul_eq_mul] at hP hQ
  have hcard' : (P.card : ℝ) + ((C.filter (fun X => ¬ s / 4 ≤ b X)).card : ℝ) = C.card := by
    exact_mod_cast hcard
  nlinarith

/-- The scale recurrence `s' ≥ s^{L+1}/c` multiplies the shifted logarithm by `L+1`. -/
theorem log_scale_powers {L : ℕ} (hL : 0 < L) {c s s' : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hnext : s ^ (L + 1) / c ≤ s') :
    ((L : ℝ) + 1) * (Real.log s - Real.log c / L) ≤ Real.log s' - Real.log c / L := by
  have hpos : 0 < s ^ (L + 1) / c := by positivity
  have hlog := Real.log_le_log hpos hnext
  rw [Real.log_div (by positivity) hc.ne', Real.log_pow] at hlog
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have : ((L : ℝ) + 1) * (Real.log c / L) = Real.log c + Real.log c / L := by
    field_simp
  push_cast at hlog
  nlinarith

end MatchingIndependentSupport
