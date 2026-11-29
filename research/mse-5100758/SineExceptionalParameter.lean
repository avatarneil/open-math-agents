import Mathlib

/-!
# Exceptional parameters for `Q_n = n^n`: the middle band can be kept forever

We exhibit real coefficients `α` such that `Int.fract (Q_n * α) ∈ [1/4, 3/4]` for every
sufficiently large `n`, where `Q_n = n^n`.  In particular `Q_n * α` stays at distance
at least `1/4` from the integers, so no bounded "endpoint digit" pattern (fractional part
near `0`/`1`) ever recurs.

The construction is a nested-interval (Cantor) argument:

* a *cell* `cell q k = [(k + 1/4)/q, (k + 3/4)/q]` is exactly the set of `x` with
  `⌊q x⌋ = k` and `fract (q x)` in the middle band;
* if `5 q ≤ q'`, every cell at level `q` contains two *disjoint* child cells at level `q'`
  (`child_subset`, `child_succ_subset`, `cell_disjoint_succ`);
* following any binary choice sequence `s : Set ℕ` gives a decreasing sequence of nonempty
  compact cells, whose intersection contains a point `α s`;
* distinct `s` give distinct `α s`, so the exceptional set is uncountable, and this
  happens inside every open interval `(u, v)`.

Main results:

* `not_countable_exceptional` — generic statement for any `Q` with `5 Q_n ≤ Q_{n+1}`.
* `not_countable_exceptional_pow_self` — specialization to `Q_n = n^n` in any `(u, v)`.
* `exists_transcendental_exceptional_pow_self` — in every open interval there is a
  *transcendental* (hence irrational) `α` with the eventual middle-band property.

## Why this matters

A generic metric statement of the form "for Lebesgue-almost every `α`,
`fract (Q_n α)` is near `0` infinitely often" cannot be specialized to a particular number
such as `α = 1/(2π)` using only that the number is irrational or transcendental: the
exceptional set constructed here is uncountable in every interval, so it contains
transcendental numbers (the algebraic numbers are countable), and those numbers are
irrational and transcendental but *do* fail the conclusion.  Any proof for `1/(2π)` must
therefore use finer arithmetic information about `π` (e.g. Diophantine/irrationality-measure
type input relative to `n^n`), not merely irrationality or transcendence.
-/

namespace SineExceptionalParameter

open Set

/-- The middle-band cell `[(k + 1/4)/q, (k + 3/4)/q]`. -/
def cell (q : ℝ) (k : ℤ) : Set ℝ := Icc ((k + 1 / 4) / q) ((k + 3 / 4) / q)

lemma isClosed_cell (q : ℝ) (k : ℤ) : IsClosed (cell q k) := isClosed_Icc

lemma isCompact_cell (q : ℝ) (k : ℤ) : IsCompact (cell q k) := isCompact_Icc

lemma cell_nonempty {q : ℝ} (hq : 0 < q) (k : ℤ) : (cell q k).Nonempty := by
  refine nonempty_Icc.2 ?_
  rw [div_le_div_iff_of_pos_right hq]
  linarith

/-- Points of a cell have fractional part of `q x` in the middle band. -/
lemma fract_mem_of_mem_cell {q : ℝ} (hq : 0 < q) {k : ℤ} {x : ℝ} (hx : x ∈ cell q k) :
    Int.fract (q * x) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := hx
  rw [div_le_iff₀ hq] at h1
  rw [le_div_iff₀ hq] at h2
  have hfl : Int.floor (q * x) = k := by
    rw [Int.floor_eq_iff]
    constructor <;> nlinarith
  rw [Int.fract, hfl]
  constructor <;> nlinarith

/-- Two consecutive cells at the same level are disjoint. -/
lemma cell_disjoint_succ {q : ℝ} (hq : 0 < q) {m : ℤ} {x : ℝ}
    (h1 : x ∈ cell q m) (h2 : x ∈ cell q (m + 1)) : False := by
  obtain ⟨-, ha⟩ := h1
  obtain ⟨hb, -⟩ := h2
  have := ha.trans' hb
  rw [div_le_div_iff_of_pos_right hq] at this
  push_cast at this
  linarith

/-- The left child index. -/
noncomputable def child (q q' : ℝ) (k : ℤ) : ℤ := ⌈q' * ((k + 1 / 4) / q) - 1 / 4⌉

lemma child_bounds {q q' : ℝ} (hq : 0 < q) (hq' : 5 * q ≤ q') (k : ℤ) :
    q' * ((k + 1 / 4) / q) - 1 / 4 ≤ child q q' k ∧
      (child q q' k : ℝ) + 1 + 3 / 4 ≤ q' * ((k + 3 / 4) / q) := by
  have hc1 := Int.le_ceil (q' * ((k + 1 / 4) / q) - 1 / 4)
  have hc2 := Int.ceil_lt_add_one (q' * ((k + 1 / 4) / q) - 1 / 4)
  refine ⟨hc1, ?_⟩
  have hsplit : q' * ((k + 3 / 4) / q) = q' * ((k + 1 / 4) / q) + q' / (2 * q) := by
    field_simp
    ring
  have hratio : (5 : ℝ) / 2 ≤ q' / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold child
  linarith

lemma child_subset {q q' : ℝ} (hq : 0 < q) (hq' : 5 * q ≤ q') (k : ℤ) :
    cell q' (child q q' k) ⊆ cell q k := by
  have hq'0 : 0 < q' := by linarith
  obtain ⟨h1, h2⟩ := child_bounds hq hq' k
  refine Icc_subset_Icc ?_ ?_
  · rw [le_div_iff₀ hq'0]; nlinarith
  · rw [div_le_iff₀ hq'0]; nlinarith

lemma child_succ_subset {q q' : ℝ} (hq : 0 < q) (hq' : 5 * q ≤ q') (k : ℤ) :
    cell q' (child q q' k + 1) ⊆ cell q k := by
  have hq'0 : 0 < q' := by linarith
  obtain ⟨h1, h2⟩ := child_bounds hq hq' k
  refine Icc_subset_Icc ?_ ?_
  · rw [le_div_iff₀ hq'0]; push_cast; nlinarith
  · rw [div_le_iff₀ hq'0]; push_cast; nlinarith

open Classical in
/-- The cell indices following the binary choice set `s`. -/
noncomputable def ks (Q : ℕ → ℝ) (N : ℕ) (k0 : ℤ) (s : Set ℕ) : ℕ → ℤ
  | 0 => k0
  | j + 1 => child (Q (N + j)) (Q (N + j + 1)) (ks Q N k0 s j) + if j ∈ s then 1 else 0

/-- **Generic nested-interval lemma.**  If `Q` is positive and grows by a factor at least
`5` from index `N` on, and `(v - u) Q_N > 2`, then uncountably many `α ∈ (u, v)` satisfy
`fract (Q_n α) ∈ [1/4, 3/4]` for all `n ≥ N`. -/
theorem not_countable_exceptional (Q : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ n ≥ N, 0 < Q n) (hgrow : ∀ n ≥ N, 5 * Q n ≤ Q (n + 1))
    {u v : ℝ} (huv : 2 < (v - u) * Q N) :
    ¬ {α : ℝ | α ∈ Ioo u v ∧
        ∀ n ≥ N, Int.fract (Q n * α) ∈ Icc (1 / 4 : ℝ) (3 / 4)}.Countable := by
  classical
  set k0 : ℤ := ⌈u * Q N⌉ with hk0
  have hQ : ∀ j, 0 < Q (N + j) := fun j => hpos _ (Nat.le_add_right _ _)
  have hG : ∀ j, 5 * Q (N + j) ≤ Q (N + j + 1) := fun j => hgrow _ (Nat.le_add_right _ _)
  let S : Set ℕ → ℕ → Set ℝ := fun s j => cell (Q (N + j)) (ks Q N k0 s j)
  have hsub : ∀ s j, S s (j + 1) ⊆ S s j := by
    intro s j
    show cell (Q (N + j + 1)) (ks Q N k0 s (j + 1)) ⊆ cell (Q (N + j)) (ks Q N k0 s j)
    simp only [ks]
    split_ifs
    · exact child_succ_subset (hQ j) (hG j) _
    · simpa using child_subset (hQ j) (hG j) _
  have hne : ∀ s, (⋂ j, S s j).Nonempty := fun s =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (S s) (hsub s)
      (fun j => cell_nonempty (hQ j) _) (isCompact_cell _ _) (fun j => isClosed_cell _ _)
  choose α hα using hne
  have hαj : ∀ s j, α s ∈ S s j := fun s j => mem_iInter.1 (hα s) j
  -- the first cell lies inside `(u, v)`
  have hcell0 : cell (Q N) k0 ⊆ Ioo u v := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hQN := hQ 0
    simp only [add_zero] at hQN
    rw [div_le_iff₀ hQN] at h1
    rw [le_div_iff₀ hQN] at h2
    have hc1 := Int.le_ceil (u * Q N)
    have hc2 := Int.ceil_lt_add_one (u * Q N)
    rw [← hk0] at hc1 hc2
    constructor
    · nlinarith
    · nlinarith
  have hmem : ∀ s, α s ∈ {α : ℝ | α ∈ Ioo u v ∧
      ∀ n ≥ N, Int.fract (Q n * α) ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
    intro s
    refine ⟨hcell0 (by simpa [S, ks] using hαj s 0), fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact fract_mem_of_mem_cell (hQ j) (hαj s j)
  -- injectivity of `s ↦ α s`
  have hinj : Function.Injective α := by
    intro s s' hss
    have key : ∀ j, ks Q N k0 s j = ks Q N k0 s' j ∧ (j ∈ s ↔ j ∈ s') := by
      have hk : ∀ j, ks Q N k0 s j = ks Q N k0 s' j →
          (j ∈ s ↔ j ∈ s') ∧ ks Q N k0 s (j + 1) = ks Q N k0 s' (j + 1) := by
        intro j hj
        have h1 := hαj s (j + 1)
        have h2 := hαj s' (j + 1)
        rw [hss] at h1
        have hq1 := hQ (j + 1)
        simp only [S, ks, hj] at h1 h2
        have hiff : j ∈ s ↔ j ∈ s' := by
          by_cases hs : j ∈ s <;> by_cases hs' : j ∈ s' <;> simp only [hs, hs'] at h1 h2 ⊢
          · simp only [if_true, if_false, add_zero] at h1 h2
            exact (cell_disjoint_succ hq1 h2 h1).elim
          · simp only [if_true, if_false, add_zero] at h1 h2
            exact (cell_disjoint_succ hq1 h1 h2).elim
        refine ⟨hiff, ?_⟩
        simp only [ks, hj]
        by_cases hs : j ∈ s
        · simp [hs, hiff.1 hs]
        · simp [hs, mt hiff.2 hs]
      have hall : ∀ j, ks Q N k0 s j = ks Q N k0 s' j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => exact (hk j ih).2
      exact fun j => ⟨hall j, (hk j (hall j)).1⟩
    ext j
    exact (key j).2
  intro hcount
  have : Countable {α : ℝ | α ∈ Ioo u v ∧
      ∀ n ≥ N, Int.fract (Q n * α) ∈ Icc (1 / 4 : ℝ) (3 / 4)} := hcount
  obtain ⟨g, hg⟩ := this.exists_injective_nat
  refine Function.cantor_injective (fun s => g ⟨α s, hmem s⟩) ?_
  intro s s' h
  exact hinj (congrArg Subtype.val (hg h))

lemma pow_self_growth {n : ℕ} (hn : 4 ≤ n) :
    5 * ((n : ℝ) ^ n) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have h1 : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  have h0 : 0 ≤ (n : ℝ) ^ n := by positivity
  rw [pow_succ]
  nlinarith

/-- **Specialization to `Q_n = n^n`.**  In every open interval `(u, v)` there are
uncountably many `α` with `fract (n^n α) ∈ [1/4, 3/4]` for all sufficiently large `n`. -/
theorem not_countable_exceptional_pow_self {u v : ℝ} (huv : u < v) :
    ¬ {α : ℝ | α ∈ Ioo u v ∧ ∀ᶠ n : ℕ in Filter.atTop,
        Int.fract (((n : ℝ) ^ n) * α) ∈ Icc (1 / 4 : ℝ) (3 / 4)}.Countable := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (v - u))
  set N := max 4 (M + 1) with hN
  have hN4 : 4 ≤ N := le_max_left _ _
  have hNM : (M : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right 4 (M + 1)
  have hNpow : (N : ℝ) ≤ (N : ℝ) ^ N := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ N := pow_le_pow_right₀ h1 (by omega)
  have hvu : 0 < v - u := sub_pos.2 huv
  have hstart : 2 < (v - u) * (fun n : ℕ => (n : ℝ) ^ n) N := by
    show 2 < (v - u) * (N : ℝ) ^ N
    rw [div_lt_iff₀ hvu] at hM
    nlinarith
  have hmain := not_countable_exceptional (fun n : ℕ => (n : ℝ) ^ n) N
    (fun n hn => by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity)
    (fun n hn => by
      have := pow_self_growth (n := n) (by omega)
      simpa using this)
    hstart
  intro hc
  apply hmain
  refine hc.mono ?_
  rintro α ⟨hα, hall⟩
  exact ⟨hα, Filter.eventually_atTop.2 ⟨N, hall⟩⟩

/-- In every open interval there is a **transcendental** `α` (in particular irrational) with
`fract (n^n α) ∈ [1/4, 3/4]` for all sufficiently large `n`.  Hence neither irrationality nor
transcendence of a coefficient such as `1/(2π)` can by itself force `n^n α` to come
arbitrarily close to an integer infinitely often. -/
theorem exists_transcendental_exceptional_pow_self {u v : ℝ} (huv : u < v) :
    ∃ α ∈ Ioo u v, Transcendental ℤ α ∧ Irrational α ∧
      ∀ᶠ n : ℕ in Filter.atTop, Int.fract (((n : ℝ) ^ n) * α) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hE := not_countable_exceptional_pow_self huv
  have hA : Set.Countable ({x : ℝ | IsAlgebraic ℤ x} ∪ range ((↑) : ℚ → ℝ)) :=
    (Algebraic.countable ℤ ℝ).union (countable_range _)
  have hdiff : ({α : ℝ | α ∈ Ioo u v ∧ ∀ᶠ n : ℕ in Filter.atTop,
        Int.fract (((n : ℝ) ^ n) * α) ∈ Icc (1 / 4 : ℝ) (3 / 4)} \
        ({x : ℝ | IsAlgebraic ℤ x} ∪ range ((↑) : ℚ → ℝ))).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hE (hA.mono h)
  obtain ⟨α, ⟨hαI, hαev⟩, hαT⟩ := hdiff
  refine ⟨α, hαI, fun h => hαT (Or.inl h), fun h => hαT (Or.inr h), hαev⟩
