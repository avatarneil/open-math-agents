import Mathlib

/-!
# Deterministic off-diagonal pair-sum bound for the self-power grid

For `e : ℕ → ℕ → ℝ` symmetric, vanishing at `e 0 n` (`n > 0`), and with
`e m n ≤ 2 m^m / (n · n^n)` for `1 ≤ m < n`, the off-diagonal sums
`∑_{i ∈ [M,N)} ∑_{j ∈ [M,N) \ {i}} e i j` are bounded uniformly in `M, N`.

This is exactly the shape of the `hoff` hypothesis of
`SineGridRecurrence.ae_frequently_of_offDiag_excess_le`, with
`e i j = μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)`.
-/

namespace SinePairSum

open Finset

/-- Copy of `SineGridArithmetic.sum_grids`. -/
private theorem sum_grids (n : ℕ) (hn : 1≤n) :
    ∑ m ∈ range (n+1), m^m ≤ 2*n^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [sum_range_succ]
    have h : 2*n^n ≤ (n+1)^(n+1) := by
      rw [pow_succ]
      simpa [mul_comm] using Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : n≤n+1) n)
        (by omega : 2≤n+1)
    omega

/-- Copy of `SineGridArithmetic.prefix_ratio`. -/
private theorem prefix_ratio (n : ℕ) (hn : 2≤n) :
    (∑ m ∈ range n, (m:ℝ)^m) / (n:ℝ)^n ≤ 2/(n:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h₀ := sum_grids k (by omega)
  have h₁ : (∑ m ∈ range (k+1), (m:ℝ)^m) ≤ 2*((k+1:ℕ):ℝ)^k := by
    exact_mod_cast h₀.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : k≤k+1) k))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_succ]
  calc _ ≤ (2*((k+1:ℕ):ℝ)^k)*((k+1:ℕ):ℝ) := by gcongr
       _ = _ := by ring

/-- The prefix ratio also holds at `n = 1`. -/
private theorem prefix_ratio' (n : ℕ) (hn : 1≤n) :
    (∑ m ∈ range n, (m:ℝ)^m) / (n:ℝ)^n ≤ 2/(n:ℝ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num
  · exact prefix_ratio n h

/-- Column bound: for any finite `s`, `∑_{i ∈ s, i < j} e i j ≤ 4 / j²`. -/
theorem column_le (e : ℕ → ℕ → ℝ)
    (h0 : ∀ n, 0 < n → e 0 n = 0)
    (hbd : ∀ m n, 1 ≤ m → m < n → e m n ≤ 2*(m:ℝ)^m / ((n:ℝ)*(n:ℝ)^n))
    (s : Finset ℕ) (j : ℕ) :
    ∑ i ∈ s.filter (· < j), e i j ≤ 4 / (j:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hb : ∀ i ∈ s.filter (· < j), e i j ≤ 2*(i:ℝ)^i / ((j:ℝ)*(j:ℝ)^j) := by
    intro i hi
    have hij : i < j := (mem_filter.mp hi).2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0 j hj]; positivity
    · exact hbd i j hi0 hij
  have hsub : s.filter (· < j) ⊆ range j := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  calc ∑ i ∈ s.filter (· < j), e i j
      ≤ ∑ i ∈ s.filter (· < j), 2*(i:ℝ)^i / ((j:ℝ)*(j:ℝ)^j) := sum_le_sum hb
    _ ≤ ∑ i ∈ range j, 2*(i:ℝ)^i / ((j:ℝ)*(j:ℝ)^j) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 2/(j:ℝ) * ((∑ i ∈ range j, (i:ℝ)^i) / (j:ℝ)^j) := by
        rw [sum_div, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        field_simp
    _ ≤ 2/(j:ℝ) * (2/(j:ℝ)) :=
        mul_le_mul_of_nonneg_left (prefix_ratio' j hj) (by positivity)
    _ = 4/(j:ℝ)^2 := by ring

theorem summable_four_div_sq : Summable (fun j : ℕ => 4 / (j:ℝ)^2) := by
  have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  exact (this.mul_left 4).congr fun j => mul_one_div 4 _

/-- **Main result.** Uniform bound on the off-diagonal pair sums, with
`C = 2 * ∑' j, 4 / j²`. -/
theorem offDiag_sum_le (e : ℕ → ℕ → ℝ)
    (hsym : ∀ i j, e i j = e j i)
    (h0 : ∀ n, 0 < n → e 0 n = 0)
    (hbd : ∀ m n, 1 ≤ m → m < n → e m n ≤ 2*(m:ℝ)^m / ((n:ℝ)*(n:ℝ)^n)) :
    ∃ C : ℝ, ∀ M N, ∑ i ∈ Ico M N, ∑ j ∈ (Ico M N).erase i, e i j ≤ C := by
  refine ⟨2 * ∑' j : ℕ, 4 / (j:ℝ)^2, fun M N => ?_⟩
  set s := Ico M N
  -- split `j ≠ i` into `j < i` and `i < j`
  have hsplit : ∀ i, ∑ j ∈ s.erase i, e i j =
      ∑ j ∈ s.filter (· < i), e i j + ∑ j ∈ s.filter (i < ·), e i j := by
    intro i
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_erase, mem_union, mem_filter, ne_iff_lt_or_gt]; tauto
    · rw [disjoint_filter]; intro j _ h1; simp only [not_lt] at h1 ⊢; omega
  simp_rw [hsplit, sum_add_distrib]
  -- the upper part is the lower part with roles swapped
  have hupper : ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), e i j =
      ∑ j ∈ s, ∑ i ∈ s.filter (· < j), e i j := by
    refine sum_comm' fun i j => ?_
    simp only [mem_filter]; tauto
  have hlower : ∑ i ∈ s, ∑ j ∈ s.filter (· < i), e i j =
      ∑ j ∈ s, ∑ i ∈ s.filter (· < j), e i j := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsym i j
  rw [hupper, hlower]
  have hcol : ∑ j ∈ s, ∑ i ∈ s.filter (· < j), e i j ≤ ∑' j : ℕ, 4 / (j:ℝ)^2 :=
    (sum_le_sum fun j _ => column_le e h0 hbd s j).trans
      (summable_four_div_sq.sum_le_tsum s fun _ _ => by positivity)
  linarith

end SinePairSum
