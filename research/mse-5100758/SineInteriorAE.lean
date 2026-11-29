import Mathlib
import SineGridArithmetic
import SineMetricEvents

/-!
# Large interior digits recur almost surely

For Lebesgue-almost every `x ∈ [0,1)` and every bound `B`, there are infinitely many `n ≥ 2`
whose self-power digit `d = ⌊n^(n+1) x⌋ mod n` stays at distance at least `B` from both
endpoints `0` and `n-1`.

Proof: the points with `min d (n-1-d) < B` have `fract (n^n x) < B/n` or
`fract (n^n x) ≥ 1 - B/n`, a set of measure at most `2B/n`. The set of points avoiding large
interior digits for every `n` in a tail lies in each of these sets, so it is null.
-/

open MeasureTheory Set Filter

namespace SineInteriorAE

open SineMetricEvents

/-- `μ.real {x | fract (n^n x) < t} = t` for `0 ≤ t ≤ 1`, `0 < n`. -/
lemma measureReal_fract_lt (n : ℕ) (hn : 0 < n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    μ.real {x : ℝ | Int.fract ((n : ℝ) ^ n * x) < t} = t := by
  rw [measureReal_def, μ_apply, natCast_pow_self,
    volume_fract_lt_inter_Ico (n ^ n) (by positivity) t ht0 ht1, ENNReal.toReal_ofReal ht0]

lemma measurableSet_fract_lt (n : ℕ) (t : ℝ) :
    MeasurableSet {x : ℝ | Int.fract ((n : ℝ) ^ n * x) < t} :=
  measurableSet_lt (measurable_fract.comp (measurable_const_mul _)) measurable_const

/-- The endpoint-near set has measure at most `2B/n` (for `B ≤ n`). -/
lemma measureReal_small_interior_le (n B : ℕ) (hn : 0 < n) (hB : B ≤ n) :
    μ.real {x : ℝ | min (⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)) ((n:ℤ)-1-⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)) < B}
      ≤ 2 * B / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hBn : (B : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hB
  have hB0 : (0 : ℝ) ≤ B / n := by positivity
  set L := {x : ℝ | Int.fract ((n : ℝ) ^ n * x) < B / n}
  set R := {x : ℝ | Int.fract ((n : ℝ) ^ n * x) < 1 - B / n}
  have hsub : {x : ℝ | min (⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)) ((n:ℤ)-1-⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)) < B}
      ⊆ L ∪ Rᶜ := by
    intro x hx
    simp only [mem_ofPred_eq, SineGridArithmetic.floor_digit n hn x] at hx
    set f := Int.fract ((n : ℝ) ^ n * x)
    have h1 : (⌊(n:ℝ) * f⌋ : ℝ) ≤ n * f := Int.floor_le _
    have h2 : (n:ℝ) * f < ⌊(n:ℝ) * f⌋ + 1 := Int.lt_floor_add_one _
    rcases min_lt_iff.1 hx with h | h
    · left
      show f < B / n
      have : (⌊(n:ℝ) * f⌋ : ℝ) + 1 ≤ B := by exact_mod_cast h
      rw [lt_div_iff₀ hn']; linarith
    · right
      show ¬ f < 1 - B / n
      have : (n : ℝ) - B ≤ ⌊(n:ℝ) * f⌋ := by
        have : (n:ℤ) - B ≤ ⌊(n:ℝ) * f⌋ := by omega
        exact_mod_cast this
      rw [not_lt]
      have : (1 - B / n : ℝ) * n = n - B := by field_simp
      nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_compl (measurableSet_fract_lt n _), probReal_univ,
    measureReal_fract_lt n hn _ hB0 hBn,
    measureReal_fract_lt n hn _ (by linarith) (by linarith)]
  rw [mul_div_assoc]; linarith

/-- **Main theorem.** Almost every `x ∈ [0,1)` has, for every bound `B`, arbitrarily large
`n ≥ 2` whose self-power digit is at distance at least `B` from both endpoints. -/
theorem interior_digit_ae :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0:ℝ) 1)), ∀ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧
      let d := ⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)
      (B:ℤ) ≤ min d ((n:ℤ)-1-d) := by
  change ∀ᵐ x ∂μ, _
  rw [ae_all_iff]; intro B
  rw [ae_all_iff]; intro N
  rw [ae_iff]
  set A := {x : ℝ | ¬ ∃ n ≥ N, 2 ≤ n ∧
      (B:ℤ) ≤ min (⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)) ((n:ℤ)-1-⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ))}
  have hle : ∀ n : ℕ, max (max N 2) B ≤ n → μ.real A ≤ 2 * B / n := by
    intro n hn
    have hN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have h2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hB : B ≤ n := le_trans (le_max_right _ _) hn
    refine le_trans (measureReal_mono ?_) (measureReal_small_interior_le n B (by omega) hB)
    intro x hx
    simp only [A, mem_ofPred_eq, not_exists, not_and, not_le] at hx
    exact hx n hN h2
  have hlim : Tendsto (fun n : ℕ => 2 * (B : ℝ) / n) atTop (nhds 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat (2 * (B : ℝ))
  have h0 : μ.real A ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨_, hle⟩)
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

end SineInteriorAE
