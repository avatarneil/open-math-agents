import Mathlib
import SineGridOverlap

/-!
# The metric events `E n = {x | fract (n^n x) < 1/n}` on `[0,1)`

`μ` is Lebesgue measure restricted to `[0,1)` (a probability measure) and
`E n = {x : ℝ | Int.fract ((n:ℝ)^n * x) < 1/(n:ℝ)}` (empty at `n = 0`).

* `measurableSet_E`      : each `E n` is measurable.
* `measureReal_E`        : `μ.real (E n) = 1/(n:ℝ)` for all `n` (both sides `0` at `n = 0`).
* `tendsto_sum_measureReal_E` : `∑_{i<N} μ.real (E i) → ∞`  (shape of `SineGridRecurrence`'s `hdiv`).
* `measureReal_inter_E_sub_le` : for `0 < m`, `0 < n`,
  `μ.real (E m ∩ E n) - μ.real (E m) * μ.real (E n) ≤ (m:ℝ)^m / ((n:ℝ) * (n:ℝ)^n)`;
  `measureReal_inter_E_sub_le_two` is the requested form with constant `2` and `0 < m < n`.

All statements use `μ` and `E` with the types `Measure ℝ` / `ℕ → Set ℝ`, so they plug directly
into `SineGridRecurrence.ae_frequently_of_offDiag_excess_le` (`Ω := ℝ`).
-/

open MeasureTheory Set Filter Finset

namespace SineMetricEvents

/-- Lebesgue measure on `[0,1)`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure μ :=
  ⟨by simp [μ, Real.volume_Ico]⟩

/-- The metric events. -/
def E (n : ℕ) : Set ℝ := {x : ℝ | Int.fract ((n : ℝ) ^ n * x) < 1 / (n : ℝ)}

lemma E_zero : E 0 = ∅ := by
  ext x; simp [E, Int.fract_nonneg]

lemma measurableSet_E (n : ℕ) : MeasurableSet (E n) :=
  measurableSet_lt (measurable_fract.comp (measurable_const_mul _)) measurable_const

lemma μ_apply (A : Set ℝ) : μ A = volume (A ∩ Ico (0 : ℝ) 1) :=
  Measure.restrict_apply' measurableSet_Ico

lemma natCast_pow_self (n : ℕ) : ((n : ℝ) ^ n) = ((n ^ n : ℕ) : ℝ) := by push_cast; rfl

/-- `volume ({x | fract (Q x) < t} ∩ [0,1)) = t` for natural `Q > 0`, `0 ≤ t ≤ 1`. -/
lemma volume_fract_lt_inter_Ico (Q : ℕ) (hQ : 0 < Q) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume ({x : ℝ | Int.fract ((Q : ℝ) * x) < t} ∩ Ico 0 1) = ENNReal.ofReal t := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hset : {x : ℝ | Int.fract ((Q : ℝ) * x) < t} ∩ Ico 0 1 =
      (fun x => (Q : ℝ) * x) ⁻¹' (SineGridOverlap.S t ∩ Ico 0 ((Q : ℝ) + 0)) := by
    ext x
    simp only [SineGridOverlap.S, mem_inter_iff, mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage, add_zero]
    constructor
    · rintro ⟨h, h0, h1⟩; exact ⟨h, by positivity, by nlinarith⟩
    · rintro ⟨h, h0, h1⟩
      refine ⟨h, ?_, ?_⟩
      · by_contra hx; push Not at hx; nlinarith
      · by_contra hx; push Not at hx; nlinarith
  rw [hset, Real.volume_preimage_mul_left hQ'.ne',
    SineGridOverlap.volume_S_Ico_zero t ht0 ht1 0 le_rfl zero_lt_one Q, min_eq_left ht0,
    add_zero, abs_of_pos (inv_pos.2 hQ'), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma measureReal_E (n : ℕ) : μ.real (E n) = 1 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [E_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn']; exact_mod_cast hn
  rw [measureReal_def, μ_apply, E, natCast_pow_self,
    volume_fract_lt_inter_Ico (n ^ n) (by positivity) _ (by positivity) h1,
    ENNReal.toReal_ofReal (by positivity)]

lemma measureReal_E_nonneg (n : ℕ) : 0 ≤ μ.real (E n) := measureReal_nonneg

/-- Divergence of `∑ μ(E n)` (harmonic series), in the shape used by `SineGridRecurrence`. -/
theorem tendsto_sum_measureReal_E :
    Tendsto (fun N => ∑ i ∈ range N, μ.real (E i)) atTop atTop := by
  simp only [measureReal_E]
  rw [← tendsto_add_atTop_iff_nat 1]
  have h : (fun N => ∑ i ∈ range (N + 1), 1 / (i : ℝ)) =
      fun N => ∑ i ∈ range N, 1 / ((i : ℝ) + 1) := by
    funext N
    rw [sum_range_succ']
    simp
  rw [h]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Pairwise excess, sharp-ish form: valid for any `0 < m`, `0 < n`. -/
theorem measureReal_inter_E_sub_le (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    μ.real (E m ∩ E n) - μ.real (E m) * μ.real (E n) ≤
      (m : ℝ) ^ m / ((n : ℝ) * (n : ℝ) ^ n) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hm
  have ht1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
  have key := SineGridOverlap.abs_volume_grid_overlap_sub (m ^ m) (n ^ n) (by positivity)
    (by positivity) (1 / (m : ℝ)) (1 / (n : ℝ)) (by positivity) hs1 (by positivity) ht1
  have hset : E m ∩ E n ∩ Ico (0 : ℝ) 1 =
      {x ∈ Ico (0 : ℝ) 1 | Int.fract (((m ^ m : ℕ) : ℝ) * x) < 1 / (m : ℝ)} ∩
        {x | Int.fract (((n ^ n : ℕ) : ℝ) * x) < 1 / (n : ℝ)} := by
    ext x
    simp only [E, mem_inter_iff, mem_ofPred_eq, ← natCast_pow_self]
    tauto
  rw [measureReal_E, measureReal_E, measureReal_def, μ_apply, hset]
  refine (le_abs_self _).trans (key.trans ?_)
  rw [← natCast_pow_self, ← natCast_pow_self]
  have hmm : (0 : ℝ) ≤ (m : ℝ) ^ m := by positivity
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hnn (by positivity)]
  have hpos : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
  have : (m : ℝ) ^ m * (1 / n) * (1 - 1 / n) * (n * n ^ n) =
      (m : ℝ) ^ m * (1 - 1 / n) * n ^ n := by field_simp
  rw [this]
  have : (1 - 1 / (n : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  nlinarith [mul_nonneg hmm hnn.le]

/-- **Requested form.** For `0 < m < n`,
`μ.real (E m ∩ E n) - μ.real (E m) μ.real (E n) ≤ 2 m^m / (n n^n)`. -/
theorem measureReal_inter_E_sub_le_two (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    μ.real (E m ∩ E n) - μ.real (E m) * μ.real (E n) ≤
      2 * (m : ℝ) ^ m / ((n : ℝ) * (n : ℝ) ^ n) := by
  refine (measureReal_inter_E_sub_le m n hm (hm.trans hmn)).trans ?_
  have : (0 : ℝ) ≤ (m : ℝ) ^ m / ((n : ℝ) * (n : ℝ) ^ n) := by positivity
  rw [mul_div_assoc]; linarith

/-- Symmetric version (for the double sum over `i ≠ j`). -/
theorem measureReal_inter_E_sub_le_two' (m n : ℕ) (hn : 0 < n) (hmn : n < m) :
    μ.real (E m ∩ E n) - μ.real (E m) * μ.real (E n) ≤
      2 * (n : ℝ) ^ n / ((m : ℝ) * (m : ℝ) ^ m) := by
  rw [inter_comm, mul_comm (μ.real (E m))]
  exact measureReal_inter_E_sub_le_two n m hn hmn

/-- Excess involving `E 0 = ∅` is `0`. -/
lemma measureReal_inter_E_zero_left (n : ℕ) :
    μ.real (E 0 ∩ E n) - μ.real (E 0) * μ.real (E n) = 0 := by
  simp [E_zero]

lemma measureReal_inter_E_zero_right (n : ℕ) :
    μ.real (E n ∩ E 0) - μ.real (E n) * μ.real (E 0) = 0 := by
  simp [E_zero]

end SineMetricEvents
