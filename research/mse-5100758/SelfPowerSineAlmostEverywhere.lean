import SelfPowerSineMetric
import SineInteriorAE

/-! The original two claims for almost every phase coefficient. The sine comparison
adapts @Ico-NLE's proof in the merged reduction mse-5100758.R1. -/

namespace SelfPowerSineAlmostEverywhere

open Filter MeasureTheory Real SineMetricEvents

noncomputable def a (x : ℝ) (n : ℕ) := (n:ℝ)*sin (π*((n:ℝ)^n*x))

lemma digit_bounds (x : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    let d := ⌊(n : ℝ) ^ (n+1) * x⌋ % (n : ℤ)
    let m : ℝ := ↑(min d ((n : ℤ) - 1 - d))
    2*m ≤ |a x n| ∧ |a x n| ≤ π*(m+1) := by
  let t := (n : ℝ)^n * x
  let u := Int.fract t
  let d := ⌊(n:ℝ)*u⌋
  let m : ℝ := min (d:ℝ) (n-1-(d:ℝ))
  have h₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  dsimp only
  rw [SineGridArithmetic.floor_digit n (by omega) x]
  push_cast
  change 2*m ≤ |a x n| ∧ |a x n| ≤ π*(m+1)
  have hleft : (d:ℝ) ≤ n*u := Int.floor_le _
  have hright : (n:ℝ)*u < d+1 := Int.lt_floor_add_one _
  have hr : |t - round t| = min u (1-u) := abs_sub_round_eq_min t
  have hnear : m ≤ n * |t - round t| ∧ n * |t - round t| ≤ m+1 := by
    rw [hr, mul_min_of_nonneg _ _ h₀]
    dsimp [m]
    constructor
    · exact le_min ((min_le_left _ _).trans hleft)
        ((min_le_right _ _).trans (by linarith))
    · rcases le_total (d:ℝ) (n-1-(d:ℝ)) with hl | hl
      · rw [min_eq_left hl]
        exact (min_le_left _ _).trans hright.le
      · rw [min_eq_right hl]
        exact (min_le_right _ _).trans (by linarith)
  let y := π*(t-round t)
  have hy : |y| = π*|t-round t| := by rw [abs_mul,abs_of_pos pi_pos]
  have hangle : |y| ≤ π/2 := by
    rw [hy]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round t) pi_pos.le]
  have hs : |Real.sin y| = |Real.sin (π*((n:ℝ)^n*x))| := by
    have hy' : y = π*((n:ℝ)^n*x) - (round t:ℝ)*π := by dsimp only [y,t]; ring
    rw [hy', Real.sin_sub_int_mul_pi, abs_mul]
    simp
  have low := Real.mul_abs_le_abs_sin hangle
  have high := Real.abs_sin_le_abs (x := y)
  rw [hs,hy] at low high
  rw [show 2/π * (π * |t - round t|) = 2*|t-round t| by field_simp] at low
  unfold a
  rw [abs_mul, abs_of_nonneg h₀]
  constructor
  · linarith [mul_le_mul_of_nonneg_left low h₀, hnear.1]
  · linarith [mul_le_mul_of_nonneg_left high h₀, mul_le_mul_of_nonneg_left hnear.2 pi_pos.le]

theorem almost_everywhere :
    ∀ᵐ x ∂μ, (¬ ∃ C : ℝ, ∀ n, |a x n| ≤ C) ∧
      ¬ Tendsto (fun n => |a x n|) atTop atTop := by
  filter_upwards [SineInteriorAE.interior_digit_ae, SelfPowerSineMetric.endpointRecurs_ae]
    with x h₁ h₂
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨B, hB⟩ := exists_nat_gt C
    obtain ⟨n, _, hn, hd⟩ := h₁ B 0
    have h := (digit_bounds x n hn).1
    dsimp only at hd h
    have h' := (Int.cast_le (R := ℝ)).mpr hd
    push_cast at h' h
    linarith [hC n, Nat.cast_nonneg (α := ℝ) B]
  · intro hlim
    obtain ⟨B, hb⟩ := h₂
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (π*((B:ℝ)+1)))
    obtain ⟨n,hn,hn₂,hd⟩ := hb N
    have h := (digit_bounds x n hn₂).2
    dsimp only at hd h
    have h' := (Int.cast_le (R := ℝ)).mpr hd
    push_cast at h' h
    linarith [hN n hn, mul_le_mul_of_nonneg_left h' pi_pos.le]

end SelfPowerSineAlmostEverywhere
