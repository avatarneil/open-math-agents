import SineMetricEvents
import SinePairSum
import SineGridRecurrence
import SineExceptionalDigits
import OMAReductions.R_mse_5100758_R1

/-! Metric analogue and exceptional coefficients for the self-power sine digit problem. -/

namespace SelfPowerSineMetric

open MeasureTheory Filter Set Finset SineMetricEvents

theorem zero_digit_ae :
    ∀ᵐ x ∂μ, ∃ᶠ n : ℕ in atTop,
      ⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ) = 0 := by
  let e := fun i j : ℕ => μ.real (E i ∩ E j) - μ.real (E i)*μ.real (E j)
  have hsym : ∀ i j, e i j=e j i := by
    intro i j
    simp only [e, inter_comm (E i) (E j), mul_comm (μ.real (E i)) (μ.real (E j))]
  obtain ⟨C,hC⟩ := SinePairSum.offDiag_sum_le e hsym
    (fun n _ => measureReal_inter_E_zero_left n) (fun m n hm hmn => measureReal_inter_E_sub_le_two m n hm hmn)
  have hh := SineGridRecurrence.ae_frequently_of_offDiag_excess_le (μ:=μ) (E:=E) measurableSet_E
    tendsto_sum_measureReal_E C hC
  filter_upwards [hh] with x hx
  exact (hx.and_eventually (eventually_ge_atTop 1)).mono (fun n ⟨h,hn⟩ =>
    (SineGridArithmetic.digit_zero_iff n hn x).2 h)

theorem endpointRecurs_ae : ∀ᵐ x ∂μ, SineExceptionalDigits.endpointRecurs x := by
  filter_upwards [zero_digit_ae] with x hx
  refine ⟨0, fun N => ?_⟩
  obtain ⟨n,hn,hz⟩ := frequently_atTop.1 hx (max N 2)
  refine ⟨n,(le_max_left ..).trans hn,(le_max_right ..).trans hn,?_⟩
  dsimp only
  exact (min_le_left ..).trans hz.le

/-- The outstanding desk statement is the specialization to its fixed coefficient. -/
theorem fixed_target :
    OMA.R_mse_5100758_R1.H2 ↔ SineExceptionalDigits.endpointRecurs (1/(2*Real.pi)) := by
  unfold OMA.R_mse_5100758_R1.H2 SineExceptionalDigits.endpointRecurs
  simp only [div_eq_mul_inv, one_mul]

end SelfPowerSineMetric
