import GibbsSiteFactorization
import OMAStatements.S_mo_405958

namespace GibbsSiteBridge
open MeasureTheory ProbabilityTheory GibbsSiteFactorization OMA.S_mo_405958

lemma expectedEnergy_eq_one_site (n k : ℕ) (hk : 0 < k) (β : ℝ)
    (h : Integrable (mean (k := k) β) (Measure.pi (fun _ : Fin k => gaussianReal 0 1))) :
    expectedEnergy n k β =
      n * ∫ x, mean β x ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
  calc
    _ = ∫ z : Fin n → Fin k → ℝ, ∑ i, mean β (z i)
        ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin k => gaussianReal 0 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => gibbs_sum hk β z)
    _ = _ := integral_sum_rows _ _ h

theorem full_comparison
    (hInt : ∀ (k : ℕ), 0 < k → ∀ β : ℝ,
      Integrable (mean (k := k) β) (Measure.pi (fun _ : Fin k => gaussianReal 0 1)))
    (hOne : ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 0 ≤ β →
      (∫ x, mean β x ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1)) ≤
        ∫ x, mean β x ∂Measure.pi (fun _ : Fin (k+1) => gaussianReal 0 1)) :
    type_of% @OMA.S_mo_405958.main := by
  intro n k _ hk β hβ
  rw [expectedEnergy_eq_one_site n k (by omega) β (hInt _ (by omega) _),
      expectedEnergy_eq_one_site n (k+1) (by omega) β (hInt _ (by omega) _)]
  exact mul_le_mul_of_nonneg_left (hOne k hk β hβ) (Nat.cast_nonneg _)

end GibbsSiteBridge
