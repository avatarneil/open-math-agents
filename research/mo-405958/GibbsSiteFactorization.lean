import Mathlib

/-! A Gibbs measure with additive energy factors over sites. -/
namespace GibbsSiteFactorization
open Finset MeasureTheory ProbabilityTheory

noncomputable def mean {k : ℕ} (β : ℝ) (z : Fin k → ℝ) : ℝ :=
  (∑ j, z j * Real.exp (β*z j)) / ∑ j, Real.exp (β*z j)

/-- Sum one weighted coordinate over the entire configuration space. -/
lemma weighted_coordinate {n k : ℕ} (w : Fin n → Fin k → ℝ) (i : Fin n)
    (v : Fin k → ℝ) :
    (∑ j : Fin n → Fin k, v (j i) * ∏ r, w r (j r)) =
      (∑ a, v a * w i a) * ∏ r ∈ univ.erase i, ∑ a, w r a := by
  classical
  let f (r : Fin n) (a : Fin k) := if r = i then v a * w r a else w r a
  have he (j : Fin n → Fin k) :
      ∏ r ∈ univ.erase i, f r (j r) = ∏ r ∈ univ.erase i, w r (j r) :=
    prod_congr rfl fun r hr => if_neg (mem_erase.mp hr).1
  have hs : ∏ r ∈ univ.erase i, ∑ a, f r a = ∏ r ∈ univ.erase i, ∑ a, w r a := by
    refine prod_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
    exact if_neg (mem_erase.mp hr).1
  calc
    _ = ∑ j : Fin n → Fin k, ∏ r, f r (j r) := by
      apply sum_congr rfl
      intro j _
      rw [← mul_prod_erase univ (fun r => f r (j r)) (mem_univ i), he,
          ← mul_prod_erase univ (fun r => w r (j r)) (mem_univ i)]
      simp [f, mul_assoc]
    _ = ∏ r, ∑ a, f r a := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [← mul_prod_erase univ (fun r => ∑ a, f r a) (mem_univ i), hs]
      simp [f]

/-- The full finite Gibbs mean is the sum of the one-site Gibbs means. -/
theorem gibbs_sum {n k : ℕ} (hk : 0 < k) (β : ℝ) (z : Fin n → Fin k → ℝ) :
    (∑ j : Fin n → Fin k, (∑ i, z i (j i)) * Real.exp (β * ∑ i, z i (j i))) /
      (∑ j : Fin n → Fin k, Real.exp (β * ∑ i, z i (j i))) = ∑ i, mean β (z i) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let w (i : Fin n) (a : Fin k) := Real.exp (β * z i a)
  have weight (j : Fin n → Fin k) : Real.exp (β * ∑ i, z i (j i)) = ∏ i, w i (j i) := by
    rw [mul_sum, Real.exp_sum]
  simp_rw [weight, sum_mul]
  rw [sum_comm, ← Fintype.prod_sum w, sum_div]
  apply sum_congr rfl
  intro i _
  rw [weighted_coordinate w i (z i), ← mul_prod_erase univ (fun r => ∑ a, w r a) (mem_univ i)]
  have hpos : 0 < ∏ r ∈ univ.erase i, ∑ a, w r a := by
    apply prod_pos
    intro r _
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  exact mul_div_mul_right _ _ hpos.ne'

/-- Integrating the row decomposition multiplies the one-site expectation by `n`. -/
theorem integral_sum_rows {n k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (F : (Fin k → ℝ) → ℝ) (hF : Integrable F μ) :
    (∫ z : Fin n → Fin k → ℝ, ∑ i, F (z i) ∂Measure.pi (fun _ => μ)) =
      (n:ℝ) * ∫ x, F x ∂μ := by
  have h (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  rw [integral_finsetSum univ (f := fun i (z : Fin n → Fin k → ℝ) => F (z i))
    (fun i _ => (h i).integrable_comp_of_integrable hF)]
  have each (i : Fin n) :
      (∫ z : Fin n → Fin k → ℝ, F (z i) ∂Measure.pi (fun _ => μ)) = ∫ x, F x ∂μ := by
    have m := (h i).map_eq
    have hf : AEStronglyMeasurable F ((Measure.pi (fun _ : Fin n => μ)).map (Function.eval i)) :=
      m.symm ▸ hF.aestronglyMeasurable
    have e := integral_map (h i).measurable.aemeasurable hf
    rw [m] at e
    exact e.symm
  simp_rw [each]
  simp

end GibbsSiteFactorization
