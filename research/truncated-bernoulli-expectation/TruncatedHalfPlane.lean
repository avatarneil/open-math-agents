import TruncatedConvexityReduction
import TruncatedMixedCoefficient

namespace TruncatedHalfPlane

open Finset Polynomial TruncatedVarianceRows TruncatedMixedCoefficient TruncatedComparison

/-- The analytic nonvanishing statement needed by the coefficient calculation. -/
def Nonvanishing : Prop := ∀ {n c d : ℕ}, c+d+2 = n → ∀ x : Fin n → ℝ,
    (∀ i, x i ∈ Set.Ioo 0 1) → ∀ r : Fin n → ℂ, (∀ i, 0 < (r i).im) →
    (((∏ i, factor (x i : ℂ) (1 - (x i : ℂ)) (r i)).coeff c).coeff d) ≠ 0

private theorem pair_as_form {n c d : ℕ} (h : c+d+2 = n)
    (x r : Fin n → ℂ) :
    2 * (((∏ i, factor (x i) (1-x i) (r i)).coeff c).coeff d) =
      r ⬝ᵥ Matrix.mulVec (A x c) r := by
  rw [pair_identity _ x (fun i => 1-x i) r c d (by simpa using h)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [A, if_true, zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  simp only [if_neg (mem_erase.mp hj).1.symm, F, mul_comm (X : ℂ[X])]
  ring

private theorem A_map {n : ℕ} (x : Fin n → ℝ) (c : ℕ) (i j : Fin n) :
    A (fun k => (x k : ℂ)) c i j = ((A x c i j : ℝ) : ℂ) := by
  by_cases h : i = j
  · simp [A, h]
  simp only [A, if_neg h]
  change _ = Complex.ofRealHom _
  rw [← Polynomial.coeff_map]
  simp [F, Polynomial.map_prod]

private theorem form_cast {n : ℕ} (x v w : Fin n → ℝ) (c : ℕ) :
    (fun k => (v k : ℂ)) ⬝ᵥ Matrix.mulVec (A (fun k => (x k : ℂ)) c) (fun k => (w k : ℂ)) =
      ((v ⬝ᵥ Matrix.mulVec (A x c) w : ℝ) : ℂ) := by
  simp [Matrix.mulVec, dotProduct, A_map]

private theorem A_symm {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (c : ℕ) :
    Matrix.IsSymm (A x c) := by
  ext i j
  by_cases h : i = j
  · subst j; rfl
  change A x c j i = A x c i j
  simp only [A, if_neg h, if_neg (Ne.symm h)]
  rw [show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm]

private theorem expand_form {n : ℕ} (x v u : Fin n → ℝ) (c : ℕ) (z : ℂ) :
    let r := fun i => (v i : ℂ) + z * (u i : ℂ)
    r ⬝ᵥ Matrix.mulVec (A (fun i => (x i : ℂ)) c) r =
      ((v ⬝ᵥ Matrix.mulVec (A x c) v : ℝ) : ℂ) +
      2 * z * ((v ⬝ᵥ Matrix.mulVec (A x c) u : ℝ) : ℂ) +
      z^2 * ((u ⬝ᵥ Matrix.mulVec (A x c) u : ℝ) : ℂ) := by
  let vc := fun i => (v i : ℂ)
  let uc := fun i => (u i : ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ := A (fun i => (x i : ℂ)) c
  change (vc + z • uc) ⬝ᵥ B.mulVec (vc + z • uc) = _
  have hsym : uc ⬝ᵥ B.mulVec vc = vc ⬝ᵥ B.mulVec uc := by
    have h := Matrix.dotProduct_transpose_mulVec B uc vc
    rwa [show B.transpose = B from A_symm _ _] at h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  simp only [vc, uc, B, form_cast]
  ring

private theorem disc_of_no_upper_zero {a b t : ℝ}
    (hn : ∀ z : ℂ, 0 < z.im → (a:ℂ) + 2*z*(b:ℂ) + z^2*(t:ℂ) ≠ 0) :
    b ^ 2 ≥ a * t := by
  by_contra! h
  have ht : t ≠ 0 := by intro e; rw [e, mul_zero] at h; nlinarith [sq_nonneg b]
  let y := Real.sqrt (a*t-b^2) / |t|
  have hy : 0 < y := div_pos (Real.sqrt_pos.2 (by linarith)) (abs_pos.2 ht)
  have hy2 : y^2*t^2 = a*t-b^2 := by
    dsimp [y]
    rw [div_pow, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ ht), Real.sq_sqrt (by linarith)]
  let z : ℂ := ⟨-b/t,y⟩
  apply hn z hy
  apply Complex.ext
  · simp [z, Complex.mul_re, Complex.add_re, Complex.mul_im, pow_two]
    field_simp [ht]
    nlinarith [hy2]
  · simp [z, Complex.mul_re, Complex.add_im, Complex.mul_im, pow_two]
    field_simp [ht]
    ring

theorem discriminant_of_nonvanishing (H : Nonvanishing) : discriminantBound := by
  intro n c hc x v hx _
  let u := variance x
  let B : Matrix (Fin n) (Fin n) ℝ := A x c
  change (v ⬝ᵥ B.mulVec u)^2 ≥ (v ⬝ᵥ B.mulVec v) * (u ⬝ᵥ B.mulVec u)
  apply disc_of_no_upper_zero
  intro z hz he
  let r := fun i => (v i : ℂ) + z*(u i : ℂ)
  have hr (i) : 0 < (r i).im := by
    have hu : 0 < u i := mul_pos (hx i).1 (sub_pos.mpr (hx i).2)
    simpa [r, Complex.add_im, Complex.mul_im] using mul_pos hz hu
  let d := n - c - 2
  have hd : c+d+2 = n := by dsimp [d]; omega
  have hpair := pair_as_form hd (fun i => (x i : ℂ)) r
  have hzero : r ⬝ᵥ Matrix.mulVec (A (fun i => (x i : ℂ)) c) r = 0 :=
    (expand_form x v u c z).trans he
  rw [hzero] at hpair
  exact H hd x hx r hr ((mul_eq_zero.mp hpair).resolve_left (by norm_num))

end TruncatedHalfPlane
