import Mathlib

namespace TruncatedPayoff

open Polynomial

noncomputable def payoff (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun r => ((min r k : ℕ) : ℝ) • LinearMap.id)

lemma payoff_monomial (k r : ℕ) (a : ℝ) :
    payoff k (monomial r a) = ((min r k : ℕ) : ℝ) * a := by
  simp [payoff, Polynomial.lsum, smul_eq_mul]

/-- The mixed second derivative of the expected capped sum extracts exactly
one coefficient of the success-count polynomial for the remaining trials. -/
theorem second_difference (k : ℕ) (p : ℝ[X]) :
    payoff (k+1) ((X-1)^2 * p) = -p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, coeff_add, neg_add]
  | monomial r a =>
    have split : (X-1)^2 * monomial r a =
        X^2 * monomial r a - X * monomial r a - X * monomial r a + monomial r a := by ring
    rw [split, X_pow_mul_monomial, X_mul_monomial, map_add, map_sub, map_sub,
      payoff_monomial, payoff_monomial, payoff_monomial, coeff_monomial]
    rcases lt_trichotomy r k with h | rfl | h
    · have h2 : r + 2 ≤ k + 1 := by omega
      have h1 : r + 1 ≤ k + 1 := by omega
      have h0 : r ≤ k + 1 := by omega
      simp only [min_eq_left h2, min_eq_left h1, min_eq_left h0, if_neg h.ne, neg_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    · simp only [min_eq_right (show r+1 ≤ r+2 by omega), min_self, min_eq_left (show r ≤ r+1 by omega), if_true, Nat.cast_add, Nat.cast_one]
      ring
    · have h2 : k + 1 ≤ r + 2 := by omega
      have h1 : k + 1 ≤ r + 1 := by omega
      have h0 : k + 1 ≤ r := by omega
      simp only [min_eq_right h2, min_eq_right h1, min_eq_right h0, if_neg h.ne', neg_zero]
      ring


/-- Powers of X record the number of successes. -/
theorem payoff_prod {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    payoff k (∏ i, (C (x i) * X + C (1-x i))) =
      ∑ S : Finset (Fin n), (min S.card k : ℕ) * ∏ i, if i ∈ S then x i else 1-x i := by
  classical
  rw [Fintype.prod_add, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  have pw := Finset.prod_piecewise Finset.univ S x (fun i => 1-x i)
  simp only [Finset.piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff] at pw
  rw [pw, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod]
  rw [mul_right_comm, ← map_mul, C_mul_X_pow_eq_monomial, payoff_monomial]

/-- The fixed-mean restriction turns the real-rootedness inequality into
the required sign of a tangent quadratic form. -/
theorem tangent_nonpos {α : Type*} [Fintype α] (A : Matrix α α ℝ) (u v : α → ℝ)
    (hdisc : (v ⬝ᵥ (A.mulVec u)) ^ 2 ≥ (v ⬝ᵥ (A.mulVec v)) * (u ⬝ᵥ (A.mulVec u)))
    (hpos : 0 < u ⬝ᵥ (A.mulVec u)) (htan : ∑ i, v i = 0)
    (hrow : ∃ b : ℝ, ∀ i, (A.mulVec u) i = b) : v ⬝ᵥ (A.mulVec v) ≤ 0 := by
  obtain ⟨b, hb⟩ := hrow
  have hzero : v ⬝ᵥ (A.mulVec u) = 0 := by
    simp only [dotProduct, hb, ← Finset.sum_mul, htan, zero_mul]
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hdisc
  exact nonpos_of_mul_nonpos_left hdisc hpos

end TruncatedPayoff


namespace TruncatedPolynomialLine

open Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The second formal derivative along an affine path in a finite product has
one summand for each ordered pair of distinct factors. -/
theorem second_derivative (s : Finset ι) (a b : ι → R) (t : R) :
    (((∏ i ∈ s, (C (a i) + C (b i) * X))).derivative.derivative).eval t =
      ∑ i ∈ s, ∑ j ∈ s.erase i, (b i * b j) *
        ∏ l ∈ (s.erase i).erase j, (a l + b l * t) := by
  classical
  simp only [derivative_prod_finset, derivative_add, derivative_C, derivative_mul,
    derivative_X, zero_mul, zero_add, mul_one, derivative_sum, mul_zero, add_zero,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TruncatedPolynomialLine

namespace TruncatedPolynomialLine

open Polynomial

/-- Apply a linear payoff to each coefficient of a polynomial path. -/
noncomputable def project (L : ℝ[X] →ₗ[ℝ] ℝ) : (ℝ[X])[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum fun n => (Polynomial.monomial n).comp L

theorem project_monomial (L : ℝ[X] →ₗ[ℝ] ℝ) (r : ℕ) (a : ℝ[X]) :
    project L (monomial r a) = monomial r (L a) := by
  simp [project, Polynomial.lsum]

theorem project_derivative (L : ℝ[X] →ₗ[ℝ] ℝ) (p : (ℝ[X])[X]) :
    project L p.derivative = (project L p).derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial, project_monomial, project_monomial, derivative_monomial]
    congr 1
    simp only [← nsmul_eq_mul', map_nsmul]

theorem project_eval (L : ℝ[X] →ₗ[ℝ] ℝ) (p : (ℝ[X])[X]) (t : ℝ) :
    (project L p).eval t = L (p.eval (C t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [project_monomial, eval_monomial, eval_monomial, ← map_pow, mul_comm a,
      ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

end TruncatedPolynomialLine


namespace TruncatedPayoff

open Polynomial TruncatedPolynomialLine

/-- A line in the success probabilities gives one scalar polynomial. Its
second derivative at each parameter is the weighted double sum of the
probabilities of exactly k successes after two trials have been omitted. -/
theorem line_curvature {n : ℕ} (k : ℕ) (x v : Fin n → ℝ) :
    ∃ p : ℝ[X],
      (∀ t : ℝ, p.eval t = ∑ S : Finset (Fin n), (min S.card (k+1) : ℕ) *
        ∏ i : Fin n, if i ∈ S then x i + v i*t else 1-(x i + v i*t)) ∧
      ∀ t : ℝ, p.derivative.derivative.eval t =
        -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (v i * v j) *
          ((∏ l ∈ (Finset.univ.erase i).erase j,
            (C (x l + v l*t) * X + C (1-(x l + v l*t)))) : ℝ[X]).coeff k) := by
  classical
  let a : Fin n → ℝ[X] := fun i => C (x i) * X + C (1-x i)
  let b : Fin n → ℝ[X] := fun i => C (v i) * (X-1)
  let path : (ℝ[X])[X] := ∏ i, (C (a i) + C (b i) * X)
  have factor (i : Fin n) (t : ℝ) :
      a i + b i * C t = C (x i+v i*t) * X + C (1-(x i+v i*t)) := by
    simp only [a, b, map_add, map_sub, map_mul, map_one]
    ring
  refine ⟨project (payoff (k+1)) path, ?_, ?_⟩
  · intro t
    rw [project_eval]
    simp only [path, eval_prod, eval_add, eval_mul, eval_C, eval_X, factor, payoff_prod]
  · intro t
    rw [← project_derivative, ← project_derivative, project_eval]
    change payoff (k+1) (((∏ i, (C (a i) + C (b i) * X))).derivative.derivative.eval (C t)) = _
    rw [second_derivative]
    simp only [map_sum, factor, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have B : b i * b j = C (v i * v j) * (X-1)^2 := by
      simp only [b, map_mul]
      ring
    rw [B, mul_assoc, ← smul_eq_C_mul, map_smul, second_difference, smul_eq_mul, mul_neg]

end TruncatedPayoff
