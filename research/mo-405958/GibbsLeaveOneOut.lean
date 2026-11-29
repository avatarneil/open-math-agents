import Mathlib

/-!
# Leave-one-out Gibbs means

For weights `w j = exp (β * x j)` with `β ≥ 0`, the average of the leave-one-out
Gibbs means is at most the full Gibbs mean.
-/

open Finset

namespace GibbsLeaveOneOut

/-- The Gibbs (softmax-weighted) mean of `x` over `S` at inverse temperature `β`. -/
noncomputable def softMean {ι : Type*} (x : ι → ℝ) (β : ℝ) (S : Finset ι) : ℝ :=
  (∑ j ∈ S, x j * Real.exp (β * x j)) / ∑ j ∈ S, Real.exp (β * x j)

theorem sum_softMean_erase_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hcard : 2 ≤ Fintype.card ι) :
    ∑ i, softMean x β (Finset.univ.erase i) ≤
      (Fintype.card ι : ℝ) * softMean x β Finset.univ := by
  set w : ι → ℝ := fun j => Real.exp (β * x j) with hw
  have wpos : ∀ j, 0 < w j := fun j => Real.exp_pos _
  set S0 := ∑ j, w j with hS0
  set A := ∑ j, x j * w j with hA
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hS0pos : 0 < S0 := Finset.sum_pos (fun j _ => wpos j) Finset.univ_nonempty
  -- S0 - w i > 0 since there is another index
  have hgap : ∀ i, 0 < S0 - w i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra h
      push Not at h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [h a, h b])
      omega
    rw [hS0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 < ∑ k ∈ Finset.univ.erase i, w k :=
      Finset.sum_pos (fun k _ => wpos k) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
    linarith
  set c : ι → ℝ := fun i => (S0 - w i)⁻¹ with hc
  -- monotonicity: (x i - x j) (c i - c j) ≥ 0
  have hmono : ∀ i j, 0 ≤ (x i - x j) * (c i - c j) := by
    intro i j
    have key : ∀ a b, x a ≤ x b → c a ≤ c b := by
      intro a b hab
      have : w a ≤ w b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hβ)
      exact inv_anti₀ (hgap b) (by linarith)
    rcases le_total (x i) (x j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [key i j h])
    · exact mul_nonneg (by linarith) (by linarith [key j i h])
  -- symmetrized double sum
  have hdouble : 0 ≤ ∑ i, ∑ j, w i * w j * ((x i - x j) * (c i - c j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (wpos i).le (wpos j).le) (hmono i j)
  have hexpand : ∑ i, ∑ j, w i * w j * ((x i - x j) * (c i - c j)) =
      2 * (S0 * ∑ i, w i * x i * c i - A * ∑ i, w i * c i) := by
    have e : ∀ i j, w i * w j * ((x i - x j) * (c i - c j)) =
        w j * (w i * x i * c i) + w i * (w j * x j * c j)
          - (x i * w i) * (w j * c j) - (x j * w j) * (w i * c i) := by
      intro i j; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [← hS0, ← hA]
    ring
  have hcov : 0 ≤ S0 * ∑ i, w i * x i * c i - A * ∑ i, w i * c i := by linarith
  -- pointwise identity for leave-one-out means
  have hM : softMean x β Finset.univ = A / S0 := rfl
  have hloo : ∀ i, softMean x β (Finset.univ.erase i) =
      A / S0 - w i * c i * (x i - A / S0) := by
    intro i
    have h1 : softMean x β (Finset.univ.erase i) = (A - x i * w i) / (S0 - w i) := by
      unfold softMean
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
        Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    rw [h1, hc]
    have := (hgap i).ne'
    field_simp
    ring
  simp only [hloo, hM, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hsum : ∑ i, w i * c i * (x i - A / S0) =
      (S0 * ∑ i, w i * x i * c i - A * ∑ i, w i * c i) / S0 := by
    rw [eq_div_iff hS0pos.ne', Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have : 0 ≤ ∑ i, w i * c i * (x i - A / S0) := by
    rw [hsum]; exact div_nonneg hcov hS0pos.le
  linarith

end GibbsLeaveOneOut

#print axioms GibbsLeaveOneOut.sum_softMean_erase_le
