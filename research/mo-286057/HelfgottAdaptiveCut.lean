import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Arithmetic and finite probability steps for adaptive fixed-cut exposure. -/

namespace HelfgottAdaptiveCut

open scoped BigOperators

/-- Each anchor except possibly the last spends at least one forward test. -/
theorem forward_budget (anchors tests m : ℕ) (hr : anchors + tests = m)
    (ha : anchors ≤ tests + 1) : m / 2 ≤ tests := by omega

/-- Each anchor permits at most two forward tests. -/
theorem earlier_exposure (anchors j r : ℕ) (hr : r = anchors + j - 1)
    (hj : 0 < j) (ha : j ≤ 2 * anchors) :
    j - 1 + (j + 1) / 2 ≤ r := by omega

/-- The success fraction of a forward query decreases with exposure. -/
theorem forward_fraction_decreasing {n t s r : ℝ} (hst : s ≤ r)
    (ht : t ≤ n) (hr : r < n) :
    (t - r) / (n - r) ≤ (t - s) / (n - s) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr ht)]

/-- An equation query's surviving branches. A forward test spends one of the
promised tests and can lose mass. An inverse query spends none. -/
inductive QueryTree (q : ℝ) : ℕ → Type
  | accept : QueryTree q 0
  | reject (d : ℕ) : QueryTree q d
  | inverse {d b : ℕ} (weight : Fin b → ℝ)
      (nonneg : ∀ i, 0 ≤ weight i) (total : ∑ i, weight i ≤ 1)
      (child : Fin b → QueryTree q d) : QueryTree q d
  | forward {d b : ℕ} (weight : Fin b → ℝ)
      (nonneg : ∀ i, 0 ≤ weight i) (total : ∑ i, weight i ≤ q)
      (child : Fin b → QueryTree q d) : QueryTree q (d + 1)

noncomputable def QueryTree.mass {q : ℝ} {d : ℕ} : QueryTree q d → ℝ
  | .accept => 1
  | .reject _ => 0
  | .inverse w _ _ child => ∑ i, w i * (child i).mass
  | .forward w _ _ child => ∑ i, w i * (child i).mass

theorem QueryTree.mass_le {q : ℝ} (hq : 0 ≤ q) {d : ℕ}
    (tree : QueryTree q d) : tree.mass ≤ q ^ d := by
  induction tree with
  | accept => simp [QueryTree.mass]
  | reject d => exact pow_nonneg hq d
  | @inverse d b w hw hsum child ih =>
    simp only [QueryTree.mass]
    calc
      ∑ i, w i * (child i).mass ≤ ∑ i, w i * q ^ d :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)
      _ = (∑ i, w i) * q ^ d := (Finset.sum_mul ..).symm
      _ ≤ q ^ d := by
        simpa using mul_le_mul_of_nonneg_right hsum (pow_nonneg hq d)
  | @forward d b w hw hsum child ih =>
    simp only [QueryTree.mass]
    calc
      ∑ i, w i * (child i).mass ≤ ∑ i, w i * q ^ d :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)
      _ = (∑ i, w i) * q ^ d := (Finset.sum_mul ..).symm
      _ ≤ q ^ (d + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hsum (pow_nonneg hq d)

/-- Sum the per-cylinder comparison over disjoint accepting cylinders. -/
theorem transfer {Ω I : Type*} [DecidableEq Ω]
    (leaves : Finset I) (cylinder : I → Finset Ω)
    (law uniform : Ω → ℝ) (c : ℝ)
    (hd : (leaves : Set I).PairwiseDisjoint cylinder)
    (h : ∀ i ∈ leaves, ∑ x ∈ cylinder i, law x ≤ c * ∑ x ∈ cylinder i, uniform x) :
    ∑ x ∈ leaves.biUnion cylinder, law x ≤ c * ∑ x ∈ leaves.biUnion cylinder, uniform x := by
  rw [Finset.sum_biUnion hd, Finset.sum_biUnion hd, Finset.mul_sum]
  exact Finset.sum_le_sum h

end HelfgottAdaptiveCut
