import MatchingCounterexample
import MatchingUniformImage

/-! # Exact tuple uniformity determines observations on preimages

An observation depending on the inverse images of a single labelled tuple
has the same expectation under every exactly uniform tuple law. Summing
such observations also allows an arbitrary deterministic condition on each
target tuple, such as the prescribed red edges of a cycle embedding.
-/

namespace MatchingTupleObservables

open MatchingConfigurationLaw MatchingCounterexample
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}

theorem inverse_tuple_mean {w : Equiv.Perm V → ℚ} (hw : ExactUpTo k w) (ht : t ≤ k)
    (y : Marked V t) (F : Marked V t → ℚ) :
    (∑ g : Equiv.Perm V, w g * F (g⁻¹ • y)) =
      (∑ x, F x) / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  have split (g : Equiv.Perm V) : w g * F (g⁻¹ • y) =
      ∑ x, (if g • x = y then w g else 0) * F x := by
    simp only [smul_eq_iff_eq_inv_smul]
    simp [ite_mul]
  simp_rw [split]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hw t ht _ y, one_div]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Summation over all marked red configurations with arbitrary target weights. -/
theorem summed_inverse_tuple_mean {w : Equiv.Perm V → ℚ} (hw : ExactUpTo k w) (ht : t ≤ k)
    (F : Marked V t → Marked V t → ℚ) :
    (∑ g : Equiv.Perm V, w g * ∑ y : Marked V t, F y (g⁻¹ • y)) =
      ∑ y, (∑ x, F y x) / ((Fintype.card V).descFactorial t : ℚ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => inverse_tuple_mean hw ht y (F y)

/-- A prescribed partner relation on the tuple; the test may contain cycles. -/
def realizes (B : Matching V) (p : Fin t → Fin t) (y : Marked V t) : Prop :=
  ∀ i, B.val (y.embedding i) = y.embedding (p i)

theorem realizes_relabel (R : Matching V) (g : Equiv.Perm V)
    (p : Fin t → Fin t) (y : Marked V t) :
    realizes (g • R) p y ↔ realizes R p (g⁻¹ • y) := by
  unfold realizes
  apply forall_congr'
  intro i
  exact g.apply_eq_iff_eq_symm_apply

/-- Any exact tuple law gives the same probability to specified blue edges. -/
theorem mean_realizes {w : Equiv.Perm V → ℚ} (hw : ExactUpTo k w) (ht : t ≤ k)
    (R : Matching V) (p : Fin t → Fin t) (y : Marked V t) :
    (∑ g : Equiv.Perm V, if realizes (g • R) p y then w g else 0) =
      (∑ x : Marked V t, if realizes R p x then (1 : ℚ) else 0) /
        ((Fintype.card V).descFactorial t : ℚ) := by
  simpa only [realizes_relabel, mul_ite, mul_one, mul_zero] using
    inverse_tuple_mean hw ht y (fun x => if realizes R p x then 1 else 0)

end MatchingTupleObservables
