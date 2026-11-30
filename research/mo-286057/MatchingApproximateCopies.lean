import MatchingExactEmbeddings
import Mathlib.Data.Real.Basic

/-!
# Relative tuple error transfers to prescribed copy expectations

The inverse image of one marked tuple determines whether its prescribed
edges appear. For each possible inverse image, compare its probability
with the uniform value and multiply by the nonnegative test. Summing
first over inverse images and then over red embeddings preserves the
same relative error.
-/

namespace MatchingApproximateCopies

open scoped BigOperators Classical
open MatchingConfigurationLaw (Matching Marked)
open MatchingCounterexample (fixed)
open MatchingPrescribedEdges (RedEmb)
open MatchingTupleObservables (realizes realizes_relabel)
open MatchingUniformEmbeddingLaw (copies)

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-- The weight of a specified ordered tuple mapping. -/
noncomputable def tupleMass (w : Equiv.Perm V → K) {t : ℕ} (x y : Marked V t) : K :=
  ∑ g : Equiv.Perm V, if g • x = y then w g else 0

/-- Relative bounds at one specified tuple size. -/
def RelativeAt (t : ℕ) (ε : K) (w : Equiv.Perm V → K) : Prop :=
  ∀ x y : Marked V t,
    (1 - ε) / ((Fintype.card V).descFactorial t : K) ≤ tupleMass w x y ∧
      tupleMass w x y ≤ (1 + ε) / ((Fintype.card V).descFactorial t : K)

/-- Relative bounds at all tuple sizes through `k`. -/
def RelativeUpTo (k : ℕ) (ε : K) (w : Equiv.Perm V → K) : Prop :=
  ∀ t ≤ k, RelativeAt t ε w

/-- Uniform permutation weights in the coefficient field. -/
noncomputable def uniform (V : Type*) [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Equiv.Perm V → K :=
  fun g => (MatchingExactEmbeddings.uniformWeight V g : K)

private theorem uniform_tupleMass {t : ℕ} (x y : Marked V t) :
    tupleMass (uniform V K) x y = 1 / ((Fintype.card V).descFactorial t : K) := by
  classical
  have h := MatchingExactEmbeddings.uniformWeight_exact (V := V) t t le_rfl x y
  have hc := congrArg (Rat.castHom K) h
  change (((∑ g : Equiv.Perm V,
    if g • x = y then MatchingExactEmbeddings.uniformWeight V g else (0 : ℚ)) : ℚ) : K) =
    ((1 / ((Fintype.card V).descFactorial t : ℚ) : ℚ) : K) at hc
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hc
  rw [tupleMass, ← hc]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g • x = y <;> simp [uniform, hg]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem inverse_tuple_expansion {t : ℕ} (w : Equiv.Perm V → K)
    (y : Marked V t) (F : Marked V t → K) :
    (∑ g : Equiv.Perm V, w g * F (g⁻¹ • y)) = ∑ x, tupleMass w x y * F x := by
  classical
  have split (g : Equiv.Perm V) : w g * F (g⁻¹ • y) =
      ∑ x, (if g • x = y then w g else 0) * F x := by
    simp only [smul_eq_iff_eq_inv_smul]
    simp [ite_mul]
  simp_rw [split]
  rw [Finset.sum_comm]
  simp only [tupleMass, Finset.sum_mul]

/-- Nonnegative tests of the inverse images of one ordered tuple inherit
the same relative bounds on their expectations. -/
theorem inverse_tuple_mean_bounds {t : ℕ} {w : Equiv.Perm V → K} {ε : K}
    (hw : RelativeAt t ε w) (y : Marked V t) (F : Marked V t → K)
    (hF : ∀ x, 0 ≤ F x) :
    let u := ∑ g : Equiv.Perm V, uniform V K g * F (g⁻¹ • y)
    let e := ∑ g : Equiv.Perm V, w g * F (g⁻¹ • y)
    (1 - ε) * u ≤ e ∧ e ≤ (1 + ε) * u := by
  dsimp only
  rw [inverse_tuple_expansion w, inverse_tuple_expansion (uniform V K)]
  simp only [Finset.mul_sum, ← mul_assoc, uniform_tupleMass, mul_one_div]
  exact ⟨Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw x y).1 (hF x),
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw x y).2 (hF x)⟩

private noncomputable def vertexLabels (t : ℕ) : Fin (2 * t) ≃ Fin t × Bool :=
  (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])).symm

private theorem edge_test_agrees {m t : ℕ} (C : Matching (Fin t × Bool))
    (B : Matching (Fin m × Bool)) (e : RedEmb t m) :
    let v := vertexLabels t
    let y : Marked (Fin m × Bool) (2 * t) := ⟨v.toEmbedding.trans e.val⟩
    let p := fun i => v.symm (C.val (v i))
    realizes B p y ↔ ∀ x, B.val (e.val x) = e.val (C.val x) := by
  dsimp only
  unfold realizes
  constructor
  · intro h x
    obtain ⟨i, rfl⟩ := (vertexLabels t).surjective x
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      using h i
  · intro h i
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      using h (vertexLabels t i)

/-- Probability of completing one prescribed red embedding, compared with
the same event under the uniform permutation law. -/
theorem mean_one_copy {m t : ℕ} (C : Matching (Fin t × Bool)) (e : RedEmb t m)
    {w : Equiv.Perm (Fin m × Bool) → K} {ε : K} (hw : RelativeAt (2 * t) ε w) :
    let unif := ∑ g : Equiv.Perm (Fin m × Bool),
      if ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x)
      then uniform (Fin m × Bool) K g else 0
    let obs := ∑ g : Equiv.Perm (Fin m × Bool),
      if ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x) then w g else 0
    (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif := by
  classical
  let v := vertexLabels t
  let y : Marked (Fin m × Bool) (2 * t) := ⟨v.toEmbedding.trans e.val⟩
  let p := fun i => v.symm (C.val (v i))
  let F (x : Marked (Fin m × Bool) (2 * t)) : K := if realizes (fixed m) p x then 1 else 0
  have hF (x) : 0 ≤ F x := by
    by_cases hx : realizes (fixed m) p x <;> simp [F, hx]
  have h := inverse_tuple_mean_bounds hw y F hF
  have he (g : Equiv.Perm (Fin m × Bool)) :
      realizes (fixed m) p (g⁻¹ • y) ↔ ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x) :=
    (realizes_relabel (fixed m) g p y).symm.trans (edge_test_agrees C (g • fixed m) e)
  simpa only [F, he, mul_ite, mul_one, mul_zero] using h

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_copies_as_events {m t : ℕ} (C : Matching (Fin t × Bool))
    (w : Equiv.Perm (Fin m × Bool) → K) :
    (∑ g, w g * (copies C (g • fixed m) : K)) =
      ∑ e : RedEmb t m, ∑ g : Equiv.Perm (Fin m × Bool),
        if ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x) then w g else 0 := by
  classical
  have hcopy (B : Matching (Fin m × Bool)) : (copies C B : K) =
      ∑ e : RedEmb t m, if ∀ x, B.val (e.val x) = e.val (C.val x) then 1 else 0 := by
    unfold copies
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  simp_rw [hcopy, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  exact Finset.sum_comm

private theorem uniform_copies {m t : ℕ} (C : Matching (Fin t × Bool)) :
    (∑ g, uniform (Fin m × Bool) K g * (copies C (g • fixed m) : K)) =
      (∑ B : Matching (Fin m × Bool), (copies C B : K)) /
        (Fintype.card (Matching (Fin m × Bool)) : K) := by
  have h := MatchingUniformImage.expectation_canonical (m := m)
    (fun B : Matching (Fin m × Bool) => (copies C B : ℚ))
  have hc := congrArg (Rat.castHom K) h
  change (((∑ g : Equiv.Perm (Fin m × Bool), (copies C (g • fixed m) : ℚ)) /
      Fintype.card (Equiv.Perm (Fin m × Bool)) : ℚ) : K) =
      (((∑ B : Matching (Fin m × Bool), (copies C B : ℚ)) /
        Fintype.card (Matching (Fin m × Bool)) : ℚ) : K) at hc
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast] at hc
  simp only [uniform, MatchingExactEmbeddings.uniformWeight, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, one_div_mul_eq_div]
  rw [← Finset.sum_div]
  exact hc

/-- Matching copy expectations are within the same relative error as the
`2t`-tuple marginals. This holds for real and rational weights. -/
theorem expected_copies_bounds {m t : ℕ} (C : Matching (Fin t × Bool))
    {w : Equiv.Perm (Fin m × Bool) → K} {ε : K} (hw : RelativeAt (2 * t) ε w) :
    let unif := (∑ B : Matching (Fin m × Bool), (copies C B : K)) /
      (Fintype.card (Matching (Fin m × Bool)) : K)
    let obs := ∑ g, w g * (copies C (g • fixed m) : K)
    (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif := by
  dsimp only
  rw [← uniform_copies C, sum_copies_as_events C w,
    sum_copies_as_events C (uniform (Fin m × Bool) K)]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (mean_one_copy C e hw).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (mean_one_copy C e hw).2

set_option maxHeartbeats 900000 in
/-- The reference copy mean is the central-binomial ratio when `t ≤ m`. -/
theorem expected_copies_bounds_ratio {m t : ℕ} (ht : t ≤ m) (C : Matching (Fin t × Bool))
    {w : Equiv.Perm (Fin m × Bool) → K} {ε : K} (hw : RelativeAt (2 * t) ε w) :
    let unif := (MatchingProfileLaw.ratio m t : K)
    let obs := ∑ g, w g * (copies C (g • fixed m) : K)
    (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif := by
  have hu : (∑ B : Matching (Fin m × Bool), (copies C B : K)) /
      (Fintype.card (Matching (Fin m × Bool)) : K) = (MatchingProfileLaw.ratio m t : K) := by
    let e : Matching (Fin m × Bool) ≃ MatchingActualProfile.Matching (Fin m × Bool) :=
      Equiv.refl _
    have hsum : (∑ B : Matching (Fin m × Bool), (copies C B : ℚ)) =
        (∑ B : MatchingActualProfile.Matching (Fin m × Bool), (copies C B : ℚ)) :=
      e.sum_comp (fun B => (copies C B : ℚ))
    have hcard := Fintype.card_congr e
    have hq : (∑ B : Matching (Fin m × Bool), (copies C B : ℚ)) /
        (Fintype.card (Matching (Fin m × Bool)) : ℚ) = MatchingProfileLaw.ratio m t := by
      rw [hsum, hcard]
      exact MatchingUniformEmbeddingLaw.expected_copies ht C
    have h := congrArg (fun u : ℚ => (u : K)) hq
    simpa only [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast] using h
  have h := expected_copies_bounds C hw
  dsimp only at h ⊢
  rwa [hu] at h

end MatchingApproximateCopies
