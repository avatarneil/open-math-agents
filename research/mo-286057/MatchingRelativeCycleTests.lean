import MatchingRelativeFalling

/-!
# Relative bounds for individual and paired short-cycle counts

One coordinate of a profile gives a single count or a falling factorial.
Two distinct coordinates give the product of the corresponding counts.
The hypotheses below are precisely the weighted profile cutoffs.
-/

open scoped BigOperators Classical
open Finset

namespace MatchingRelativeCycleTests

open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingProfileLaw (Profile size size_single intensity ratio)
open MatchingSharpLower (widthCount widthCount_eq_referenceShort centralRatio_eq_momentRatio)
open MatchingCapLower (momentRatio)
open MatchingRelativeFalling (fallingTest fallingMean referenceFalling RelativeFallingMoments)

private theorem prod_single_eval {r : ℕ} {M : Type*} [CommMonoid M]
    (i : Fin r) (n : ℕ) (f : Fin r → ℕ → M) (hf : ∀ l, f l 0 = 1) :
    (∏ l, f l ((Finsupp.single i n : Profile r) l)) = f i n := by
  rw [prod_eq_single i]
  · simp
  · intro l _ hl
    simp [Ne.symm hl, hf]
  · simp

private theorem prod_pair_eval {r : ℕ} {M : Type*} [CommMonoid M]
    (i j : Fin r) (hij : i ≠ j) (f : Fin r → ℕ → M) (hf : ∀ l, f l 0 = 1) :
    (∏ l, f l ((Finsupp.single i 1 + Finsupp.single j 1 : Profile r) l)) = f i 1 * f j 1 := by
  rw [prod_eq_mul i j hij]
  · simp [hij, Ne.symm hij]
  · intro l _ hl
    simp [Ne.symm hl.1, Ne.symm hl.2, hf]
  · simp
  · simp

private theorem exists_index {r i : ℕ} (hi : 0 < i) (hir : i ≤ r) :
    ∃ fi : Fin r, fi.val + 1 = i :=
  ⟨⟨i - 1, by omega⟩, by simp only; omega⟩

private theorem intensity_eq {r i : ℕ} (fi : Fin r) (hfi : fi.val + 1 = i) :
    intensity fi = 1 / (2 * (i : ℚ)) := by
  rw [intensity, show (fi.val : ℚ) + 1 = i by exact_mod_cast hfi]

private theorem reference_of_profile {m r s : ℕ} (a : Profile r) (hs : size a = s)
    (hsm : s ≤ m) (c : ℚ) (hc : (∏ j : Fin r, intensity j ^ a j) = c) :
    referenceFalling m a = (c : ℝ) * (momentRatio m s : ℝ) := by
  change ((∏ j : Fin r, intensity j ^ a j : ℚ) : ℝ) * (ratio m (size a) : ℝ) = _
  rw [hc, hs, centralRatio_eq_momentRatio m s hsm]

private theorem bounds_of_profile {m r : ℕ} {ε : ℝ} {w : Equiv.Perm (Vertices m) → ℝ}
    (hw : RelativeFallingMoments m r ε w) (a : Profile r) (ha : size a ≤ r)
    (X : Equiv.Perm (Vertices m) → ℝ) (R : ℝ)
    (hX : ∀ g, fallingTest a (g • fixed m) = X g) (hR : referenceFalling m a = R) :
    (1 - ε) * R ≤ (∑ g, w g * X g) ∧ (∑ g, w g * X g) ≤ (1 + ε) * R := by
  simpa only [fallingMean, hX, hR] using hw a ha

/-- Width `i` has its first moment within the same relative error. -/
theorem cycle_first {m r : ℕ} (hrm : r ≤ m) {ε : ℝ} {w : Equiv.Perm (Vertices m) → ℝ}
    (hw : RelativeFallingMoments m r ε w) {i : ℕ} (hi : 0 < i) (hir : i ≤ r) :
    let obs := ∑ g, w g * (widthCount (g • fixed m) i : ℝ)
    let unif := (momentRatio m i : ℝ) / (2 * i)
    (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif := by
  obtain ⟨fi, hfi⟩ := exists_index hi hir
  let a : Profile r := Finsupp.single fi 1
  have hsize : size a = i := by simp [a, hfi]
  apply bounds_of_profile hw a (hsize ▸ hir)
  · intro g
    unfold fallingTest a
    rw [prod_single_eval fi 1
      (fun l n => ((MatchingSharpLaw.referenceShort (g • fixed m) l).descFactorial n : ℝ))
      (by simp)]
    rw [Nat.descFactorial_one, ← widthCount_eq_referenceShort, hfi]
  · rw [reference_of_profile a hsize (hir.trans hrm) (1 / (2 * (i : ℚ))) (by
      unfold a
      rw [prod_single_eval fi 1 (fun l n => intensity l ^ n) (by simp), pow_one, intensity_eq fi hfi])]
    push_cast
    ring

/-- Two distinct cycles of the same width give the second falling factorial. -/
theorem cycle_diag {m r : ℕ} (hrm : r ≤ m) {ε : ℝ} {w : Equiv.Perm (Vertices m) → ℝ}
    (hw : RelativeFallingMoments m r ε w) {i : ℕ} (hi : 0 < i) (hir : 2 * i ≤ r) :
    let obs := ∑ g, w g * ((widthCount (g • fixed m) i).descFactorial 2 : ℝ)
    let unif := (momentRatio m (2 * i) : ℝ) / (4 * i * i)
    (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif := by
  obtain ⟨fi, hfi⟩ := exists_index hi (show i ≤ r by omega)
  let a : Profile r := Finsupp.single fi 2
  have hsize : size a = 2 * i := by simp [a, hfi, mul_comm]
  apply bounds_of_profile hw a (hsize ▸ hir)
  · intro g
    unfold fallingTest a
    rw [prod_single_eval fi 2
      (fun l n => ((MatchingSharpLaw.referenceShort (g • fixed m) l).descFactorial n : ℝ))
      (by simp)]
    rw [← widthCount_eq_referenceShort, hfi]
  · rw [reference_of_profile a hsize (hir.trans hrm) ((1 / (2 * (i : ℚ))) ^ 2) (by
      unfold a
      rw [prod_single_eval fi 2 (fun l n => intensity l ^ n) (by simp), intensity_eq fi hfi])]
    push_cast
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    field_simp
    ring

/-- Distinct widths give the mixed second moment. -/
theorem cycle_off {m r : ℕ} (hrm : r ≤ m) {ε : ℝ} {w : Equiv.Perm (Vertices m) → ℝ}
    (hw : RelativeFallingMoments m r ε w) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hij : i ≠ j) (hrij : i + j ≤ r) :
    let obs := ∑ g, w g * ((widthCount (g • fixed m) i : ℝ) * (widthCount (g • fixed m) j : ℝ))
    let unif := (momentRatio m (i + j) : ℝ) / (4 * i * j)
    (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif := by
  obtain ⟨fi, hfi⟩ := exists_index hi (show i ≤ r by omega)
  obtain ⟨fj, hfj⟩ := exists_index hj (show j ≤ r by omega)
  have hne : fi ≠ fj := fun h => hij (by rw [← hfi, ← hfj, h])
  let a : Profile r := Finsupp.single fi 1 + Finsupp.single fj 1
  have hsize : size a = i + j := by simp [a, MatchingProfileLaw.size_add, hfi, hfj]
  apply bounds_of_profile hw a (hsize ▸ hrij)
  · intro g
    unfold fallingTest a
    rw [prod_pair_eval fi fj hne
      (fun l n => ((MatchingSharpLaw.referenceShort (g • fixed m) l).descFactorial n : ℝ))
      (by simp)]
    simp only [Nat.descFactorial_one, ← widthCount_eq_referenceShort, hfi, hfj]
  · rw [reference_of_profile a hsize (hrij.trans hrm)
      ((1 / (2 * (i : ℚ))) * (1 / (2 * (j : ℚ)))) (by
        unfold a
        rw [prod_pair_eval fi fj hne (fun l n => intensity l ^ n) (by simp),
          pow_one, pow_one, intensity_eq fi hfi, intensity_eq fj hfj])]
    push_cast
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    field_simp
    ring

end MatchingRelativeCycleTests
