import MatchingSharpMoments
import MatchingApproximateCopies

/-!
# Relative bounds for short-cycle falling factorial moments

A prescribed profile copy count is its falling factorial test multiplied by
the number of possible starting vertices. This factor is strictly positive
and independent of the sampled matching, so the relative error stays the same
after removing it.
-/

open scoped BigOperators Classical

namespace MatchingRelativeFalling

open MatchingConfigurationLaw (Matching)
open MatchingConcreteSurgery (Vertices)
open MatchingProfileLaw (Profile size intensity ratio)
open MatchingSharpLaw (referenceShort)
open MatchingCounterexample (fixed)
open MatchingEmbeddingTransport (profileMatching)
open MatchingUniformEmbeddingLaw (copies)

/-- The product of falling factorials of the short-cycle counts. -/
noncomputable def fallingTest {m r : ℕ} (a : Profile r) (B : Matching (Vertices m)) : ℝ :=
  ∏ j : Fin r, ((referenceShort B j).descFactorial (a j) : ℝ)

/-- The falling factorial test averaged with respect to the permutation weights. -/
noncomputable def fallingMean {m r : ℕ} (a : Profile r)
    (w : Equiv.Perm (Vertices m) → ℝ) : ℝ :=
  ∑ g, w g * fallingTest a (g • fixed m)

private noncomputable def scale {r : ℕ} (a : Profile r) : ℝ :=
  ((∏ j : Fin r, intensity j ^ a j : ℚ) : ℝ)

/-- The falling factorial mean under uniform matching. -/
noncomputable def referenceFalling {r : ℕ} (m : ℕ) (a : Profile r) : ℝ :=
  scale a * (ratio m (size a) : ℝ)

/-- Relative bounds on all short-cycle falling factorial moments of weighted degree at most `r`. -/
def RelativeFallingMoments (m r : ℕ) (ε : ℝ) (w : Equiv.Perm (Vertices m) → ℝ) : Prop :=
  ∀ a : Profile r, size a ≤ r →
    (1 - ε) * referenceFalling m a ≤ fallingMean a w ∧
      fallingMean a w ≤ (1 + ε) * referenceFalling m a

/-- The reference formula is the actual mean of the test over all blue matchings. -/
theorem referenceFalling_eq_uniform {m r : ℕ} (hm : r ≤ m) (a : Profile r)
    (ha : size a ≤ r) :
    referenceFalling m a =
      (∑ B : Matching (Vertices m), fallingTest a B) /
        (Fintype.card (Matching (Vertices m)) : ℝ) := by
  have hq := MatchingSharpMoments.uniform_falling_moments hm a ha
  have h := congrArg (Rat.castHom ℝ) hq
  change ((((∑ B : Matching (Vertices m), ∏ j : Fin r,
        ((referenceShort B j).descFactorial (a j) : ℚ)) /
      (Fintype.card (Matching (Vertices m)) : ℚ)) : ℚ) : ℝ) =
    (((∏ j : Fin r, intensity j ^ a j) * ratio m (size a) : ℚ) : ℝ) at h
  simpa only [fallingTest, referenceFalling, scale, Rat.cast_div, Rat.cast_sum,
    Rat.cast_prod, Rat.cast_natCast, Rat.cast_mul] using h.symm

private theorem scale_pos {r : ℕ} (a : Profile r) : 0 < scale a := by
  exact Rat.cast_pos_of_pos (Finset.prod_pos fun j _ => pow_pos (MatchingProfileLaw.intensity_pos j) _)

private theorem fallingTest_eq_scaled_copies {m r : ℕ} (a : Profile r) (B : Matching (Vertices m)) :
    fallingTest a B = scale a * (copies (profileMatching a) B : ℝ) := by
  have hq := MatchingEmbeddingMoment.remove_root_choices a _ _
    (MatchingSharpMoments.cast_copies_profile a B)
  have h := congrArg (Rat.castHom ℝ) hq
  change (((∏ j : Fin r, ((referenceShort B j).descFactorial (a j) : ℚ)) : ℚ) : ℝ) =
    (((∏ j : Fin r, intensity j ^ a j) * (copies (profileMatching a) B : ℚ) : ℚ) : ℝ) at h
  simpa only [fallingTest, scale, Rat.cast_prod, Rat.cast_mul, Rat.cast_natCast] using h

private theorem fallingMean_eq_scaled_copies {m r : ℕ} (a : Profile r)
    (w : Equiv.Perm (Vertices m) → ℝ) :
    fallingMean a w =
      scale a * ∑ g, w g * (copies (profileMatching a) (g • fixed m) : ℝ) := by
  rw [fallingMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [fallingTest_eq_scaled_copies, mul_left_comm]

/-- Relative bounds on prescribed-profile copies imply the same relative
bounds on falling factorial moments. -/
theorem relativeFallingMoments_of_copy_bounds {m r : ℕ} {ε : ℝ}
    {w : Equiv.Perm (Vertices m) → ℝ}
    (hc : ∀ a : Profile r, size a ≤ r →
      let obs := ∑ g, w g * (copies (profileMatching a) (g • fixed m) : ℝ)
      let unif := (ratio m (size a) : ℝ)
      (1 - ε) * unif ≤ obs ∧ obs ≤ (1 + ε) * unif) :
    RelativeFallingMoments m r ε w := by
  intro a ha
  have h := hc a ha
  dsimp only at h
  rw [fallingMean_eq_scaled_copies, referenceFalling]
  have hscale := (scale_pos a).le
  exact ⟨by simpa only [mul_left_comm (scale a) (1 - ε)] using
      mul_le_mul_of_nonneg_left h.1 hscale,
    by simpa only [mul_left_comm (scale a) (1 + ε)] using
      mul_le_mul_of_nonneg_left h.2 hscale⟩

/-- Relative tuple marginals through size `k` imply relative falling
factorial moments through weighted degree `r`, provided `2*r ≤ k`. -/
theorem relativeFallingMoments_of_relativeUpTo {m r k : ℕ} (hm : r ≤ m) (hk : 2 * r ≤ k)
    {ε : ℝ} {w : Equiv.Perm (Vertices m) → ℝ}
    (hw : MatchingApproximateCopies.RelativeUpTo k ε w) :
    RelativeFallingMoments m r ε w := by
  apply relativeFallingMoments_of_copy_bounds
  intro a ha
  exact MatchingApproximateCopies.expected_copies_bounds_ratio (ha.trans hm) (profileMatching a)
    (hw (2 * size a) (by omega))

end MatchingRelativeFalling
