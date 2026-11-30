import MatchingActualProfile
import MatchingProfileLaw

/-!
# Normalization of the expected number of prescribed alternating-cycle embeddings

The expected number can be counted by placing the source red pairs first
and completing the prescribed blue pairs, or by choosing oriented target
cycles. This module records the rational normalization common to both counts.
-/

namespace MatchingEmbeddingMoment

open MatchingProfileLaw
open scoped BigOperators

def matchings (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, (2*i+1)

theorem matchings_pos (m : ℕ) : 0 < matchings m :=
  Finset.prod_pos (fun _ _ => by omega)

theorem central_eq (m : ℕ) : MatchingMomentInversion.centralMoment m =
    (matchings m : ℚ) / (2^m * (m.factorial : ℚ)) := by
  change MatchingUniformMoments.centralMoment m = _
  rw [MatchingActualProfile.centralMoment_eq_ewens]
  unfold MatchingActualProfile.ewens matchings
  push_cast
  simp only [add_comm (1 : ℚ)]

/-- The uniform expectation of ordered embeddings computed from the complement
matching count is the central-binomial ratio used by the profile construction. -/
theorem ratio_eq_embedding_count (m t : ℕ) (ht : t ≤ m) :
    ratio m t = (2^t * (m.descFactorial t : ℚ)) * (matchings (m-t) : ℚ) / matchings m := by
  have htwo : (2:ℚ)^m = 2^(m-t)*2^t := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  have hfac : (m.factorial : ℚ) =
      ((m-t).factorial : ℚ) * (m.descFactorial t : ℚ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial ht).symm
  have hm := (show (0:ℚ) < matchings m by exact_mod_cast matchings_pos m).ne'
  have hmfac : ((m-t).factorial : ℚ) ≠ 0 := by positivity
  have hdesc : (m.descFactorial t : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr ht).ne'
  rw [ratio, central_eq, central_eq, htwo, hfac]
  field_simp

/-- Divide out the choices of marked starting vertices, one per source cycle. -/
theorem remove_root_choices {r : ℕ} (a : Profile r) (x y : ℚ)
    (h : (∏ j : Fin r, (2*((j.val:ℚ)+1)) ^ a j) * x = y) :
    x = (∏ j : Fin r, intensity j ^ a j) * y := by
  rw [← h, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hcancel (j : Fin r) : intensity j ^ a j * (2*((j.val:ℚ)+1)) ^ a j = 1 := by
    rw [← mul_pow, intensity, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  simp only [hcancel, Finset.prod_const_one, one_mul]

end MatchingEmbeddingMoment
