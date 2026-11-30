import MatchingOptimalCap
import MatchingZeroResidue
import MatchingFourCycleMoments

/-! # The least possible largest component for bounded-wise uniform permutations

Fix a perfect matching on `2*m` vertices. Over real probability laws whose
action on ordered tuples is uniform through length `k`, the least achievable
upper bound for all component sizes is `2*(r+2)`, where `r = k/2 ≥ 20` and
`m ≥ r*(r+2)`. This includes all even vertex counts from 5200 at strength 100.
-/

namespace MatchingAllResidues

open MatchingCounterexample (fixed)
open MatchingOptimalCap (RealAttainable)
open MatchingSharpLower (widthCount)
open scoped BigOperators Classical

private theorem low_eq_four {m : ℕ} (B : MatchingConfigurationLaw.Matching (Fin m × Bool)) :
    MatchingZeroResidue.lowCount (widthCount B) = MatchingFourCycleMoments.fourCount B := by
  have hi : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  simp [MatchingZeroResidue.lowCount, MatchingFourCycleMoments.fourCount, hi, add_assoc]

theorem optimal_all {m k : ℕ} (hr : 20 ≤ k/2) (hm : (k/2)*(k/2+2) ≤ m) :
    IsLeast {cap | RealAttainable m k cap} (2*(k/2+2)) := by
  by_cases hz : m % (k/2+1) = 0
  · have hs : (k/2+1)^2 = (k/2)*(k/2+2)+1 := by ring
    refine ⟨MatchingOptimalCap.real_iff.mpr (MatchingSharpMoments.sharp_matching_law m k (by omega)), ?_⟩
    intro cap hc
    obtain ⟨w, hw, _, he, hb⟩ := MatchingOptimalCap.real_iff.mp hc
    have hrm : k/2 ≤ m := (Nat.le_mul_of_pos_right _ (by omega)).trans hm
    have hf : MatchingFourCycleMoments.PermutationFallingMoments m (k/2) w := by
      intro a ha
      simpa only [MatchingSharpLower.widthCount_eq_referenceShort] using
        (MatchingOptimalCap.exact_falling_moments (k := k) (by omega) hrm he a ha)
    have hfirst := MatchingSharpLower.firstMoments_of_uniform_transfer hrm
      (MatchingSharpMoments.uniform_falling_moments hrm).binomial
      (MatchingExactEmbeddings.uniformFirstMomentTransfer (by omega)
        MatchingEmbeddingTransport.profileMatching MatchingSharpMoments.copies_profile he)
    have hsecond := (MatchingFourCycleMoments.fourCount_moment_bounds (by omega) hm hf).2
    by_contra! hcap
    refine MatchingZeroResidue.not_boundedLaw_of_firstMoments_zero hr hm hz hcap w hw hfirst ?_ hb
    simpa only [MatchingZeroResidue.SecondMomentBound, MatchingZeroResidue.secondLow,
      low_eq_four, mul_div_assoc] using hsecond
  · exact MatchingOptimalCap.optimal_nonzero (by omega) hm (Nat.pos_of_ne_zero hz)

theorem optimal_100wise {m : ℕ} (hm : 2600 ≤ m) :
    IsLeast {cap | RealAttainable m 100 cap} 104 :=
  optimal_all (m := m) (k := 100) (by decide) hm

end MatchingAllResidues
