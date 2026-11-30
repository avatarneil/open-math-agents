import MatchingSharpMoments
import MatchingExactEmbeddings
import MatchingResidueObstruction
import MatchingRationalSupport

/-! # Optimal component cap at exact tuple strength

For strength 100 at 5200 vertices the least possible cap is exactly 104.
The upper construction and the lower obstruction use rational probability
weights on the finite permutation group.
-/

namespace MatchingOptimalCap

open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed ExactUpTo)
open MatchingGraphComponents (BoundedLaw)
open scoped BigOperators Classical

theorem exact_falling_moments {m k r : ℕ} (hrk : 2*r ≤ k) (hrm : r ≤ m)
    {w : Equiv.Perm (Vertices m) → ℚ} (hw : ExactUpTo k w)
    (a : MatchingProfileLaw.Profile r) (ha : MatchingProfileLaw.size a ≤ r) :
    (∑ g, w g * ∏ j, ((MatchingSharpLaw.referenceShort (g • fixed m) j).descFactorial
        (a j) : ℚ)) =
      (∏ j, MatchingProfileLaw.intensity j ^ a j) *
        MatchingProfileLaw.ratio m (MatchingProfileLaw.size a) := by
  refine MatchingEmbeddingMoment.remove_root_choices a _ _ ?_
  rw [Finset.mul_sum]
  calc
    _ = ∑ g, w g * (MatchingUniformEmbeddingLaw.copies
        (MatchingEmbeddingTransport.profileMatching a) (g • fixed m) : ℚ) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [mul_left_comm, MatchingSharpMoments.cast_copies_profile]
    _ = _ := MatchingMeanTransport.expected_copies_eq_ratio
      (k := k) (by omega) (ha.trans hrm) _ hw

theorem lower_bound {m r k cap : ℕ} (hr : 0 < r) (hm : 2*r ≤ m)
    (hrk : 2*r ≤ k) (hres : m % (r+1) = r) (hcap : cap < 2*(r+2))
    (w : Equiv.Perm (Vertices m) → ℚ) (hw : ∀ g, 0 ≤ w g)
    (ht : ∑ g, w g = 1) (hexact : ExactUpTo k w) :
    ¬ BoundedLaw (fixed m) w cap := by
  apply MatchingSharpLower.not_boundedLaw_of_uniform_transfer hr hm hres hcap w hw ht
  · exact (MatchingSharpMoments.uniform_falling_moments (by omega)).binomial
  · exact MatchingExactEmbeddings.uniformFirstMomentTransfer hrk
      MatchingEmbeddingTransport.profileMatching MatchingSharpMoments.copies_profile hexact

/-- A cap is achievable if one normalized exact law bounds all its
positive-mass matching overlays by that many vertices. -/
def Attainable (m k cap : ℕ) : Prop :=
  ∃ w : Equiv.Perm (Vertices m) → ℚ, (∀ g, 0 ≤ w g) ∧ (∑ g, w g = 1) ∧
    ExactUpTo k w ∧ BoundedLaw (fixed m) w cap

/-- Sharp on every admissible size in the residue class `m ≡ r mod (r+1)`. -/
theorem optimal {m k : ℕ} (hpos : 0 < k/2) (hm : (k/2+1)^2 - 1 ≤ m)
    (hres : m % (k/2+1) = k/2) :
    IsLeast {cap | Attainable m k cap} (2*(k/2+2)) := by
  refine ⟨MatchingSharpMoments.sharp_matching_law m k hm, ?_⟩
  rintro cap ⟨w,hw,ht,hexact,hbound⟩
  by_contra! hcap
  have hsq : 2*(k/2) ≤ (k/2+1)^2 - 1 := by
    rw [pow_two, Nat.add_mul, Nat.mul_add]
    omega
  exact lower_bound hpos (hsq.trans hm) (by omega) hres hcap w hw ht hexact hbound

theorem optimum_104 : IsLeast {cap | Attainable 2600 100 cap} 104 :=
  optimal (by decide) (by decide) (by decide)

/-- Feasibility using arbitrary real probability weights and actual graph components. -/
def RealAttainable (m k cap : ℕ) : Prop :=
  ∃ w : Equiv.Perm (Vertices m) → ℝ, (∀ g, 0 ≤ w g) ∧ (∑ g, w g = 1) ∧
    (∀ t ≤ k, ∀ x y : MatchingConfigurationLaw.Marked (Vertices m) t,
      (∑ g : Equiv.Perm (Vertices m), if g • x = y then w g else 0) =
        1 / ((Fintype.card (Vertices m)).descFactorial t : ℝ)) ∧
    ∀ g, w g ≠ 0 → ∀ c : (MatchingGraphComponents.unionGraph (fixed m)
      (g • fixed m)).ConnectedComponent, c.supp.ncard ≤ cap

theorem real_iff {m k cap : ℕ} : RealAttainable m k cap ↔ Attainable m k cap := by
  classical
  constructor
  · rintro ⟨w,h0,h1,ht,hb⟩
    obtain ⟨q,hq,hq1,hs,he⟩ :=
      MatchingRationalSupport.rationalize_exact_marked_law k w h0 h1 ht
    refine ⟨q,hq,hq1,he,fun g hg => ?_⟩
    exact MatchingGraphComponents.reach_card_le _ _ _ (hb g (fun h => hg ((hs g).mpr h)))
  · rintro ⟨q,h0,h1,ht,hb⟩
    refine ⟨fun g => (q g : ℝ), ?_, ?_, ?_, ?_⟩
    · intro g
      change 0 ≤ (q g : ℝ)
      exact_mod_cast h0 g
    · change (∑ g, (q g : ℝ)) = 1
      exact_mod_cast h1
    · intro t ht' x y
      have h := ht t ht' x y
      have hc := congrArg (fun z : ℚ => (z : ℝ)) h
      simpa only [Rat.cast_sum, apply_ite (fun z : ℚ => (z : ℝ)), Rat.cast_zero,
        Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hc
    · intro g hg
      exact hb.component_le (fun h => hg (by simp [h]))

theorem optimal_nonzero {m k : ℕ} (hr : 0 < k/2) (hm : (k/2)*(k/2+2) ≤ m)
    (hres : 0 < m % (k/2+1)) :
    IsLeast {cap | RealAttainable m k cap} (2*(k/2+2)) := by
  have hsq : (k/2+1)^2 = (k/2)*(k/2+2)+1 := by ring
  have hs : (k/2+1)^2 - 1 ≤ m := by omega
  refine ⟨real_iff.mpr (MatchingSharpMoments.sharp_matching_law m k hs), ?_⟩
  intro cap hc
  obtain ⟨w,hw,ht,he,hb⟩ := real_iff.mp hc
  by_contra! hcap
  refine MatchingResidueObstruction.not_boundedLaw_of_firstMoments hr hm hres hcap w hw ht ?_ hb
  have hrm : k/2 ≤ m := (Nat.le_mul_of_pos_right _ (by omega)).trans hm
  apply MatchingSharpLower.firstMoments_of_uniform_transfer hrm
    (MatchingSharpLaw.UniformFallingMoments.binomial
      (MatchingSharpMoments.uniform_falling_moments hrm))
  exact MatchingExactEmbeddings.uniformFirstMomentTransfer (by omega)
    MatchingEmbeddingTransport.profileMatching MatchingSharpMoments.copies_profile he

end MatchingOptimalCap
