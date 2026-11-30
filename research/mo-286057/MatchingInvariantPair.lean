import MatchingOrbitConnection
import Mathlib.Data.Real.Basic

/-! # Connectivity of two independent images with one invariant support

On `2m` vertices, the two images have a positive chance of being connected
if each has expected overlap with the fixed matching below one and the
second image support is closed under relabellings preserving that matching.
Exact pairwise uniformity implies the required expectation for every m ≥ 2.
-/

namespace MatchingInvariantPair

open MatchingConfigurationLaw MatchingGraphComponents MatchingIncidenceRelabel
open MatchingOrbitConnection MatchingNoCommonEdge
open MatchingUniformImage (canonicalRed)
open scoped BigOperators Classical

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Perm (m : ℕ) := Equiv.Perm (V m)

/-- Closure of the set of positive-mass images under the red stabilizer. -/
def OrbitClosed {m : ℕ} (w : Perm m → K) : Prop :=
  ∀ g, 0 < w g → ∀ h : MulAction.stabilizer (Perm m) (canonicalRed m),
    ∃ g', 0 < w g' ∧ g' • canonicalRed m = h.val • (g • canonicalRed m)

/-- Probability mass of a particular blue matching. -/
noncomputable def imageMass {m : ℕ} (w : Perm m → K) (B : Matching (V m)) : K :=
  ∑ g, if g • canonicalRed m = B then w g else 0

theorem imageMass_pos_iff {m : ℕ} (w : Perm m → K) (hw : ∀ g, 0 ≤ w g)
    (B : Matching (V m)) :
    0 < imageMass w B ↔ ∃ g, 0 < w g ∧ g • canonicalRed m = B := by
  classical
  unfold imageMass
  rw [Finset.sum_pos_iff_of_nonneg (fun g _ => by split_ifs <;> simp [hw g])]
  constructor
  · rintro ⟨g,_,hg⟩
    split_ifs at hg with h
    · exact ⟨g,hg,h⟩
    · exact (lt_irrefl _ hg).elim
  · rintro ⟨g,hg,h⟩
    exact ⟨g, Finset.mem_univ _, by simpa only [if_pos h] using hg⟩

theorem orbitClosed_of_imageMass_invariant {m : ℕ} (w : Perm m → K) (hw : ∀ g, 0 ≤ w g)
    (hinv : ∀ (h : MulAction.stabilizer (Perm m) (canonicalRed m)) B,
      imageMass w (h.val • B) = imageMass w B) : OrbitClosed w := by
  intro g hg h
  apply (imageMass_pos_iff w hw _).mp
  rw [hinv]
  exact (imageMass_pos_iff w hw _).mpr ⟨g,hg,rfl⟩

/-- The connected-event mass under the independent product of the two laws. -/
noncomputable def connectedMass {m : ℕ} (w z : Perm m → K) : K :=
  ∑ g, ∑ h, if (unionGraph (g • canonicalRed m) (h • canonicalRed m)).Connected
    then w g * z h else 0

theorem connectedMass_pos_of_supported {m : ℕ} (hm : 0 < m) (w z : Perm m → K)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g) (hclosed : OrbitClosed z)
    (hb : ∃ g, 0 < w g ∧ NoCommonEdge (g • canonicalRed m))
    (hc : ∃ h, 0 < z h ∧ NoCommonEdge (h • canonicalRed m)) :
    0 < connectedMass w z := by
  classical
  obtain ⟨g,hg,hB⟩ := hb
  obtain ⟨h,hh,hC⟩ := hc
  obtain ⟨a,ha⟩ := one_representative_of_no_common hm _ _ hB hC
  obtain ⟨h',hh',heq⟩ := hclosed h hh a
  rw [← heq] at ha
  unfold connectedMass
  apply Finset.sum_pos'
  · intro i _
    exact Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (hw i) (hz j)
      · exact le_rfl
  · refine ⟨g, Finset.mem_univ _, Finset.sum_pos' ?_ ?_⟩
    · intro j _
      split_ifs
      · exact mul_nonneg hg.le (hz j)
      · exact le_rfl
    · exact ⟨h', Finset.mem_univ _, by rw [if_pos ha]; exact mul_pos hg hh'⟩

theorem connectedMass_pos_of_overlap {m : ℕ} (hm : 0 < m) (w z : Perm m → K)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hw1 : ∑ g, w g = 1) (hz1 : ∑ g, z g = 1)
    (hmw : meanShared (fun g => g • canonicalRed m) w < 1)
    (hmz : meanShared (fun g => g • canonicalRed m) z < 1) (hclosed : OrbitClosed z) :
    0 < connectedMass w z :=
  connectedMass_pos_of_supported hm w z hw hz hclosed
    (exists_supported_of_mean_lt_one _ w hw hw1 hmw)
    (exists_supported_of_mean_lt_one _ z hz hz1 hmz)

theorem two_independent_connected {m : ℕ} (hm : 2 ≤ m) (w z : Perm m → K)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hw1 : ∑ g, w g = 1) (hz1 : ∑ g, z g = 1)
    (hwp : ExactPairs w) (hzp : ExactPairs z) (hclosed : OrbitClosed z) :
    0 < connectedMass w z :=
  connectedMass_pos_of_supported (by omega) w z hw hz hclosed
    (exists_supported_no_common_edge hm w hw hw1 hwp)
    (exists_supported_no_common_edge hm z hz hz1 hzp)

/-- For real-valued permutation laws the relative ordered-pair error may be
anything strictly below `1-1/m`. Only its upper bound is used. -/
theorem two_approx_independent_connected {m : ℕ} (hm : 2 ≤ m) (w z : Perm m → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hw1 : ∑ g, w g = 1) (hz1 : ∑ g, z g = 1)
    (ε : ℝ) (hε : ε < 1 - 1 / (m : ℝ))
    (hwp : ∀ x y : Marked (V m) 2,
      (∑ g : Perm m, if g • x = y then w g else 0) ≤
        (1 + ε) / ((Fintype.card (V m)).descFactorial 2 : ℝ))
    (hzp : ∀ x y : Marked (V m) 2,
      (∑ g : Perm m, if g • x = y then z g else 0) ≤
        (1 + ε) / ((Fintype.card (V m)).descFactorial 2 : ℝ))
    (hclosed : OrbitClosed z) : 0 < connectedMass w z :=
  connectedMass_pos_of_overlap (by omega) w z hw hz hw1 hz1
    (meanShared_lt_one_of_approx_pairs hm w ε hε hwp)
    (meanShared_lt_one_of_approx_pairs hm z ε hε hzp) hclosed

end MatchingInvariantPair
