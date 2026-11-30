import MatchingAllResidues
import MatchingRelativeCycleTests
import MatchingRobustFour
import MatchingRobustResidues

/-! # The sharp component bound under relative error

The minimum possible component cap for a perfect matching and its random
image is 104 for all even orders at least 5200, provided every ordered tuple
of length at most 100 has its uniform mapping probability within relative
error at most 1/256. The attaining law is exactly uniform on those tuples.
-/

namespace MatchingRobustOptimum

open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingSharpLower (widthCount)
open MatchingApproximateCopies (RelativeUpTo tupleMass)
open MatchingRobustResidues (RealBoundedLaw RobustFirstMoments)
open MatchingRelativeCycleTests (cycle_first cycle_diag cycle_off)
open scoped BigOperators Classical

def Attainable (m k cap : ℕ) (ε : ℝ) : Prop :=
  ∃ w : Equiv.Perm (Vertices m) → ℝ, (∀ g, 0 ≤ w g) ∧ (∑ g, w g = 1) ∧
    RelativeUpTo k ε w ∧ RealBoundedLaw m w cap

private theorem weaken {m k : ℕ} {δ ε : ℝ} {w : Equiv.Perm (Vertices m) → ℝ}
    (h : δ ≤ ε) (hw : RelativeUpTo k δ w) : RelativeUpTo k ε w := by
  intro t ht x y
  obtain ⟨hlo, hhi⟩ := hw t ht x y
  exact ⟨(div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hlo,
    hhi.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

private theorem four_moments {m : ℕ} (hm : 50 ≤ m) {ε : ℝ}
    {w : Equiv.Perm (Vertices m) → ℝ}
    (hw : MatchingRelativeFalling.RelativeFallingMoments m 50 ε w) :
    MatchingRobustFour.RobustPairMoments ε m w (fun g => widthCount (g • fixed m)) := by
  have first (i : ℕ) (hi : i ∈ Finset.Icc 1 4) :=
    cycle_first hm hw (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 (by decide : 4 ≤ 50))
  have diag (i : ℕ) (hi : i ∈ Finset.Icc 1 4) :=
    cycle_diag hm hw (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
  have off (i : ℕ) (hi : i ∈ Finset.Icc 1 4) (j : ℕ) (hj : j ∈ Finset.Icc 1 4) (hne : i ≠ j) :=
    cycle_off hm hw (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hne
      (by have := (Finset.mem_Icc.mp hi).2; have := (Finset.mem_Icc.mp hj).2; omega)
  refine ⟨fun i hi => (first i hi).1, fun i hi => (first i hi).2, ?_, ?_,
    fun i hi j hj hne => (off i hi j hj hne).1, fun i hi j hj hne => (off i hi j hj hne).2⟩
  · intro i hi
    simpa only [two_mul, MatchingRobustFour.ratioR] using (diag i hi).1
  · intro i hi
    simpa only [two_mul, MatchingRobustFour.ratioR] using (diag i hi).2

theorem optimum_100wise {m : ℕ} (hm : 2600 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1/256) :
    IsLeast {cap | Attainable m 100 cap ε} 104 := by
  obtain ⟨w, hw, hsum, ht, hcap⟩ := (MatchingAllResidues.optimal_100wise hm).1
  constructor
  · refine ⟨w, hw, hsum, weaken h0 ?_, hcap⟩
    intro t htk x y
    change _ ≤ (∑ g, if g • x = y then w g else 0) ∧ _ ≤ _
    rw [ht t htk x y]
    simp [tupleMass, ht t htk x y]
  · rintro cap ⟨p, hp, htotal, hexact, hb⟩
    by_contra! hsmall
    have h50 : 50 ≤ m := by omega
    have hf := MatchingRelativeFalling.relativeFallingMoments_of_relativeUpTo h50
      (by decide : 2 * 50 ≤ 100) (weaken hε hexact)
    have hmean : RobustFirstMoments m 50 (1/256) p :=
      fun i hi => (cycle_first h50 hf (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2
    by_cases hz : m % 51 = 0
    · refine MatchingRobustFour.not_realBoundedLaw_robust hm hz hsmall p hp
        (four_moments h50 hf) ?_ ?_
      · simpa only [mul_div_assoc] using MatchingRobustResidues.meanS50_le_robust hm p hmean
      · exact fun g hg => MatchingGraphComponents.reach_card_le _ _ _ (hb g hg)
    · exact MatchingRobustResidues.no_cap_lt_104_robust hm (Nat.pos_of_ne_zero hz) hsmall
        p hp htotal hmean hb

end MatchingRobustOptimum
