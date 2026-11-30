import HelfgottFiveWisePair
import HelfgottFiveWiseTriple

/-! Independent matching images under the explicit five-tuple law. -/

open MatchingConfigurationLaw MatchingGraphComponents HelfgottFiveTupleLaw
open scoped BigOperators Classical

namespace HelfgottFiveWiseThreshold

private noncomputable instance permFintype (r : ℕ) : Fintype (Equiv.Perm (Vertices r)) := inferInstance

private theorem image_pos {r : ℕ} (hr : 2 ≤ r) (R : Matching (Vertices r))
    {g : Equiv.Perm (Vertices r)} (hg : 0 < law R g) :
    0 < ∑ h : Equiv.Perm (Vertices r), if h • R = g • R then law R h else 0 := by
  classical
  have le := Finset.single_le_sum (s := Finset.univ)
    (f := fun h : Equiv.Perm (Vertices r) => if h • R = g • R then law R h else 0)
    (fun h _ => by split_ifs <;> first | exact law_nonneg hr R h | rfl)
    (Finset.mem_univ g)
  exact hg.trans_le (by simpa using le)

/-- Every pair of independent draws misses the >90% event almost surely, while
three independent draws have positive probability even of full connectivity. -/
theorem exact_threshold {r : ℕ} (hr : 2 ≤ r) (R : Matching (Vertices r)) :
    (∀ g, 0 ≤ law R g) ∧ (∑ g, law R g) = 1 ∧
    (∀ t ≤ 5, ∀ x y : Fin t ↪ Vertices r,
      (∑ g : Equiv.Perm (Vertices r), if ∀ i, g (x i) = y i then law R g else 0) =
        1 / ((2 * 4^r : ℕ).descFactorial t : ℚ)) ∧
    (∑ p : Equiv.Perm (Vertices r) × Equiv.Perm (Vertices r),
      if ∃ C : (unionGraph (p.1 • R) (p.2 • R)).ConnectedComponent,
        9 * Fintype.card (Vertices r) < 10 * C.supp.ncard
      then law R p.1 * law R p.2 else 0) = 0 ∧
    0 < ∑ p : Equiv.Perm (Vertices r) × Equiv.Perm (Vertices r) × Equiv.Perm (Vertices r),
      if (graph (p.1 • R) ⊔ graph (p.2.1 • R) ⊔ graph (p.2.2 • R)).Connected
      then law R p.1 * law R p.2.1 * law R p.2.2 else 0 := by
  classical
  refine ⟨law_nonneg hr R, law_total hr R, fun t ht x y => law_ordered_tuple hr ht R x y, ?_, ?_⟩
  · apply Finset.sum_eq_zero
    rintro ⟨g,h⟩ _
    by_cases hg : law R g = 0
    · simp [hg]
    by_cases hh : law R h = 0
    · simp [hh]
    have hs := HelfgottFiveWisePair.positive_image_component_bound hr R (g • R) (h • R)
      (image_pos hr R (lt_of_le_of_ne (law_nonneg hr R g) (Ne.symm hg)))
      (image_pos hr R (lt_of_le_of_ne (law_nonneg hr R h) (Ne.symm hh)))
    apply if_neg
    rintro ⟨C,hC⟩
    have := hs C
    omega
  · obtain ⟨g,h,j,hg,hh,hj,hconn⟩ := HelfgottFiveWiseTriple.exists_connected_triple hr R
    apply Finset.sum_pos'
    · intro p hp
      split_ifs
      · exact mul_nonneg (mul_nonneg (law_nonneg hr R _) (law_nonneg hr R _)) (law_nonneg hr R _)
      · rfl
    · exact ⟨(g,h,j), Finset.mem_univ _, by simpa [hconn] using mul_pos (mul_pos hg hh) hj⟩

#print axioms exact_threshold

end HelfgottFiveWiseThreshold
