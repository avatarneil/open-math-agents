import MatchingSharpMoments
import MatchingGraphComponents

/-!
# Exact permutation laws supported on a giant alternating component

Sample the truncated short-cycle profile, then place the remaining pairs
in a single alternating component. Shuffle by the stabilizer of the
reference matching and lift uniformly along the fibers of its orbit map.
-/

namespace HelfgottGiantDesign

open scoped BigOperators Classical
open MatchingConfigurationLaw (Matching Marked)
open MatchingConcreteSurgery (Vertices Model partner)
open MatchingCyclePartition (Reach componentIndex componentIndex_surjective component_size)
open MatchingProfileLaw (Profile cutoff size profileWeight targetMoment)
open MatchingSharpRealization (shortWidths shortWidths_sum shortWidths_mem shortWidths_count)
open MatchingSharpLaw (referenceModel referenceShort UniformBinomialMoments)
open MatchingHomPolynomial (shortCount cycleLength)
open MatchingMomentTests (weightedDegree weightedSum weightedCount)
open MatchingPatternCounts (indCount offDiag)
open MatchingCounterexample (fixed ExactUpTo)
open MatchingGraphComponents (unionGraph supp_eq reach_card_smul)

private def widths {r : ℕ} (m : ℕ) (p : Profile r) : List ℕ :=
  (m - size p) :: shortWidths p

private theorem widths_sum {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : 2 * r < m) : (widths m p).sum = m := by
  simp only [widths, List.sum_cons, shortWidths_sum]
  omega

private theorem widths_pos {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : 2 * r < m) (i : Fin (widths m p).length) : 0 < (widths m p).get i := by
  have hi := List.get_mem (widths m p) i
  rcases List.mem_cons.mp hi with h | h
  · rw [h]
    omega
  · exact (shortWidths_mem p h).1

private def giantMatching {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : 2 * r < m) : Matching (Vertices m) :=
  ⟨MatchingConcreteSurgery.blueFor _ (widths_sum p hp hm),
    MatchingConcreteSurgery.blueFor_involutive _ _,
    MatchingConcreteSurgery.blueFor_ne_self _ _⟩

private def giantModel {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : 2 * r < m) : Model (giantMatching p hp hm).val :=
  MatchingConcreteSurgery.constructedModel _ (widths_sum p hp hm) (widths_pos p hp hm)

private theorem giantModel_shortCount {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : 2 * r < m) (j : Fin r) :
    shortCount (giantModel p hp hm).evenLength j = p j := by
  let M := giantModel p hp hm
  rw [MatchingHomPolynomial.shortCount_eq_lengths_count, M.lengths_eq, Multiset.coe_count]
  rw [List.count_map_of_injective M.widths (2 * ·) (by
    intro x y h
    change 2 * x = 2 * y at h
    omega)]
  change List.count (j.val + 1) (widths m p) = p j
  have hne : m - size p ≠ j.val + 1 := by have := j.isLt; omega
  simp [widths, hne, shortWidths_count]

private theorem giantMatching_reach_card {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : 2 * r < m) :
    ∃ x : Vertices m, Nat.card {y // Reach (fixed m).val (giantMatching p hp hm).val x y} =
      2 * (m - size p) := by
  let l := widths m p
  let h : (∑ i : Fin l.length, l.get i) = m :=
    (MatchingCyclePartition.sum_list_get l).trans (widths_sum p hp hm)
  let i : Fin l.length := ⟨0, Nat.zero_lt_succ _⟩
  obtain ⟨x, hx⟩ := componentIndex_surjective l.get h (widths_pos p hp hm) i
  refine ⟨x, ?_⟩
  change Nat.card {y // Reach MatchingCyclePartition.red
    (MatchingCyclePartition.blue l.get h) x y} = _
  rw [component_size, hx]
  rfl

private theorem graph_eq {m : ℕ} (B : Matching (Vertices m)) :
    MatchingPatternShuffle.graph (fixed m) B = fun c x y => partner B.val c x = y := by
  funext c x y
  cases c <;> rfl

private theorem probe_subset {V : Type*} {t : ℕ} (R : Matching V) (x y : Marked V t) :
    MatchingPatternShuffle.probe R x y ⊆ offDiag Bool t :=
  Finset.filter_subset _ _

/-- At strength `k`, the remainder outside a largest component uses at most
`k / 2` red pairs. -/
theorem giant_matching_law (m k : ℕ) (hm : 2 * (k / 2) < m) :
    ∃ law : Equiv.Perm (Vertices m) → ℚ,
      (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧ ExactUpTo k law ∧
      ∀ g, 0 < law g →
        ∃ c : (unionGraph (fixed m) (g • fixed m)).ConnectedComponent,
          2 * (m - k / 2) ≤ c.supp.ncard := by
  classical
  let r := k / 2
  have hr : r < m := by omega
  let A := ↥(cutoff r r)
  let w (a : A) : ℚ := profileWeight m r a.val
  have hsize (a : A) : size a.val ≤ r := (MatchingProfileLaw.mem_cutoff _).mp a.property
  let F (a : A) : Matching (Vertices m) := giantMatching a.val (hsize a) hm
  let M (a : A) : Model (F a).val := giantModel a.val (hsize a) hm
  have hshort (a : A) (j : Fin r) : shortCount (M a).evenLength j = a.val j :=
    giantModel_shortCount a.val (hsize a) hm j
  have href : UniformBinomialMoments m r :=
    (MatchingSharpMoments.uniform_falling_moments (by omega : r ≤ m)).binomial
  let q : Matching (Vertices m) → ℚ :=
    fun _ => 1 / (Fintype.card (Matching (Vertices m)) : ℚ)
  have hw0 (a : A) : 0 ≤ w a :=
    (MatchingProfileLaw.profileWeight_pos m r hr a.val
      (hsize a)).le
  have hw1 : ∑ a : A, w a = 1 := by
    change (∑ a : ↥(cutoff r r), profileWeight m r a.val) = 1
    rw [Finset.univ_eq_attach, Finset.sum_attach]
    exact MatchingProfileLaw.profileWeight_sum m r
  have hchoose (d : Fin r → ℕ) (hd : weightedDegree cycleLength d ≤ r) :
      weightedSum w (fun a => ∏ j,
          ((shortCount (M a).evenLength j).choose (d j) : ℚ)) =
        weightedSum q (fun B => ∏ j, ((referenceShort B j).choose (d j) : ℚ)) := by
    let e : Profile r := Finsupp.equivFunOnFinite.symm d
    have he : ∀ j, e j = d j :=
      fun j => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply d) j
    have he' : size e ≤ r := by
      simpa only [size, weightedDegree, cycleLength, he] using hd
    simp only [hshort, weightedSum, w, q, one_div_mul_eq_div]
    rw [← Finset.sum_div]
    calc
      (∑ a : A, profileWeight m r a.val * ∏ j, ((a.val j).choose (d j) : ℚ)) =
          targetMoment m e := by
        simp_rw [← he]
        change (∑ a : ↥(cutoff r r), profileWeight m r a.val *
          ∏ j, ((a.val j).choose (e j) : ℚ)) = _
        rw [Finset.univ_eq_attach]
        exact (Finset.sum_attach (cutoff r r) (fun a : Profile r =>
          profileWeight m r a * ∏ j, ((a j).choose (e j) : ℚ))).trans
          (MatchingProfileLaw.profileWeight_moments m r e he')
      _ = _ := by
        simpa only [he] using (href e he').symm
  have hindCounts := MatchingHomPolynomial.weighted_indCount_eq_of_cycleMoments k w q
    (fun a => (F a).val) (fun B : Matching (Vertices m) => B.val)
    M referenceModel hchoose
  have hind : ∀ t ≤ k, ∀ x y : Marked (Vertices m) t,
      (∑ a : A, w a * (indCount (MatchingPatternShuffle.graph (fixed m) (F a))
        (MatchingPatternShuffle.probe (fixed m) x y) : ℚ)) =
        (∑ g : Equiv.Perm (Vertices m), (indCount (MatchingPatternShuffle.graph (fixed m)
          (g • fixed m)) (MatchingPatternShuffle.probe (fixed m) x y) : ℚ)) /
          Fintype.card (Equiv.Perm (Vertices m)) := by
    intro t ht x y
    let P := MatchingPatternShuffle.probe (fixed m) x y
    have hP : P ⊆ offDiag Bool t := probe_subset (fixed m) x y
    have he := hindCounts t ht P hP
    simp only [← graph_eq, weightedCount, weightedSum] at he
    change (∑ a : A, w a * (indCount (MatchingPatternShuffle.graph (fixed m) (F a)) P : ℚ)) =
      _
    rw [he]
    simp only [q, one_div_mul_eq_div]
    rw [← Finset.sum_div]
    exact (MatchingUniformImage.expectation_canonical (m := m)
      (fun B => (indCount (MatchingPatternShuffle.graph (fixed m) B) P : ℚ))).symm
  obtain ⟨law, hnonneg, htotal, hsupport, hexact⟩ :=
    MatchingWeightedShuffle.exists_law (fixed m) F w k hw0 hw1
      (fun a => MatchingUniformImage.transitive (F a)) hind
  refine ⟨law, hnonneg, htotal, hexact, ?_⟩
  intro g hg
  obtain ⟨a, h, _, he⟩ := hsupport g hg.ne'
  obtain ⟨x, hx⟩ := giantMatching_reach_card a.val (hsize a) hm
  have hc := reach_card_smul h.val (fixed m) (F a) x
  rw [show h.val • fixed m = fixed m from h.property, he, hx] at hc
  refine ⟨(unionGraph (fixed m) (g • fixed m)).connectedComponentMk (h.val x), ?_⟩
  rw [supp_eq, ← Nat.card_coe_set_eq]
  change 2 * (m - r) ≤ Nat.card {y // Reach (fixed m).val (g • fixed m).val (h.val x) y}
  rw [hc]
  exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (hsize a) m)

/-- For `2 * r < m`, the law is uniform on ordered tuples through `2 * r + 1`
and every supported image has a union component of at least `2 * (m - r)` vertices. -/
theorem exists_giant_design (m r : ℕ) (hm : 2 * r < m) :
    ∃ law : Equiv.Perm (Vertices m) → ℚ,
      (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧ ExactUpTo (2 * r + 1) law ∧
      ∀ g, 0 < law g →
        ∃ c : (unionGraph (fixed m) (g • fixed m)).ConnectedComponent,
          2 * (m - r) ≤ c.supp.ncard := by
  have he : (2 * r + 1) / 2 = r := by omega
  simpa only [he] using giant_matching_law m (2 * r + 1) (by rwa [he])

end HelfgottGiantDesign

#print axioms HelfgottGiantDesign.exists_giant_design
