import MatchingHomPolynomial
import MatchingSharpRealization
import MatchingWeightedShuffle
import MatchingUniformImage
import MatchingCounterexample

/-!
# From uniform matching moments to the sharp permutation law

The sole statistical hypothesis is the explicit binomial-moment formula
for the alternating cycle counts under a uniform perfect matching.
The argument uses that formula to match all induced tests, shuffles each
realized matching by the red stabilizer, and lifts through uniform
transporters to an exact rational law on permutations.
-/

open scoped BigOperators Classical

namespace MatchingSharpLaw

open MatchingConfigurationLaw (Matching Marked)
open MatchingConcreteSurgery (Vertices Model partner originalModel)
open MatchingHomPolynomial (shortCount cycleLength)
open MatchingMomentTests (weightedDegree weightedSum weightedCount)
open MatchingProfileLaw (Profile cutoff size profileWeight targetMoment)
open MatchingPatternCounts (indCount offDiag)
open MatchingCounterexample (fixed ExactUpTo)
open MatchingGraphComponents (BoundedLaw reach_bound_smul)

/-- The canonical alternating-cycle model of an actual blue matching. -/
noncomputable def referenceModel {m : ℕ} (B : Matching (Vertices m)) : Model B.val :=
  originalModel B.val B.property.1 B.property.2

noncomputable def referenceShort {m r : ℕ} (B : Matching (Vertices m)) (j : Fin r) : ℕ :=
  shortCount (referenceModel B).evenLength j

theorem referenceShort_eq_widths_count {m r : ℕ} (B : Matching (Vertices m)) (j : Fin r) :
    referenceShort B j = (referenceModel B).widths.count (j.val + 1) := by
  rw [referenceShort, MatchingHomPolynomial.shortCount_eq_lengths_count,
    (referenceModel B).lengths_eq, Multiset.coe_count]
  exact List.count_map_of_injective (referenceModel B).widths (2 * ·) (by
    intro x y h
    change 2 * x = 2 * y at h
    omega) (j.val + 1)

/-- Short binomial moments of a uniform blue matching over the fixed red matching.
The right side is `[∏_j (1/(2(j+1)))^(a j)/(a j)!] · h_(m-size a)/h_m`,
where `h_n = choose(2n,n)/4^n`. -/
def UniformBinomialMoments (m r : ℕ) : Prop :=
  ∀ a : Profile r, size a ≤ r →
    (∑ B : Matching (Vertices m), ∏ j, ((referenceShort B j).choose (a j) : ℚ)) /
      (Fintype.card (Matching (Vertices m)) : ℚ) = targetMoment m a

/-- The equivalent formula written with falling factorials. -/
def UniformFallingMoments (m r : ℕ) : Prop :=
  ∀ a : Profile r, size a ≤ r →
    (∑ B : Matching (Vertices m), ∏ j, ((referenceShort B j).descFactorial (a j) : ℚ)) /
      (Fintype.card (Matching (Vertices m)) : ℚ) =
    (∏ j, (MatchingProfileLaw.intensity j) ^ a j) * MatchingProfileLaw.ratio m (size a)

theorem UniformFallingMoments.binomial {m r : ℕ} (h : UniformFallingMoments m r) :
    UniformBinomialMoments m r := by
  intro a ha
  have hmoment := h a ha
  let scale : ℚ := ∏ j, ((a j).factorial : ℚ)
  have hs : 0 < scale := by
    unfold scale
    exact Finset.prod_pos (fun _ _ => by positivity)
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    Finset.prod_mul_distrib, ← Finset.mul_sum, mul_div_assoc] at hmoment
  apply mul_left_cancel₀ hs.ne'
  calc
    _ = (∏ j, (MatchingProfileLaw.intensity j) ^ a j) *
        MatchingProfileLaw.ratio m (size a) := hmoment
    _ = scale * targetMoment m a := by
      unfold targetMoment
      rw [← mul_assoc]
      congr 1
      unfold scale MatchingProfileLaw.profileFactor
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      simp only [one_mul]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]

private theorem graph_eq {m : ℕ} (B : Matching (Vertices m)) :
    MatchingPatternShuffle.graph (fixed m) B = fun c x y => partner B.val c x = y := by
  funext c x y
  cases c <;> rfl

private theorem probe_subset {V : Type*} {t : ℕ} (R : Matching V) (x y : Marked V t) :
    MatchingPatternShuffle.probe R x y ⊆ offDiag Bool t :=
  Finset.filter_subset _ _

/-- Every realization has the short profile prescribed by its sample. -/
theorem realization_shortCount {m r : ℕ} {p : Profile r}
    (a : MatchingSharpRealization.Realization m p) (j : Fin r) :
    shortCount a.model.evenLength j = p j := by
  rw [MatchingHomPolynomial.shortCount_eq_lengths_count]
  exact a.even_length_count j

/-- Sharp component-cap law, conditional only on the binomial-moment formula
for actual uniformly sampled matchings. -/
theorem sharp_matching_law (m k : ℕ) (hm : (k / 2 + 1)^2 - 1 ≤ m)
    (href : UniformBinomialMoments m (k / 2)) :
    ∃ law : Equiv.Perm (Vertices m) → ℚ,
      (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧ ExactUpTo k law ∧
        BoundedLaw (fixed m) law (2 * (k / 2 + 2)) := by
  classical
  by_cases hzero : k / 2 = 0
  · obtain ⟨law, hnonneg, htotal, hexact, hbounded⟩ :=
      MatchingCounterexample.bounded_matching_law m k
    refine ⟨law, hnonneg, htotal, hexact, ?_⟩
    intro g hg x
    exact (hbounded g hg x).trans (by simp [hzero])
  let r := k / 2
  have hr : r < m := by
    have hp : 0 < (r + 1) * r := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hzero)
    have hsq : (r + 1)^2 - 1 = (r + 1) * r + r := by
      rw [pow_two, Nat.mul_succ]
      omega
    change (r + 1)^2 - 1 ≤ m at hm
    rw [hsq] at hm
    omega
  let A := ↥(cutoff r r)
  let w (a : A) : ℚ := profileWeight m r a.val
  let realization (a : A) : MatchingSharpRealization.Realization m a.val :=
    MatchingSharpRealization.realize_cutoff a.val a.property hm
  let F (a : A) : Matching (Vertices m) :=
    ⟨(realization a).blue, (realization a).involutive, (realization a).fixedPointFree⟩
  let q : Matching (Vertices m) → ℚ :=
    fun _ => 1 / (Fintype.card (Matching (Vertices m)) : ℚ)
  have hw0 (a : A) : 0 ≤ w a :=
    (MatchingProfileLaw.profileWeight_pos m r hr a.val
      ((MatchingProfileLaw.mem_cutoff a.val).mp a.property)).le
  have hw1 : ∑ a : A, w a = 1 := by
    change (∑ a : ↥(cutoff r r), profileWeight m r a.val) = 1
    rw [Finset.univ_eq_attach, Finset.sum_attach]
    exact MatchingProfileLaw.profileWeight_sum m r
  have hchoose (d : Fin r → ℕ) (hd : weightedDegree cycleLength d ≤ r) :
      weightedSum w (fun a => ∏ j,
          ((shortCount (realization a).model.evenLength j).choose (d j) : ℚ)) =
        weightedSum q (fun B => ∏ j, ((referenceShort B j).choose (d j) : ℚ)) := by
    let e : Profile r := Finsupp.equivFunOnFinite.symm d
    have he : ∀ j, e j = d j :=
      fun j => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply d) j
    have he' : size e ≤ r := by
      simpa only [size, weightedDegree, cycleLength, he] using hd
    simp only [realization_shortCount, weightedSum, w, q, one_div_mul_eq_div]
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
    (fun a => (realization a).model) referenceModel hchoose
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
  intro g hg x
  obtain ⟨a, h, _, he⟩ := hsupport g hg
  have hb : ∀ u : Vertices m,
      Nat.card {v // MatchingCyclePartition.Reach (fixed m).val (F a).val u v} ≤
        2 * (r + 2) := (realization a).reachable_bound
  have hx := reach_bound_smul h.val (fixed m) (F a) _ hb x
  rw [show h.val • fixed m = fixed m from h.property, he] at hx
  exact hx

end MatchingSharpLaw
