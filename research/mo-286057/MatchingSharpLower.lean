import MatchingSharpLaw
import MatchingCapLower

/-!
# A component lower bound on the worst residue class

The first-moment hypothesis prescribes the actual law's expected short
cycle counts. Under the residue condition, it forces a supported
permutation with a genuinely large connected component of its overlay.
-/

open scoped BigOperators Classical
open Finset

namespace MatchingSharpLower

open MatchingConfigurationLaw (Matching)
open MatchingConcreteSurgery (Vertices Model pairPartner partner)
open MatchingCounterexample (fixed)
open MatchingSharpLaw (referenceModel referenceShort)
open MatchingCyclePartition (Reach red Blocks blockBlue block_reach_iff)
open MatchingCapLower (shortMass momentRatio)
open MatchingGraphComponents (unionGraph BoundedLaw supp_eq)

noncomputable def widthCount {m : ℕ} (B : Matching (Vertices m)) (j : ℕ) : ℕ :=
  (referenceModel B).widths.count j

theorem widthCount_eq_referenceShort {m r : ℕ} (B : Matching (Vertices m)) (j : Fin r) :
    widthCount B (j.val + 1) = referenceShort B j :=
  (MatchingSharpLaw.referenceShort_eq_widths_count B j).symm

private theorem list_shortMass (r : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, j ∈ Icc 1 r) :
    shortMass r (fun j => l.count j) = l.sum := by
  induction l with
  | nil => simp [shortMass]
  | cons x l ih =>
    have hx : x ∈ Icc 1 r := h x (by simp)
    have htail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hcount (j : ℕ) : List.count j (x :: l) =
        l.count j + if j = x then 1 else 0 := by
      by_cases he : j = x <;> simp [he, Ne.symm]
    unfold shortMass at htail ⊢
    simp_rw [hcount, Nat.mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos hx, htail]
    simp [Nat.add_comm]

theorem widthCount_mass {m : ℕ} (B : Matching (Vertices m)) :
    shortMass m (widthCount B) = m := by
  let M := referenceModel B
  change shortMass m (fun j => M.widths.count j) = m
  rw [list_shortMass, M.total]
  intro j hj
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
  refine mem_Icc.mpr ⟨M.positive i, ?_⟩
  calc
    M.widths.get i ≤ M.widths.sum := List.le_sum_of_mem (List.get_mem _ _)
    _ = m := M.total

/-- The block-coordinate model associated to the actual overlay. -/
private def blockEquiv {m : ℕ} {b : Vertices m → Vertices m} (M : Model b) :
    Blocks M.widths.get ≃ Vertices m :=
  (show Blocks M.widths.get ≃ (Σ i : Fin M.widths.length, Fin (M.widths.get i) × Bool) from
    ⟨fun x => ⟨x.1.1, (x.1.2, x.2)⟩, fun y => (⟨y.1, y.2.1⟩, y.2.2),
      by rintro ⟨⟨i,j⟩,c⟩; rfl, by rintro ⟨i,j,c⟩; rfl⟩).trans M.equiv

private theorem blockEquiv_red {m : ℕ} {b : Vertices m → Vertices m} (M : Model b)
    (x : Blocks M.widths.get) : blockEquiv M (red x) = red (blockEquiv M x) := by
  rcases x with ⟨⟨i,j⟩,c⟩
  exact (M.preserves true i (j,c)).symm

private theorem blockEquiv_blue {m : ℕ} {b : Vertices m → Vertices m} (M : Model b)
    (x : Blocks M.widths.get) :
    blockEquiv M (blockBlue M.widths.get x) = b (blockEquiv M x) := by
  rcases x with ⟨⟨i,j⟩,c⟩
  cases c
  · exact (M.preserves false i (j,false)).symm
  · exact (M.preserves false i (j,true)).symm

private theorem reach_blockEquiv {m : ℕ} {b : Vertices m → Vertices m} (M : Model b)
    (x y : Blocks M.widths.get) :
    Reach red (blockBlue M.widths.get) x y ↔
      Reach red b (blockEquiv M x) (blockEquiv M y) := by
  let e := blockEquiv M
  have hr (z : Vertices m) : e.symm (red z) = red (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply, blockEquiv_red, e.apply_symm_apply]
  have hb (z : Vertices m) : e.symm (b z) = blockBlue M.widths.get (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply, blockEquiv_blue, e.apply_symm_apply]
  constructor
  · intro h
    refine h.lift e (p := fun u v : Vertices m => red u = v ∨ b u = v) ?_
    intro u v hstep
    exact hstep.imp (fun hu => (blockEquiv_red M u).symm.trans (congrArg e hu))
      (fun hu => (blockEquiv_blue M u).symm.trans (congrArg e hu))
  · intro h
    have h' := h.lift e.symm
      (p := fun u v : Blocks M.widths.get => red u = v ∨ blockBlue M.widths.get u = v)
      (fun u v hstep => hstep.imp
        (fun hu => (hr u).symm.trans (congrArg e.symm hu))
        (fun hu => (hb u).symm.trans (congrArg e.symm hu)))
    change Reach red (blockBlue M.widths.get) (e.symm (e x)) (e.symm (e y)) at h'
    simpa only [e.symm_apply_apply] using h'

private def blockFiberEquiv {k : ℕ} (len : Fin k → ℕ) (i : Fin k) :
    {y : Blocks len // y.1.1 = i} ≃ (Fin (len i) × Bool) where
  toFun := by
    rintro ⟨⟨⟨j,t⟩,c⟩,h⟩
    change j = i at h
    subst j
    exact (t,c)
  invFun z := ⟨(⟨i,z.1⟩,z.2),rfl⟩
  left_inv := by
    rintro ⟨⟨⟨j,t⟩,c⟩,h⟩
    change j = i at h
    subst j
    rfl
  right_inv := by rintro ⟨t,c⟩; rfl

/-- The block with half-length `d` is an actual component with exactly `2d` vertices. -/
theorem model_reach_card {m : ℕ} {b : Vertices m → Vertices m} (M : Model b)
    (i : Fin M.widths.length) (z : Fin (M.widths.get i) × Bool) :
    Nat.card {y // Reach red b (M.equiv ⟨i,z⟩) y} = 2 * M.widths.get i := by
  let x : Blocks M.widths.get := (⟨i,z.1⟩,z.2)
  let e := blockEquiv M
  have ex : e x = M.equiv ⟨i,z⟩ := by cases z; rfl
  have h₁ : {y : Blocks M.widths.get // Reach red (blockBlue M.widths.get) x y} ≃
      {y // Reach red b (e x) y} :=
    e.subtypeEquiv (fun y => reach_blockEquiv M x y)
  have h₂ : {y : Blocks M.widths.get // Reach red (blockBlue M.widths.get) x y} ≃
      {y : Blocks M.widths.get // y.1.1 = i} :=
    Equiv.subtypeEquivRight (fun y => (block_reach_iff M.widths.get x y).trans eq_comm)
  rw [← ex, Nat.card_congr (h₁.symm.trans (h₂.trans (blockFiberEquiv _ i)))]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

theorem exists_component_of_count_pos {m j : ℕ} (B : Matching (Vertices m))
    (h : 0 < widthCount B j) :
    ∃ c : (unionGraph (fixed m) B).ConnectedComponent, c.supp.ncard = 2 * j := by
  let M := referenceModel B
  change 0 < M.widths.count j at h
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.count_pos_iff.mp h)
  let z : Fin (M.widths.get i) × Bool := (⟨0,M.positive i⟩,false)
  let x := M.equiv ⟨i,z⟩
  refine ⟨(unionGraph (fixed m) B).connectedComponentMk x, ?_⟩
  rw [supp_eq, ← Nat.card_coe_set_eq]
  change Nat.card {y // Reach red B.val (M.equiv ⟨i,z⟩) y} = 2 * j
  rw [model_reach_card M i z, hi]

/-- The first moments of short cycles in the actual permutation law. -/
def PermutationFirstMoments (m r : ℕ) (w : Equiv.Perm (Vertices m) → ℚ) : Prop :=
  ∀ j ∈ Icc 1 r,
    (∑ g, w g * (widthCount (g • fixed m) j : ℚ)) = momentRatio m j / (2 * j)

/-- The condition that short cycle counts have the same expectations as
under a uniform blue matching. This separates the local-observation argument
from evaluating the uniform moments. -/
def UniformFirstMomentTransfer (m r : ℕ) (w : Equiv.Perm (Vertices m) → ℚ) : Prop :=
  ∀ j ∈ Icc 1 r,
    (∑ g, w g * (widthCount (g • fixed m) j : ℚ)) =
      (∑ B : Matching (Vertices m), (widthCount B j : ℚ)) /
        (Fintype.card (Matching (Vertices m)) : ℚ)

/-- Equality of cycle-count means against uniform relabelings also gives
equality against uniformly sampled matchings. -/
theorem uniformFirstMomentTransfer_of_relabel_means {m r : ℕ}
    (w : Equiv.Perm (Vertices m) → ℚ)
    (h : ∀ j ∈ Icc 1 r,
      (∑ g, w g * (widthCount (g • fixed m) j : ℚ)) =
        (∑ g : Equiv.Perm (Vertices m), (widthCount (g • fixed m) j : ℚ)) /
          Fintype.card (Equiv.Perm (Vertices m))) :
    UniformFirstMomentTransfer m r w := by
  intro j hj
  exact (h j hj).trans (MatchingUniformImage.expectation_canonical
    (fun B : Matching (Vertices m) => (widthCount B j : ℚ)))

open MatchingMomentInversion (centralMoment centralMoment_pos centralMoment_step)

private theorem centralRatio_succ (n : ℕ) :
    centralMoment n / centralMoment (n + 1) = ((n : ℚ) + 1) / ((n : ℚ) + 1 / 2) := by
  apply (div_eq_div_iff (centralMoment_pos (n + 1)).ne' (by positivity)).mpr
  simpa only [mul_comm] using (centralMoment_step n).symm

/-- The two explicit forms of the finite uniform correction factor agree. -/
theorem centralRatio_eq_momentRatio (m j : ℕ) (h : j ≤ m) :
    MatchingProfileLaw.ratio m j = momentRatio m j := by
  induction j with
  | zero => simp [MatchingProfileLaw.ratio, momentRatio, (centralMoment_pos m).ne']
  | succ j ih =>
    let t := m - (j + 1)
    have hprev : m - j = t + 1 := by omega
    have hcast : (m : ℚ) - j = (t : ℚ) + 1 := by
      rw [← Nat.cast_sub (show j ≤ m by omega), hprev, Nat.cast_add, Nat.cast_one]
    rw [momentRatio, Finset.prod_range_succ]
    change MatchingProfileLaw.ratio m (j + 1) =
      momentRatio m j * (((m : ℚ) - j) / ((m : ℚ) - j - 1 / 2))
    rw [← ih (by omega)]
    unfold MatchingProfileLaw.ratio
    rw [hprev, hcast]
    change centralMoment t / centralMoment m =
      centralMoment (t + 1) / centralMoment m * (((t : ℚ) + 1) / ((t : ℚ) + 1 - 1 / 2))
    rw [show (t : ℚ) + 1 - 1 / 2 = (t : ℚ) + 1 / 2 by ring, ← centralRatio_succ]
    field_simp [(centralMoment_pos m).ne', (centralMoment_pos (t + 1)).ne']

theorem uniform_width_firstMoment {m r : ℕ} (hrm : r ≤ m)
    (h : MatchingSharpLaw.UniformBinomialMoments m r) {j : ℕ} (hj : j ∈ Icc 1 r) :
    (∑ B : Matching (Vertices m), (widthCount B j : ℚ)) /
      (Fintype.card (Matching (Vertices m)) : ℚ) = momentRatio m j / (2 * j) := by
  classical
  obtain ⟨hj₁,hjr⟩ := mem_Icc.mp hj
  let i : Fin r := ⟨j - 1, by omega⟩
  let e : MatchingProfileLaw.Profile r := Finsupp.single i 1
  have hi : i.val + 1 = j := by dsimp [i]; omega
  have he : MatchingProfileLaw.size e = j := by
    rw [show e = Finsupp.single i 1 from rfl, MatchingProfileLaw.size_single, mul_one, hi]
  have hchoose (B : Matching (Vertices m)) :
      (∏ l, ((referenceShort B l).choose (e l) : ℚ)) = (widthCount B j : ℚ) := by
    rw [Finset.prod_eq_single i]
    · rw [show e i = 1 by simp [e], Nat.choose_one_right, ← widthCount_eq_referenceShort, hi]
    · intro l _ hl
      have hel : e l = 0 := by simp [e, Finsupp.single_eq_of_ne hl]
      simp [hel]
    · simp
  have hfactor : MatchingProfileLaw.profileFactor 1 e = MatchingProfileLaw.intensity i := by
    unfold MatchingProfileLaw.profileFactor
    rw [Finset.prod_eq_single i]
    · simp [e]
    · intro l _ hl
      have hel : e l = 0 := by simp [e, Finsupp.single_eq_of_ne hl]
      simp [hel]
    · simp
  have ha := h e (he.trans_le hjr)
  simp_rw [hchoose] at ha
  rw [MatchingProfileLaw.targetMoment, hfactor, he, centralRatio_eq_momentRatio m j (hjr.trans hrm)] at ha
  have hcast : (i.val : ℚ) + 1 = (j : ℚ) := by exact_mod_cast hi
  rw [MatchingProfileLaw.intensity, hcast, one_div_mul_eq_div] at ha
  exact ha

theorem firstMoments_of_uniform_transfer {m r : ℕ} (hrm : r ≤ m)
    (h : MatchingSharpLaw.UniformBinomialMoments m r) {w : Equiv.Perm (Vertices m) → ℚ}
    (htransfer : UniformFirstMomentTransfer m r w) :
    PermutationFirstMoments m r w :=
  fun _ hj => (htransfer _ hj).trans (uniform_width_firstMoment hrm h hj)

/-- On the worst residue class the actual law assigns positive weight to a
permutation with an overlay component of at least `2(r+2)` vertices. -/
theorem exists_large_component_of_firstMoments {m r : ℕ}
    (hr : 0 < r) (hm : 2 * r ≤ m) (hres : m % (r + 1) = r)
    (w : Equiv.Perm (Vertices m) → ℚ) (hw : ∀ g, 0 ≤ w g) (ht : ∑ g, w g = 1)
    (hmean : PermutationFirstMoments m r w) :
    ∃ g, 0 < w g ∧
      ∃ c : (unionGraph (fixed m) (g • fixed m)).ConnectedComponent,
        2 * (r + 2) ≤ c.supp.ncard := by
  obtain ⟨g, hg, j, hj, _, hcount⟩ := MatchingCapLower.exists_long_cycle_of_worst_residue
    r m hr hm hres w (fun g => widthCount (g • fixed m)) hw ht
    (fun g => widthCount_mass (g • fixed m)) hmean
  obtain ⟨c, hc⟩ := exists_component_of_count_pos (g • fixed m) hcount
  exact ⟨g, hg, c, by omega⟩

theorem not_boundedLaw_of_firstMoments {m r cap : ℕ}
    (hr : 0 < r) (hm : 2 * r ≤ m) (hres : m % (r + 1) = r)
    (hcap : cap < 2 * (r + 2))
    (w : Equiv.Perm (Vertices m) → ℚ) (hw : ∀ g, 0 ≤ w g) (ht : ∑ g, w g = 1)
    (hmean : PermutationFirstMoments m r w) :
    ¬ BoundedLaw (fixed m) w cap := by
  intro hlaw
  obtain ⟨g, hg, c, hc⟩ := exists_large_component_of_firstMoments hr hm hres w hw ht hmean
  exact (not_le_of_gt hcap) (hc.trans (hlaw.component_le hg.ne' c))

theorem not_boundedLaw_of_uniform_transfer {m r cap : ℕ}
    (hr : 0 < r) (hm : 2 * r ≤ m) (hres : m % (r + 1) = r)
    (hcap : cap < 2 * (r + 2))
    (w : Equiv.Perm (Vertices m) → ℚ) (hw : ∀ g, 0 ≤ w g) (ht : ∑ g, w g = 1)
    (href : MatchingSharpLaw.UniformBinomialMoments m r)
    (htransfer : UniformFirstMomentTransfer m r w) :
    ¬ BoundedLaw (fixed m) w cap :=
  not_boundedLaw_of_firstMoments hr hm hres hcap w hw ht
    (firstMoments_of_uniform_transfer (by omega) href htransfer)

/-- A concrete sharpness consequence at 5,200 vertices, conditional on the
actual permutation law having the prescribed first moments through size 50. -/
theorem no_cap_103_at_5200 (w : Equiv.Perm (Vertices 2600) → ℚ)
    (hw : ∀ g, 0 ≤ w g) (ht : ∑ g, w g = 1)
    (hmean : PermutationFirstMoments 2600 50 w) :
    ¬ BoundedLaw (fixed 2600) w 103 :=
  not_boundedLaw_of_firstMoments (by decide) (by decide) (by decide) (by decide) w hw ht hmean

end MatchingSharpLower
