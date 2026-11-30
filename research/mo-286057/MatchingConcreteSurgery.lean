import MatchingCycleClassification
import MatchingCyclePartition
import MatchingCycleSurgery
import MatchingSurgeryCounts

/-!
# Concrete surgery on a pair of matchings

Classify the original overlay into alternating cycles, split its long
half-lengths by the arithmetic surgery, and realize that list with the
same canonical red matching. Both overlays have color-preserving
equivalences to the modular cycle model.
-/

namespace MatchingConcreteSurgery

open scoped BigOperators
open MatchingCyclePartition (red)
open MatchingCycleClassification (asPerm)

abbrev Vertices (m : ℕ) := Fin m × Bool

/-- The red or blue partner within one cycle written as red pairs. -/
def pairPartner {n : ℕ} (c : Bool) (x : Fin n × Bool) : Fin n × Bool :=
  if c then (x.1, !x.2) else
  if x.2 then (finRotate n x.1, false) else ((finRotate n).symm x.1, true)

def partner {m : ℕ} (b : Vertices m → Vertices m) (c : Bool) :
    Vertices m → Vertices m :=
  if c then red else b

/-- A list of the overlay's half-lengths with a color-preserving model. -/
structure Model {m : ℕ} (b : Vertices m → Vertices m) where
  widths : List ℕ
  total : widths.sum = m
  positive : ∀ i : Fin widths.length, 0 < widths.get i
  equiv : (Σ i : Fin widths.length, Fin (widths.get i) × Bool) ≃ Vertices m
  preserves : ∀ c i x,
    partner b c (equiv ⟨i, x⟩) = equiv ⟨i, pairPartner c x⟩

/-- Replace each part of at least `d` by parts in `[d,2d−1]`,
leaving the entire ordered list of short parts unchanged. -/
theorem surgery_list (d : ℕ) (hd : 0 < d) (old : List ℕ)
    (hpos : ∀ n ∈ old, 0 < n) :
    ∃ new : List ℕ, new.sum = old.sum ∧
      new.filter (fun n => n < d) = old.filter (fun n => n < d) ∧
      ∀ n ∈ new, 0 < n ∧ n ≤ 2*d-1 := by
  induction old with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a old ih =>
      obtain ⟨tail, hsum, hshort, htail⟩ := ih (fun n hn => hpos n (by simp [hn]))
      by_cases ha : a < d
      · refine ⟨a :: tail, by simp [hsum], by simp [ha, hshort], ?_⟩
        intro n hn
        rcases List.mem_cons.1 hn with h | h
        · subst n
          exact ⟨hpos _ (by simp), by omega⟩
        · exact htail n h
      · obtain ⟨parts, hpSum, hp⟩ := MatchingCycleSurgery.bounded_parts a d hd (by omega)
        have hnil : parts.filter (fun n => n < d) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro n hn
          simpa using not_lt_of_ge (hp n hn).1
        refine ⟨parts ++ tail, by simp [hpSum, hsum], ?_, ?_⟩
        · simp [List.filter_append, hnil, hshort, ha]
        · intro n hn
          rcases List.mem_append.1 hn with h | h
          · exact ⟨lt_of_lt_of_le hd (hp n h).1, (hp n h).2⟩
          · exact htail n h

private theorem cast_pairPartner {n n' : ℕ} (h : n = n') (c : Bool)
    (x : Fin n × Bool) :
    (finCongr h (pairPartner c x).1, (pairPartner c x).2) =
      pairPartner c (finCongr h x.1, x.2) := by
  subst n'
  rfl

private def canonicalRed (m : ℕ) : Equiv.Perm (Vertices m) :=
  asPerm red MatchingCyclePartition.red_involutive

/-- Classify an arbitrary blue matching over the canonical red matching. -/
noncomputable def originalModel {m : ℕ} (b : Vertices m → Vertices m)
    (hb : Function.Involutive b) (hb₀ : ∀ x, b x ≠ x) : Model b := by
  let r := canonicalRed m
  let bp := asPerm b hb
  let hr : Function.Involutive r := MatchingCyclePartition.red_involutive
  let hr₀ : ∀ x, r x ≠ x := MatchingCyclePartition.red_ne_self
  let C := MatchingCycleClassification.Component (r := r) (b := bp) hr hb
  letI : Fintype C := Fintype.ofFinite C
  let w : C → ℕ := MatchingCycleClassification.width hr hb
  let index := (Fintype.equivFin C).symm
  let l := List.ofFn (fun i => w (index i))
  let ei : Fin l.length ≃ C := (finCongr List.length_ofFn).trans index
  have hw (i : Fin l.length) : l.get i = w (ei i) := by
    simp [l, ei, List.get_eq_getElem, Fin.cast]
  let entry (i : Fin l.length) : Fin (l.get i) × Bool ≃ Fin (w (ei i)) × Bool :=
    Equiv.prodCongr (finCongr (hw i)) (Equiv.refl Bool)
  let ec : (Σ i : Fin l.length, Fin (l.get i) × Bool) ≃ Σ i : C, Fin (w i) × Bool :=
    Equiv.sigmaCongr ei entry
  let ed := MatchingCycleClassification.decompose (r := r) (b := bp) hr hb hr₀ hb₀
  refine ⟨l, ?_, ?_, ec.trans ed, ?_⟩
  · have hcard := MatchingCycleClassification.card_eq_two_mul_sum_width (r := r) (b := bp)
      hr hb hr₀ hb₀
    have hsum : l.sum = ∑ i : C, w i := by
      change (List.ofFn (fun i => w (index i))).sum = _
      rw [List.sum_ofFn]
      exact index.sum_comp w
    have hv : Fintype.card (Vertices m) = m * 2 := by simp
    rw [hv, ← hsum] at hcard
    omega
  · intro i
    rw [hw i]
    exact MatchingCycleClassification.width_pos (r := r) (b := bp) hr hb (ei i)
  · rintro c i ⟨j, x⟩
    have hstep : entry i (pairPartner c (j, x)) = pairPartner c (entry i (j, x)) :=
      cast_pairPartner (hw i) c (j, x)
    change partner b c (ed ⟨ei i, entry i (j, x)⟩) =
      ed ⟨ei i, entry i (pairPartner c (j, x))⟩
    rw [hstep]
    cases c
    · cases x
      · exact MatchingCycleClassification.decompose_blue_false (r := r) (b := bp)
          hr hb hr₀ hb₀ _ _
      · exact MatchingCycleClassification.decompose_blue_true (r := r) (b := bp)
          hr hb hr₀ hb₀ _ _
    · exact MatchingCycleClassification.decompose_red (r := r) (b := bp) hr hb hr₀ hb₀ _ _ _

private theorem listSum {m : ℕ} (l : List ℕ) (h : l.sum = m) :
    (∑ i : Fin l.length, l.get i) = m :=
  (MatchingCyclePartition.sum_list_get l).trans h

/-- The canonical replacement matching for the given list of half-lengths. -/
def blueFor {m : ℕ} (l : List ℕ) (h : l.sum = m) : Vertices m → Vertices m :=
  MatchingCyclePartition.blue l.get (listSum l h)

theorem blueFor_involutive {m : ℕ} (l : List ℕ) (h : l.sum = m) :
    Function.Involutive (blueFor l h) :=
  MatchingCyclePartition.blue_involutive _ _

theorem blueFor_ne_self {m : ℕ} (l : List ℕ) (h : l.sum = m) (x : Vertices m) :
    blueFor l h x ≠ x :=
  MatchingCyclePartition.blue_ne_self _ _ _

def liftFor {m : ℕ} (l : List ℕ) (h : l.sum = m) : Equiv.Perm (Vertices m) :=
  MatchingCyclePartition.lift l.get (listSum l h)

theorem liftFor_red {m : ℕ} (l : List ℕ) (h : l.sum = m) (x : Vertices m) :
    liftFor l h (red x) = blueFor l h (liftFor l h x) :=
  MatchingCyclePartition.lift_red _ _ _

/-- The constructed matching has precisely the given color model. -/
def constructedModel {m : ℕ} (l : List ℕ) (h : l.sum = m)
    (hpos : ∀ i : Fin l.length, 0 < l.get i) : Model (blueFor l h) := by
  let n := MatchingCyclePartition.numbered l.get (listSum l h)
  let e := (Equiv.sigmaProdDistrib (fun i : Fin l.length => Fin (l.get i)) Bool).symm
  refine ⟨l, h, hpos, e.trans n, ?_⟩
  rintro c i ⟨j, d⟩
  cases c
  · change n (MatchingCyclePartition.blockBlue l.get (n.symm (n (⟨i, j⟩, d)))) =
      n (⟨i, (pairPartner false (j, d)).1⟩, (pairPartner false (j, d)).2)
    rw [Equiv.symm_apply_apply]
    cases d <;> rfl
  · rfl

structure Surgery {m : ℕ} (original : Vertices m → Vertices m) (d : ℕ) where
  before : Model original
  replacement : Vertices m → Vertices m
  after : Model replacement
  short_eq : after.widths.filter (fun n => n < d) = before.widths.filter (fun n => n < d)
  bounded : ∀ n ∈ after.widths, n ≤ 2*d-1
  reachable_bound : ∀ v,
    Nat.card {w // MatchingCyclePartition.Reach red replacement v w} ≤ 2 * (2*d-1)
  involutive : Function.Involutive replacement
  fixedPointFree : ∀ x, replacement x ≠ x
  lift : Equiv.Perm (Vertices m)
  lift_red : ∀ x, lift (red x) = replacement (lift x)

/-- Cycle surgery for any blue perfect matching over canonical red. -/
theorem exists_surgery {m : ℕ} (b : Vertices m → Vertices m)
    (hb : Function.Involutive b) (hb₀ : ∀ x, b x ≠ x) (d : ℕ) (hd : 0 < d) :
    Nonempty (Surgery b d) := by
  let old := originalModel b hb hb₀
  have hpos (n : ℕ) (hn : n ∈ old.widths) : 0 < n := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hn
    exact old.positive i
  obtain ⟨l, hs, hshort, hbound⟩ := surgery_list d hd old.widths hpos
  let hh := hs.trans old.total
  have hnew (i : Fin l.length) : 0 < l.get i := (hbound _ (List.get_mem _ _)).1
  refine ⟨⟨old, blueFor l hh, constructedModel l hh hnew, hshort, fun n hn => (hbound n hn).2,
    ?_, blueFor_involutive l hh, blueFor_ne_self l hh, liftFor l hh, liftFor_red l hh⟩⟩
  intro v
  change Nat.card {w // MatchingCyclePartition.Reach red
    (MatchingCyclePartition.blue l.get (listSum l hh)) v w} ≤ _
  rw [MatchingCyclePartition.component_size]
  exact Nat.mul_le_mul_left 2 ((hbound _ (List.get_mem _ _)).2)

/-- The number of vertices in each modular cycle. -/
def Model.evenLength {m : ℕ} {b : Vertices m → Vertices m} (a : Model b)
    (i : Fin a.widths.length) : ℕ :=
  2 * a.widths.get i

/-- Install this family of instances when applying lemmas about the modular model. -/
theorem Model.evenLength_neZero {m : ℕ} {b : Vertices m → Vertices m} (a : Model b) :
    ∀ i, NeZero (a.evenLength i) := fun i => ⟨by
      have hp := a.positive i
      unfold Model.evenLength
      omega⟩

/-- The model's cycle lengths agree with twice each entry of its list. -/
theorem Model.lengths_eq {m : ℕ} {b : Vertices m → Vertices m} (a : Model b) :
    MatchingSurgeryCounts.lengths a.evenLength = (a.widths.map (2 * ·) : Multiset ℕ) := by
  rw [MatchingSurgeryCounts.lengths, Finset.val_univ_fin]
  change (((List.finRange _).map ((2 * ·) ∘ a.widths.get)) : Multiset ℕ) = _
  rw [← List.map_map, List.map_get_finRange]

private theorem sum_map_double (l : List ℕ) :
    (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.mul_add]

theorem Model.lengths_sum {m : ℕ} {b : Vertices m → Vertices m} (a : Model b) :
    (MatchingSurgeryCounts.lengths a.evenLength).sum = 2 * m := by
  rw [a.lengths_eq]
  change (a.widths.map (2 * ·)).sum = _
  rw [sum_map_double, a.total]

/-- The explicit color-preserving modular model for the overlay. -/
noncomputable def Model.modEquiv {m : ℕ} {b : Vertices m → Vertices m} (a : Model b) :
    MatchingSurgeryCounts.Cycles a.evenLength ≃ Vertices m := by
  letI := a.evenLength_neZero
  let e (i : Fin a.widths.length) : ZMod (a.evenLength i) ≃ Fin (a.widths.get i) × Bool := by
    letI : NeZero (2 * a.widths.get i) := a.evenLength_neZero i
    exact (MatchingCyclePartition.cycleCoordinates (a.widths.get i)).symm
  exact (Equiv.sigmaCongrRight e).trans a.equiv

theorem Model.modEquiv_partner {m : ℕ} {b : Vertices m → Vertices m} (a : Model b) :
    letI := a.evenLength_neZero
    ∀ c (x : MatchingSurgeryCounts.Cycles a.evenLength),
      partner b c (a.modEquiv x) =
        a.modEquiv (MatchingSurgeryCounts.sigP a.evenLength c x) := by
  let := a.evenLength_neZero
  rintro c ⟨i, z⟩
  let : NeZero (2 * a.widths.get i) := a.evenLength_neZero i
  let e := MatchingCyclePartition.cycleCoordinates (a.widths.get i)
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective z
  have hstep : e (pairPartner c (j, d)) =
      MatchingLocalCover.cycP (a.evenLength i) c (e (j, d)) :=
    MatchingCyclePartition.cycleCoordinates_step c j d
  change partner b c (a.equiv ⟨i, e.symm (e (j, d))⟩) =
    a.equiv ⟨i, e.symm (MatchingLocalCover.cycP (a.evenLength i) c (e (j, d)))⟩
  rw [← hstep, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact a.preserves c i (j, d)

private theorem filter_doubled (l : List ℕ) {d k : ℕ} (h : k < 2*d) :
    (l.map (2 * ·)).filter (fun n => n ≤ k) =
      ((l.filter (fun n => n < d)).map (2 * ·)).filter (fun n => n ≤ k) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
      by_cases hn : n < d
      · by_cases hk : 2*n ≤ k <;> simp [hn, hk, ih]
      · have hk : ¬ 2*n ≤ k := by omega
        simp [hn, hk, ih]

/-- The full vertex lengths at most `k` are unchanged whenever `k < 2*d`. -/
theorem Surgery.short_lengths_eq {m : ℕ} {b : Vertices m → Vertices m} {d : ℕ}
    (s : Surgery b d) {k : ℕ} (h : k < 2*d) :
    (MatchingSurgeryCounts.lengths s.before.evenLength).filter (· ≤ k) =
      (MatchingSurgeryCounts.lengths s.after.evenLength).filter (· ≤ k) := by
  rw [s.before.lengths_eq, s.after.lengths_eq]
  change (((s.before.widths.map (2 * ·)).filter (fun n => n ≤ k)) : Multiset ℕ) =
    (((s.after.widths.map (2 * ·)).filter (fun n => n ≤ k)) : Multiset ℕ)
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  rw [filter_doubled s.before.widths h, filter_doubled s.after.widths h, s.short_eq]

/-- The total vertex mass in full lengths larger than `k` is also unchanged. -/
theorem Surgery.long_lengths_sum_eq {m : ℕ} {b : Vertices m → Vertices m} {d : ℕ}
    (s : Surgery b d) {k : ℕ} (h : k < 2*d) :
    ((MatchingSurgeryCounts.lengths s.before.evenLength).filter (k < ·)).sum =
      ((MatchingSurgeryCounts.lengths s.after.evenLength).filter (k < ·)).sum := by
  have hsplit (l : Multiset ℕ) : (l.filter (· ≤ k)).sum + (l.filter (k < ·)).sum = l.sum := by
    rw [← Multiset.sum_add]
    have he : l.filter (k < ·) = l.filter (fun n => ¬ n ≤ k) := by
      apply Multiset.filter_congr
      simp
    rw [he, Multiset.filter_add_not]
  have hbefore := hsplit (MatchingSurgeryCounts.lengths s.before.evenLength)
  have hafter := hsplit (MatchingSurgeryCounts.lengths s.after.evenLength)
  rw [s.before.lengths_sum, s.short_lengths_eq h] at hbefore
  rw [s.after.lengths_sum] at hafter
  omega

end MatchingConcreteSurgery
