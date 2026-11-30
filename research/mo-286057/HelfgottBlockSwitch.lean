import MatchingSwitchDescent
import Mathlib.Data.Real.Basic

/-!
# Connecting two perfect matchings by within-block relabelling

The projection retains the edges of both matchings, allowing loops. Connectivity depends
only on the presence of projected edges. A surjective labelling assigns one label to each
nonempty block of the partition.
-/

namespace HelfgottBlockSwitch

open MatchingConfigurationLaw MatchingCyclePartition MatchingGraphComponents
  MatchingComponentSwitch MatchingSwitchDescent
open scoped BigOperators Classical

variable {V I : Type*}

/-- The subgroup of permutations acting within the fibres of the block map. -/
def blockGroup (p : V → I) : Subgroup (Equiv.Perm V) where
  carrier := {g | ∀ x, p (g x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' {g h} hg hh := fun x =>
    (hg (h x)).trans (hh x)
  inv_mem' {g} hg := fun x => by
    have h := hg (g.symm x)
    simpa using h.symm

/-- Directed presentation of the projected edges of one matching. Both orientations
are present since the matching is involutive. -/
def ProjectedEdge (p : V → I) (M : Matching V) (i j : I) : Prop :=
  ∃ x, p x = i ∧ p (M.val x) = j

/-- Reachability in the union of the two projected edge relations. -/
def BlockReach (p : V → I) (B C : Matching V) : I → I → Prop :=
  Relation.ReflTransGen (fun i j => ProjectedEdge p B i j ∨ ProjectedEdge p C i j)

theorem projectedEdge_smul_iff (p : V → I) (C : Matching V)
    {g : Equiv.Perm V} (hg : g ∈ blockGroup p) (i j : I) :
    ProjectedEdge p (g • C) i j ↔ ProjectedEdge p C i j := by
  have hfix : ∀ x, p (g x) = p x := hg
  have hsymm : ∀ x, p (g.symm x) = p x := (blockGroup p).inv_mem hg
  constructor
  · rintro ⟨x, hx, he⟩
    change p (g (C.val (g.symm x))) = j at he
    exact ⟨g.symm x, (hsymm x).trans hx, (hfix _).symm.trans he⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨g x, (hfix x).trans hx, ?_⟩
    change p (g (C.val (g.symm (g x)))) = j
    simpa only [Equiv.symm_apply_apply, hfix] using he

theorem blockReach_smul_iff (p : V → I) (B C : Matching V)
    {g : Equiv.Perm V} (hg : g ∈ blockGroup p) (i j : I) :
    BlockReach p B (g • C) i j ↔ BlockReach p B C i j := by
  unfold BlockReach
  simp only [projectedEdge_smul_iff p C hg]

private theorem swap_mem_blockGroup (p : V → I) {a b : V} (hab : p a = p b) :
    Equiv.swap a b ∈ blockGroup p := by
  change ∀ x, p (Equiv.swap a b x) = p x
  intro x
  by_cases ha : x = a
  · subst x
    rw [Equiv.swap_apply_left, hab]
  by_cases hb : x = b
  · subst x
    rw [Equiv.swap_apply_right, hab]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem blockReach_of_reach (p : V → I) (B C : Matching V) {x y : V}
    (h : Reach B.val C.val x y) : BlockReach p B C (p x) (p y) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    apply ih.tail
    rcases huv with e | e
    · exact Or.inl ⟨u, rfl, congrArg p e⟩
    · exact Or.inr ⟨u, rfl, congrArg p e⟩

/-- When each fibre lies in one union component, projected walks lift to connectivity
between any vertices above their endpoints. -/
private theorem reach_of_blockReach (p : V → I) (B C : Matching V)
    (hfibre : ∀ x y, p x = p y → Reach B.val C.val x y)
    {i j : I} (h : BlockReach p B C i j) :
    ∀ x y, p x = i → p y = j → Reach B.val C.val x y := by
  induction h with
  | refl => exact fun x y hx hy => hfibre x y (hx.trans hy.symm)
  | tail _ huv ih =>
    intro x y hx hy
    rcases huv with ⟨u, hu, hv⟩ | ⟨u, hu, hv⟩
    · exact ((ih x u hx hu).trans (reach_first B C u)).trans
        (hfibre _ _ (hv.trans hy.symm))
    · exact ((ih x u hx hu).trans (reach_second B C u)).trans
        (hfibre _ _ (hv.trans hy.symm))

private theorem exists_block_reach [Finite V] (p : V → I) (B : Matching V) :
    ∀ (n : ℕ) (C : Matching V),
      Nat.card (unionGraph B C).ConnectedComponent = n →
      (∀ i j, BlockReach p B C i j) →
      ∃ g ∈ blockGroup p, ∀ x y, Reach B.val (g • C).val x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn hblock
    by_cases hfibre : ∀ x y, p x = p y → Reach B.val C.val x y
    · refine ⟨1, (blockGroup p).one_mem, ?_⟩
      rw [one_smul]
      exact fun x y => reach_of_blockReach p B C hfibre (hblock (p x) (p y)) x y rfl rfl
    · push Not at hfibre
      obtain ⟨a, b, hab, hne⟩ := hfibre
      have hs := swap_mem_blockGroup p hab
      have hlt := card_components_switch_lt hne
      rw [hn] at hlt
      have hblock' : ∀ i j, BlockReach p B (switch C a b) i j :=
        fun i j => (blockReach_smul_iff p B C hs i j).2 (hblock i j)
      obtain ⟨g, hg, hreach⟩ := ih _ hlt _ rfl hblock'
      refine ⟨g * Equiv.swap a b, (blockGroup p).mul_mem hg hs, ?_⟩
      rw [mul_smul]
      exact hreach

/-- A within-block relabelling of the second matching connects the union exactly when
the projected union is connected. -/
theorem exists_block_connected_iff [Finite V] [Nonempty V] (p : V → I)
    (hp : Function.Surjective p) (B C : Matching V) :
    (∃ g : blockGroup p, (unionGraph B ((g : Equiv.Perm V) • C)).Connected) ↔
      ∀ i j, BlockReach p B C i j := by
  constructor
  · rintro ⟨g, hg⟩ i j
    obtain ⟨x, rfl⟩ := hp i
    obtain ⟨y, rfl⟩ := hp j
    exact (blockReach_smul_iff p B C g.property (p x) (p y)).1
      (blockReach_of_reach p B _ ((connected_iff_reach B _).1 hg x y))
  · intro h
    obtain ⟨g, hg, hreach⟩ := exists_block_reach p B _ C rfl h
    exact ⟨⟨g, hg⟩, (connected_iff_reach B _).2 hreach⟩

/-- Closure of a matching law's positive support under within-block relabelling. -/
def BlockSupportClosed (p : V → I) (z : Matching V → ℝ) : Prop :=
  ∀ (C : Matching V) (g : blockGroup p), 0 < z C →
    0 < z ((g : Equiv.Perm V) • C)

/-- Mass of the connected event under the independent product of two matching laws. -/
noncomputable def connectedMass [Finite V] (w z : Matching V → ℝ) : ℝ :=
  letI := Fintype.ofFinite (Matching V)
  ∑ B, ∑ C, if (unionGraph B C).Connected then w B * z C else 0

theorem connectedMass_pos_iff [Finite V] [Nonempty V] (p : V → I)
    (hp : Function.Surjective p) (w z : Matching V → ℝ)
    (hw : ∀ B, 0 ≤ w B) (hz : ∀ C, 0 ≤ z C) (hclosed : BlockSupportClosed p z) :
    0 < connectedMass w z ↔
      ∃ B C, 0 < w B ∧ 0 < z C ∧ ∀ i j, BlockReach p B C i j := by
  let := Fintype.ofFinite (Matching V)
  have hnonneg (B C : Matching V) :
      0 ≤ (if (unionGraph B C).Connected then w B * z C else 0) := by
    split_ifs
    · exact mul_nonneg (hw B) (hz C)
    · exact le_rfl
  have hmass : 0 < connectedMass w z ↔
      ∃ B C, 0 < w B ∧ 0 < z C ∧ (unionGraph B C).Connected := by
    unfold connectedMass
    rw [Finset.sum_pos_iff_of_nonneg (fun B _ => Finset.sum_nonneg fun C _ => hnonneg B C)]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨B, hB⟩
      rw [Finset.sum_pos_iff_of_nonneg (fun C _ => hnonneg B C)] at hB
      obtain ⟨C, _, hC⟩ := hB
      split_ifs at hC with hcon
      · refine ⟨B, C, lt_of_le_of_ne (hw B) ?_, lt_of_le_of_ne (hz C) ?_, hcon⟩
        · intro he
          simp [← he] at hC
        · intro he
          simp [← he] at hC
      · exact (lt_irrefl _ hC).elim
    · rintro ⟨B, C, hB, hC, hcon⟩
      refine ⟨B, Finset.sum_pos' (fun D _ => hnonneg B D) ?_⟩
      exact ⟨C, Finset.mem_univ _, by rw [if_pos hcon]; exact mul_pos hB hC⟩
  rw [hmass]
  constructor
  · rintro ⟨B, C, hB, hC, hcon⟩
    exact ⟨B, C, hB, hC, (exists_block_connected_iff p hp B C).1 ⟨1, by simpa using hcon⟩⟩
  · rintro ⟨B, C, hB, hC, hcon⟩
    obtain ⟨g, hg⟩ := (exists_block_connected_iff p hp B C).2 hcon
    exact ⟨B, _, hB, hclosed C g hC, hg⟩

/-- A crossing in the first matching connects a two-block projection, regardless of the
second matching. -/
theorem bool_blockReach_of_crossing (p : V → Bool) (B C : Matching V)
    (hcross : ∃ x, p x ≠ p (B.val x)) : ∀ i j, BlockReach p B C i j := by
  obtain ⟨x, hx⟩ := hcross
  have hfor : BlockReach p B C (p x) (p (B.val x)) := .single (Or.inl ⟨x, rfl, rfl⟩)
  have hback : BlockReach p B C (p (B.val x)) (p x) :=
    .single (Or.inl ⟨B.val x, rfl, congrArg p (B.property.1 x)⟩)
  intro i j
  rcases hi : p x <;> rcases hj : p (B.val x) <;> cases i <;> cases j <;>
    simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false] <;>
    exact .refl

theorem connectedMass_pos_of_two_blocks [Finite V] [Nonempty V] (p : V → Bool)
    (hp : Function.Surjective p) (w z : Matching V → ℝ)
    (hw : ∀ B, 0 ≤ w B) (hz : ∀ C, 0 ≤ z C) (hclosed : BlockSupportClosed p z)
    (hB : ∃ B, 0 < w B ∧ ∃ x, p x ≠ p (B.val x))
    (hC : ∃ C, 0 < z C) : 0 < connectedMass w z := by
  obtain ⟨B, hB, hcross⟩ := hB
  obtain ⟨C, hC⟩ := hC
  exact (connectedMass_pos_iff p hp w z hw hz hclosed).2
    ⟨B, C, hB, hC, bool_blockReach_of_crossing p B C hcross⟩

/-- Consecutive projected edges along an ordering of the blocks certify connectivity.
Each edge can come from either matching. -/
theorem blockReach_of_path {n : ℕ} (p : V → Fin (n + 1)) (B C : Matching V)
    (hedge : ∀ i : Fin n,
      ProjectedEdge p B i.castSucc i.succ ∨ ProjectedEdge p C i.castSucc i.succ) :
    ∀ i j, BlockReach p B C i j := by
  have reverseEdge (M : Matching V) {i j} (h : ProjectedEdge p M i j) :
      ProjectedEdge p M j i := by
    obtain ⟨x, hx, hy⟩ := h
    exact ⟨M.val x, hy, by rw [M.property.1 x, hx]⟩
  have forward : ∀ i, BlockReach p B C 0 i :=
    Fin.induction .refl (fun i ih => ih.tail (hedge i))
  have backward : ∀ i, BlockReach p B C i 0 := by
    refine Fin.induction .refl (fun i ih => Relation.ReflTransGen.head ?_ ih)
    exact (hedge i).imp (reverseEdge B) (reverseEdge C)
  exact fun i j => (backward i).trans (forward j)

/-- Independent positive-mass witnesses that supply alternate edges of a block path
give positive connected mass under closure of the second support. -/
theorem connectedMass_pos_of_alternating_path [Finite V] [Nonempty V] {n : ℕ}
    (p : V → Fin (n + 1)) (hp : Function.Surjective p) (w z : Matching V → ℝ)
    (hw : ∀ B, 0 ≤ w B) (hz : ∀ C, 0 ≤ z C) (hclosed : BlockSupportClosed p z)
    (hB : ∃ B, 0 < w B ∧ ∀ i : Fin n, i.val % 2 = 0 →
      ProjectedEdge p B i.castSucc i.succ)
    (hC : ∃ C, 0 < z C ∧ ∀ i : Fin n, i.val % 2 ≠ 0 →
      ProjectedEdge p C i.castSucc i.succ) : 0 < connectedMass w z := by
  obtain ⟨B, hwB, hB⟩ := hB
  obtain ⟨C, hzC, hC⟩ := hC
  refine (connectedMass_pos_iff p hp w z hw hz hclosed).2
    ⟨B, C, hwB, hzC, blockReach_of_path p B C ?_⟩
  intro i
  by_cases hi : i.val % 2 = 0
  · exact Or.inl (hB i hi)
  · exact Or.inr (hC i hi)

end HelfgottBlockSwitch
