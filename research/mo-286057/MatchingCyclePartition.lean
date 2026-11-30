import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Prescribed alternating cycles for a fixed perfect matching

For each part of size `r`, use `Fin r × Bool`. Red flips the Boolean
coordinate. Blue pairs `(j, true)` with `(j + 1, false)`, using cyclic
indices. Numbering the fibers consecutively transports the construction
to `Fin m × Bool` and preserves the canonical red matching.
-/

namespace MatchingCyclePartition

open scoped BigOperators

/-- The canonical red partner. -/
def red {α : Type*} (x : α × Bool) : α × Bool := (x.1, !x.2)

theorem red_involutive {α : Type*} : Function.Involutive (@red α) := by
  rintro ⟨i, b⟩
  cases b <;> rfl

theorem red_ne_self {α : Type*} (x : α × Bool) : red x ≠ x := by
  rcases x with ⟨i, b⟩
  cases b <;> simp [red]

/-- Reachability by either color. The two partner maps are involutions
in the construction, so this is undirected connectivity. -/
def Reach {α : Type*} (r b : α → α) : α → α → Prop :=
  Relation.ReflTransGen (fun x y => r x = y ∨ b x = y)

abbrev Blocks {k : ℕ} (len : Fin k → ℕ) := (Σ i : Fin k, Fin (len i)) × Bool

/-- Blue partner in the indexed model with one fiber per cycle. -/
def blockBlue {k : ℕ} (len : Fin k → ℕ) : Blocks len → Blocks len
  | (⟨i, j⟩, true) => (⟨i, finRotate (len i) j⟩, false)
  | (⟨i, j⟩, false) => (⟨i, (finRotate (len i)).symm j⟩, true)

theorem blockBlue_involutive {k : ℕ} (len : Fin k → ℕ) :
    Function.Involutive (blockBlue len) := by
  rintro ⟨⟨i, j⟩, b⟩
  cases b <;> simp only [blockBlue, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem blockBlue_ne_self {k : ℕ} (len : Fin k → ℕ) (x : Blocks len) :
    blockBlue len x ≠ x := by
  rintro hx
  rcases x with ⟨⟨i, j⟩, b⟩
  have hb := congrArg Prod.snd hx
  cases b <;> simp [blockBlue] at hb

private theorem rotate_transitive {n : ℕ} (x y : Fin n) :
    ∃ t : ℕ, ((finRotate n) ^ t) x = y := by
  by_cases hn : 2 ≤ n
  · have hmove (z : Fin n) : finRotate n z ≠ z := by
      apply Equiv.Perm.mem_support.mp
      rw [support_finRotate_of_le hn]
      exact Finset.mem_univ _
    exact (isCycle_finRotate_of_le hn).exists_pow_eq (hmove x) (hmove y)
  · refine ⟨0, ?_⟩
    suffices x = y by simpa using this
    apply Fin.ext
    omega

private theorem reach_rotate {k : ℕ} (len : Fin k → ℕ) (i : Fin k)
    (x : Fin (len i)) (t : ℕ) :
    Reach red (blockBlue len) (⟨i, x⟩, false)
      (⟨i, ((finRotate (len i)) ^ t) x⟩, false) := by
  induction t with
  | zero =>
      rw [pow_zero, Equiv.Perm.one_apply]
      exact .refl
  | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih.tail (Or.inl rfl)).tail (Or.inr rfl)

/-- Two vertices in the indexed model are connected exactly when their
block indices agree. -/
theorem block_reach_iff {k : ℕ} (len : Fin k → ℕ) (x y : Blocks len) :
    Reach red (blockBlue len) x y ↔ x.1.1 = y.1.1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail u v _ huv ih =>
        refine ih.trans ?_
        rcases huv with h | h
        · rw [← h]
          rfl
        · rw [← h]
          rcases u with ⟨⟨i, j⟩, b⟩
          cases b <;> rfl
  · rcases x with ⟨⟨i, x⟩, b⟩
    rcases y with ⟨⟨j, y⟩, d⟩
    intro h
    change i = j at h
    subst j
    obtain ⟨t, ht⟩ := rotate_transitive x y
    have hfirst : Reach red (blockBlue len) (⟨i, x⟩, b) (⟨i, x⟩, false) := by
      cases b
      · exact .refl
      · exact .single (Or.inl rfl)
    have hlast : Reach red (blockBlue len) (⟨i, y⟩, false) (⟨i, y⟩, d) := by
      cases d
      · exact .refl
      · exact .single (Or.inl rfl)
    have hmiddle := reach_rotate len i x t
    rw [ht] at hmiddle
    exact hfirst.trans (hmiddle.trans hlast)

/-- Number the fibers consecutively, keeping the endpoint bit. -/
def numbered {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m) :
    Blocks len ≃ Fin m × Bool :=
  Equiv.prodCongr (finSigmaFinEquiv.trans (finCongr h)) (Equiv.refl Bool)

theorem numbered_red {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (x : Blocks len) : numbered len h (red x) = red (numbered len h x) := by
  rfl

/-- The constructed blue partner on the same vertex set as the canonical red
matching. -/
def blue {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m) (x : Fin m × Bool) :
    Fin m × Bool :=
  numbered len h (blockBlue len ((numbered len h).symm x))

theorem blue_involutive {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m) :
    Function.Involutive (blue len h) := by
  intro x
  simp only [blue, Equiv.symm_apply_apply]
  rw [blockBlue_involutive len, Equiv.apply_symm_apply]

theorem blue_ne_self {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (x : Fin m × Bool) : blue len h x ≠ x := by
  intro hx
  have := congrArg (numbered len h).symm hx
  exact blockBlue_ne_self len _ (by simpa [blue] using this)

/-- Map each red pair to its corresponding blue pair within a block. -/
def blockLift {k : ℕ} (len : Fin k → ℕ) : Equiv.Perm (Blocks len) where
  toFun
    | (⟨i, j⟩, false) => (⟨i, j⟩, false)
    | (⟨i, j⟩, true) => (⟨i, (finRotate (len i)).symm j⟩, true)
  invFun
    | (⟨i, j⟩, false) => (⟨i, j⟩, false)
    | (⟨i, j⟩, true) => (⟨i, finRotate (len i) j⟩, true)
  left_inv := by
    rintro ⟨⟨i, j⟩, b⟩
    cases b
    · rfl
    · change ((⟨i, finRotate (len i) ((finRotate (len i)).symm j)⟩, true) : Blocks len) =
        (⟨i, j⟩, true)
      rw [Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨⟨i, j⟩, b⟩
    cases b
    · rfl
    · change ((⟨i, (finRotate (len i)).symm (finRotate (len i) j)⟩, true) : Blocks len) =
        (⟨i, j⟩, true)
      rw [Equiv.symm_apply_apply]

theorem blockLift_red {k : ℕ} (len : Fin k → ℕ) (x : Blocks len) :
    blockLift len (red x) = blockBlue len (blockLift len x) := by
  rcases x with ⟨⟨i, j⟩, b⟩
  cases b
  · rfl
  · change ((⟨i, j⟩, false) : Blocks len) =
      (⟨i, finRotate (len i) ((finRotate (len i)).symm j)⟩, false)
    rw [Equiv.apply_symm_apply]

/-- An explicit permutation sending the canonical red matching to blue. -/
def lift {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m) :
    Equiv.Perm (Fin m × Bool) :=
  ((numbered len h).symm.trans (blockLift len)).trans (numbered len h)

theorem lift_red {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m) (x : Fin m × Bool) :
    lift len h (red x) = blue len h (lift len h x) := by
  let e := numbered len h
  have hred : e.symm (red x) = red (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, numbered_red, e.apply_symm_apply]
  change e (blockLift len (e.symm (red x))) =
    e (blockBlue len (e.symm (e (blockLift len (e.symm x)))))
  rw [hred, blockLift_red, Equiv.symm_apply_apply]

/-- Index of the alternating component of a numbered vertex. -/
def componentIndex {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (x : Fin m × Bool) : Fin k :=
  ((numbered len h).symm x).1.1

theorem reach_iff_componentIndex {k m : ℕ} (len : Fin k → ℕ)
    (h : (∑ i, len i) = m) (x y : Fin m × Bool) :
    Reach red (blue len h) x y ↔ componentIndex len h x = componentIndex len h y := by
  let e := numbered len h
  have hr (v) : e.symm (red v) = red (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply, numbered_red, e.apply_symm_apply]
  have hb (v) : e.symm (blue len h v) = blockBlue len (e.symm v) := by
    simp [e, blue]
  constructor
  · intro hxy
    apply (block_reach_iff len _ _).mp
    exact hxy.lift e.symm (fun _ _ hp => hp.imp
      (fun he => by rw [← hr, he]) (fun he => by rw [← hb, he]))
  · intro hxy
    have hReach := (block_reach_iff len (e.symm x) (e.symm y)).2 hxy
    have hLift := hReach.lift e (p := fun u v => red u = v ∨ blue len h u = v)
      (fun _ _ hp => hp.imp (fun he => by rw [← numbered_red, he])
        (fun he => by simp [e, blue, he]))
    change Reach red (blue len h) (e (e.symm x)) (e (e.symm y)) at hLift
    simpa only [e.apply_symm_apply] using hLift

/-- Every block with positive half-length occurs. -/
theorem componentIndex_surjective {k m : ℕ} (len : Fin k → ℕ)
    (h : (∑ i, len i) = m) (hpos : ∀ i, 0 < len i) :
    Function.Surjective (componentIndex len h) := by
  intro i
  refine ⟨numbered len h (⟨i, ⟨0, hpos i⟩⟩, false), ?_⟩
  simp [componentIndex]

/-- A component fiber carries precisely the two endpoints of each of its
prescribed red pairs. -/
noncomputable def fiberEquiv {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (i : Fin k) :
    Fin (len i) × Bool ≃ {x : Fin m × Bool // componentIndex len h x = i} := by
  let e := numbered len h
  let f : Fin (len i) × Bool → {x : Fin m × Bool // componentIndex len h x = i} :=
    fun x => ⟨e (⟨i, x.1⟩, x.2), by simp [e, componentIndex]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨u, b⟩ ⟨v, d⟩ huv
    have he := e.injective (congrArg Subtype.val huv)
    cases he
    rfl
  · intro x
    rcases hx : e.symm x.val with ⟨⟨j, u⟩, b⟩
    have hj : j = i := by
      have hxi := x.property
      change (e.symm x.val).1.1 = i at hxi
      rw [hx] at hxi
      exact hxi
    subst j
    refine ⟨(u, b), Subtype.ext ?_⟩
    change e (⟨i, u⟩, b) = x.val
    rw [← hx, e.apply_symm_apply]

theorem fiberEquiv_red {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (i : Fin k) (j : Fin (len i)) (b : Bool) :
    red (fiberEquiv len h i (j, b)).val = (fiberEquiv len h i (j, !b)).val :=
  rfl

theorem fiberEquiv_blue_true {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (i : Fin k) (j : Fin (len i)) :
    blue len h (fiberEquiv len h i (j, true)).val =
      (fiberEquiv len h i (finRotate (len i) j, false)).val := by
  change numbered len h (blockBlue len ((numbered len h).symm
    (numbered len h (⟨i, j⟩, true)))) = numbered len h (⟨i, finRotate (len i) j⟩, false)
  rw [Equiv.symm_apply_apply]
  rfl

theorem fiberEquiv_blue_false {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (i : Fin k) (j : Fin (len i)) :
    blue len h (fiberEquiv len h i (j, false)).val =
      (fiberEquiv len h i ((finRotate (len i)).symm j, true)).val := by
  change numbered len h (blockBlue len ((numbered len h).symm
    (numbered len h (⟨i, j⟩, false)))) =
      numbered len h (⟨i, (finRotate (len i)).symm j⟩, true)
  rw [Equiv.symm_apply_apply]
  rfl

theorem component_size {k m : ℕ} (len : Fin k → ℕ) (h : (∑ i, len i) = m)
    (x : Fin m × Bool) :
    Nat.card {y // Reach red (blue len h) x y} = 2 * len (componentIndex len h x) := by
  have e : {y // Reach red (blue len h) x y} ≃
      {y // componentIndex len h y = componentIndex len h x} :=
    Equiv.subtypeEquivRight (fun y => (reach_iff_componentIndex len h x y).trans eq_comm)
  rw [Nat.card_congr (e.trans (fiberEquiv len h _).symm)]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

theorem sum_list_get (l : List ℕ) : (∑ i : Fin l.length, l.get i) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp [Fin.sum_univ_succ]

/-- Every list of positive half-lengths summing to `m) is realized on
`Fin m × Bool` with the canonical red matching. -/
theorem realize_list (l : List ℕ) {m : ℕ} (hsum : l.sum = m)
    (hpos : ∀ i : Fin l.length, 0 < l.get i) :
    ∃ (b : Fin m × Bool → Fin m × Bool) (idx : Fin m × Bool → Fin l.length),
      Function.Involutive b ∧ (∀ x, b x ≠ x) ∧ Function.Surjective idx ∧
      (∀ x y, Reach red b x y ↔ idx x = idx y) ∧
      ∀ x, Nat.card {y // Reach red b x y} = 2 * l.get (idx x) := by
  let hh := (sum_list_get l).trans hsum
  exact ⟨blue l.get hh, componentIndex l.get hh, blue_involutive _ _,
    blue_ne_self _ _, componentIndex_surjective _ _ hpos, reach_iff_componentIndex _ _,
    component_size _ _⟩

private def digit {n : ℕ} (x : Fin n × Bool) : ℕ := 2 * x.1.val + x.2.toNat

private theorem digit_lt {n : ℕ} (x : Fin n × Bool) : digit x < 2 * n := by
  rcases x with ⟨j, b⟩
  have hj := j.isLt
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  change 2 * j.val + b.toNat < 2 * n
  omega

/-- Interleave the even and odd endpoints to obtain modular cycle coordinates. -/
noncomputable def cycleCoordinates (n : ℕ) [NeZero (2 * n)] :
    Fin n × Bool ≃ ZMod (2 * n) := by
  refine Equiv.ofBijective (fun x => (digit x : ZMod (2 * n))) ⟨?_, ?_⟩
  · rintro ⟨j, b⟩ ⟨k, d⟩ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (digit_lt (j, b)),
      ZMod.val_natCast_of_lt (digit_lt (k, d))] at hv
    have hjk : j = k := by
      apply Fin.ext
      cases b <;> cases d <;> simp [digit] at hv <;> omega
    subst k
    cases b <;> cases d <;> simp [digit] at hv ⊢
  · intro z
    have hz := ZMod.val_lt z
    let j : Fin n := ⟨z.val / 2, by omega⟩
    refine ⟨(j, decide (z.val % 2 = 1)), ?_⟩
    have hdigit : digit (j, decide (z.val % 2 = 1)) = z.val := by
      by_cases hp : z.val % 2 = 1 <;> simp [digit, j, hp] <;> omega
    change ((digit (j, decide (z.val % 2 = 1)) : ℕ) : ZMod (2 * n)) = z
    rw [hdigit, ZMod.natCast_zmod_val]

theorem cycleCoordinates_apply {n : ℕ} [NeZero (2 * n)] (j : Fin n) (b : Bool) :
    cycleCoordinates n (j, b) = (2 * j.val + b.toNat : ℕ) := rfl

theorem cycleCoordinates_val {n : ℕ} [NeZero (2 * n)] (j : Fin n) (b : Bool) :
    (cycleCoordinates n (j, b)).val = 2 * j.val + b.toNat :=
  ZMod.val_natCast_of_lt (digit_lt (j, b))

theorem cycleCoordinates_red_false {n : ℕ} [NeZero (2 * n)] (j : Fin n) :
    cycleCoordinates n (j, true) = cycleCoordinates n (j, false) + 1 := by
  simp [cycleCoordinates_apply, Nat.cast_add]

theorem cycleCoordinates_red_true {n : ℕ} [NeZero (2 * n)] (j : Fin n) :
    cycleCoordinates n (j, false) = cycleCoordinates n (j, true) - 1 :=
  eq_sub_of_add_eq (cycleCoordinates_red_false j).symm

/-- In modular coordinates a blue step from an odd vertex is addition by one,
including the step that wraps around the cycle. -/
theorem cycleCoordinates_blue_true {n : ℕ} [NeZero (2 * n)] (j : Fin n) :
    cycleCoordinates n (finRotate n j, false) = cycleCoordinates n (j, true) + 1 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
      simp only [cycleCoordinates_apply, Bool.toNat_false, Bool.toNat_true, add_zero,
        coe_finRotate]
      by_cases h : j = Fin.last n
      · rw [if_pos h, h, Fin.val_last]
        have hcast : ((2 * (n + 1) : ℕ) : ZMod (2 * (n + 1))) = 0 :=
          ZMod.natCast_self _
        push_cast at hcast ⊢
        exact hcast.symm.trans (by ring)
      · rw [if_neg h]
        push_cast
        ring

theorem cycleCoordinates_blue_false {n : ℕ} [NeZero (2 * n)] (j : Fin n) :
    cycleCoordinates n ((finRotate n).symm j, true) = cycleCoordinates n (j, false) - 1 := by
  apply eq_sub_of_add_eq
  simpa only [Equiv.apply_symm_apply] using
    (cycleCoordinates_blue_true ((finRotate n).symm j)).symm

/-- In these coordinates a red step moves forward from an even vertex
and a blue step moves forward from an odd vertex. -/
theorem cycleCoordinates_step {n : ℕ} [NeZero (2 * n)] (c : Bool) (j : Fin n) (b : Bool) :
    let z := cycleCoordinates n (j, b)
    let next := if c then (j, !b) else if b then (finRotate n j, false)
      else ((finRotate n).symm j, true)
    cycleCoordinates n next =
      z + ((if decide ((z.val : ℤ) % 2 = 0) = c then 1 else -1 : ℤ) : ZMod (2 * n)) := by
  dsimp only
  have hparity : ((cycleCoordinates n (j, b)).val : ℤ) % 2 = (b.toNat : ℤ) := by
    rw [cycleCoordinates_val]
    cases b <;> simp
  rw [hparity]
  cases c <;> cases b
  · simpa [sub_eq_add_neg] using cycleCoordinates_blue_false j
  · simpa using cycleCoordinates_blue_true j
  · simpa using cycleCoordinates_red_false j
  · simpa [sub_eq_add_neg] using cycleCoordinates_red_true j

end MatchingCyclePartition
