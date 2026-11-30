import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Relation

/-!
# Alternating cycles of two perfect matchings

Let `f = b * r`, the permutation that follows a red edge and then a
blue edge. Conjugating `f` by `r` reverses it. If red took some point
to its own `f`-orbit, its action on that orbit would be a reflection.
The even and odd reflection parameters would force a fixed point of
red and blue, respectively. Thus a connected component consists of
two disjoint `f)-orbits exchanged by red.
-/

namespace MatchingCycleClassification

open Equiv.Perm
open scoped BigOperators

variable {α : Type*}

/-- Regard an involutive partner function as a permutation. -/
def asPerm (f : α → α) (hf : Function.Involutive f) : Equiv.Perm α :=
  ⟨f, f, hf, hf⟩

@[simp] theorem asPerm_apply (f : α → α) (hf : Function.Involutive f) (x : α) :
    asPerm f hf x = f x := rfl

/-- Reachability using the red or blue partner map. -/
def Reach (r b : Equiv.Perm α) : α → α → Prop :=
  Relation.ReflTransGen (fun x y => r x = y ∨ b x = y)

private theorem reach_red (r b : Equiv.Perm α) (x : α) : Reach r b x (r x) :=
  .single (Or.inl rfl)

private theorem reach_blue (r b : Equiv.Perm α) (x : α) : Reach r b x (b x) :=
  .single (Or.inr rfl)

private theorem involution_inv {p : Equiv.Perm α} (hp : Function.Involutive p) :
    p⁻¹ = p := by
  have h : p * p = 1 := by
    ext x
    exact hp x
  exact inv_eq_of_mul_eq_one_right h

private theorem step_inv {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) : (b * r)⁻¹ = r * b := by
  rw [mul_inv_rev, involution_inv hr, involution_inv hb]

/-- Red conjugates the two-step permutation to its inverse. -/
theorem red_reflects {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (x : α) (t : ℤ) :
    r (((b * r) ^ t) x) = ((b * r) ^ (-t)) (r x) := by
  have hs : SemiconjBy r (b * r) ((b * r)⁻¹) := by
    change r * (b * r) = (b * r)⁻¹ * r
    rw [step_inv hr hb, mul_assoc]
  have hz : r * ((b * r) ^ t) = (((b * r)⁻¹) ^ t) * r := hs.zpow_right t
  rw [inv_zpow, ← zpow_neg] at hz
  exact congrArg (fun p : Equiv.Perm α => p x) hz

private theorem zpow_apply_add (f : Equiv.Perm α) (s t : ℤ) (x : α) :
    (f ^ s) ((f ^ t) x) = (f ^ (s + t)) x := by
  rw [zpow_add, Equiv.Perm.mul_apply]

/-- A vertex and its red partner lie in distinct two-step orbits. This
requires no finiteness assumption. -/
theorem not_sameCycle_red {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (x : α) : ¬ (b * r).SameCycle x (r x) := by
  rintro ⟨k, hk⟩
  by_cases heven : k % 2 = 0
  · let t := k / 2
    have h := red_reflects hr hb x t
    rw [← hk, zpow_apply_add] at h
    have ht : -t + k = t := by dsimp [t]; omega
    rw [ht] at h
    exact hr₀ _ h
  · let t := k / 2 + 1
    have h := red_reflects hr hb x t
    rw [← hk, zpow_apply_add] at h
    have hfix : b (((b * r) ^ t) x) = ((b * r) ^ t) x := by
      calc
        b (((b * r) ^ t) x) = (b * r) (r (((b * r) ^ t) x)) := by
          rw [Equiv.Perm.mul_apply, hr]
        _ = (b * r) (((b * r) ^ (-t + k)) x) := congrArg (fun y => (b * r) y) h
        _ = ((b * r) ^ t) x := by
          have he : 1 + (-t + k) = t := by dsimp [t]; omega
          simpa only [he, zpow_one] using zpow_apply_add (b * r) 1 (-t + k) x
    exact hb₀ _ hfix

/-- Red sends every two-step orbit onto the orbit of the red partner. -/
theorem sameCycle_red_iff {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (x y : α) :
    (b * r).SameCycle (r x) (r y) ↔ (b * r).SameCycle x y := by
  have hforward (u v : α) : (b * r).SameCycle u v →
      (b * r).SameCycle (r u) (r v) := by
    rintro ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    rw [← red_reflects hr hb, ht]
  refine ⟨?_, hforward x y⟩
  intro h
  have hh := hforward _ _ h
  rwa [hr x, hr y] at hh

private theorem reach_pow {r b : Equiv.Perm α} (p : Equiv.Perm α)
    (hp : ∀ x, Reach r b x (p x)) (x : α) (n : ℕ) : Reach r b x ((p ^ n) x) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hp _)

theorem reach_step_zpow {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (x : α) (t : ℤ) :
    Reach r b x (((b * r) ^ t) x) := by
  cases t with
  | ofNat n =>
      exact reach_pow (b * r) (fun y => (reach_red r b y).trans (reach_blue r b (r y))) x n
  | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, step_inv hr hb]
      exact reach_pow (r * b) (fun y => (reach_blue r b y).trans (reach_red r b (b y))) x (n + 1)

/-- The component of `x` is the union of the orbit of `x` and the orbit
of its red partner. -/
theorem reach_iff_sameCycle {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (x y : α) :
    Reach r b x y ↔ (b * r).SameCycle x y ∨ (b * r).SameCycle (r x) y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl SameCycle.rfl
    | @tail u v _ huv ih =>
        have hred : (b * r).SameCycle x (r u) ∨ (b * r).SameCycle (r x) (r u) := by
          rcases ih with hu | hu
          · exact Or.inr ((sameCycle_red_iff hr hb _ _).2 hu)
          · have hh := (sameCycle_red_iff hr hb _ _).2 hu
            rw [hr x] at hh
            exact Or.inl hh
        rcases huv with huv | huv
        · exact huv ▸ hred
        · have hblue : (b * r) (r u) = b u := by rw [Equiv.Perm.mul_apply, hr]
          rw [← huv, ← hblue]
          simpa only [sameCycle_apply_right] using hred
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact reach_step_zpow hr hb x t
    · exact (reach_red r b x).trans (reach_step_zpow hr hb (r x) t)

/-- These two two-step orbits are disjoint. -/
theorem orbits_disjoint {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (x y : α) (h₁ : (b * r).SameCycle x y) (h₂ : (b * r).SameCycle (r x) y) : False :=
  not_sameCycle_red hr hb hr₀ hb₀ x (h₁.trans h₂.symm)

private noncomputable def orbitFinset [Fintype α] (f : Equiv.Perm α) (x : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (f.SameCycle x)

private theorem mem_orbitFinset [Fintype α] (f : Equiv.Perm α) (x y : α) :
    y ∈ orbitFinset f x ↔ f.SameCycle x y := by
  classical
  simp [orbitFinset]

/-- The size of one two-step orbit, which is the half-length of its
alternating cycle. -/
noncomputable def halfLength [Fintype α] (r b : Equiv.Perm α) (x : α) : ℕ :=
  (orbitFinset (b * r) x).card

theorem halfLength_pos [Fintype α] (r b : Equiv.Perm α) (x : α) :
    0 < halfLength r b x :=
  Finset.card_pos.mpr ⟨x, (mem_orbitFinset _ _ _).2 SameCycle.rfl⟩

/-- A two-vertex component occurs exactly when the matching edges coincide. -/
theorem halfLength_eq_one_iff [Fintype α] {r b : Equiv.Perm α}
    (hb : Function.Involutive b) (x : α) :
    halfLength r b x = 1 ↔ r x = b x := by
  classical
  have hfixed : (b * r) x = x ↔ r x = b x := by
    change b (r x) = x ↔ r x = b x
    rw [← b.injective.eq_iff (a := r x) (b := b x), hb x]
  rw [← hfixed]
  change (orbitFinset (b * r) x).card = 1 ↔ (b * r) x = x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
    have hx := (mem_orbitFinset (b * r) x x).2 SameCycle.rfl
    have hnext := (mem_orbitFinset (b * r) x ((b * r) x)).2
      (sameCycle_apply_right.2 SameCycle.rfl)
    rw [hy, Finset.mem_singleton] at hx hnext
    exact hnext.trans hx.symm
  · intro h
    have hs : orbitFinset (b * r) x = {x} := by
      ext y
      rw [mem_orbitFinset, Finset.mem_singleton]
      exact ⟨fun hy => (hy.eq_of_left h).symm, fun hy => hy.symm.sameCycle _⟩
    simp [hs]

private theorem orbit_isCycleOn [Fintype α] (f : Equiv.Perm α) (x : α) :
    f.IsCycleOn (↑(orbitFinset f x) : Set α) := by
  have hmem (y : α) : y ∈ (↑(orbitFinset f x) : Set α) ↔ f.SameCycle x y :=
    mem_orbitFinset _ _ _
  refine ⟨⟨?_, f.injective.injOn, ?_⟩, ?_⟩
  · intro y hy
    exact (hmem _).2 (sameCycle_apply_right.2 ((hmem _).1 hy))
  · intro y hy
    exact ⟨f.symm y, (hmem _).2 (sameCycle_symm_apply_right.2 ((hmem _).1 hy)),
      f.apply_symm_apply y⟩
  · intro u hu v hv
    exact ((hmem _).1 hu).symm.trans ((hmem _).1 hv)

private theorem pow_sameCycle (f : Equiv.Perm α) (x : α) (n : ℕ) :
    f.SameCycle x ((f ^ n) x) :=
  ⟨n, by rw [zpow_natCast]⟩

private theorem orbit_rank_injective [Fintype α] (r b : Equiv.Perm α) (x : α) :
    Function.Injective (fun j : Fin (halfLength r b x) => (((b * r) ^ j.val) x)) := by
  intro i j hij
  have h := (orbit_isCycleOn (b * r) x).pow_apply_eq_pow_apply
    ((mem_orbitFinset _ _ _).2 SameCycle.rfl) |>.mp hij
  change i.val % halfLength r b x = j.val % halfLength r b x at h
  exact Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h)

private theorem orbit_rank_succ [Fintype α] (r b : Equiv.Perm α) (x : α)
    (j : Fin (halfLength r b x)) :
    (((b * r) ^ (finRotate _ j).val) x) = (b * r) (((b * r) ^ j.val) x) := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (orbit_isCycleOn (b * r) x).pow_apply_eq_pow_apply
    ((mem_orbitFinset _ _ _).2 SameCycle.rfl) |>.mpr
  have := j.neZero
  have h : (finRotate (halfLength r b x) j).val = (j.val + 1) % halfLength r b x := by
    rw [finRotate_apply, Fin.val_add]
    change (j.val + 1 % halfLength r b x) % halfLength r b x = _
    rw [Nat.add_mod_mod]
  rw [h]
  exact Nat.mod_modEq _ _

/-- The cycle vertex with a given half-edge rank and endpoint bit. -/
noncomputable def point [Fintype α] (r b : Equiv.Perm α) (x : α)
    (z : Fin (halfLength r b x) × Bool) : α :=
  if z.2 then r (((b * r) ^ z.1.val) x) else (((b * r) ^ z.1.val) x)

theorem point_red [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (x : α) (i : Fin (halfLength r b x)) (c : Bool) :
    r (point r b x (i, c)) = point r b x (i, !c) := by
  cases c
  · rfl
  · exact hr _

theorem point_blue_true [Fintype α] (r b : Equiv.Perm α)
    (x : α) (i : Fin (halfLength r b x)) :
    b (point r b x (i, true)) = point r b x (finRotate _ i, false) :=
  (orbit_rank_succ r b x i).symm

theorem point_blue_false [Fintype α] {r b : Equiv.Perm α} (hb : Function.Involutive b)
    (x : α) (i : Fin (halfLength r b x)) :
    b (point r b x (i, false)) = point r b x ((finRotate _).symm i, true) := by
  have h := point_blue_true r b x ((finRotate _).symm i)
  rw [Equiv.apply_symm_apply] at h
  have hh := congrArg (fun y => b y) h
  rw [hb] at hh
  exact hh.symm

private theorem point_reach [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (x : α) (z : Fin (halfLength r b x) × Bool) :
    Reach r b x (point r b x z) := by
  rcases z with ⟨j, c⟩
  have h := reach_step_zpow hr hb x (j.val : ℤ)
  rw [zpow_natCast] at h
  cases c
  · exact h
  · exact h.trans (reach_red r b _)

private theorem point_injective [Fintype α] {r b : Equiv.Perm α}
    (hr : Function.Involutive r) (hb : Function.Involutive b)
    (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x) (x : α) :
    Function.Injective (point r b x) := by
  have hdisjoint (i j : Fin (halfLength r b x)) :
      point r b x (i, false) ≠ point r b x (j, true) := by
    intro h
    have h₁ := pow_sameCycle (b * r) x i.val
    have h₂ := (sameCycle_red_iff hr hb _ _).2 (pow_sameCycle (b * r) x j.val)
    have he : (((b * r) ^ i.val) x) = r (((b * r) ^ j.val) x) := h
    rw [← he] at h₂
    exact orbits_disjoint hr hb hr₀ hb₀ x _ h₁ h₂
  rintro ⟨i, c⟩ ⟨j, d⟩ hij
  cases c <;> cases d
  · have he : (((b * r) ^ i.val) x) = (((b * r) ^ j.val) x) := hij
    rw [orbit_rank_injective r b x he]
  · exact (hdisjoint i j hij).elim
  · exact (hdisjoint j i hij.symm).elim
  · have he : r (((b * r) ^ i.val) x) = r (((b * r) ^ j.val) x) := hij
    rw [orbit_rank_injective r b x (r.injective he)]

private theorem point_surjOn [Fintype α] {r b : Equiv.Perm α}
    (hr : Function.Involutive r) (hb : Function.Involutive b)
    (x y : α) (hy : Reach r b x y) : ∃ z, point r b x z = y := by
  have hex (v : α) (hv : (b * r).SameCycle x v) :
      ∃ j : Fin (halfLength r b x), (((b * r) ^ j.val) x) = v := by
    obtain ⟨n, hn, he⟩ := (orbit_isCycleOn (b * r) x).exists_pow_eq
      ((mem_orbitFinset _ _ _).2 SameCycle.rfl) ((mem_orbitFinset _ _ _).2 hv)
    exact ⟨⟨n, hn⟩, he⟩
  rcases (reach_iff_sameCycle hr hb x y).1 hy with h | h
  · obtain ⟨j, hj⟩ := hex y h
    exact ⟨(j, false), hj⟩
  · have hh := (sameCycle_red_iff hr hb _ _).2 h
    rw [hr x] at hh
    obtain ⟨j, hj⟩ := hex (r y) hh
    refine ⟨(j, true), ?_⟩
    change r (((b * r) ^ j.val) x) = y
    rw [hj, hr y]

/-- One alternating component is a cyclic row of red pairs. The color
formulas for this equivalence are `point_red`, `point_blue_true` and
`point_blue_false`. -/
noncomputable def componentEquiv [Fintype α] {r b : Equiv.Perm α}
    (hr : Function.Involutive r) (hb : Function.Involutive b)
    (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x) (x : α) :
    Fin (halfLength r b x) × Bool ≃ {y // Reach r b x y} := by
  refine Equiv.ofBijective (fun z => ⟨point r b x z, point_reach hr hb x z⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact point_injective hr hb hr₀ hb₀ x (congrArg Subtype.val hij)
  · intro y
    obtain ⟨z, hz⟩ := point_surjOn hr hb x y.val y.property
    exact ⟨z, Subtype.ext hz⟩

theorem card_component [Fintype α] {r b : Equiv.Perm α}
    (hr : Function.Involutive r) (hb : Function.Involutive b)
    (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x) (x : α) :
    Nat.card {y // Reach r b x y} = 2 * halfLength r b x := by
  rw [Nat.card_congr (componentEquiv hr hb hr₀ hb₀ x).symm]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Connectivity in two involutive colors is an equivalence relation. -/
def componentSetoid {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) : Setoid α where
  r := Reach r b
  iseqv := {
    refl := fun _ => .refl
    symm := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | @tail u v _ huv ih =>
          have hrev : Reach r b v u := by
            rcases huv with hv | hv
            · exact .single (Or.inl (by rw [← hv, hr u]))
            · exact .single (Or.inr (by rw [← hv, hb u]))
          exact hrev.trans ih
    trans := fun h₁ h₂ => h₁.trans h₂ }

/-- The index type of alternating components. -/
abbrev Component {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) := Quotient (componentSetoid hr hb)

/-- The half-length of an alternating component. -/
noncomputable def width [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (c : Component hr hb) : ℕ :=
  halfLength r b c.out

theorem width_pos [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (c : Component hr hb) : 0 < width hr hb c :=
  halfLength_pos r b c.out

theorem reach_quotient_iff {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (c : Component hr hb) (x : α) :
    Reach r b c.out x ↔ Quotient.mk (componentSetoid hr hb) x = c := by
  constructor
  · intro hx
    exact (Quotient.sound (s := componentSetoid hr hb) hx).symm.trans c.out_eq
  · intro hx
    exact Quotient.exact (c.out_eq.trans hx.symm)

/-- The complete color-preserving decomposition into alternating cycles.
The three color formulas below describe the two partner maps under this
equivalence. -/
noncomputable def decompose [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x) :
    (Σ c : Component hr hb, Fin (width hr hb c) × Bool) ≃ α := by
  let q : α → Component hr hb := Quotient.mk (componentSetoid hr hb)
  let e (c : Component hr hb) : Fin (width hr hb c) × Bool ≃ {x // q x = c} :=
    (componentEquiv hr hb hr₀ hb₀ c.out).trans
      (Equiv.subtypeEquivRight (reach_quotient_iff hr hb c))
  exact (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv q)

theorem decompose_apply [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (c : Component hr hb) (z : Fin (width hr hb c) × Bool) :
    decompose hr hb hr₀ hb₀ ⟨c, z⟩ = point r b c.out z :=
  rfl

theorem decompose_component [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (c : Component hr hb) (z : Fin (width hr hb c) × Bool) :
    Quotient.mk (componentSetoid hr hb) (decompose hr hb hr₀ hb₀ ⟨c, z⟩) = c :=
  (reach_quotient_iff hr hb c _).1 (point_reach hr hb c.out z)

theorem decompose_red [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (c : Component hr hb) (i : Fin (width hr hb c)) (d : Bool) :
    r (decompose hr hb hr₀ hb₀ ⟨c, (i, d)⟩) = decompose hr hb hr₀ hb₀ ⟨c, (i, !d)⟩ :=
  point_red hr c.out i d

theorem decompose_blue_true [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (c : Component hr hb) (i : Fin (width hr hb c)) :
    b (decompose hr hb hr₀ hb₀ ⟨c, (i, true)⟩) =
      decompose hr hb hr₀ hb₀ ⟨c, (finRotate _ i, false)⟩ :=
  point_blue_true r b c.out i

theorem decompose_blue_false [Fintype α] {r b : Equiv.Perm α} (hr : Function.Involutive r)
    (hb : Function.Involutive b) (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x)
    (c : Component hr hb) (i : Fin (width hr hb c)) :
    b (decompose hr hb hr₀ hb₀ ⟨c, (i, false)⟩) =
      decompose hr hb hr₀ hb₀ ⟨c, ((finRotate _).symm i, true)⟩ :=
  point_blue_false hb c.out i

/-- Summing the half-lengths counts half of the vertices. -/
theorem card_eq_two_mul_sum_width [Fintype α] {r b : Equiv.Perm α}
    (hr : Function.Involutive r) (hb : Function.Involutive b)
    (hr₀ : ∀ x, r x ≠ x) (hb₀ : ∀ x, b x ≠ x) [Fintype (Component hr hb)] :
    Fintype.card α = 2 * ∑ c : Component hr hb, width hr hb c := by
  calc
    _ = Fintype.card (Σ c : Component hr hb, Fin (width hr hb c) × Bool) :=
      (Fintype.card_congr (decompose hr hb hr₀ hb₀)).symm
    _ = ∑ c : Component hr hb, 2 * width hr hb c := by
      simp [Fintype.card_sigma, Nat.mul_comm]
    _ = _ := (Finset.mul_sum _ _ _).symm

end MatchingCycleClassification
