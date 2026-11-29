import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.SetTheory.Cardinal.Finite

namespace MatchingOrbitLift

open scoped BigOperators Classical

section OneAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The group elements taking the source to the target. -/
abbrev Transporter (source target : X) := {g : G // g • source = target}

/-- Left multiplication by a witness identifies a transporter with the source stabilizer. -/
def transporterEquiv (source target : X) (a : G) (ha : a • source = target) :
    Transporter (G := G) source source ≃ Transporter (G := G) source target where
  toFun g := ⟨a * g, by rw [mul_smul, g.property, ha]⟩
  invFun g := ⟨a⁻¹ * g, by rw [mul_smul, g.property, ← ha, inv_smul_smul]⟩
  left_inv g := Subtype.ext (inv_mul_cancel_left a g)
  right_inv g := Subtype.ext (mul_inv_cancel_left a g)

theorem transporter_card_eq (source target : X) (h : ∃ a : G, a • source = target) :
    Nat.card (Transporter (G := G) source target) =
      Nat.card (Transporter (G := G) source source) := by
  obtain ⟨a, ha⟩ := h
  exact Nat.card_congr (transporterEquiv source target a ha).symm

theorem transporter_card_eq_zero (source target : X) (h : ¬ ∃ a : G, a • source = target) :
    Nat.card (Transporter (G := G) source target) = 0 := by
  have : IsEmpty (Transporter (G := G) source target) := ⟨fun g => h ⟨g, g.property⟩⟩
  exact Nat.card_of_isEmpty

end OneAction

section TwoActions

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Compatibility means that the two targets are attained by the same group element. -/
def Compatible (M B : X) (x y : Y) : Prop := ∃ a : G, a • M = B ∧ a • x = y

theorem compatible_iff (M B : X) (x y : Y) :
    Compatible (G := G) M B x y ↔ ∃ a : G, a • (M, x) = (B, y) := by
  simp [Compatible, Prod.ext_iff]

/-- Number of simultaneous transporters, counted in the diagonal action. -/
noncomputable def jointCount (M B : X) (x y : Y) : ℕ :=
  Nat.card (Transporter (G := G) (M, x) (B, y))

theorem jointCount_eq (M B : X) (x y : Y) (h : Compatible (G := G) M B x y) :
    jointCount (G := G) M B x y = jointCount (G := G) M M x x :=
  transporter_card_eq (M, x) (B, y) ((compatible_iff M B x y).mp h)

theorem jointCount_eq_zero (M B : X) (x y : Y) (h : ¬ Compatible (G := G) M B x y) :
    jointCount (G := G) M B x y = 0 :=
  transporter_card_eq_zero (M, x) (B, y) (fun h' => h ((compatible_iff M B x y).mpr h'))

theorem transporter_card_pos [Finite G] (source target : X)
    (h : ∃ a : G, a • source = target) :
    0 < Nat.card (Transporter (G := G) source target) := by
  obtain ⟨a, ha⟩ := h
  have : Nonempty (Transporter (G := G) source target) := ⟨⟨a, ha⟩⟩
  exact Nat.card_pos

/-- Conditional mass at `y` when sampling uniformly from the transporter to `B`. -/
noncomputable def tupleMass (M B : X) (x y : Y) : ℚ :=
  (jointCount (G := G) M B x y : ℚ) / Nat.card (Transporter (G := G) M B)

/-- The conditional mass of a compatible target is the ratio of the stabilizer sizes. -/
theorem tupleMass_eq (M B : X) (x y : Y) (h : Compatible (G := G) M B x y) :
    tupleMass (G := G) M B x y =
      (jointCount (G := G) M M x x : ℚ) / Nat.card (Transporter (G := G) M M) := by
  unfold tupleMass
  rw [jointCount_eq M B x y h, transporter_card_eq M B]
  obtain ⟨a, ha, _⟩ := h
  exact ⟨a, ha⟩

theorem tupleMass_eq_zero (M B : X) (x y : Y) (h : ¬ Compatible (G := G) M B x y) :
    tupleMass (G := G) M B x y = 0 := by
  simp [tupleMass, jointCount_eq_zero M B x y h]

/-- Partition the single transporter by the image of the second source. -/
def transporterSigmaEquiv (M B : X) (x : Y) :
    (Σ y : Y, Transporter (G := G) (M, x) (B, y)) ≃ Transporter (G := G) M B :=
  (Equiv.sigmaCongrRight fun _ => {
    toFun := fun g => ⟨⟨g.val, congrArg Prod.fst g.property⟩, congrArg Prod.snd g.property⟩
    invFun := fun g => ⟨g.val.val, Prod.ext g.val.property g.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }).trans (Equiv.sigmaFiberEquiv fun g : Transporter (G := G) M B => g.val • x)

theorem sum_jointCount [Finite G] [Fintype Y] (M B : X) (x : Y) :
    (∑ y, jointCount (G := G) M B x y) = Nat.card (Transporter (G := G) M B) := by
  simp only [jointCount, ← Nat.card_sigma]
  exact Nat.card_congr (transporterSigmaEquiv M B x)

theorem sum_tupleMass [Finite G] [Fintype Y] (M B : X) (x : Y)
    (h : ∃ a : G, a • M = B) :
    (∑ y, tupleMass (G := G) M B x y) = 1 := by
  have hcard : (Nat.card (Transporter (G := G) M B) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (transporter_card_pos M B h).ne'
  simp only [tupleMass, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_jointCount M B x, mul_inv_cancel₀ hcard]

/-- Mixing uniform transporters amounts to summing the weights of compatible targets. -/
theorem sum_weighted_tupleMass [Fintype X] (M : X) (x y : Y) (weight : X → ℚ) :
    (∑ B, weight B * tupleMass (G := G) M B x y) =
      ((∑ B ∈ Finset.univ.filter (fun B => Compatible (G := G) M B x y), weight B) *
        ((jointCount (G := G) M M x x : ℚ) / Nat.card (Transporter (G := G) M M))) := by
  classical
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : Compatible (G := G) M B x y
  · rw [if_pos h, tupleMass_eq M B x y h]
  · simp [h, tupleMass_eq_zero M B x y h]

/-- If aggregate compatible weights are constant, the lifted tuple image is uniform. -/
theorem uniform_of_compatible_weight_eq [Finite G] [Fintype X] [Fintype Y]
    (M : X) (x : Y) (weight : X → ℚ)
    (hsupport : ∀ B, weight B ≠ 0 → ∃ a : G, a • M = B)
    (htotal : ∑ B, weight B = 1)
    (hconst : ∀ y z : Y,
      (∑ B ∈ Finset.univ.filter (fun B => Compatible (G := G) M B x y), weight B) =
      (∑ B ∈ Finset.univ.filter (fun B => Compatible (G := G) M B x z), weight B))
    (y : Y) :
    (∑ B, weight B * tupleMass (G := G) M B x y) = 1 / (Fintype.card Y : ℚ) := by
  let mass (z : Y) : ℚ := ∑ B, weight B * tupleMass (G := G) M B x z
  have hmass (z : Y) : mass z = mass y := by
    dsimp [mass]
    rw [sum_weighted_tupleMass, sum_weighted_tupleMass, hconst z y]
  have hsum : ∑ z, mass z = 1 := by
    dsimp [mass]
    rw [Finset.sum_comm, ← htotal]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : weight B = 0
    · simp [h]
    · rw [← Finset.mul_sum, sum_tupleMass M B x (hsupport B h), mul_one]
  have hcard : (Fintype.card Y : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne'
  change mass y = 1 / (Fintype.card Y : ℚ)
  apply (eq_div_iff hcard).mpr
  calc
    mass y * (Fintype.card Y : ℚ) = ∑ _z : Y, mass y := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ z, mass z := Finset.sum_congr rfl (fun z _ => (hmass z).symm)
    _ = 1 := hsum

end TwoActions

end MatchingOrbitLift
