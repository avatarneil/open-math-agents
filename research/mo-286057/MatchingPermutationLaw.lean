import MatchingOrbitLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lifting a matching law to one law on permutations

For a finite group acting on configurations, give each group element a share
of the weight of its image configuration by dividing equally among its
transporters. The resulting law has the original configuration weights,
and every auxiliary action with equal compatible mass has uniform marginals.
The group law itself is independent of the choice of auxiliary action.
-/

namespace MatchingPermutationLaw

open MatchingOrbitLift
open scoped BigOperators Classical

variable {G X Y : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]

noncomputable def lift (M : X) (w : X → ℚ) (g : G) : ℚ :=
  w (g • M) / Nat.card (Transporter (G := G) M (g • M))

private theorem sum_indicator {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] (q : ℚ) :
    (∑ a : A, if P a then q else 0) = (Nat.card {a // P a} : ℚ) * q := by
  classical
  rw [← Finset.sum_filter]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, nsmul_eq_mul]

omit [Fintype G] [Fintype X] in
theorem nonneg (M : X) (w : X → ℚ) (hw : ∀ B, 0 ≤ w B) (g : G) :
    0 ≤ lift M w g := div_nonneg (hw _) (Nat.cast_nonneg _)

omit [Fintype X] in
theorem pushforward (M : X) (w : X → ℚ)
    (hs : ∀ B, w B ≠ 0 → ∃ g : G, g • M = B) (B : X) :
    (∑ g : G, if g • M = B then lift M w g else 0) = w B := by
  classical
  calc
    _ = ∑ g : G, if g • M = B then w B / Nat.card (Transporter (G := G) M B) else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : g • M = B <;> simp [lift, h]
    _ = _ := by
      rw [sum_indicator]
      by_cases h : w B = 0
      · simp [h]
      · have hp : (Nat.card (Transporter (G := G) M B) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (transporter_card_pos M B (hs B h)).ne'
        change (Nat.card (Transporter (G := G) M B) : ℚ) *
          (w B / Nat.card (Transporter (G := G) M B)) = w B
        rw [mul_comm, div_mul_cancel₀ _ hp]

theorem total (M : X) (w : X → ℚ)
    (hs : ∀ B, w B ≠ 0 → ∃ g : G, g • M = B) (hw : ∑ B, w B = 1) :
    (∑ g : G, lift M w g) = 1 := by
  classical
  calc
    _ = ∑ g : G, ∑ B : X, if g • M = B then lift M w g else 0 := by simp
    _ = ∑ B : X, ∑ g : G, if g • M = B then lift M w g else 0 := Finset.sum_comm
    _ = 1 := by simpa only [pushforward M w hs] using hw

variable [MulAction G Y]

theorem tuple_event (M : X) (w : X → ℚ) (x y : Y) :
    (∑ g : G, if g • x = y then lift M w g else 0) =
      ∑ B, w B * tupleMass (G := G) M B x y := by
  classical
  let term (B : X) (g : G) : ℚ :=
    if g • (M,x) = (B,y) then w B / Nat.card (Transporter (G := G) M B) else 0
  have split (g : G) : (if g • x = y then lift M w g else 0) = ∑ B, term B g := by
    by_cases h : g • x = y <;> simp [term, Prod.ext_iff, h, lift]
  simp_rw [split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  dsimp only [term]
  refine (sum_indicator (fun g : G => g • (M,x) = (B,y))
    (w B / Nat.card (Transporter (G := G) M B))).trans ?_
  unfold tupleMass jointCount
  change (Nat.card (Transporter (G := G) (M,x) (B,y)) : ℚ) * _ = _
  ring

theorem tuple_uniform [Fintype Y] (M : X) (w : X → ℚ) (x y : Y)
    (hs : ∀ B, w B ≠ 0 → ∃ g : G, g • M = B) (hw : ∑ B, w B = 1)
    (h : ∀ y z : Y,
      (∑ B ∈ Finset.univ.filter (fun B => Compatible (G := G) M B x y), w B) =
      (∑ B ∈ Finset.univ.filter (fun B => Compatible (G := G) M B x z), w B)) :
    (∑ g : G, if g • x = y then lift M w g else 0) = 1 / (Fintype.card Y : ℚ) := by
  rw [tuple_event]
  exact uniform_of_compatible_weight_eq M x w hs hw h y

end MatchingPermutationLaw
