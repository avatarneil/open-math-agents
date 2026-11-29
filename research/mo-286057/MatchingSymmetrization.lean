import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Pattern counts after a uniform relabeling

Let a finite group act on configurations and transitively on a finite set of
marked tuples. An observable invariant under simultaneous relabeling has the
same value averaged over group relabelings of a fixed configuration as it does
averaged over all marked tuples. Apply this one red tuple-pattern class at a
time, with the observable indicating a specified blue pattern.
-/

namespace MatchingSymmetrization

open scoped BigOperators

variable {G X Y : Type*} [Group G] [Fintype G] [MulAction G X]
  [Fintype Y] [MulAction G Y] [MulAction.IsPretransitive G Y]

theorem orbit_average (obs : X → Y → ℚ)
    (hinv : ∀ (g : G) (x : X) (y : Y), obs (g • x) (g • y) = obs x y)
    (x : X) (y : Y) :
    (∑ g : G, obs (g • x) y) / Fintype.card G =
      (∑ z : Y, obs x z) / Fintype.card Y := by
  classical
  let f (z : Y) : ℚ := ∑ g : G, obs (g • x) z
  have hconst (z : Y) : f z = f y := by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G y z
    dsimp [f]
    calc
      (∑ g : G, obs (g • x) (h • y)) =
          ∑ g : G, obs ((h * g) • x) (h • y) :=
        ((Group.mulLeft_bijective h).sum_comp (fun g : G => obs (g • x) (h • y))).symm
      _ = ∑ g : G, obs (g • x) y := by simp only [mul_smul, hinv]
  have hrows (g : G) : (∑ z : Y, obs (g • x) z) = ∑ z : Y, obs x z := by
    calc
      (∑ z : Y, obs (g • x) z) = ∑ z : Y, obs (g • x) (g • z) :=
        ((MulAction.toPerm g : Equiv.Perm Y).bijective.sum_comp (fun z => obs (g • x) z)).symm
      _ = _ := by simp only [hinv]
  have cross : f y * Fintype.card Y = (∑ z : Y, obs x z) * Fintype.card G := by
    calc
      f y * Fintype.card Y = ∑ _z : Y, f y := by simp [mul_comm]
      _ = ∑ z : Y, f z := Finset.sum_congr rfl (fun z _ => (hconst z).symm)
      _ = ∑ g : G, ∑ z : Y, obs (g • x) z := Finset.sum_comm
      _ = (∑ z : Y, obs x z) * Fintype.card G := by simp [hrows, mul_comm]
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hY : (Fintype.card Y : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne'
  exact (div_eq_div_iff hG hY).mpr cross

end MatchingSymmetrization
