import MatchingConfigurationLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field

/-! # The pushforward of a uniform finite sampling experiment -/

namespace MatchingSampleLaw

open scoped BigOperators Classical

variable {A X : Type*} [Fintype A] [Fintype X]

noncomputable def weight (f : A → X) (x : X) : ℚ :=
  (∑ a : A, if f a = x then (1 : ℚ) else 0) / Fintype.card A

omit [Fintype X] in
theorem weight_nonneg (f : A → X) (x : X) : 0 ≤ weight f x := by
  unfold weight
  positivity

omit [Fintype X] in
theorem weight_supported (f : A → X) (x : X) (hx : weight f x ≠ 0) :
    ∃ a, f a = x := by
  by_contra! h
  exact hx (by simp [weight, h])

theorem push_expect (f : A → X) (obs : X → ℚ) :
    (∑ x, weight f x * obs x) = (∑ a, obs (f a)) / Fintype.card A := by
  classical
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem mass_one [Nonempty A] (f : A → X) : ∑ x, weight f x = 1 := by
  have h := push_expect f (fun _ => 1)
  have hc : (Fintype.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [hc] using h

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty A]
open MatchingConfigurationLaw

/-- One permutation law, with explicit support and all tuple strengths at once.
The finite experiment samples a matching and each result is a relabeling of R. -/
theorem exists_exact_law (R : Matching V) (f : A → Matching V) (k : ℕ)
    (hf : ∀ a, ∃ g : Equiv.Perm V, g • R = f a)
    (hpattern : ∀ t ≤ k, ∀ x y z : Marked V t,
      (∑ a : A, if samePattern R (f a) x y then (1 : ℚ) else 0) =
      (∑ a : A, if samePattern R (f a) x z then (1 : ℚ) else 0)) :
    ∃ law : Equiv.Perm V → ℚ, (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧
      (∀ g, law g ≠ 0 → ∃ a, f a = g • R) ∧
      ∀ t ≤ k, ∀ x y : Marked V t,
        (∑ g : Equiv.Perm V, if g • x = y then law g else 0) =
          1 / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  let w := weight f
  have hs (B : Matching V) (hb : w B ≠ 0) : ∃ g : Equiv.Perm V, g • R = B := by
    obtain ⟨a,rfl⟩ := weight_supported f B hb
    exact hf a
  refine ⟨MatchingPermutationLaw.lift R w,
    MatchingPermutationLaw.nonneg R w (weight_nonneg f),
    MatchingPermutationLaw.total R w hs (mass_one f), ?_, ?_⟩
  · intro g hg
    apply weight_supported f
    intro hz
    exact hg (by simp [MatchingPermutationLaw.lift, w, hz])
  · intro t ht x y
    apply exact_tuple R w hs (mass_one f) x y
    intro u v
    have hsum (z : Marked V t) :
        (∑ B : Matching V, if samePattern R B x z then w B else 0) =
          (∑ a : A, if samePattern R (f a) x z then (1 : ℚ) else 0) / Fintype.card A := by
      simpa [mul_ite, w] using push_expect f (fun B => if samePattern R B x z then 1 else 0)
    rw [hsum, hsum, hpattern t ht x u v]

end MatchingSampleLaw
