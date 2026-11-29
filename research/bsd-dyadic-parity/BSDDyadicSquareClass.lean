import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-! # Square classes of consecutive dyadic counts in the BSD reduction -/

namespace BSDDyadicSquareClass

theorem square_class {a m : ℕ} (hm : m ≠ 0) :
    IsSquare (2 ^ a * (m * m)) ↔ Even a := by
  constructor
  · rintro ⟨t, eq⟩
    have ht : t ≠ 0 := by rintro rfl; simp at eq; exact hm eq
    have val := congrArg (fun x : ℕ => x.factorization 2) eq
    simp only [Nat.factorization_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0))
      (mul_ne_zero hm hm), Nat.factorization_mul hm hm, Nat.factorization_mul ht ht,
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two] at val
    exact ⟨t.factorization 2 - m.factorization 2, by omega⟩
  · rintro ⟨u,rfl⟩
    exact ⟨2 ^ u * m, by rw [pow_add]; ring⟩

theorem consecutive {a m n : ℕ} (hm : m ≠ 0) (growth : n = 2 ^ a * m) :
    (IsSquare (n * m) ↔ Even a) ∧ (IsSquare (2 * (n*m)) ↔ Odd a) := by
  rw [growth,mul_assoc]
  refine ⟨square_class hm,?_⟩
  rw [← mul_assoc,← pow_succ',square_class hm]
  exact Nat.even_add_one.trans Nat.not_even_iff_odd

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-- Both tests are stated directly with the cardinalities from the merged H3.
No division of possibly zero or infinite cardinalities is used. -/
theorem consequences (h : H3) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (fourier : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    let P := fun n : ℕ =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ a : ℕ, (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∧
      ∃ M : ℕ, ∀ n ≥ M, (IsSquare (P (n+1) * P n) ↔ Even a) ∧
        (IsSquare (2 * (P (n+1) * P n)) ↔ Odd a) := by
  intro P
  obtain ⟨a,early,term,M,growth⟩ := h E N f fourier
  exact ⟨a,early,term,M,fun n hn => consecutive (growth n hn).1 (growth n hn).2⟩

end BSDDyadicSquareClass
