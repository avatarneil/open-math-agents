import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-! # Comparing the modular representatives in the rational BSD reduction -/

namespace BSDLevelIndependence

open UpperHalfPlane

abbrev groupAt (N : ℕ) :=
  (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

abbrev formAt (N : ℕ) := CuspForm (groupAt N) 2

theorem period_one (N : ℕ) : (1 : ℝ) ∈ (groupAt N).strictPeriods := by
  have h := (groupAt N).strictWidthInfty_mem_strictPeriods
  rwa [show (groupAt N).strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h

/-- Positive Fourier coefficients determine a cusp form as a function even
when the two forms are given at different levels. -/
theorem coe_eq_of_coeff {N M : ℕ} [NeZero N] [NeZero M] (f : formAt N) (g : formAt M)
    (coeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) :
    (f : UpperHalfPlane → ℂ) = (g : UpperHalfPlane → ℂ) := by
  have qeq : qExpansion 1 f = qExpansion 1 g := by
    ext n
    cases n with
    | zero => rw [CuspFormClass.qExpansion_coeff_zero f one_pos (period_one N),
        CuspFormClass.qExpansion_coeff_zero g one_pos (period_one M)]
    | succ n => exact coeff (n+1) (by omega)
  funext z
  have hf := ModularForm.hasSum_qExpansion f one_pos (period_one N) z
  have hg := ModularForm.hasSum_qExpansion g one_pos (period_one M) z
  rw [qeq] at hf
  exact hf.unique hg

theorem L_eq_of_coeff {N M : ℕ} [NeZero N] [NeZero M] (f : formAt N) (g : formAt M)
    (coeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f = ModularForm.L (two_pos : (0 : ℤ) < 2) g := by
  have fg := coe_eq_of_coeff f g coeff
  funext s
  simp only [ModularForm.L, CuspForm.Λ_eq_mellin]
  exact congrArg (fun h : UpperHalfPlane → ℂ =>
    mellin (fun t : ℝ => h (ofComplex (Complex.I * t))) s * (2 / Complex.Gammaℂ s)) fg

abbrev Matches (E : WeierstrassCurve.Affine ℚ) {N : ℕ} (f : formAt N) :=
  ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

abbrev CentralGrowth (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) :=
  let P := fun n : ℕ =>
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  ∃ a : ℕ, (∀ j < a, iteratedDeriv j L 1 = 0) ∧ iteratedDeriv a L 1 ≠ 0 ∧
    ∃ M : ℕ, ∀ n ≥ M, P n ≠ 0 ∧ P (n+1) = 2^a * P n

/-- The universal assertion in H3 can be checked on one matching form per
represented curve. This equivalence does not assume modularity. -/
theorem H3_iff_one_representative :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 ↔
      ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
        (∃ (N : ℕ) (_ : NeZero N) (f : formAt N), Matches E f) →
          ∃ (C : ℕ) (_ : NeZero C) (g : formAt C), Matches E g ∧
            CentralGrowth E (ModularForm.L (two_pos : (0 : ℤ) < 2) g) := by
  constructor
  · rintro h E _ ⟨N,i,f,hf⟩
    let : NeZero N := i
    exact ⟨N,i,f,hf,h E N f hf⟩
  · intro h E _ N _ f hf
    obtain ⟨C,i,g,hg,ok⟩ := h E ⟨N,inferInstance,f,hf⟩
    let : NeZero C := i
    have eqL := L_eq_of_coeff f g (fun n hn => (hf n hn).trans (hg n hn).symm)
    change CentralGrowth E (ModularForm.L _ f)
    rw [eqL]
    exact ok

end BSDLevelIndependence
