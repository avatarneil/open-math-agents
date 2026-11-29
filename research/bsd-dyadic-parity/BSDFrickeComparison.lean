import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-! # Fricke reflection and central order for matching BSD representatives -/

/- # Square classes of consecutive dyadic counts in the BSD reduction -/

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


/-
# Conditional analytic parity at the centre for weight-two `ModularForm.L`

Context: step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3`, whose statement involves the
first nonzero central Taylor derivative `iteratedDeriv a (ModularForm.L two_pos f) 1`.

This file proves the *analytic* half of the parity statement `ε = (-1)^a`, conditional on a
functional equation for a completed L-function. It does **not** claim that Mathlib's
unnormalized `ModularForm.Λ` satisfies a simple reflection: that is an arithmetic input (it
needs `f` to be a Fricke / Atkin–Lehner eigenform of level `N`, and the `N^{s/2}` rescaling).

Contents.
1. `iteratedDeriv_reflect`: if `F (2c - s) = ε F s` for all `s`, then
   `(-1)^n * F⁽ⁿ⁾(c) = ε * F⁽ⁿ⁾(c)` for every `n`. No regularity needed.
2. `iteratedDeriv_eq_unit_mul`: if `F = u * L` near `c` with `u`, `L` analytic at `c` and
   the derivatives `L⁽ʲ⁾(c)` vanish for `j < a`, then `F⁽ⁿ⁾(c) = u(c) * L⁽ⁿ⁾(c)` for all `n ≤ a`.
   So, when `u(c) ≠ 0`, `F` and `L` have the same central order.
3. `parity_of_reflection_of_unit`: combines 1 and 2: `ε = (-1)^a`.
4. `cuspForm_central_parity`: the weight-two wrapper for an arbitrary arithmetic `Γ` and any
   weight-two cusp form `f`. The completed function is `F s = N^(s/2) * Λ s`, with `N > 0`
   real. It is related to the ordinary `ModularForm.L` through the explicit unit
   `u s = N^(s/2) * Gammaℂ s / 2`, which is analytic and nonzero at `s = 1`.
5. `weakBSD_H3_central_parity`: the same result for the exact cusp-form type of the H3 step,
   `CuspForm ((Gamma0 N).map (mapGL ℝ)) 2`, with the conductor-type prefactor `N^(s/2)`.

The positive scale in the reflection may be chosen independently of the level used
to present the form. To apply the result to the L-function of an elliptic curve,
one needs a correctly normalized functional equation for a matching representative.
The theorem gives the parity of the analytic order. Identifying that order with
the full dyadic growth exponent is the remaining arithmetic question.
-/

open Complex Filter Topology
open scoped Real

namespace BSDCentralParity

/- ### 1. Exact sign identity for a reflected function -/

/-- If `F (2c - s) = ε F s` for all `s`, then `(-1)^n F⁽ⁿ⁾(c) = ε F⁽ⁿ⁾(c)` for all `n`. -/
theorem iteratedDeriv_reflect (F : ℂ → ℂ) (c ε : ℂ) (h : ∀ s, F (2 * c - s) = ε * F s)
    (n : ℕ) : (-1 : ℂ) ^ n * iteratedDeriv n F c = ε * iteratedDeriv n F c := by
  have hfun : (fun s ↦ F (2 * c - s)) = fun s ↦ ε * F s := funext h
  have h1 := congrFun (iteratedDeriv_comp_const_sub n F (2 * c)) c
  have h2 : iteratedDeriv n (fun s ↦ ε * F s) c = ε * iteratedDeriv n F c := by
    simp [iteratedDeriv_const_mul_field]
  rw [hfun, h2] at h1
  have hc : 2 * c - c = c := by ring
  rw [hc, smul_eq_mul] at h1
  exact h1.symm

/-- Root-number form: a nonzero `n`-th central derivative forces `ε = (-1)^n`. -/
theorem eq_neg_one_pow_of_reflect (F : ℂ → ℂ) (c ε : ℂ) (h : ∀ s, F (2 * c - s) = ε * F s)
    (n : ℕ) (hn : iteratedDeriv n F c ≠ 0) : ε = (-1 : ℂ) ^ n :=
  (mul_right_cancel₀ hn (iteratedDeriv_reflect F c ε h n)).symm

/- ### 2. Transfer through a nonvanishing analytic unit -/

/-- If `F = u * L` near `c` (both analytic at `c`) and `L⁽ʲ⁾(c) = 0` for `j < a`, then
`F⁽ⁿ⁾(c) = u(c) L⁽ⁿ⁾(c)` for all `n ≤ a` (Leibniz rule; every other term involves a lower
derivative of `L`). -/
theorem iteratedDeriv_eq_unit_mul {F u L : ℂ → ℂ} {c : ℂ} (hFuL : F =ᶠ[𝓝 c] fun s ↦ u s * L s)
    (hu : AnalyticAt ℂ u c) (hL : AnalyticAt ℂ L c) {a : ℕ}
    (hlow : ∀ j < a, iteratedDeriv j L c = 0) {n : ℕ} (hn : n ≤ a) :
    iteratedDeriv n F c = u c * iteratedDeriv n L c := by
  rw [hFuL.iteratedDeriv_eq n]
  rw [iteratedDeriv_fun_mul hu.contDiffAt hL.contDiffAt]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi_mem hi
    have := Finset.mem_range.1 hi_mem
    have : iteratedDeriv (n - i) L c = 0 := hlow _ (by omega)
    simp [this]
  · intro h; simp at h

/-- Lower central derivatives of `F` vanish too, so `F` has central order exactly `a` when
`u(c) ≠ 0`. -/
theorem order_transfer {F u L : ℂ → ℂ} {c : ℂ} (hFuL : F =ᶠ[𝓝 c] fun s ↦ u s * L s)
    (hu : AnalyticAt ℂ u c) (hL : AnalyticAt ℂ L c) (huc : u c ≠ 0) {a : ℕ}
    (hlow : ∀ j < a, iteratedDeriv j L c = 0) (ha : iteratedDeriv a L c ≠ 0) :
    (∀ j < a, iteratedDeriv j F c = 0) ∧ iteratedDeriv a F c ≠ 0 := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [iteratedDeriv_eq_unit_mul hFuL hu hL hlow hj.le, hlow j hj, mul_zero]
  · rw [iteratedDeriv_eq_unit_mul hFuL hu hL hlow le_rfl]
    exact mul_ne_zero huc ha

/- ### 3. Abstract conditional parity -/

/-- **Conditional parity.** `F` satisfies `F (2c - s) = ε F s`, `F = u L` near `c` with `u`
analytic and nonzero at `c`, and `a` is the first order at which `L⁽ᵃ⁾(c) ≠ 0`. Then
`ε = (-1)^a`. -/
theorem parity_of_reflection_of_unit {F u L : ℂ → ℂ} {c ε : ℂ}
    (hrefl : ∀ s, F (2 * c - s) = ε * F s) (hFuL : F =ᶠ[𝓝 c] fun s ↦ u s * L s)
    (hu : AnalyticAt ℂ u c) (hL : AnalyticAt ℂ L c) (huc : u c ≠ 0) {a : ℕ}
    (hlow : ∀ j < a, iteratedDeriv j L c = 0) (ha : iteratedDeriv a L c ≠ 0) :
    ε = (-1 : ℂ) ^ a :=
  eq_neg_one_pow_of_reflect F c ε hrefl a (order_transfer hFuL hu hL huc hlow ha).2

/- ### 4. The explicit unit for weight-two `ModularForm.L` -/

/-- The explicit unit `u s = N^(s/2) * Gammaℂ s / 2` relating `F s = N^(s/2) Λ s` to
`ModularForm.L s = Λ s * (2 / Gammaℂ s)`. -/
noncomputable def unit (N : ℝ) (s : ℂ) : ℂ := (N : ℂ) ^ (s / 2) * (Gammaℂ s / 2)

lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  exact (cpow_ne_zero_iff (y := -s)).mpr (.inl (by simp [Real.pi_ne_zero]))

lemma differentiableAt_Gammaℂ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℂ s := by
  have hG : DifferentiableAt ℂ Gamma s := by
    refine differentiableAt_Gamma s fun m hm ↦ ?_
    have := congrArg Complex.re hm
    simp at this
    linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]
  have hc : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * (π : ℂ)) ^ (-s)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl (by simp [Real.pi_ne_zero]))
  have : Gammaℂ = fun s ↦ 2 * (2 * (π : ℂ)) ^ (-s) * Gamma s := funext Gammaℂ_def
  rw [this]
  exact (hc.const_mul 2).mul hG

lemma analyticAt_unit_one {N : ℝ} (hN : 0 < N) : AnalyticAt ℂ (unit N) 1 := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) ?_
    (hopen.mem_nhds (by simp))
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold unit
  refine DifferentiableAt.mul ?_ ((differentiableAt_Gammaℂ_of_re_pos hs).div_const 2)
  exact (differentiableAt_id.div_const 2).const_cpow
    (Or.inl (by exact_mod_cast hN.ne'))

lemma unit_one_ne_zero {N : ℝ} (hN : 0 < N) : unit N 1 ≠ 0 := by
  unfold unit
  refine mul_ne_zero ?_ ?_
  · exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (by exact_mod_cast hN.ne')
  · rw [Gammaℂ_one]
    simp [Real.pi_ne_zero]

section CuspForm

open ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F' : Type*} [FunLike F' UpperHalfPlane ℂ]
  [CuspFormClass F' Γ 2] (f : F')

/-- The completed L-function `N^(s/2) Λ(f, s)`. -/
noncomputable def completed (N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * Λ (two_pos : (0 : ℤ) < 2) f s

/-- `completed = unit * ModularForm.L` on `Re s > 0`, in particular near `s = 1`. -/
lemma completed_eventuallyEq (N : ℝ) :
    completed f N =ᶠ[𝓝 1] fun s ↦ unit N s * L (two_pos : (0 : ℤ) < 2) f s := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hopen.mem_nhds (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re})] with s hs
  have hG := Gammaℂ_ne_zero_of_re_pos (s := s) hs
  simp only [completed, unit, L]
  field_simp

/-- **Weight-two conditional central parity.** For a weight-two cusp form `f` on an arithmetic
group, assume the completed function `N^(s/2) Λ(f, s)` (`N > 0`) satisfies
`F (2 - s) = ε F s`. If `a` is the first order at which the central derivative
`iteratedDeriv a (ModularForm.L two_pos f) 1` is nonzero, then `ε = (-1)^a`. Moreover the
completed function has exactly the same central order, with `F⁽ᵃ⁾(1) = √N/(2π) · L⁽ᵃ⁾(1)`
(written `unit N 1 * L⁽ᵃ⁾(1)`). -/
theorem cuspForm_central_parity {N : ℝ} (hN : 0 < N) {ε : ℂ}
    (hrefl : ∀ s, completed f N (2 - s) = ε * completed f N s) {a : ℕ}
    (hlow : ∀ j < a, iteratedDeriv j (L (two_pos : (0 : ℤ) < 2) f) 1 = 0)
    (ha : iteratedDeriv a (L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) :
    ε = (-1 : ℂ) ^ a ∧
      (∀ j < a, iteratedDeriv j (completed f N) 1 = 0) ∧
      iteratedDeriv a (completed f N) 1 =
        unit N 1 * iteratedDeriv a (L (two_pos : (0 : ℤ) < 2) f) 1 := by
  have hL : AnalyticAt ℂ (L (two_pos : (0 : ℤ) < 2) f) 1 :=
    (CuspForm.differentiable_L _ f).analyticAt 1
  have hrefl' : ∀ s, completed f N (2 * 1 - s) = ε * completed f N s := by
    intro s; rw [mul_one]; exact hrefl s
  refine ⟨parity_of_reflection_of_unit hrefl' (completed_eventuallyEq f N)
    (analyticAt_unit_one hN) hL (unit_one_ne_zero hN) hlow ha, ?_, ?_⟩
  · exact (order_transfer (completed_eventuallyEq f N) (analyticAt_unit_one hN) hL
      (unit_one_ne_zero hN) hlow ha).1
  · exact iteratedDeriv_eq_unit_mul (completed_eventuallyEq f N) (analyticAt_unit_one hN) hL
      hlow le_rfl

/-- The value of the unit at the centre: `unit N 1 = √N / (2π)` (as `N^(1/2) / (2π)`). -/
lemma unit_one (N : ℝ) : unit N 1 = (N : ℂ) ^ ((1 : ℂ) / 2) / (2 * π) := by
  simp only [unit, Gammaℂ_one]
  ring

/-- Real-sign corollary: for `ε = ±1`, the root number determines the parity of `a`. -/
theorem cuspForm_central_parity_even_iff {N : ℝ} (hN : 0 < N) {ε : ℂ}
    (hrefl : ∀ s, completed f N (2 - s) = ε * completed f N s) {a : ℕ}
    (hlow : ∀ j < a, iteratedDeriv j (L (two_pos : (0 : ℤ) < 2) f) 1 = 0)
    (ha : iteratedDeriv a (L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) :
    (ε = 1 ↔ Even a) ∧ (ε = -1 ↔ Odd a) := by
  have hε := (cuspForm_central_parity f hN hrefl hlow ha).1
  subst hε
  rcases Nat.even_or_odd a with h | h
  · have h1 : (-1 : ℂ) ^ a = 1 := h.neg_one_pow
    refine ⟨by simp [h], ?_⟩
    rw [h1]
    constructor
    · intro h'; norm_num at h'
    · intro h'; exact absurd h (Nat.not_even_iff_odd.2 h')
  · have h1 : (-1 : ℂ) ^ a = -1 := h.neg_one_pow
    refine ⟨?_, by simp [h1, h]⟩
    rw [h1]
    constructor
    · intro h'; norm_num at h'
    · intro h'; exact absurd h' (Nat.not_even_iff_odd.2 h)

end CuspForm

/- ### 5. Specialization to the H3 cusp-form type -/

/-- The parity statement for exactly the cusp forms in step
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3`, using the conductor-type prefactor
`N^(s/2)` with `N` the level. -/
theorem weakBSD_H3_central_parity (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {ε : ℂ} (hrefl : ∀ s, completed f (N : ℝ) (2 - s) = ε * completed f (N : ℝ) s) {a : ℕ}
    (hlow : ∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0)
    (ha : iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) :
    ε = (-1 : ℂ) ^ a :=
  (cuspForm_central_parity f (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    hrefl hlow ha).1

end BSDCentralParity

namespace BSDParityComparison

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-- Consecutive dyadic counts detect the sign of the normalized reflection
when the dyadic growth and Taylor order agree. The scale C is independent
of the presentation level N. -/
theorem square_iff_reflection_sign (growth : H3)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (fourier : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {C : ℝ} (hC : 0 < C) {ε : ℂ}
    (reflection : ∀ s, BSDCentralParity.completed f C (2-s) = ε * BSDCentralParity.completed f C s) :
    let P := fun n : ℕ =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    ∃ M : ℕ, ∀ n ≥ M, (IsSquare (P (n+1) * P n) ↔ ε = 1) ∧
      (IsSquare (2 * (P (n+1) * P n)) ↔ ε = -1) := by
  intro P
  obtain ⟨a,low,term,M,check⟩ := BSDDyadicSquareClass.consequences growth E N f fourier
  obtain ⟨even,odd⟩ := BSDCentralParity.cuspForm_central_parity_even_iff f hC reflection low term
  exact ⟨M,fun n hn => ⟨((check n hn).1).trans even.symm, ((check n hn).2).trans odd.symm⟩⟩

end BSDParityComparison


/- # Comparing the modular representatives in the rational BSD reduction -/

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


/-
# Fricke eigenfunctions and the vertical kernel

For `C > 0` let `W = !![0, -1; C, 0] ∈ GL(2, ℝ)` (determinant `C`). Pinned Mathlib's weight-`k`
slash action (`ModularForm.slash_def`) is

  `(f ∣[k] g) τ = σ g (f (g • τ)) * |det g| ^ (k - 1) * denom g τ ^ (-k)`.

For `W` and `k = 2`: `σ W = id` (since `det W = C > 0`), the determinant twist is
`|C| ^ (2 - 1) = C`, `W • τ = -1 / (C τ)` and `denom W τ = C τ`, so

  `(f ∣[2] W) τ = C * f (-1/(Cτ)) / (C τ)^2 = f (-1/(Cτ)) / (C τ^2)`.

Hence `f ∣[2] W = λ • f` gives `f (-1/(Cτ)) = λ * C * τ^2 * f τ`; at `τ = I t` this is
`K ((C t)⁻¹) = (-λ) * C * t^2 * K t` for the vertical kernel `K t = f (ofComplex (I * t))`.

We also show the det-one normalisation `W₁ = !![0, -1/√C; √C, 0]` (`W = √C • W₁`) gives the
*same* weight-two slash operator (`slash_fricke_eq_slash_frickeNorm`), so the eigenvalue `λ`
does not depend on which convention is used in weight two.

Nothing here asserts that any particular cusp form is a Fricke eigenform; the eigen-relation
is always a hypothesis.
-/

namespace BSDFrickeSlash

open UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups ModularForm

noncomputable section

/-- The Fricke matrix `!![0, -1; C, 0]` as an element of `GL(2, ℝ)`, for `C ≠ 0`. -/
def fricke (C : ℝ) (hC : 0 < C) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -1; C, 0] (by simp [det_fin_two]; exact hC.ne')

@[simp] lemma fricke_apply (C : ℝ) (hC : 0 < C) (i j : Fin 2) :
    (fricke C hC) i j = (!![0, -1; C, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

lemma fricke_det (C : ℝ) (hC : 0 < C) : (fricke C hC).det.val = C := by
  simp [fricke, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]

/-- The determinant-one normalised Fricke matrix `!![0, -1/√C; √C, 0]`. -/
def frickeNorm (C : ℝ) (hC : 0 < C) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -(√C)⁻¹; √C, 0] (by
    have : (0 : ℝ) < √C := Real.sqrt_pos.mpr hC
    simp [det_fin_two, this.ne'])

lemma frickeNorm_det (C : ℝ) (hC : 0 < C) : (frickeNorm C hC).det.val = 1 := by
  have : (0 : ℝ) < √C := Real.sqrt_pos.mpr hC
  simp [frickeNorm, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]
  field_simp

/-- `W • τ = -1 / (C τ)`. -/
lemma coe_fricke_smul (C : ℝ) (hC : 0 < C) (τ : ℍ) :
    ((fricke C hC • τ : ℍ) : ℂ) = -1 / ((C : ℂ) * τ) := by
  rw [coe_smul_of_det_pos (by rw [fricke_det]; exact hC)]
  simp [num, denom]

/-- The concrete weight-two slash by the Fricke matrix (determinant twist `|C|^(2-1) = C`). -/
theorem slash_fricke_apply (C : ℝ) (hC : 0 < C) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] fricke C hC) τ = f (fricke C hC • τ) / ((C : ℂ) * (τ : ℂ) ^ 2) := by
  have hdet : 0 < (fricke C hC).det.val := by rw [fricke_det]; exact hC
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [slash_apply, σ, if_pos hdet, fricke_det, abs_of_pos hC]
  simp only [ContinuousAlgEquiv.refl_apply, denom, fricke_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Complex.ofReal_zero]
  push_cast
  field_simp
  rw [add_zero]; ring

/-- In weight two the det-one normalised Fricke matrix gives the same slash operator. -/
theorem slash_fricke_eq_slash_frickeNorm (C : ℝ) (hC : 0 < C) (f : ℍ → ℂ) :
    f ∣[(2 : ℤ)] fricke C hC = f ∣[(2 : ℤ)] frickeNorm C hC := by
  have hs : (0 : ℝ) < √C := Real.sqrt_pos.mpr hC
  have hsq : (√C : ℂ) ^ 2 = C := by exact_mod_cast Real.sq_sqrt hC.le
  have hdet : 0 < (frickeNorm C hC).det.val := by rw [frickeNorm_det]; exact one_pos
  have hs' : (√C : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpt : frickeNorm C hC • τ = fricke C hC • τ := by
    ext
    rw [coe_smul_of_det_pos hdet, coe_fricke_smul]
    simp [num, denom, frickeNorm, GeneralLinearGroup.mkOfDetNeZero]
    rw [← hsq]
    field_simp
  rw [slash_fricke_apply, slash_apply, σ, if_pos hdet, frickeNorm_det, hpt]
  simp [denom, frickeNorm, GeneralLinearGroup.mkOfDetNeZero]
  rw [← hsq]
  field_simp

/-- The point `ofComplex (I * t)`, `t > 0`, is sent by `W` to `ofComplex (I * (C t)⁻¹)`. -/
lemma fricke_smul_vertical (C : ℝ) (hC : 0 < C) {t : ℝ} (ht : 0 < t) :
    fricke C hC • ofComplex (Complex.I * t) = ofComplex (Complex.I * ((C * t)⁻¹ : ℝ)) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  have him' : 0 < (Complex.I * (((C * t)⁻¹ : ℝ) : ℂ)).im := by simp; positivity
  ext
  rw [coe_fricke_smul, ofComplex_apply_of_im_pos him, ofComplex_apply_of_im_pos him']
  change -1 / ((C : ℂ) * (Complex.I * t)) = Complex.I * (((C * t)⁻¹ : ℝ) : ℂ)
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  push_cast
  field_simp
  rw [Complex.I_sq]

/-- **Main theorem (pointwise slash hypothesis).** If `(f ∣[2] W) τ = λ * f τ` for all `τ`, then the
vertical kernel `K t = f (ofComplex (I t))` satisfies `K ((C t)⁻¹) = (-λ) C t² K t` for `t > 0`. -/
theorem vertical_kernel_of_slash_apply (C : ℝ) (hC : 0 < C) (f : ℍ → ℂ) (lam : ℂ)
    (h : ∀ τ : ℍ, (f ∣[(2 : ℤ)] fricke C hC) τ = lam * f τ) :
    ∀ t : ℝ, 0 < t →
      f (ofComplex (Complex.I * (((C * t)⁻¹ : ℝ) : ℂ))) =
        (-lam) * (C : ℂ) * (t : ℂ) ^ 2 * f (ofComplex (Complex.I * t)) := by
  intro t ht
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hτ : ((ofComplex (Complex.I * t) : ℍ) : ℂ) = Complex.I * t := by
    rw [ofComplex_apply_of_im_pos him]
  have h1 := h (ofComplex (Complex.I * t))
  rw [slash_fricke_apply, fricke_smul_vertical C hC ht, hτ] at h1
  have hden : (C : ℂ) * (Complex.I * (t : ℂ)) ^ 2 ≠ 0 := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [hC', this, Complex.I_ne_zero]
  rw [div_eq_iff hden] at h1
  rw [h1, mul_pow, Complex.I_sq]; ring

/-- **Main theorem (slash equality of functions).** `f ∣[2] W = λ • f` gives the vertical relation. -/
theorem vertical_kernel_of_slash_eq (C : ℝ) (hC : 0 < C) (f : ℍ → ℂ) (lam : ℂ)
    (h : f ∣[(2 : ℤ)] fricke C hC = lam • f) :
    ∀ t : ℝ, 0 < t →
      f (ofComplex (Complex.I * (((C * t)⁻¹ : ℝ) : ℂ))) =
        (-lam) * (C : ℂ) * (t : ℂ) ^ 2 * f (ofComplex (Complex.I * t)) :=
  vertical_kernel_of_slash_apply C hC f lam fun τ => by rw [h]; rfl

/-- The same relation stated with the det-one normalised Fricke matrix. -/
theorem vertical_kernel_of_slash_eq_norm (C : ℝ) (hC : 0 < C) (f : ℍ → ℂ) (lam : ℂ)
    (h : f ∣[(2 : ℤ)] frickeNorm C hC = lam • f) :
    ∀ t : ℝ, 0 < t →
      f (ofComplex (Complex.I * (((C * t)⁻¹ : ℝ) : ℂ))) =
        (-lam) * (C : ℂ) * (t : ℂ) ^ 2 * f (ofComplex (Complex.I * t)) :=
  vertical_kernel_of_slash_eq C hC f lam (by rw [slash_fricke_eq_slash_frickeNorm, h])

/-- Usable directly on a cusp form `F` (coerced to `ℍ → ℂ`) for any subgroup `Γ`: the Fricke
eigen-relation is a hypothesis, not a claim about `F`. -/
theorem CuspForm.vertical_kernel {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (C : ℝ) (hC : 0 < C) (lam : ℂ)
    (h : ∀ τ : ℍ, ((F : ℍ → ℂ) ∣[(2 : ℤ)] fricke C hC) τ = lam * F τ) :
    ∀ t : ℝ, 0 < t →
      F (ofComplex (Complex.I * (((C * t)⁻¹ : ℝ) : ℂ))) =
        (-lam) * (C : ℂ) * (t : ℂ) ^ 2 * F (ofComplex (Complex.I * t)) :=
  vertical_kernel_of_slash_apply C hC F lam h

end

end BSDFrickeSlash


/-
# Mellin reflection from a vertical (Fricke-type) transformation

This discharges the analytic part of hypothesis (A1) of `BSDCentralParity.lean`: the functional
equation of the normalized Mellin transform is derived from a transformation law on the
imaginary axis. The arithmetic input (that a newform satisfies the vertical law, via the Fricke
slash action) is **not** proved here.

* `mellin_reflection`: for `K : ℝ → ℂ`, `C > 0`, `ε : ℂ` with
  `K ((C t)⁻¹) = ε · C · t² · K t` for all `t > 0`, the function
  `F s = C^(s/2) · mellin K s` satisfies `F (2 - s) = ε · F s` for every `s : ℂ`.
  No integrability hypothesis is needed: both sides are rewritten as the same Mellin integral
  (Mathlib's Bochner integral convention makes non-integrable cases agree as well).
* `cuspForm_reflection`: the wrapper for a weight-two cusp form `f`, giving exactly
  `∀ s, N^((2-s)/2) * Λ(f, 2-s) = ε * (N^(s/2) * Λ(f, s))`, i.e. the hypothesis `hrefl` of
  `BSDCentralParity.cuspForm_central_parity` (whose `completed f N s` unfolds to
  `(N : ℂ) ^ (s / 2) * Λ two_pos f s`). `N` is an arbitrary positive real, not tied to any
  level of `Γ`.

Sign check. Write `G = mellin K`. Mellin of `t ↦ K ((C t)⁻¹)` at `w` is `C^(-w) G(-w)`
(`mellin_comp_mul_left`, `mellin_comp_inv`), and Mellin of `t ↦ ε C t² K t` at `w` is
`ε C G(w + 2)` (`mellin_cpow_smul`). At `w = s - 2`: `C^(2-s) G(2-s) = ε C G(s)`, so
`G(2-s) = ε C^(s-1) G(s)` and `C^((2-s)/2) G(2-s) = ε C^(1 - s/2 + s - 1) G(s) = ε C^(s/2) G(s)`.
-/

open Complex Set MeasureTheory

namespace BSDFrickeMellin

/-- **Mellin reflection.** A vertical transformation `K ((C t)⁻¹) = ε C t² K t` (`t > 0`)
implies `F (2 - s) = ε F s` for `F s = C^(s/2) · mellin K s`, for every complex `s`. -/
theorem mellin_reflection (K : ℝ → ℂ) {C : ℝ} (hC : 0 < C) (ε : ℂ)
    (hK : ∀ t : ℝ, 0 < t → K ((C * t)⁻¹) = ε * (C : ℂ) * (t : ℂ) ^ 2 * K t) (s : ℂ) :
    (C : ℂ) ^ ((2 - s) / 2) * mellin K (2 - s) = ε * ((C : ℂ) ^ (s / 2) * mellin K s) := by
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  -- left Mellin computation
  have h1 : mellin (fun t : ℝ ↦ K ((C * t)⁻¹)) (s - 2) =
      (C : ℂ) ^ (2 - s) * mellin K (2 - s) := by
    have := mellin_comp_mul_left (fun u : ℝ ↦ K u⁻¹) (s - 2) hC
    rw [this, mellin_comp_inv, smul_eq_mul, neg_sub]
  -- right Mellin computation
  have h2 : mellin (fun t : ℝ ↦ K ((C * t)⁻¹)) (s - 2) = ε * (C : ℂ) * mellin K s := by
    have hcongr : mellin (fun t : ℝ ↦ K ((C * t)⁻¹)) (s - 2) =
        mellin (fun t : ℝ ↦ (t : ℂ) ^ (2 : ℂ) • ((ε * (C : ℂ)) • K t)) (s - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [smul_eq_mul]
      rw [hK t ht, show (t : ℂ) ^ (2 : ℂ) = (t : ℂ) ^ (2 : ℕ) by norm_cast]
      ring
    rw [hcongr, mellin_cpow_smul, mellin_const_smul, sub_add_cancel, smul_eq_mul]
  have key : (C : ℂ) ^ (2 - s) * mellin K (2 - s) = ε * (C : ℂ) * mellin K s := h1.symm.trans h2
  -- split `C^(2-s) = C^((2-s)/2) * C^((2-s)/2)` and `C^((2-s)/2) * C^(s/2) = C`, then cancel.
  have e1 : (C : ℂ) ^ (2 - s) = (C : ℂ) ^ ((2 - s) / 2) * (C : ℂ) ^ ((2 - s) / 2) := by
    rw [← cpow_add _ _ hC0]; ring_nf
  have e2 : (C : ℂ) ^ ((2 - s) / 2) * (C : ℂ) ^ (s / 2) = C := by
    rw [← cpow_add _ _ hC0]; ring_nf; exact cpow_one _
  have hne : (C : ℂ) ^ ((2 - s) / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  refine mul_left_cancel₀ hne ?_
  calc (C : ℂ) ^ ((2 - s) / 2) * ((C : ℂ) ^ ((2 - s) / 2) * mellin K (2 - s))
      = (C : ℂ) ^ (2 - s) * mellin K (2 - s) := by rw [e1]; ring
    _ = ε * ((C : ℂ) ^ ((2 - s) / 2) * (C : ℂ) ^ (s / 2)) * mellin K s := by rw [key, e2]
    _ = _ := by ring

section CuspForm

open ModularForm UpperHalfPlane

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F' : Type*} [FunLike F' ℍ ℂ]
  [CuspFormClass F' Γ 2] (f : F')

/-- **Weight-two wrapper.** If the weight-two cusp form `f` satisfies the vertical law
`f (i / (N t)) = ε · N · t² · f (i t)` for `t > 0` (on the imaginary axis, written with
`ofComplex`), then `N^(s/2) Λ(f, s)` reflects with sign `ε`. The conclusion is literally the
hypothesis `hrefl` of `BSDCentralParity.cuspForm_central_parity` after unfolding
`completed f N s = (N : ℂ) ^ (s / 2) * Λ two_pos f s`. `N > 0` is arbitrary. -/
theorem cuspForm_reflection {N : ℝ} (hN : 0 < N) {ε : ℂ}
    (hvert : ∀ t : ℝ, 0 < t → f (ofComplex (Complex.I * ((N * t)⁻¹ : ℝ))) =
      ε * (N : ℂ) * (t : ℂ) ^ 2 * f (ofComplex (Complex.I * t))) (s : ℂ) :
    (N : ℂ) ^ ((2 - s) / 2) * Λ (two_pos : (0 : ℤ) < 2) f (2 - s) =
      ε * ((N : ℂ) ^ (s / 2) * Λ (two_pos : (0 : ℤ) < 2) f s) := by
  rw [CuspForm.Λ_eq_mellin]
  exact mellin_reflection (fun t : ℝ ↦ f (ofComplex (Complex.I * t))) hN ε hvert s

end CuspForm

end BSDFrickeMellin

namespace BSDFrickeComparison

open BSDLevelIndependence UpperHalfPlane
open scoped ModularForm

/-- A Fricke eigenfunction with the same positive coefficients supplies the
reflection at its own scale, even when the input form has another level. -/
theorem reflection_from_representative {N M : ℕ} [NeZero N] [NeZero M]
    (f : formAt N) (g : formAt M)
    (coeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n)
    {C : ℝ} (hC : 0 < C) (lam : ℂ)
    (eigen : ((g : ℍ → ℂ) ∣[(2 : ℤ)] BSDFrickeSlash.fricke C hC) = lam • (g : ℍ → ℂ)) :
    ∀ s, BSDCentralParity.completed f C (2-s) = (-lam) * BSDCentralParity.completed f C s := by
  have fg := coe_eq_of_coeff f g coeff
  have he : ((f : ℍ → ℂ) ∣[(2 : ℤ)] BSDFrickeSlash.fricke C hC) = lam • (f : ℍ → ℂ) := by
    simpa only [fg] using eigen
  exact BSDFrickeMellin.cuspForm_reflection f hC
    (BSDFrickeSlash.vertical_kernel_of_slash_eq C hC f lam he)

/-- The ordinary central derivative order detects the negative of the Fricke eigenvalue. -/
theorem sign_of_central_order {N M : ℕ} [NeZero N] [NeZero M] (f : formAt N) (g : formAt M)
    (coeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n)
    {C : ℝ} (hC : 0 < C) (lam : ℂ)
    (eigen : ((g : ℍ → ℂ) ∣[(2 : ℤ)] BSDFrickeSlash.fricke C hC) = lam • (g : ℍ → ℂ))
    {a : ℕ} (low : ∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0)
    (nz : iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) :
    -lam = (-1 : ℂ)^a :=
  (BSDCentralParity.cuspForm_central_parity f hC
    (reflection_from_representative f g coeff hC lam eigen) low nz).1

/-- Under the BSD growth comparison, the consecutive dyadic counts determine
the Fricke eigenvalue of every matching eigenfunction at a positive scale. -/
theorem dyadic_square_from_fricke
    (growth : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {N M : ℕ} [NeZero N] [NeZero M]
    (f : formAt N) (g : formAt M) (hf : Matches E f) (hg : Matches E g)
    {C : ℝ} (hC : 0 < C) (lam : ℂ)
    (eigen : ((g : ℍ → ℂ) ∣[(2 : ℤ)] BSDFrickeSlash.fricke C hC) = lam • (g : ℍ → ℂ)) :
    let P := fun n : ℕ =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    ∃ B : ℕ, ∀ n ≥ B, (IsSquare (P (n+1) * P n) ↔ lam = -1) ∧
      (IsSquare (2 * (P (n+1) * P n)) ↔ lam = 1) := by
  have refl := reflection_from_representative f g (fun n hn => (hf n hn).trans (hg n hn).symm)
    hC lam eigen
  have h := BSDParityComparison.square_iff_reflection_sign growth E N f hf hC refl
  simpa only [neg_eq_iff_eq_neg, neg_neg] using h

end BSDFrickeComparison
