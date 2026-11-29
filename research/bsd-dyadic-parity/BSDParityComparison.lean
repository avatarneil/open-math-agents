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
