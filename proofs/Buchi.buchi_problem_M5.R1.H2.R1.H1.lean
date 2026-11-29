import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

/-!
# Büchi five squares: the analytic fourth-difference bound

Let `f(z) = √(z² - D)`.  If `r_i ≥ 0` are integers with `r_i² = (x+i)² - D`
(`i = 0,…,4`), `x > 0`, `D > 0`, then `r_i = f(x+i)` and the fourth finite difference
`Δ⁴ = r₄ - 4r₃ + 6r₂ - 4r₁ + r₀` is an integer.  By the iterated mean value theorem
`Δ⁴ = f⁗(ξ)` for some `ξ ∈ (x, x+4)`, and

  `f⁗(z) = -3D(4z² + D) / f(z)⁷ < 0`.

Hence `Δ⁴ ≤ -1`, i.e. `f(ξ)⁷ ≤ 3D(4ξ² + D)`.  Since `f(ξ) ≥ f(x) = r₀`, `D ≤ x²`
and `ξ < x + 4`, we get `r₀⁷ ≤ 3x²(4(x+4)² + x²) ≤ 15 (x+4)⁴`.
The case `r₀ = 0` is trivial (and is split off so that `f` is smooth on `[x, ∞)`).
-/

namespace BuchiFourthDifference

open Real

/-! ### Iterated mean value theorem for step-1 differences -/

/-- One MVT step on `[a, a+1]`, assuming a derivative on all of `[a, ∞)`. -/
lemma mvt_step (F F' : ℝ → ℝ) (a : ℝ) (hF : ∀ t, a ≤ t → HasDerivAt F (F' t) t) :
    ∃ η, a < η ∧ η < a + 1 ∧ F (a + 1) - F a = F' η := by
  have hlt : a < a + 1 := by linarith
  have hcont : ContinuousOn F (Set.Icc a (a + 1)) := fun t ht =>
    (hF t ht.1).continuousAt.continuousWithinAt
  obtain ⟨η, hη, h⟩ := exists_hasDerivAt_eq_slope F F' hlt hcont
    (fun t ht => hF t (le_of_lt ht.1))
  refine ⟨η, hη.1, hη.2, ?_⟩
  rw [h]; field_simp; ring

/-- Fourth difference equals a fourth derivative at an interior point of `(a, a+4)`. -/
lemma fourth_diff_eq (g : Fin 5 → ℝ → ℝ) (a : ℝ)
    (hg : ∀ k : Fin 4, ∀ t, a ≤ t → HasDerivAt (g k.castSucc) (g k.succ t) t) :
    ∃ ξ, a < ξ ∧ ξ < a + 4 ∧
      g 0 (a + 4) - 4 * g 0 (a + 3) + 6 * g 0 (a + 2) - 4 * g 0 (a + 1) + g 0 a = g 4 ξ := by
  -- step 1 : Δ⁴ g0 (a) = Δ³ g1 (η₁)
  obtain ⟨η₁, h1a, h1b, h1⟩ := mvt_step
    (fun t => g 0 (t + 3) - 3 * g 0 (t + 2) + 3 * g 0 (t + 1) - g 0 t)
    (fun t => g 1 (t + 3) - 3 * g 1 (t + 2) + 3 * g 1 (t + 1) - g 1 t) a (by
      intro t ht
      have h := hg 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h
      exact ((((h (t + 3) (by linarith)).comp_add_const t 3).sub
        (((h (t + 2) (by linarith)).comp_add_const t 2).const_mul 3)).add
        (((h (t + 1) (by linarith)).comp_add_const t 1).const_mul 3)).sub (h t ht))
  -- step 2 : Δ³ g1 (η₁) = Δ² g2 (η₂)
  obtain ⟨η₂, h2a, h2b, h2⟩ := mvt_step
    (fun t => g 1 (t + 2) - 2 * g 1 (t + 1) + g 1 t)
    (fun t => g 2 (t + 2) - 2 * g 2 (t + 1) + g 2 t) η₁ (by
      intro t ht
      have h := hg 1
      simp only [Fin.castSucc_one] at h
      exact ((((h (t + 2) (by linarith)).comp_add_const t 2).sub
        (((h (t + 1) (by linarith)).comp_add_const t 1).const_mul 2)).add
        (h t (by linarith))))
  -- step 3 : Δ² g2 (η₂) = Δ g3 (η₃)
  obtain ⟨η₃, h3a, h3b, h3⟩ := mvt_step
    (fun t => g 2 (t + 1) - g 2 t) (fun t => g 3 (t + 1) - g 3 t) η₂ (by
      intro t ht
      have h := hg 2
      exact (((h (t + 1) (by linarith)).comp_add_const t 1).sub (h t (by linarith))))
  -- step 4 : Δ g3 (η₃) = g4 (ξ)
  obtain ⟨ξ, h4a, h4b, h4⟩ := mvt_step (g 3) (g 4) η₃ (by
      intro t ht
      exact hg 3 t (by linarith))
  refine ⟨ξ, by linarith, by linarith, ?_⟩
  have e1 : g 0 (a + 4) - 4 * g 0 (a + 3) + 6 * g 0 (a + 2) - 4 * g 0 (a + 1) + g 0 a =
      (g 0 (a + 1 + 3) - 3 * g 0 (a + 1 + 2) + 3 * g 0 (a + 1 + 1) - g 0 (a + 1)) -
      (g 0 (a + 3) - 3 * g 0 (a + 2) + 3 * g 0 (a + 1) - g 0 a) := by
    ring_nf
  have e2 : g 1 (η₁ + 3) - 3 * g 1 (η₁ + 2) + 3 * g 1 (η₁ + 1) - g 1 η₁ =
      (g 1 (η₁ + 1 + 2) - 2 * g 1 (η₁ + 1 + 1) + g 1 (η₁ + 1)) -
      (g 1 (η₁ + 2) - 2 * g 1 (η₁ + 1) + g 1 η₁) := by
    ring_nf
  have e3 : g 2 (η₂ + 2) - 2 * g 2 (η₂ + 1) + g 2 η₂ =
      (g 2 (η₂ + 1 + 1) - g 2 (η₂ + 1)) - (g 2 (η₂ + 1) - g 2 η₂) := by
    ring_nf
  rw [e1, h1, e2, h2, e3, h3, h4]

/-! ### The function `√(z² - D)` and its first four derivatives -/

/-- `S D z = √(z² - D)`. -/
noncomputable def S (D z : ℝ) : ℝ := √(z ^ 2 - D)

/-- The derivatives `f, f', f'', f''', f⁗` of `f = S D`. -/
noncomputable def G (D : ℝ) : Fin 5 → ℝ → ℝ
  | 0 => fun z => S D z
  | 1 => fun z => z / S D z
  | 2 => fun z => -D / S D z ^ 3
  | 3 => fun z => 3 * D * z / S D z ^ 5
  | 4 => fun z => -(3 * D * (4 * z ^ 2 + D)) / S D z ^ 7

lemma S_sq {D z : ℝ} (h : D < z ^ 2) : S D z ^ 2 = z ^ 2 - D :=
  Real.sq_sqrt (by linarith)

lemma S_pos {D z : ℝ} (h : D < z ^ 2) : 0 < S D z :=
  Real.sqrt_pos.2 (by linarith)

lemma hasDerivAt_S {D z : ℝ} (h : D < z ^ 2) : HasDerivAt (S D) (z / S D z) z := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - D) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).sub_const D
  have h2 := h1.sqrt (by linarith : z ^ 2 - D ≠ 0)
  have hs : √(z ^ 2 - D) ≠ 0 := (S_pos h).ne'
  refine h2.congr_deriv ?_
  show 2 * z / (2 * √(z ^ 2 - D)) = z / √(z ^ 2 - D)
  field_simp

lemma hasDerivAt_G {D z : ℝ} (h : D < z ^ 2) (k : Fin 4) :
    HasDerivAt (G D k.castSucc) (G D k.succ z) z := by
  have hs := S_pos h
  have hsq := S_sq h
  have hS := hasDerivAt_S h
  have hs0 : S D z ≠ 0 := hs.ne'
  fin_cases k
  · simpa [G] using hS
  · show HasDerivAt (fun z => z / S D z) (-D / S D z ^ 3) z
    refine ((hasDerivAt_id' z).div hS hs0).congr_deriv ?_
    field_simp
    linear_combination hsq
  · show HasDerivAt (fun z => -D / S D z ^ 3) (3 * D * z / S D z ^ 5) z
    refine ((hasDerivAt_const z (-D)).div (hS.pow 3) (pow_ne_zero 3 hs0)).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  · show HasDerivAt (fun z => 3 * D * z / S D z ^ 5)
      (-(3 * D * (4 * z ^ 2 + D)) / S D z ^ 7) z
    refine (((hasDerivAt_id' z).const_mul (3 * D)).div (hS.pow 5)
      (pow_ne_zero 5 hs0)).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    linear_combination (D * S D z ^ 4) * hsq

lemma G4_neg {D z : ℝ} (hD : 0 < D) (h : D < z ^ 2) : G D 4 z < 0 := by
  have hs := S_pos h
  show -(3 * D * (4 * z ^ 2 + D)) / S D z ^ 7 < 0
  apply div_neg_of_neg_of_pos _ (pow_pos hs 7)
  have : 0 < 3 * D * (4 * z ^ 2 + D) := by positivity
  linarith

/-! ### Main theorem -/

/-- **Analytic fourth-difference bound.** Five consecutive values `(x+i)² - D`
(`i = 0,…,4`, `x > 0`, `D > 0`) that are all squares of nonnegative integers force
`r₀⁷ ≤ 15 (x+4)⁴`. -/
theorem r0_pow_seven_le (x D r0 r1 r2 r3 r4 : ℤ) (hx : 0 < x) (hD : 0 < D)
    (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (h3 : 0 ≤ r3) (h4 : 0 ≤ r4)
    (e0 : r0 ^ 2 = x ^ 2 - D) (e1 : r1 ^ 2 = (x + 1) ^ 2 - D)
    (e2 : r2 ^ 2 = (x + 2) ^ 2 - D) (e3 : r3 ^ 2 = (x + 3) ^ 2 - D)
    (e4 : r4 ^ 2 = (x + 4) ^ 2 - D) :
    r0 ^ 7 ≤ 15 * (x + 4) ^ 4 := by
  rcases h0.eq_or_lt with hr | hr
  · subst hr; positivity
  -- now `r0 > 0`, so `D < x²` and `S D` is smooth on `[x, ∞)`
  have hDx : (D : ℝ) < (x : ℝ) ^ 2 := by
    have : (0 : ℤ) < r0 ^ 2 := by positivity
    exact_mod_cast (by linarith : D < x ^ 2)
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hdom : ∀ t : ℝ, (x : ℝ) ≤ t → (D : ℝ) < t ^ 2 := fun t ht => by nlinarith
  -- identify `r_i` with `S D (x+i)`
  have hval : ∀ (r : ℤ) (c : ℝ), 0 ≤ r → (r : ℝ) ^ 2 = ((x : ℝ) + c) ^ 2 - D →
      S D ((x : ℝ) + c) = r := by
    intro r c hr he
    unfold S; rw [← he]; exact Real.sqrt_sq (by exact_mod_cast hr)
  have v0 : S D (x : ℝ) = r0 := by
    have := hval r0 0 h0 (by simpa using congrArg (fun t : ℤ => (t : ℝ)) e0)
    simpa using this
  have v1 := hval r1 1 h1 (by exact_mod_cast e1)
  have v2 := hval r2 2 h2 (by exact_mod_cast e2)
  have v3 := hval r3 3 h3 (by exact_mod_cast e3)
  have v4 := hval r4 4 h4 (by exact_mod_cast e4)
  obtain ⟨ξ, hξa, hξb, hξ⟩ := fourth_diff_eq (G D) (x : ℝ)
    (fun k t ht => hasDerivAt_G (hdom t ht) k)
  simp only [G] at hξ
  rw [v0, v1, v2, v3, v4] at hξ
  have hξD : (D : ℝ) < ξ ^ 2 := hdom ξ hξa.le
  -- the integer fourth difference is negative, hence `≤ -1`
  set Δ : ℤ := r4 - 4 * r3 + 6 * r2 - 4 * r1 + r0 with hΔ
  have hΔR : (Δ : ℝ) = G D 4 ξ := by
    rw [hΔ]
    show _ = -(3 * (D : ℝ) * (4 * ξ ^ 2 + D)) / S D ξ ^ 7
    push_cast; exact hξ
  have hneg : (Δ : ℝ) < 0 := hΔR ▸ G4_neg hDR hξD
  have hle : Δ ≤ -1 := by
    have : Δ < 0 := by exact_mod_cast hneg
    omega
  have hleR : G D 4 ξ ≤ -1 := by rw [← hΔR]; exact_mod_cast hle
  -- unpack: `S(ξ)⁷ ≤ 3D(4ξ² + D)`
  have hsξ := S_pos hξD
  have key : S D ξ ^ 7 ≤ 3 * D * (4 * ξ ^ 2 + D) := by
    have hp : 0 < S D ξ ^ 7 := pow_pos hsξ 7
    simp only [G] at hleR
    rw [div_le_iff₀ hp] at hleR
    linarith
  -- monotonicity: `r0 = S(x) ≤ S(ξ)`
  have hmono : (r0 : ℝ) ≤ S D ξ := by
    rw [← v0]; unfold S
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hr0R : (0 : ℝ) ≤ r0 := by exact_mod_cast h0
  have h7 : (r0 : ℝ) ^ 7 ≤ S D ξ ^ 7 := pow_le_pow_left₀ hr0R hmono 7
  -- crude bounds `D ≤ x²`, `ξ ≤ x+4`
  have hξ0 : 0 < ξ := by linarith
  have hξ2 : ξ ^ 2 ≤ ((x : ℝ) + 4) ^ 2 := by nlinarith
  have hD2 : (D : ℝ) ≤ ((x : ℝ) + 4) ^ 2 := by nlinarith
  have hfin : 3 * (D : ℝ) * (4 * ξ ^ 2 + D) ≤ 15 * ((x : ℝ) + 4) ^ 4 := by
    have hA : 0 ≤ ((x : ℝ) + 4) ^ 2 := by positivity
    have : 4 * ξ ^ 2 + D ≤ 5 * ((x : ℝ) + 4) ^ 2 := by linarith
    calc 3 * (D : ℝ) * (4 * ξ ^ 2 + D) ≤ 3 * ((x : ℝ) + 4) ^ 2 * (5 * ((x : ℝ) + 4) ^ 2) := by
          apply mul_le_mul (by linarith) this (by positivity) (by positivity)
      _ = 15 * ((x : ℝ) + 4) ^ 4 := by ring
  have : (r0 : ℝ) ^ 7 ≤ 15 * ((x : ℝ) + 4) ^ 4 := by linarith
  exact_mod_cast this

/-- Specialisation to the stated regime `x > 10⁶`. -/
theorem r0_pow_seven_le_of_large (x D r0 r1 r2 r3 r4 : ℤ) (hx : 10 ^ 6 < x) (hD : 0 < D)
    (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (h3 : 0 ≤ r3) (h4 : 0 ≤ r4)
    (e0 : r0 ^ 2 = x ^ 2 - D) (e1 : r1 ^ 2 = (x + 1) ^ 2 - D)
    (e2 : r2 ^ 2 = (x + 2) ^ 2 - D) (e3 : r3 ^ 2 = (x + 3) ^ 2 - D)
    (e4 : r4 ^ 2 = (x + 4) ^ 2 - D) :
    r0 ^ 7 ≤ 15 * (x + 4) ^ 4 :=
  r0_pow_seven_le x D r0 r1 r2 r3 r4 (by linarith) hD h0 h1 h2 h3 h4 e0 e1 e2 e3 e4

end BuchiFourthDifference


theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H1 := by
  exact BuchiFourthDifference.r0_pow_seven_le
