import Mathlib

/-!
# Stability of the truncated quadratic (real-rootedness component, MO 239529)

For `0 < x_i < 1` and `a + b + 2 = n`, let
`Q(y) = [z^a t^b] ∏_i (y_i + x_i z + (1 - x_i) t)` (`Qc x a b`).

* `stable_dd` : if `p` is homogeneous of positive degree with real coefficients and has no zero
  on the open upper half-plane `ℍⁿ`, and `v > 0`, then `D_v p = ∑ v_i ∂_i p` has no zero on `ℍⁿ`
  (Gauss–Lucas applied to `μ ↦ p(w + μ v)`, `Polynomial.rootSet_derivative_subset_convexHull_rootSet`).
* `Qc_eq` : Taylor identity `a! b! Q = D_x^a D_{1-x}^b (∏ y_i)`.
* `Qc_homog_stable` : `Q` is homogeneous of degree 2 and nonvanishing on `ℍⁿ`.
* `Qc_real_rooted` : for real `y`, `u > 0`, every complex root of `s ↦ Q(y + s u)` is real.
* `nonvanishing` : the same statement in the layout of `TruncatedMixedCoefficient.factor`
  (outer variable `z` weighted by `x_i`, inner `t` by `1 - x_i`), i.e. exactly
  `TruncatedHalfPlane.Nonvanishing` after unfolding `factor`.
-/

open MvPolynomial

namespace TSQ

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem eval_aeval (f : σ → Polynomial S) (p : MvPolynomial σ R) (μ : S) :
    (aeval f p).eval μ = aeval (fun i => (f i).eval μ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem derivative_aeval [Fintype σ] (f : σ → Polynomial S) (p : MvPolynomial σ R) :
    Polynomial.derivative (aeval f p) =
      ∑ i, aeval f (pderiv i p) * Polynomial.derivative (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz, pderiv_X,
      smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp only [Pi.single_apply, apply_ite (aeval f), map_one, map_zero, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : ∑ i, aeval f (pderiv i p) * Polynomial.derivative (f i) * f j =
        ∑ i, f j * aeval f (pderiv i p) * Polynomial.derivative (f i) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [key]
    abel

section Stable
variable [Fintype σ]

/-- Open upper half-plane in every coordinate. -/
def UHP (w : σ → ℂ) : Prop := ∀ i, 0 < (w i).im

/-- Real-coefficient polynomial, nonvanishing on `UHP`. -/
def Stable (p : MvPolynomial σ ℝ) : Prop := ∀ w : σ → ℂ, UHP w → aeval w p ≠ 0

/-- Directional derivative `D_v p = ∑ v_i ∂_i p`. -/
noncomputable def dd (v : σ → ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i, C (v i) * pderiv i p

theorem aeval_smul_of_isHomogeneous {p : MvPolynomial σ ℝ} {m : ℕ} (hp : p.IsHomogeneous m)
    (c : ℂ) (w : σ → ℂ) : aeval (fun i => c * w i) p = c ^ m * aeval w p := by
  classical
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i = m := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring


theorem aeval_pos_ne_zero {p : MvPolynomial σ ℝ} {m : ℕ} (hp : p.IsHomogeneous m)
    (hs : Stable p) {v : σ → ℝ} (hv : ∀ i, 0 < v i) :
    aeval (fun i => (v i : ℂ)) p ≠ 0 := by
  intro h
  apply hs (fun i => Complex.I * v i)
  · intro i; simpa using hv i
  · rw [aeval_smul_of_isHomogeneous hp, h, mul_zero]

theorem stable_dd {p : MvPolynomial σ ℝ} {d : ℕ} (hp : p.IsHomogeneous (d + 1))
    (hs : Stable p) {v : σ → ℝ} (hv : ∀ i, 0 < v i) : Stable (dd v p) := by
  intro w hw hz
  set g : Polynomial ℂ :=
    aeval (fun i => Polynomial.C (w i) + Polynomial.C (v i : ℂ) * Polynomial.X) p with hg
  have hgeval : ∀ μ, g.eval μ = aeval (fun i => w i + v i * μ) p := by
    intro μ; simp [g, eval_aeval]
  have hroot : ∀ μ, g.eval μ = 0 → μ.im < 0 := by
    intro μ h
    by_contra hc
    push Not at hc
    refine hs _ (fun i => ?_) ((hgeval μ).symm.trans h)
    have h1 := hw i
    have h2 := mul_nonneg (hv i).le hc
    simp [Complex.add_im, Complex.mul_im]
    linarith
  have hderiv : g.derivative.eval 0 = aeval w (dd v p) := by
    rw [hg, derivative_aeval]
    simp [dd, eval_aeval, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hdeg : 0 < g.degree := by
    by_contra hc
    push Not at hc
    have hgc := Polynomial.eq_C_of_degree_le_zero hc
    set c := g.coeff 0
    set h : Polynomial ℂ :=
      aeval (fun i => Polynomial.C (v i : ℂ) + Polynomial.C (w i) * Polynomial.X) p with hh
    have hheval : ∀ ν, h.eval ν = aeval (fun i => (v i : ℂ) + w i * ν) p := by
      intro ν; simp [h, eval_aeval]
    have hEq : h = Polynomial.C c * Polynomial.X ^ (d + 1) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := {0}ᶜ)
      · intro ν hν
        have hν : ν ≠ 0 := hν
        simp only [Set.mem_ofPred_eq, hheval, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have : (fun i => (v i : ℂ) + w i * ν) = fun i => ν * (w i + v i * ν⁻¹) := by
          funext i; field_simp; ring
        rw [this, aeval_smul_of_isHomogeneous hp, ← hgeval, hgc]
        simp [mul_comm]
      · exact (Set.finite_singleton 0).infinite_compl
    have h0 := congrArg (Polynomial.eval 0) hEq
    rw [hheval] at h0
    simp at h0
    exact aeval_pos_ne_zero hp hs hv (by simpa using h0)
  have hd0 : g.derivative ≠ 0 := by
    intro h0
    have := Polynomial.derivative_eq_zero.mp h0
    rw [← Polynomial.natDegree_pos_iff_degree_pos] at hdeg
    omega
  have hmem : (0 : ℂ) ∈ g.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]
    exact ⟨hd0, hderiv.trans hz⟩
  have hsub : convexHull ℝ (g.rootSet ℂ) ⊆ {z : ℂ | z.im < 0} := by
    apply convexHull_min
    · intro z hz'
      rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval] at hz'
      exact hroot z hz'.2
    · exact convex_halfSpace_lt Complex.imLm.isLinear 0
  have := hsub (Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg hmem)
  simp at this


theorem isHomogeneous_dd {p : MvPolynomial σ ℝ} {d : ℕ} (hp : p.IsHomogeneous (d + 1))
    (v : σ → ℝ) : (dd v p).IsHomogeneous d := by
  unfold dd
  apply IsHomogeneous.sum
  intro i _
  simpa using (hp.pderiv (i := i)).C_mul (v i)

theorem iter_dd {v : σ → ℝ} (hv : ∀ i, 0 < v i) (m j : ℕ) :
    ∀ p : MvPolynomial σ ℝ, p.IsHomogeneous (m + j) → Stable p →
      ((dd v)^[j] p).IsHomogeneous m ∧ Stable ((dd v)^[j] p) := by
  induction j with
  | zero => intro p hp hs; exact ⟨hp, hs⟩
  | succ j ih =>
    intro p hp hs
    rw [Function.iterate_succ_apply]
    have hp' : p.IsHomogeneous ((m + j) + 1) := by simpa [add_assoc] using hp
    exact ih _ (isHomogeneous_dd hp' v) (stable_dd hp' hs hv)

/-- `π = ∏ X_i`. -/
noncomputable def prodX : MvPolynomial σ ℝ := ∏ i, X i

theorem isHomogeneous_prodX : (prodX : MvPolynomial σ ℝ).IsHomogeneous (Fintype.card σ) := by
  have := IsHomogeneous.prod (Finset.univ : Finset σ) (fun i => (X i : MvPolynomial σ ℝ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℝ i)
  simpa [prodX] using this

theorem stable_prodX : Stable (prodX : MvPolynomial σ ℝ) := by
  intro w hw
  simp only [prodX, map_prod, aeval_X]
  rw [Finset.prod_ne_zero_iff]
  intro i _ h
  have := hw i
  rw [h] at this
  simp at this


/-- Taylor shift `q ↦ q(X + t v)` as a polynomial in `t`. -/
noncomputable def T (v : σ → ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] Polynomial (MvPolynomial σ ℝ) :=
  aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X)

theorem derivative_T (v : σ → ℝ) (q : MvPolynomial σ ℝ) :
    Polynomial.derivative (T v q) = T v (dd v q) := by
  rw [T, derivative_aeval, dd, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, zero_mul, aeval_C,
    Polynomial.algebraMap_apply, algebraMap_eq]
  ring

theorem coeff_zero_T (v : σ → ℝ) (q : MvPolynomial σ ℝ) : (T v q).coeff 0 = q := by
  rw [Polynomial.coeff_zero_eq_eval_zero, T, eval_aeval]
  simp

theorem coeff_T (v : σ → ℝ) (q : MvPolynomial σ ℝ) (j : ℕ) :
    j.factorial • (T v q).coeff j = (dd v)^[j] q := by
  have hit : ∀ q, Polynomial.derivative^[j] (T v q) = T v ((dd v)^[j] q) := by
    induction j with
    | zero => intro q; rfl
    | succ j ih =>
      intro q
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_T, ih]
  have := Polynomial.coeff_iterate_derivative (k := j) (T v q) 0
  rw [hit, coeff_zero_T, zero_add, Nat.descFactorial_self] at this
  exact this.symm


/-- `∏_i (y_i + x_i z + (1 - x_i) t)` in `ℝ[y][z][t]` (outer variable `t`, inner `z`). -/
noncomputable def bigP (x : σ → ℝ) : Polynomial (Polynomial (MvPolynomial σ ℝ)) :=
  ∏ i, (Polynomial.C (Polynomial.C (X i) + Polynomial.C (C (x i)) * Polynomial.X) +
    Polynomial.C (Polynomial.C (C (1 - x i))) * Polynomial.X)

/-- `Q = [z^a t^b] ∏_i (y_i + x_i z + (1 - x_i) t)`, as a polynomial in `y`. -/
noncomputable def Qc (x : σ → ℝ) (a b : ℕ) : MvPolynomial σ ℝ := ((bigP x).coeff b).coeff a

theorem bigP_eq (x : σ → ℝ) :
    bigP x = Polynomial.map (T x).toRingHom (T (fun i => 1 - x i) prodX) := by
  simp [bigP, T, prodX, Polynomial.map_prod, Polynomial.algebraMap_apply]

/-- Taylor identity: `a! b! Q = D_x^a D_{1-x}^b π`. -/
theorem Qc_eq (x : σ → ℝ) (a b : ℕ) :
    a.factorial • b.factorial • Qc x a b = (dd x)^[a] ((dd (fun i => 1 - x i))^[b] prodX) := by
  rw [← coeff_T, ← coeff_T, Qc, bigP_eq, Polynomial.coeff_map, ← Polynomial.coeff_smul,
    ← Polynomial.coeff_smul]
  congr 1
  simp [map_nsmul]


theorem Qc_homog_stable {x : σ → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) {a b m : ℕ}
    (hn : Fintype.card σ = m + a + b) :
    (Qc x a b).IsHomogeneous m ∧ Stable (Qc x a b) := by
  have hv' : ∀ i, 0 < 1 - x i := fun i => by linarith [hx1 i]
  obtain ⟨h1, s1⟩ := iter_dd hv' (m + a) b prodX (by rw [← hn]; exact isHomogeneous_prodX)
    stable_prodX
  obtain ⟨h2, s2⟩ := iter_dd hx0 m a _ h1 s1
  rw [← Qc_eq] at h2 s2
  have hc : ((a.factorial * b.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · intro d hd
    apply h2
    rw [smul_smul, coeff_smul, nsmul_eq_mul]
    exact mul_ne_zero hc hd
  · intro w hw h
    apply s2 w hw
    rw [smul_smul, map_nsmul, h, smul_zero]


/-- Real-rootedness: for real `y` and positive `u`, every complex root of
`s ↦ Q(y + s u)` is real. -/
theorem Qc_real_rooted {x : σ → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) {a b : ℕ}
    (hn : Fintype.card σ = 2 + a + b) (y u : σ → ℝ) (hu : ∀ i, 0 < u i) (s : ℂ)
    (hs : aeval (fun i => (y i : ℂ) + s * u i) (Qc x a b) = 0) : s.im = 0 := by
  obtain ⟨hh, hst⟩ := Qc_homog_stable hx0 hx1 hn
  rcases lt_trichotomy s.im 0 with h | h | h
  · exfalso
    apply hst (fun i => -1 * ((y i : ℂ) + s * u i))
    · intro i
      have := mul_pos (neg_pos.mpr h) (hu i)
      simpa using this
    · rw [aeval_smul_of_isHomogeneous hh, hs, mul_zero]
  · exact h
  · exfalso
    apply hst (fun i => (y i : ℂ) + s * u i) _ hs
    intro i
    simpa using mul_pos h (hu i)

/-- Nonvanishing in the outer-`z`/inner-`t` layout of `TruncatedMixedCoefficient.factor`:
`factor a b r = C (C r + X * C b) + X * C (C a)` with `a = x_i`, `b = 1 - x_i`. -/
theorem nonvanishing {n c d : ℕ} (h : c + d + 2 = n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo 0 1) (r : Fin n → ℂ) (hr : ∀ i, 0 < (r i).im) :
    (((∏ i, (Polynomial.C (Polynomial.C (r i) + Polynomial.X * Polynomial.C (1 - (x i : ℂ))) +
        Polynomial.X * Polynomial.C (Polynomial.C (x i : ℂ)))).coeff c).coeff d) ≠ 0 := by
  set x' : Fin n → ℝ := fun i => 1 - x i
  have hst := (Qc_homog_stable (x := x') (a := d) (b := c) (m := 2)
    (fun i => by simp [x']; exact (hx i).2) (fun i => by simp [x']; exact (hx i).1)
    (by simp; omega)).2 r hr
  let φ : Polynomial (MvPolynomial (Fin n) ℝ) →+* Polynomial ℂ :=
    Polynomial.mapRingHom (aeval r).toRingHom
  have hmap : Polynomial.map φ (bigP x') =
      ∏ i, (Polynomial.C (Polynomial.C (r i) + Polynomial.X * Polynomial.C (1 - (x i : ℂ))) +
        Polynomial.X * Polynomial.C (Polynomial.C (x i : ℂ))) := by
    simp only [bigP, Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [φ, x']
    exact mul_comm _ _
  rw [← hmap, Polynomial.coeff_map]
  simpa [φ, Polynomial.coeff_map, Qc] using hst

end Stable
end TSQ
