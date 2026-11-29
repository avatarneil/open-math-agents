import Mathlib

namespace TruncatedPayoff

open Polynomial

noncomputable def payoff (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun r => ((min r k : ℕ) : ℝ) • LinearMap.id)

lemma payoff_monomial (k r : ℕ) (a : ℝ) :
    payoff k (monomial r a) = ((min r k : ℕ) : ℝ) * a := by
  simp [payoff, Polynomial.lsum, smul_eq_mul]

/-- The mixed second derivative of the expected capped sum extracts exactly
one coefficient of the success-count polynomial for the remaining trials. -/
theorem second_difference (k : ℕ) (p : ℝ[X]) :
    payoff (k+1) ((X-1)^2 * p) = -p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, coeff_add, neg_add]
  | monomial r a =>
    have split : (X-1)^2 * monomial r a =
        X^2 * monomial r a - X * monomial r a - X * monomial r a + monomial r a := by ring
    rw [split, X_pow_mul_monomial, X_mul_monomial, map_add, map_sub, map_sub,
      payoff_monomial, payoff_monomial, payoff_monomial, coeff_monomial]
    rcases lt_trichotomy r k with h | rfl | h
    · have h2 : r + 2 ≤ k + 1 := by omega
      have h1 : r + 1 ≤ k + 1 := by omega
      have h0 : r ≤ k + 1 := by omega
      simp only [min_eq_left h2, min_eq_left h1, min_eq_left h0, if_neg h.ne, neg_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    · simp only [min_eq_right (show r+1 ≤ r+2 by omega), min_self, min_eq_left (show r ≤ r+1 by omega), if_true, Nat.cast_add, Nat.cast_one]
      ring
    · have h2 : k + 1 ≤ r + 2 := by omega
      have h1 : k + 1 ≤ r + 1 := by omega
      have h0 : k + 1 ≤ r := by omega
      simp only [min_eq_right h2, min_eq_right h1, min_eq_right h0, if_neg h.ne', neg_zero]
      ring


/-- Powers of X record the number of successes. -/
theorem payoff_prod {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    payoff k (∏ i, (C (x i) * X + C (1-x i))) =
      ∑ S : Finset (Fin n), (min S.card k : ℕ) * ∏ i, if i ∈ S then x i else 1-x i := by
  classical
  rw [Fintype.prod_add, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  have pw := Finset.prod_piecewise Finset.univ S x (fun i => 1-x i)
  simp only [Finset.piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff] at pw
  rw [pw, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod]
  rw [mul_right_comm, ← map_mul, C_mul_X_pow_eq_monomial, payoff_monomial]

/-- The fixed-mean restriction turns the real-rootedness inequality into
the required sign of a tangent quadratic form. -/
theorem tangent_nonpos {α : Type*} [Fintype α] (A : Matrix α α ℝ) (u v : α → ℝ)
    (hdisc : (v ⬝ᵥ (A.mulVec u)) ^ 2 ≥ (v ⬝ᵥ (A.mulVec v)) * (u ⬝ᵥ (A.mulVec u)))
    (hpos : 0 < u ⬝ᵥ (A.mulVec u)) (htan : ∑ i, v i = 0)
    (hrow : ∃ b : ℝ, ∀ i, (A.mulVec u) i = b) : v ⬝ᵥ (A.mulVec v) ≤ 0 := by
  obtain ⟨b, hb⟩ := hrow
  have hzero : v ⬝ᵥ (A.mulVec u) = 0 := by
    simp only [dotProduct, hb, ← Finset.sum_mul, htan, zero_mul]
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hdisc
  exact nonpos_of_mul_nonpos_left hdisc hpos

end TruncatedPayoff


namespace TruncatedPolynomialLine

open Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The second formal derivative along an affine path in a finite product has
one summand for each ordered pair of distinct factors. -/
theorem second_derivative (s : Finset ι) (a b : ι → R) (t : R) :
    (((∏ i ∈ s, (C (a i) + C (b i) * X))).derivative.derivative).eval t =
      ∑ i ∈ s, ∑ j ∈ s.erase i, (b i * b j) *
        ∏ l ∈ (s.erase i).erase j, (a l + b l * t) := by
  classical
  simp only [derivative_prod_finset, derivative_add, derivative_C, derivative_mul,
    derivative_X, zero_mul, zero_add, mul_one, derivative_sum, mul_zero, add_zero,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TruncatedPolynomialLine

namespace TruncatedPolynomialLine

open Polynomial

/-- Apply a linear payoff to each coefficient of a polynomial path. -/
noncomputable def project (L : ℝ[X] →ₗ[ℝ] ℝ) : (ℝ[X])[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum fun n => (Polynomial.monomial n).comp L

theorem project_monomial (L : ℝ[X] →ₗ[ℝ] ℝ) (r : ℕ) (a : ℝ[X]) :
    project L (monomial r a) = monomial r (L a) := by
  simp [project, Polynomial.lsum]

theorem project_derivative (L : ℝ[X] →ₗ[ℝ] ℝ) (p : (ℝ[X])[X]) :
    project L p.derivative = (project L p).derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial, project_monomial, project_monomial, derivative_monomial]
    congr 1
    simp only [← nsmul_eq_mul', map_nsmul]

theorem project_eval (L : ℝ[X] →ₗ[ℝ] ℝ) (p : (ℝ[X])[X]) (t : ℝ) :
    (project L p).eval t = L (p.eval (C t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [project_monomial, eval_monomial, eval_monomial, ← map_pow, mul_comm a,
      ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

end TruncatedPolynomialLine


namespace TruncatedPayoff

open Polynomial TruncatedPolynomialLine

/-- A line in the success probabilities gives one scalar polynomial. Its
second derivative at each parameter is the weighted double sum of the
probabilities of exactly k successes after two trials have been omitted. -/
theorem line_curvature {n : ℕ} (k : ℕ) (x v : Fin n → ℝ) :
    ∃ p : ℝ[X],
      (∀ t : ℝ, p.eval t = ∑ S : Finset (Fin n), (min S.card (k+1) : ℕ) *
        ∏ i : Fin n, if i ∈ S then x i + v i*t else 1-(x i + v i*t)) ∧
      ∀ t : ℝ, p.derivative.derivative.eval t =
        -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (v i * v j) *
          ((∏ l ∈ (Finset.univ.erase i).erase j,
            (C (x l + v l*t) * X + C (1-(x l + v l*t)))) : ℝ[X]).coeff k) := by
  classical
  let a : Fin n → ℝ[X] := fun i => C (x i) * X + C (1-x i)
  let b : Fin n → ℝ[X] := fun i => C (v i) * (X-1)
  let path : (ℝ[X])[X] := ∏ i, (C (a i) + C (b i) * X)
  have factor (i : Fin n) (t : ℝ) :
      a i + b i * C t = C (x i+v i*t) * X + C (1-(x i+v i*t)) := by
    simp only [a, b, map_add, map_sub, map_mul, map_one]
    ring
  refine ⟨project (payoff (k+1)) path, ?_, ?_⟩
  · intro t
    rw [project_eval]
    simp only [path, eval_prod, eval_add, eval_mul, eval_C, eval_X, factor, payoff_prod]
  · intro t
    rw [← project_derivative, ← project_derivative, project_eval]
    change payoff (k+1) (((∏ i, (C (a i) + C (b i) * X))).derivative.derivative.eval (C t)) = _
    rw [second_derivative]
    simp only [map_sum, factor, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have B : b i * b j = C (v i * v j) * (X-1)^2 := by
      simp only [b, map_mul]
      ring
    rw [B, mul_assoc, ← smul_eq_C_mul, map_smul, second_difference, smul_eq_mul, mul_neg]

end TruncatedPayoff


namespace TruncatedPositive

open Finset Polynomial

theorem mass_coeff {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo (0:ℝ) 1) (S : Finset ι) (d : ℕ) :
    let P := ∏ i ∈ S, (C (1-x i) + C (x i) * X)
    0 ≤ P.coeff d ∧ (d ≤ S.card → 0 < P.coeff d) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    cases d <;> simp [Polynomial.coeff_one]
  | @insert i S hi ih =>
    have h0 := (hx i).1
    have h1 := sub_pos.mpr (hx i).2
    simp only [prod_insert hi, card_insert_of_notMem hi, add_mul, mul_assoc, coeff_add,
      coeff_C_mul]
    cases d with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, add_zero]
      exact ⟨mul_nonneg h1.le (ih 0).1, fun _ => mul_pos h1 ((ih 0).2 (Nat.zero_le _))⟩
    | succ d =>
      simp only [coeff_X_mul]
      have hleft := mul_nonneg h1.le (ih (d+1)).1
      exact ⟨add_nonneg hleft (mul_nonneg h0.le (ih d).1),
        fun hd => add_pos_of_nonneg_of_pos hleft (mul_pos h0 ((ih d).2 (by omega)))⟩

end TruncatedPositive


namespace TruncatedSlice

open Set

abbrev closedSlice (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Icc 0 1) ∧ ∑ i, x i = m}

abbrev openSlice (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 1) ∧ ∑ i, x i = m}

lemma sum_mix {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) :
    ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

lemma closed_convex (n : ℕ) (m : ℝ) : Convex ℝ (closedSlice n m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => convex_Icc (0:ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  rw [sum_mix, hx.2, hy.2, ← add_mul, hab, one_mul]

lemma open_convex (n : ℕ) (m : ℝ) : Convex ℝ (openSlice n m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => convex_Ioo (0:ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  rw [sum_mix, hx.2, hy.2, ← add_mul, hab, one_mul]

theorem closed_subset_closure {n : ℕ} {m : ℝ} (hm : 0 < m) (hmn : m < n) :
    closedSlice n m ⊆ closure (openSlice n m) := by
  intro x hx
  have hn : 0 < (n : ℝ) := hm.trans hmn
  let c : Fin n → ℝ := fun _ => m/n
  have hc : c ∈ openSlice n m := by
    refine ⟨fun _ => ⟨div_pos hm hn, (div_lt_one hn).2 hmn⟩, ?_⟩
    simp [c, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀, hn.ne']
  have hseg : openSegment ℝ x c ⊆ openSlice n m := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · change 0 < a * x i + b * c i ∧ a * x i + b * c i < 1
      obtain ⟨hx0,hx1⟩ := hx.1 i
      obtain ⟨hc0,hc1⟩ := hc.1 i
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx0) (mul_pos hb hc0)
      · nlinarith [mul_le_mul_of_nonneg_left hx1 ha.le, mul_lt_mul_of_pos_left hc1 hb]
    · rw [sum_mix, hx.2, hc.2, ← add_mul, hab, one_mul]
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x c))

theorem extend_to_closed {n : ℕ} {m : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hm : 0 < m) (hmn : m < n) (hf : Continuous f)
    (h : ConvexOn ℝ (openSlice n m) f) : ConvexOn ℝ (closedSlice n m) f := by
  refine ⟨closed_convex n m, ?_⟩
  intro x hx y hy a b ha hb hab
  let U := openSlice n m
  let good : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {z | f (a • z.1 + b • z.2) ≤ a * f z.1 + b * f z.2}
  have hg : IsClosed good := by
    apply isClosed_le <;> fun_prop
  have hu : U ×ˢ U ⊆ good := fun _ hz => h.2 hz.1 hz.2 ha hb hab
  have hxy : (x,y) ∈ closure (U ×ˢ U) := by
    rw [closure_prod_eq]
    exact ⟨closed_subset_closure hm hmn hx, closed_subset_closure hm hmn hy⟩
  exact (closure_minimal hu hg) hxy

/-- A polynomial certificate along each line suffices for convexity. -/
theorem convex_of_polynomial_lines {n : ℕ} {m : ℝ} (f : (Fin n → ℝ) → ℝ)
    (cert : ∀ x ∈ openSlice n m, ∀ y ∈ openSlice n m, ∃ p : Polynomial ℝ,
      (∀ t : ℝ, p.eval t = f ((1-t) • x + t • y)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ p.derivative.derivative.eval t) :
    ConvexOn ℝ (openSlice n m) f := by
  refine ⟨open_convex n m, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨p, path, pos⟩ := cert x hx y hy
  have h : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => p.eval t) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) p.continuous.continuousOn
      (fun t _ => (p.hasDerivAt t).hasDerivWithinAt)
      (fun t _ => (p.derivative.hasDerivAt t).hasDerivWithinAt)
    simpa only [interior_Icc] using pos
  have j := h.2 (x := (0:ℝ)) (y := 1) (by simp) (by simp) ha hb hab
  have ha' : 1-b=a := by linarith
  simpa [smul_eq_mul, path, ha'] using j

end TruncatedSlice


/-!
# Constant row sums for the truncated variance matrix

Let `F_l(z) = 1 - x_l + x_l z`. For `i ≠ j` put
`A_ij = [z^c] ∏_{l ≠ i, j} F_l` and `A_ii = 0`. With `u_l = x_l (1 - x_l)` and
`∑ x_l = c + 1` (i.e. `k = c + 1`, coefficient `k - 1 = c`), the vector `A u` is constant.

Over any commutative ring; no bounds on `x` and no `n ≥ 2` needed.

* `stein_prod` : `∑_{l∈S} u_l (z-1) ∏_{m∈S∖l} F_m = z P' - (∑_{l∈S} x_l) P`, `P = ∏_{S} F`.
* `stein_coeff` : coefficient version `[z^c](…) = (c - ∑_{S} x) [z^c] P`.
* `row_const` : `(A u)_i = (A u)_j`.
-/

namespace TruncatedVarianceRows

open Polynomial Finset

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F_l = 1 - x_l + x_l z`. -/
noncomputable def F (x : ι → R) (l : ι) : R[X] := C (1 - x l) + C (x l) * X

/-- The truncated matrix `A_ij = [z^c] ∏_{l ≠ i,j} F_l`, zero on the diagonal. -/
noncomputable def A (x : ι → R) (c : ℕ) (i j : ι) : R :=
  if i = j then 0 else (∏ l ∈ (univ.erase i).erase j, F x l).coeff c

omit [Fintype ι] [DecidableEq ι] in
lemma derivative_F (x : ι → R) (l : ι) : derivative (F x l) = C (x l) := by
  simp [F]

omit [Fintype ι] in
/-- Polynomial Stein identity, for any finite product. -/
theorem stein_prod (x : ι → R) (S : Finset ι) :
    ∑ l ∈ S, C (x l * (1 - x l)) * (X - 1) * ∏ m ∈ S.erase l, F x m
      = X * derivative (∏ m ∈ S, F x m) - C (∑ l ∈ S, x l) * ∏ m ∈ S, F x m := by
  rw [derivative_prod_finset, mul_sum, map_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [derivative_F, ← mul_prod_erase S (F x) hl]
  simp only [F, map_mul, map_sub, map_one]
  ring

lemma coeff_X_mul_derivative (p : R[X]) (c : ℕ) :
    (X * derivative p).coeff c = (c : R) * p.coeff c := by
  cases c with
  | zero => simp
  | succ c => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

omit [Fintype ι] in
/-- Coefficient version of the Stein identity, for any finite product. -/
theorem stein_coeff (x : ι → R) (S : Finset ι) (c : ℕ) :
    (∑ l ∈ S, C (x l * (1 - x l)) * (X - 1) * ∏ m ∈ S.erase l, F x m).coeff c
      = ((c : R) - ∑ l ∈ S, x l) * (∏ m ∈ S, F x m).coeff c := by
  rw [stein_prod, coeff_sub, coeff_X_mul_derivative, coeff_C_mul]
  ring

lemma erase_erase_eq_insert {i j l : ι} (hij : i ≠ j)
    (hl : l ∈ (univ.erase i).erase j) :
    (univ.erase i).erase l = insert j (((univ.erase i).erase j).erase l) := by
  simp only [mem_erase, mem_univ, and_true] at hl
  ext m
  simp only [mem_erase, mem_univ, and_true, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩; by_cases hm : m = j
    · exact Or.inl hm
    · exact Or.inr ⟨h1, hm, h2⟩
  · rintro (rfl | ⟨h1, _, h2⟩)
    · exact ⟨fun h => hl.1 h.symm, fun h => hij h.symm⟩
    · exact ⟨h1, h2⟩

/-- Splitting row `i` at column `j`. -/
lemma row_split (x : ι → R) (c : ℕ) (u : ι → R) {i j : ι} (hij : i ≠ j) :
    ∑ l, A x c i l * u l = A x c i j * u j +
      ∑ l ∈ (univ.erase i).erase j,
        (F x j * ∏ m ∈ ((univ.erase i).erase j).erase l, F x m).coeff c * u l := by
  rw [← add_sum_erase univ (fun l => A x c i l * u l) (mem_univ i),
    ← add_sum_erase (univ.erase i) (fun l => A x c i l * u l)
      (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  rw [show A x c i i = 0 from if_pos rfl, zero_mul, zero_add]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hli : i ≠ l := fun h => by subst h; simp at hl
  have hlj : j ∉ ((univ.erase i).erase j).erase l := by simp
  rw [A, if_neg hli, erase_erase_eq_insert hij hl, prod_insert hlj]

/-- Main theorem: `(A u)_i` does not depend on `i`, where `u_l = x_l (1 - x_l)`
and `∑ x = c + 1`. -/
theorem row_const (x : ι → R) (c : ℕ) (hsum : ∑ l, x l = (c : R) + 1) (i j : ι) :
    ∑ l, A x c i l * (x l * (1 - x l)) = ∑ l, A x c j l * (x l * (1 - x l)) := by
  by_cases hij : i = j
  · rw [hij]
  set S := (univ.erase i).erase j with hS
  have hSji : (univ.erase j).erase i = S := erase_right_comm
  have hAji : A x c j i = A x c i j := by
    rw [A, A, if_neg hij, if_neg (Ne.symm hij), hSji]
  rw [row_split x c _ hij, row_split x c _ (Ne.symm hij), hSji, hAji]
  -- the sum of `x` over `S`
  have hxS : ∑ l ∈ S, x l = (c : R) + 1 - x i - x j := by
    rw [← hsum, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
    ring
  -- difference of the inner sums via Stein
  have hdiff :
      (∑ l ∈ S, (F x j * ∏ m ∈ S.erase l, F x m).coeff c * (x l * (1 - x l)))
        - ∑ l ∈ S, (F x i * ∏ m ∈ S.erase l, F x m).coeff c * (x l * (1 - x l))
      = (x j - x i) * (((c : R) - ∑ l ∈ S, x l) * A x c i j) := by
    have hA : A x c i j = (∏ m ∈ S, F x m).coeff c := by rw [A, if_neg hij]
    rw [hA, ← stein_coeff, finsetSum_coeff, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    have : F x j - F x i = C (x j - x i) * (X - 1) := by
      simp only [F, map_sub, map_one]; ring
    rw [← sub_mul, ← coeff_sub, ← sub_mul, this, mul_assoc, coeff_C_mul,
      mul_assoc (C (x l * (1 - x l))), coeff_C_mul]
    ring
  rw [hxS] at hdiff
  linear_combination hdiff

end TruncatedVarianceRows



namespace TruncatedComparison

open TruncatedSlice TruncatedVarianceRows TruncatedPayoff Finset Polynomial Set

theorem offdiag_positive {n c : ℕ} (hn : c+1 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo 0 1) {i j : Fin n} (hij : i ≠ j) : 0 < A x c i j := by
  rw [A, if_neg hij]
  apply (TruncatedPositive.mass_coeff x hx _ c).2
  rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩), card_erase_of_mem (mem_univ i)]
  simp only [card_univ, Fintype.card_fin]
  omega

theorem curvature_form {n c : ℕ} (x v : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.mulVec (A x c) v) =
      ∑ i, ∑ j ∈ univ.erase i, (v i * v j) *
        ((∏ l ∈ (univ.erase i).erase j, (C (x l) * X + C (1-x l))) : ℝ[X]).coeff c := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [A, if_true, zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have hfactor (l : Fin n) : F x l = C (x l) * X + C (1-x l) := add_comm _ _
  simp only [if_neg hij, hfactor]
  ring

abbrev variance {n : ℕ} (x : Fin n → ℝ) := fun i => x i * (1-x i)

/-- The discriminant bound needed from the real-rooted quadratic. -/
def discriminantBound : Prop := ∀ (n c : ℕ), c+1 < n → ∀ (x v : Fin n → ℝ),
  (∀ i, x i ∈ Set.Ioo 0 1) → ∑ i, x i = (c : ℝ)+1 →
  let B : Matrix _ _ ℝ := A x c
  let u := variance x
  (v ⬝ᵥ B.mulVec u)^2 ≥ (v ⬝ᵥ B.mulVec v) * (u ⬝ᵥ B.mulVec u)

theorem tangent_of_discriminant (D : discriminantBound) {n c : ℕ} (hn : c+1 < n)
    (x v : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ioo 0 1) (hs : ∑ i, x i = (c : ℝ)+1)
    (hv : ∑ i, v i = 0) : v ⬝ᵥ (Matrix.mulVec (A x c) v) ≤ 0 := by
  let B : Matrix _ _ ℝ := A x c
  let u := variance x
  have hu (i) : 0 < u i := mul_pos (hx i).1 (sub_pos.mpr (hx i).2)
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hBu (i) : 0 < B.mulVec u i := by
    obtain ⟨j,hji⟩ := exists_ne i
    change 0 < ∑ j, A x c i j * u j
    apply Finset.sum_pos'
    · intro l _
      by_cases h : i = l
      · simp [A, h]
      · exact mul_nonneg (offdiag_positive hn x hx h).le (hu l).le
    · exact ⟨j,mem_univ _,mul_pos (offdiag_positive hn x hx hji.symm) (hu j)⟩
  have hpos : 0 < u ⬝ᵥ B.mulVec u := Finset.sum_pos (fun i _ => mul_pos (hu i) (hBu i)) univ_nonempty
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  exact tangent_nonpos B u v (D n c hn x v hx hs) hpos hv ⟨_,fun j => row_const x c hs j i⟩

noncomputable def expected {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (min S.card k : ℕ) *
    ∏ i : Fin n, if i ∈ S then x i else 1 - x i

theorem continuous_expected {n : ℕ} (k : ℕ) : Continuous (expected (n:=n) k) := by
  unfold expected
  apply continuous_finsetSum
  intro S _
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false] <;> fun_prop

theorem full_slice_of_discriminant (D : discriminantBound) (n k : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    ConvexOn ℝ (closedSlice n k) (expected k) := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · subst k
    have onevec (x : Fin n → ℝ) (hx : x ∈ closedSlice n n) : x = fun _ => 1 := by
      funext i
      exact (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin n))) => (hx.1 j).2)).1
        (by simpa using hx.2) i (mem_univ _)
    refine ⟨closed_convex _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [show y=x from (onevec y hy).trans (onevec x hx).symm, ← add_smul, hab, one_smul,
      ← add_smul, hab, one_smul]
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    apply extend_to_closed (by exact_mod_cast hk) (by exact_mod_cast hlt) (continuous_expected _)
    apply convex_of_polynomial_lines
    intro x hx y hy
    let v := fun i => y i-x i
    have hv : ∑ i, v i = 0 := by simp only [v, sum_sub_distrib, hx.2, hy.2, sub_self]
    have mix (t : ℝ) : (fun i => x i + v i * t) = (1-t) • x + t • y := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]; ring
    obtain ⟨p, he, hd⟩ := line_curvature c x v
    refine ⟨p, fun t => ?_, fun t ht => ?_⟩
    · rw [← mix]
      exact he t
    · have hm := (open_convex n ((c+1 : ℕ) : ℝ)) hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← mix] at hm
      let z := fun i => x i + v i * t
      have hz : ∑ i, z i = (c : ℝ)+1 := by simpa [z] using hm.2
      rw [hd, neg_nonneg]
      exact (curvature_form (c:=c) z v).ge.trans (tangent_of_discriminant D hlt z v hm.1 hz hv)

end TruncatedComparison
