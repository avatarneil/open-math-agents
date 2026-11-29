import OMAStatements.S_mo_239529

/-! A proof of convexity of the truncated Bernoulli expectation on the fixed-mean slice. -/

section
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
end

section
namespace TruncatedMixedCoefficient

open Polynomial Finset

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- Integer indices make the three coefficient recurrences uniform at the boundary. -/
private def zcoeff (p : R[X]) (k : ℤ) : R := if 0 ≤ k then p.coeff k.toNat else 0

private lemma zcoeff_nat (p : R[X]) (k : ℕ) : zcoeff p k = p.coeff k := by
  simp [zcoeff]

private lemma zcoeff_zero (k : ℤ) : zcoeff (0 : R[X]) k = 0 := by
  simp [zcoeff]

private lemma zcoeff_one (k : ℤ) : zcoeff (1 : R[X]) k = if k = 0 then 1 else 0 := by
  cases k with
  | ofNat k => simp [zcoeff, coeff_one]
  | negSucc k => simp [zcoeff]

private lemma zcoeff_add (p q : R[X]) (k : ℤ) :
    zcoeff (p + q) k = zcoeff p k + zcoeff q k := by
  by_cases h : 0 ≤ k <;> simp [zcoeff, h]

private lemma zcoeff_C_mul (r : R) (p : R[X]) (k : ℤ) :
    zcoeff (C r * p) k = r * zcoeff p k := by
  by_cases h : 0 ≤ k <;> simp [zcoeff, h]

private lemma zcoeff_X_mul (p : R[X]) (k : ℤ) :
    zcoeff (X * p) k = zcoeff p (k - 1) := by
  cases k with
  | ofNat k =>
    cases k with
    | zero => simp [zcoeff]
    | succ k => simp [zcoeff]; omega
  | negSucc k =>
    simp [zcoeff]

noncomputable def factor (a b r : R) : R[X][X] :=
  C (C r + X * C b) + X * C (C a)

private noncomputable def entry (p : R[X][X]) (i j : ℤ) : R := zcoeff (zcoeff p i) j

private lemma insert_entry (p : R[X][X]) (a b r : R) (i j : ℤ) :
    entry (factor a b r * p) i j = r * entry p i j +
      b * entry p i (j-1) + a * entry p (i-1) j := by
  simp only [entry, factor, add_mul, mul_assoc, zcoeff_add, zcoeff_C_mul,
    zcoeff_X_mul]

/-- Cyclically permuting the three homogeneous variables permutes their exponents. -/
private theorem cyclic (S : Finset ι) (a b r : ι → R) (i j k : ℤ)
    (h : i + j + k = S.card) :
    entry (∏ t ∈ S, factor (a t) (b t) (r t)) i j =
      entry (∏ t ∈ S, factor (r t) (a t) (b t)) k i := by
  induction S using Finset.induction_on generalizing i j k with
  | empty =>
    simp only [prod_empty, card_empty, Nat.cast_zero] at *
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; have hk : k = 0 := by omega
        subst k; rfl
      · have hk : k ≠ 0 := by omega
        simp [entry, zcoeff_one, zcoeff_zero, hj, hk]
    · by_cases hk : k = 0 <;> simp [entry, zcoeff_one, zcoeff_zero, hi, hk]
  | @insert t S ht ih =>
    rw [card_insert_of_notMem ht, Nat.cast_add_one] at h
    simp only [prod_insert ht, insert_entry]
    rw [ih i j (k-1) (by omega), ih i (j-1) k (by omega), ih (i-1) j k (by omega)]
    ring

theorem cycle_coeff (S : Finset ι) (a b r : ι → R) (i j k : ℕ)
    (h : i + j + k = S.card) :
    (((∏ t ∈ S, factor (a t) (b t) (r t))).coeff i).coeff j =
      (((∏ t ∈ S, factor (r t) (a t) (b t))).coeff k).coeff i := by
  have H := cyclic S a b r (i:ℤ) (j:ℤ) (k:ℤ) (by exact_mod_cast h)
  simpa only [entry, zcoeff_nat] using H

end TruncatedMixedCoefficient

namespace TruncatedMixedCoefficient

open Polynomial Finset

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

private theorem twice_second (S : Finset ι) (a b : ι → R) :
    2 * (∏ t ∈ S, (C (a t) + X * C (b t))).coeff 2 =
      ∑ i ∈ S, ∑ j ∈ S.erase i, (b i * b j) * ∏ t ∈ (S.erase i).erase j, a t := by
  let P := ∏ t ∈ S, (C (a t) + X * C (b t))
  have h : P.derivative.derivative.eval 0 = 2 * P.coeff 2 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative]
    norm_num
    ring
  change 2 * P.coeff 2 = _
  rw [← h]
  dsimp only [P]
  simp only [derivative_prod_finset, derivative_add, derivative_C, derivative_mul,
    derivative_X, zero_mul, zero_add, one_mul, derivative_sum, mul_zero, add_zero,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_C, eval_X]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring

/-- The mixed coefficient of the product is half its ordered-pair expression. -/
theorem pair_identity (S : Finset ι) (a b r : ι → R) (c d : ℕ)
    (h : c + d + 2 = S.card) :
    2 * (((∏ t ∈ S, factor (a t) (b t) (r t))).coeff c).coeff d =
      ∑ i ∈ S, ∑ j ∈ S.erase i, r i * r j *
        (∏ t ∈ (S.erase i).erase j, (C (b t) + X * C (a t))).coeff c := by
  rw [cycle_coeff S a b r c d 2 h]
  have H := twice_second S (fun t => C (b t) + X * C (a t)) (fun t => C (r t))
  have H' := congrArg (fun p : R[X] => p.coeff c) H
  simpa only [factor, ← map_mul, finsetSum_coeff, coeff_C_mul, ← C_ofNat, coeff_C_mul] using H'

end TruncatedMixedCoefficient


namespace TruncatedMixedCoefficient

open Polynomial Finset

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- On the top-degree edge every factor contributes a variable, so the affine offsets disappear. -/
theorem edge_coeff (S : Finset ι) (a b r : ι → R) (c d : ℕ)
    (h : c + d = S.card) :
    (((∏ t ∈ S, factor (a t) (b t) (r t))).coeff c).coeff d =
      (∏ t ∈ S, (C (b t) + X * C (a t))).coeff c := by
  rw [cycle_coeff S a b r c d 0 (by omega), coeff_zero_eq_eval_zero]
  simp only [factor, eval_prod, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]

end TruncatedMixedCoefficient
end

section
namespace TruncatedHalfPlane

open Finset Polynomial TruncatedVarianceRows TruncatedMixedCoefficient TruncatedComparison

/-- The analytic nonvanishing statement needed by the coefficient calculation. -/
def Nonvanishing : Prop := ∀ {n c d : ℕ}, c+d+2 = n → ∀ x : Fin n → ℝ,
    (∀ i, x i ∈ Set.Ioo 0 1) → ∀ r : Fin n → ℂ, (∀ i, 0 < (r i).im) →
    (((∏ i, factor (x i : ℂ) (1 - (x i : ℂ)) (r i)).coeff c).coeff d) ≠ 0

private theorem pair_as_form {n c d : ℕ} (h : c+d+2 = n)
    (x r : Fin n → ℂ) :
    2 * (((∏ i, factor (x i) (1-x i) (r i)).coeff c).coeff d) =
      r ⬝ᵥ Matrix.mulVec (A x c) r := by
  rw [pair_identity _ x (fun i => 1-x i) r c d (by simpa using h)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [A, if_true, zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  simp only [if_neg (mem_erase.mp hj).1.symm, F, mul_comm (X : ℂ[X])]
  ring

private theorem A_map {n : ℕ} (x : Fin n → ℝ) (c : ℕ) (i j : Fin n) :
    A (fun k => (x k : ℂ)) c i j = ((A x c i j : ℝ) : ℂ) := by
  by_cases h : i = j
  · simp [A, h]
  simp only [A, if_neg h]
  change _ = Complex.ofRealHom _
  rw [← Polynomial.coeff_map]
  simp [F, Polynomial.map_prod]

private theorem form_cast {n : ℕ} (x v w : Fin n → ℝ) (c : ℕ) :
    (fun k => (v k : ℂ)) ⬝ᵥ Matrix.mulVec (A (fun k => (x k : ℂ)) c) (fun k => (w k : ℂ)) =
      ((v ⬝ᵥ Matrix.mulVec (A x c) w : ℝ) : ℂ) := by
  simp [Matrix.mulVec, dotProduct, A_map]

private theorem A_symm {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (c : ℕ) :
    Matrix.IsSymm (A x c) := by
  ext i j
  by_cases h : i = j
  · subst j; rfl
  change A x c j i = A x c i j
  simp only [A, if_neg h, if_neg (Ne.symm h)]
  rw [show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm]

private theorem expand_form {n : ℕ} (x v u : Fin n → ℝ) (c : ℕ) (z : ℂ) :
    let r := fun i => (v i : ℂ) + z * (u i : ℂ)
    r ⬝ᵥ Matrix.mulVec (A (fun i => (x i : ℂ)) c) r =
      ((v ⬝ᵥ Matrix.mulVec (A x c) v : ℝ) : ℂ) +
      2 * z * ((v ⬝ᵥ Matrix.mulVec (A x c) u : ℝ) : ℂ) +
      z^2 * ((u ⬝ᵥ Matrix.mulVec (A x c) u : ℝ) : ℂ) := by
  let vc := fun i => (v i : ℂ)
  let uc := fun i => (u i : ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ := A (fun i => (x i : ℂ)) c
  change (vc + z • uc) ⬝ᵥ B.mulVec (vc + z • uc) = _
  have hsym : uc ⬝ᵥ B.mulVec vc = vc ⬝ᵥ B.mulVec uc := by
    have h := Matrix.dotProduct_transpose_mulVec B uc vc
    rwa [show B.transpose = B from A_symm _ _] at h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  simp only [vc, uc, B, form_cast]
  ring

private theorem disc_of_no_upper_zero {a b t : ℝ}
    (hn : ∀ z : ℂ, 0 < z.im → (a:ℂ) + 2*z*(b:ℂ) + z^2*(t:ℂ) ≠ 0) :
    b ^ 2 ≥ a * t := by
  by_contra! h
  have ht : t ≠ 0 := by intro e; rw [e, mul_zero] at h; nlinarith [sq_nonneg b]
  let y := Real.sqrt (a*t-b^2) / |t|
  have hy : 0 < y := div_pos (Real.sqrt_pos.2 (by linarith)) (abs_pos.2 ht)
  have hy2 : y^2*t^2 = a*t-b^2 := by
    dsimp [y]
    rw [div_pow, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ ht), Real.sq_sqrt (by linarith)]
  let z : ℂ := ⟨-b/t,y⟩
  apply hn z hy
  apply Complex.ext
  · simp [z, Complex.mul_re, Complex.add_re, Complex.mul_im, pow_two]
    field_simp [ht]
    nlinarith [hy2]
  · simp [z, Complex.mul_re, Complex.add_im, Complex.mul_im, pow_two]
    field_simp [ht]
    ring

theorem discriminant_of_nonvanishing (H : Nonvanishing) : discriminantBound := by
  intro n c hc x v hx _
  let u := variance x
  let B : Matrix (Fin n) (Fin n) ℝ := A x c
  change (v ⬝ᵥ B.mulVec u)^2 ≥ (v ⬝ᵥ B.mulVec v) * (u ⬝ᵥ B.mulVec u)
  apply disc_of_no_upper_zero
  intro z hz he
  let r := fun i => (v i : ℂ) + z*(u i : ℂ)
  have hr (i) : 0 < (r i).im := by
    have hu : 0 < u i := mul_pos (hx i).1 (sub_pos.mpr (hx i).2)
    simpa [r, Complex.add_im, Complex.mul_im] using mul_pos hz hu
  let d := n - c - 2
  have hd : c+d+2 = n := by dsimp [d]; omega
  have hpair := pair_as_form hd (fun i => (x i : ℂ)) r
  have hzero : r ⬝ᵥ Matrix.mulVec (A (fun i => (x i : ℂ)) c) r = 0 :=
    (expand_form x v u c z).trans he
  rw [hzero] at hpair
  exact H hd x hx r hr ((mul_eq_zero.mp hpair).resolve_left (by norm_num))

end TruncatedHalfPlane
end

section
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
end

-- Credit: @avatarneil
theorem OMA.solution : type_of% @OMA.S_mo_239529.main :=
  TruncatedComparison.full_slice_of_discriminant
    (TruncatedHalfPlane.discriminant_of_nonvanishing (fun h x hx r hr =>
      TSQ.nonvanishing h x hx r hr))
