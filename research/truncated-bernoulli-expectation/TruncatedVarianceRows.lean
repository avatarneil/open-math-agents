import Mathlib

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

/-! ### Axiom checks -/
#print axioms TruncatedVarianceRows.stein_prod
#print axioms TruncatedVarianceRows.stein_coeff
#print axioms TruncatedVarianceRows.row_const
