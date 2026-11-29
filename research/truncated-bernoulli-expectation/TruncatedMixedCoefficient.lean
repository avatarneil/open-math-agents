import Mathlib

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
