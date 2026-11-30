import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive moment inversion for alternating cycle profiles

The tail lemma turns a vanishing full convolution with a strictly negative
tail into the strict positivity needed for the truncated probability weights.
The central-binomial specialization proves that convolution from its
coefficient recurrence. The polynomial lemmas extract the finite profile
weights and restore the prescribed binomial moments by substituting `X + 1`
after the construction substitutes `X - 1`. Grouping those finite
coefficient sums by total size to obtain the truncated central convolution
is supplied in the cycle-profile proof in prose.
-/

open scoped BigOperators
open Finset

namespace MatchingMomentInversion

/-- Each strict truncation of a vanishing convolution has positive sum
when all discarded summands have negative sign. -/
theorem positive_truncated_convolution (h b : ℕ → ℚ) (n q : ℕ) (hq : q < n)
    (hpos : ∀ j, 0 < h j) (hbneg : ∀ j, 0 < j → b j < 0)
    (hconv : (∑ j ∈ range (n + 1), b j * h (n - j)) = 0) :
    0 < ∑ j ∈ range (q + 1), b j * h (n - j) := by
  let tail := range (n + 1) \ range (q + 1)
  have hsub : range (q + 1) ⊆ range (n + 1) := range_mono (by omega)
  have hn : n ∈ tail := by simp [tail]; omega
  have htail (j : ℕ) (hj : j ∈ tail) : b j * h (n - j) < 0 := by
    have hjpos : 0 < j := by
      have hj' := (mem_sdiff.mp hj).2
      simp only [mem_range, not_lt] at hj'
      omega
    exact mul_neg_of_neg_of_pos (hbneg j hjpos) (hpos _)
  have hneg : (∑ j ∈ tail, b j * h (n - j)) < ∑ _j ∈ tail, (0 : ℚ) :=
    sum_lt_sum_of_nonempty ⟨n, hn⟩ htail
  have hsplit :
      (∑ j ∈ tail, b j * h (n - j)) + (∑ j ∈ range (q + 1), b j * h (n - j)) = 0 :=
    (sum_sdiff hsub).trans hconv
  simp only [sum_const_zero] at hneg
  linarith

/-- The truncated coefficient formula, with its positive scale and common denominator. -/
theorem positive_inversion_weight (h b : ℕ → ℚ) (n q : ℕ) (scale : ℚ)
    (hq : q < n) (hscale : 0 < scale)
    (hpos : ∀ j, 0 < h j) (hbneg : ∀ j, 0 < j → b j < 0)
    (hconv : (∑ j ∈ range (n + 1), b j * h (n - j)) = 0) :
    0 < scale * (∑ j ∈ range (q + 1), b j * (h (n - j) / h n)) := by
  have hfactor : (∑ j ∈ range (q + 1), b j * (h (n - j) / h n)) =
      (∑ j ∈ range (q + 1), b j * h (n - j)) / h n := by
    simp only [div_eq_mul_inv, sum_mul, mul_assoc]
  rw [hfactor]
  exact mul_pos hscale (div_pos (positive_truncated_convolution h b n q hq hpos hbneg hconv)
    (hpos n))

section CentralBinomial

/-- The coefficients of `(1-X)^{-1/2}`. -/
def centralMoment (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ) / (4 : ℚ)^n

/-- The coefficients of `(1-X)^{1/2}`, obtained by multiplication by `1-X`. -/
def signedMoment : ℕ → ℚ
  | 0 => centralMoment 0
  | n + 1 => centralMoment (n + 1) - centralMoment n

@[simp]
theorem centralMoment_zero : centralMoment 0 = 1 := by simp [centralMoment]

theorem centralMoment_pos (n : ℕ) : 0 < centralMoment n := by
  have h : 0 < (Nat.centralBinom n : ℚ) := by exact_mod_cast Nat.centralBinom_pos n
  exact div_pos h (by positivity)

theorem centralMoment_step (n : ℕ) :
    ((n : ℚ) + 1) * centralMoment (n + 1) = ((n : ℚ) + 1 / 2) * centralMoment n := by
  have hcast : ((n : ℚ) + 1) * ((n + 1).centralBinom : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralMoment
  rw [pow_succ, ← mul_div_assoc, hcast, ← mul_div_assoc]
  field_simp
  ring

theorem signedMoment_neg (j : ℕ) (hj : 0 < j) : signedMoment j < 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  change centralMoment (n + 1) - centralMoment n < 0
  apply sub_neg.mpr
  have hn : 0 < (n : ℚ) + 1 := by positivity
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [centralMoment_step]
  exact mul_lt_mul_of_pos_right (by linarith) (centralMoment_pos n)

private def squareCoeff (n : ℕ) : ℚ :=
  ∑ p ∈ antidiagonal n, centralMoment p.1 * centralMoment p.2

private def weightedCoeff (n : ℕ) : ℚ :=
  ∑ p ∈ antidiagonal n, (p.1 : ℚ) * (centralMoment p.1 * centralMoment p.2)

private theorem twice_weightedCoeff (n : ℕ) :
    2 * weightedCoeff n = (n : ℚ) * squareCoeff n := by
  have hswap : weightedCoeff n =
      ∑ p ∈ antidiagonal n, (p.2 : ℚ) * (centralMoment p.1 * centralMoment p.2) := by
    unfold weightedCoeff
    rw [← Finset.Nat.sum_antidiagonal_swap (f :=
      fun p => (p.1 : ℚ) * (centralMoment p.1 * centralMoment p.2))]
    apply sum_congr rfl
    intro p _
    simp [mul_comm (centralMoment p.2) (centralMoment p.1)]
  calc
    2 * weightedCoeff n =
      weightedCoeff n + ∑ p ∈ antidiagonal n,
          (p.2 : ℚ) * (centralMoment p.1 * centralMoment p.2) := by
      rw [two_mul, ← hswap]
    _ = (n : ℚ) * squareCoeff n := by
      rw [weightedCoeff, squareCoeff, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [← add_mul, ← Nat.cast_add, mem_antidiagonal.mp hp]

private theorem weightedCoeff_step (n : ℕ) :
    weightedCoeff (n + 1) = weightedCoeff n + (1 / 2 : ℚ) * squareCoeff n := by
  rw [weightedCoeff, Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [weightedCoeff, squareCoeff, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, centralMoment_step, mul_assoc, add_mul]

private theorem squareCoeff_eq_one (n : ℕ) : squareCoeff n = 1 := by
  induction n with
  | zero => simp [squareCoeff]
  | succ n ih =>
    have h :
        ((n : ℚ) + 1) * squareCoeff (n + 1) = ((n : ℚ) + 1) * squareCoeff n := by
      calc
        ((n : ℚ) + 1) * squareCoeff (n + 1) = 2 * weightedCoeff (n + 1) := by
          simpa only [Nat.cast_add, Nat.cast_one] using (twice_weightedCoeff (n + 1)).symm
        _ = 2 * weightedCoeff n + squareCoeff n := by rw [weightedCoeff_step]; ring
        _ = ((n : ℚ) + 1) * squareCoeff n := by rw [twice_weightedCoeff]; ring
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_left_cancel₀ hn h).trans ih

theorem centralMoment_convolution (n : ℕ) :
    (∑ j ∈ range (n + 1), centralMoment j * centralMoment (n - j)) = 1 := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => centralMoment i * centralMoment j) n]
  exact squareCoeff_eq_one n

theorem signedMoment_convolution (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range (n + 1), signedMoment j * centralMoment (n - j)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => signedMoment i * centralMoment j) (m + 1)]
  change (∑ p ∈ antidiagonal (m + 1), signedMoment p.1 * centralMoment p.2) = 0
  rw [Finset.Nat.sum_antidiagonal_succ]
  change centralMoment 0 * centralMoment (m + 1) +
    (∑ p ∈ antidiagonal m,
      (centralMoment (p.1 + 1) - centralMoment p.1) * centralMoment p.2) = 0
  simp only [sub_mul, sum_sub_distrib]
  have h : centralMoment 0 * centralMoment (m + 1) +
      (∑ p ∈ antidiagonal m, centralMoment (p.1 + 1) * centralMoment p.2) =
      squareCoeff (m + 1) := (Finset.Nat.sum_antidiagonal_succ (f :=
        fun p => centralMoment p.1 * centralMoment p.2)).symm
  rw [← add_sub_assoc, h, ← squareCoeff, squareCoeff_eq_one, squareCoeff_eq_one, sub_self]

/-- The coefficients in the explicit probability construction have strictly
positive truncated sums for every profile of weight below the full size. -/
theorem positive_central_inversion_weight (n q : ℕ) (scale : ℚ)
    (hq : q < n) (hscale : 0 < scale) :
    0 < scale * (∑ j ∈ range (q + 1),
      signedMoment j * (centralMoment (n - j) / centralMoment n)) :=
  positive_inversion_weight centralMoment signedMoment n q scale hq hscale
    centralMoment_pos signedMoment_neg (signedMoment_convolution n (by omega))

end CentralBinomial

section Polynomial

open MvPolynomial

variable {ι : Type*}

/-- Translate each variable by the same rational constant. -/
noncomputable def shift (c : ℚ) : MvPolynomial ι ℚ →+* MvPolynomial ι ℚ :=
  eval₂Hom C (fun j => X j + C c)

@[simp]
theorem shift_C (c a : ℚ) : shift (ι := ι) c (C a) = C a := by
  simp [shift]

@[simp]
theorem shift_X (c : ℚ) (j : ι) : shift c (X j) = X j + C c := by
  simp [shift]

/-- Translating back undoes the finite inversion. -/
theorem shift_add_one_after_sub_one (P : MvPolynomial ι ℚ) :
    shift 1 (shift (-1) P) = P := by
  have h : (shift (ι := ι) 1).comp (shift (-1)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      simp only [RingHom.comp_apply, shift_X, map_add, shift_C, RingHom.id_apply]
      rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
  exact DFunLike.congr_fun h P

/-- The finite moment array before the substitution `X - 1`. -/
noncomputable def momentArray (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ) :
    MvPolynomial ι ℚ :=
  ∑ a ∈ S, monomial a (moment a)

/-- The generating polynomial whose coefficients are the restored profile weights. -/
noncomputable def inversionPolynomial (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ) :
    MvPolynomial ι ℚ :=
  shift (-1) (momentArray S moment)

/-- Expanding the inversion polynomial about the all-ones point recovers
the original prescribed moments on every retained index. -/
theorem restored_moment (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ)
    (a : ι →₀ ℕ) (ha : a ∈ S) :
    coeff a (shift 1 (inversionPolynomial S moment)) = moment a := by
  classical
  rw [inversionPolynomial, shift_add_one_after_sub_one, momentArray, coeff_sum]
  simp [coeff_monomial, ha, eq_comm]

variable [Fintype ι]

/-- Binomial factors for a multivariate coefficient after translating by `c`. -/
def shiftFactor (c : ℚ) (a p : ι →₀ ℕ) : ℚ :=
  ∏ j, ((p j).choose (a j) : ℚ) * c ^ (p j - a j)

private theorem shiftFactor_eq_zero (c : ℚ) (a p : ι →₀ ℕ) {j : ι} (h : p j < a j) :
    shiftFactor c a p = 0 := by
  classical
  unfold shiftFactor
  apply prod_eq_zero (mem_univ j)
  simp [Nat.choose_eq_zero_of_lt h]

private theorem coeff_shift_monic (c : ℚ) (a p : ι →₀ ℕ) :
    coeff a (shift c (monomial p (1 : ℚ))) = shiftFactor c a p := by
  classical
  let box : Finset (ι → ℕ) := Fintype.piFinset (fun j => range (p j + 1))
  let factor (j : ι) (t : ℕ) : ℚ := ((p j).choose t : ℚ) * c ^ (p j - t)
  have hshift : shift c (monomial p (1 : ℚ)) =
      ∏ j, (X j + C c : MvPolynomial ι ℚ) ^ p j := by
    rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [map_prod, map_pow, shift_X]
  have hbox : (∏ j, (X j + C c : MvPolynomial ι ℚ) ^ p j) =
      ∑ f ∈ box, ∏ j, (X j : MvPolynomial ι ℚ) ^ f j *
        C c ^ (p j - f j) * (((p j).choose (f j) : ℕ) : MvPolynomial ι ℚ) := by
    calc
      _ = ∏ j, ∑ t ∈ range (p j + 1),
          (X j : MvPolynomial ι ℚ) ^ t * C c ^ (p j - t) *
            (((p j).choose t : ℕ) : MvPolynomial ι ℚ) := by
        exact prod_congr rfl (fun j _ => add_pow (X j) (C c) (p j))
      _ = _ := prod_univ_sum _ _
  rw [hshift, hbox, coeff_sum]
  have hterm (f : ι → ℕ) :
      coeff a (∏ j, (X j : MvPolynomial ι ℚ) ^ f j * C c ^ (p j - f j) *
        (((p j).choose (f j) : ℕ) : MvPolynomial ι ℚ)) =
        if f = (a : ι → ℕ) then ∏ j, factor j (a j) else 0 := by
    have hprod : (∏ j, (X j : MvPolynomial ι ℚ) ^ f j * C c ^ (p j - f j) *
        (((p j).choose (f j) : ℕ) : MvPolynomial ι ℚ)) =
      C (∏ j, factor j (f j)) * ∏ j, (X j : MvPolynomial ι ℚ) ^ f j := by
      rw [map_prod, ← prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      simp only [factor, map_mul, map_pow, C_eq_coe_nat]
      ac_rfl
    rw [hprod, coeff_C_mul, coeff_prod_X_pow]
    have heq : a = Finsupp.indicator (univ : Finset ι) (fun j _ => f j) ↔
        f = (a : ι → ℕ) := by
      simp [Finsupp.ext_iff, funext_iff, eq_comm]
    by_cases hf : f = (a : ι → ℕ)
    · rw [if_pos (heq.mpr hf), if_pos hf, mul_one, hf]
    · rw [if_neg (heq.not.mpr hf), if_neg hf, mul_zero]
  simp_rw [hterm]
  by_cases ha : (a : ι → ℕ) ∈ box
  · simp [ha, shiftFactor, factor]
  · have hbig : ∃ j, p j < a j := by
      simpa only [box, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff, not_forall, not_le] using ha
    obtain ⟨j, hj⟩ := hbig
    simp [ha, shiftFactor_eq_zero c a p hj]

theorem coeff_shift_monomial (c t : ℚ) (a p : ι →₀ ℕ) :
    coeff a (shift c (monomial p t)) = t * shiftFactor c a p := by
  rw [show monomial p t = C t * monomial p 1 by simp [monomial_eq], map_mul,
    shift_C, coeff_C_mul, coeff_shift_monic]

/-- A translated coefficient is the finite binomial-moment sum over the profile weights. -/
theorem coeff_shift_eq_sum (c : ℚ) (P : MvPolynomial ι ℚ) (a : ι →₀ ℕ) :
    coeff a (shift c P) =
      ∑ p ∈ P.support, coeff p P * shiftFactor c a p := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, coeff_sum, coeff_shift_monomial]

/-- Coefficient extraction for the explicit profile weights before grouping by total size. -/
theorem inversion_coeff_eq_sum (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ)
    (p : ι →₀ ℕ) :
    coeff p (inversionPolynomial S moment) =
      ∑ a ∈ S, moment a * shiftFactor (-1) p a := by
  simp only [inversionPolynomial, momentArray, map_sum, coeff_sum, coeff_shift_monomial]

/-- A down-closed moment cutoff contains every profile with nonzero weight. -/
theorem support_inversion_subset (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ)
    (hdown : ∀ a ∈ S, ∀ p : ι →₀ ℕ, (∀ j, p j ≤ a j) → p ∈ S) :
    (inversionPolynomial S moment).support ⊆ S := by
  classical
  intro p hp
  by_contra hnot
  apply mem_support_iff.mp hp
  rw [inversion_coeff_eq_sum]
  apply sum_eq_zero
  intro a ha
  have hbig : ∃ j, a j < p j := by
    by_contra! h
    exact hnot (hdown a ha p h)
  obtain ⟨j, hj⟩ := hbig
  rw [shiftFactor_eq_zero (-1) p a hj, mul_zero]

/-- The exact inversion identity for the expected multivariate binomial moments. -/
theorem sum_binomial_moments (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ)
    (a : ι →₀ ℕ) (ha : a ∈ S) :
    (∑ p ∈ (inversionPolynomial S moment).support,
      coeff p (inversionPolynomial S moment) * ∏ j, ((p j).choose (a j) : ℚ)) = moment a := by
  simpa only [shiftFactor, one_pow, mul_one, coeff_shift_eq_sum]
    using restored_moment S moment a ha

/-- The coefficient mass equals the prescribed zeroth moment. -/
theorem sum_profile_weights (S : Finset (ι →₀ ℕ)) (moment : (ι →₀ ℕ) → ℚ)
    (hzero : (0 : ι →₀ ℕ) ∈ S) :
    (∑ p ∈ (inversionPolynomial S moment).support, coeff p (inversionPolynomial S moment)) =
      moment 0 := by
  simpa using sum_binomial_moments S moment 0 hzero

end Polynomial

end MatchingMomentInversion
