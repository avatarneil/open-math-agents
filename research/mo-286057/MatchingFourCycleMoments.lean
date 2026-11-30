import MatchingSharpLower

/-!
# First and second moments of the four shortest cycle counts

For an actual permutation law `w`, let `C_j` be the number of overlay
components with `j` red edges and put `Z = C₁ + C₂ + C₃ + C₄`. Exact
falling-factorial moments through profile size `8 ≤ r` give

* `E Z ≥ 25/24`, since every correction ratio is at least `1`;
* `E Z² ≤ (25/24 + (25/24)²) · m/(m-8)`, since `E Z² = Σ λᵢ Rᵢ + Σᵢⱼ λᵢλⱼ R_{i+j}`
  and every ratio `R_t` with `t ≤ 8` is below the telescoping bound `m/(m-t)`.

The premise `PermutationFallingMoments` is the exact factorial-moment formula
for the actual law. It is reduced to the pair statement `PairMoments`, from
which the two scalar bounds are proved.
-/

open scoped BigOperators Classical
open Finset

namespace MatchingFourCycleMoments

open MatchingConfigurationLaw (Matching)
open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingProfileLaw (Profile size intensity ratio size_single)
open MatchingSharpLower (widthCount centralRatio_eq_momentRatio)
open MatchingCapLower (momentRatio momentRatio_lt_telescope)

/-- The number of components of red widths one through four. -/
noncomputable def fourCount {m : ℕ} (B : Matching (Vertices m)) : ℕ :=
  ∑ j ∈ Icc 1 4, widthCount B j

/-- Exact falling-factorial moments of the actual law through profile size `r`. -/
def PermutationFallingMoments (m r : ℕ) (w : Equiv.Perm (Vertices m) → ℚ) : Prop :=
  ∀ a : Profile r, size a ≤ r →
    (∑ g, w g * ∏ j : Fin r,
        ((widthCount (g • fixed m) (j.val + 1)).descFactorial (a j) : ℚ)) =
      (∏ j, intensity j ^ a j) * ratio m (size a)

/-- The first and mixed second moments of the widths one through four. -/
def PairMoments (m : ℕ) (w : Equiv.Perm (Vertices m) → ℚ) : Prop :=
  (∀ i ∈ Icc 1 4,
      (∑ g, w g * (widthCount (g • fixed m) i : ℚ)) = momentRatio m i / (2 * i)) ∧
  (∀ i ∈ Icc 1 4, ∀ j ∈ Icc 1 4,
      (∑ g, w g * ((widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) j : ℚ))) =
        (if i = j then momentRatio m i / (2 * i) else 0) + momentRatio m (i + j) / (4 * i * j))

/-! ## Scalar estimates on the correction ratio -/

theorem one_le_momentRatio (m j : ℕ) (hj : j ≤ m) : 1 ≤ momentRatio m j := by
  induction j with
  | zero => simp [momentRatio]
  | succ j ih =>
    rw [momentRatio, prod_range_succ]
    have hpos : (0 : ℚ) < (m : ℚ) - j - 1 / 2 := by
      have : (j : ℚ) + 1 ≤ m := by exact_mod_cast hj
      linarith
    have hfac : 1 ≤ ((m : ℚ) - j) / ((m : ℚ) - j - 1 / 2) :=
      (one_le_div hpos).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le (ih (by omega)) hfac

theorem momentRatio_le_eight (m t : ℕ) (ht : 0 < t) (ht8 : t ≤ 8) (hm : 8 < m) :
    momentRatio m t ≤ (m : ℚ) / ((m : ℚ) - 8) := by
  have h1 := momentRatio_lt_telescope m t ht (by omega)
  have hm8 : (8 : ℚ) < m := by exact_mod_cast hm
  have ht' : (t : ℚ) ≤ 8 := by exact_mod_cast ht8
  refine h1.le.trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

private theorem icc_four : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide

/-! ## Scalar bounds from the pair moments -/

theorem mean_fourCount_eq {m : ℕ} {w : Equiv.Perm (Vertices m) → ℚ} (h : PairMoments m w) :
    (∑ g, w g * (fourCount (g • fixed m) : ℚ)) =
      ∑ i ∈ Icc 1 4, momentRatio m i / (2 * i) := by
  simp only [fourCount, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => h.1 i hi

theorem sq_mean_fourCount_eq {m : ℕ} {w : Equiv.Perm (Vertices m) → ℚ} (h : PairMoments m w) :
    (∑ g, w g * (fourCount (g • fixed m) : ℚ) ^ 2) =
      ∑ i ∈ Icc 1 4, ∑ j ∈ Icc 1 4,
        ((if i = j then momentRatio m i / (2 * i) else 0) +
          momentRatio m (i + j) / (4 * i * j)) := by
  have hsq (g : Equiv.Perm (Vertices m)) : (fourCount (g • fixed m) : ℚ) ^ 2 =
      ∑ i ∈ Icc 1 4, ∑ j ∈ Icc 1 4,
        (widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) j : ℚ) := by
    rw [fourCount, Nat.cast_sum, sq, sum_mul_sum]
  simp only [hsq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj => h.2 i hi j hj

/-- The four-width mean is at least `25/24`. -/
theorem mean_fourCount_ge {m : ℕ} (hm : 4 ≤ m) {w : Equiv.Perm (Vertices m) → ℚ}
    (h : PairMoments m w) :
    (25 / 24 : ℚ) ≤ ∑ g, w g * (fourCount (g • fixed m) : ℚ) := by
  rw [mean_fourCount_eq h, icc_four]
  have h1 := one_le_momentRatio m 1 (by omega)
  have h2 := one_le_momentRatio m 2 (by omega)
  have h3 := one_le_momentRatio m 3 (by omega)
  have h4 := one_le_momentRatio m 4 (by omega)
  simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceEqDiff]
  push_cast
  linarith

/-- The four-width second moment is at most `(μ + μ²) m / (m - 8)` with `μ = 25/24`. -/
theorem sq_mean_fourCount_le {m : ℕ} (hm : 8 < m) {w : Equiv.Perm (Vertices m) → ℚ}
    (h : PairMoments m w) :
    (∑ g, w g * (fourCount (g • fixed m) : ℚ) ^ 2) ≤
      ((25 / 24 : ℚ) + (25 / 24) ^ 2) * m / ((m : ℚ) - 8) := by
  rw [sq_mean_fourCount_eq h, icc_four, mul_div_assoc]
  have hb (t : ℕ) (ht : 0 < t) (ht8 : t ≤ 8) := momentRatio_le_eight m t ht ht8 hm
  have h1 := hb 1 (by norm_num) (by norm_num)
  have h2 := hb 2 (by norm_num) (by norm_num)
  have h3 := hb 3 (by norm_num) (by norm_num)
  have h4 := hb 4 (by norm_num) (by norm_num)
  have h5 := hb 5 (by norm_num) (by norm_num)
  have h6 := hb 6 (by norm_num) (by norm_num)
  have h7 := hb 7 (by norm_num) (by norm_num)
  have h8 := hb 8 (by norm_num) (by norm_num)
  simp only [mem_insert, mem_singleton, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, or_self,
    not_false_eq_true, sum_insert, sum_singleton, Nat.reduceEqDiff, if_true,
    if_false, Nat.reduceAdd]
  push_cast
  set B : ℚ := (m : ℚ) / ((m : ℚ) - 8)
  linarith

/-! ## From the falling-factorial premise to the pair moments -/

private theorem prod_single_eval {r : ℕ} (i : Fin r) (n : ℕ) (f : Fin r → ℕ → ℚ)
    (hf : ∀ l, f l 0 = 1) :
    (∏ l, f l ((Finsupp.single i n : Profile r) l)) = f i n := by
  rw [prod_eq_single i]
  · simp
  · intro l _ hl
    simp [Ne.symm hl, hf]
  · simp

private theorem prod_pair_eval {r : ℕ} (i j : Fin r) (hij : i ≠ j) (f : Fin r → ℕ → ℚ)
    (hf : ∀ l, f l 0 = 1) :
    (∏ l, f l ((Finsupp.single i 1 + Finsupp.single j 1 : Profile r) l)) = f i 1 * f j 1 := by
  rw [prod_eq_mul i j hij]
  · simp [hij, Ne.symm hij]
  · intro l _ hl
    simp [Ne.symm hl.1, Ne.symm hl.2, hf]
  · simp
  · simp

private theorem cast_descFactorial_two (n : ℕ) :
    ((n.descFactorial 2 : ℕ) : ℚ) = (n : ℚ) * n - n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.add_sub_cancel, mul_one]
    push_cast
    ring

private theorem intensity_eq {r i : ℕ} (fi : Fin r) (hfi : fi.val + 1 = i) :
    intensity fi = 1 / (2 * (i : ℚ)) := by
  rw [intensity, show (fi.val : ℚ) + 1 = i by exact_mod_cast hfi]

private theorem moment_of_profile {m r : ℕ} {w : Equiv.Perm (Vertices m) → ℚ}
    (hw : PermutationFallingMoments m r w) (a : Profile r) (ha : size a ≤ r)
    (X : Equiv.Perm (Vertices m) → ℚ)
    (hX : ∀ g, (∏ j : Fin r,
        ((widthCount (g • fixed m) (j.val + 1)).descFactorial (a j) : ℚ)) = X g)
    (c : ℚ) (hc : (∏ j, intensity j ^ a j) = c) (s : ℕ) (hs : size a = s) (hsm : s ≤ m) :
    (∑ g, w g * X g) = c * momentRatio m s := by
  rw [← centralRatio_eq_momentRatio m s hsm, ← hs, ← hc, ← hw a ha]
  exact sum_congr rfl fun g _ => by rw [hX g]

private theorem exists_index {r i : ℕ} (hr : 8 ≤ r) (hi : i ∈ Icc 1 4) :
    ∃ fi : Fin r, fi.val + 1 = i := by
  obtain ⟨h1, h4⟩ := mem_Icc.mp hi
  exact ⟨⟨i - 1, by omega⟩, by simp only; omega⟩

theorem pair_first {m r : ℕ} (hr : 8 ≤ r) (hrm : r ≤ m) {w : Equiv.Perm (Vertices m) → ℚ}
    (hw : PermutationFallingMoments m r w) {i : ℕ} (hi : i ∈ Icc 1 4) :
    (∑ g, w g * (widthCount (g • fixed m) i : ℚ)) = momentRatio m i / (2 * i) := by
  obtain ⟨fi, hfi⟩ := exists_index hr hi
  obtain ⟨_, h4⟩ := mem_Icc.mp hi
  have h := moment_of_profile hw (Finsupp.single fi 1) (by simp only [size_single]; omega)
    (fun g => (widthCount (g • fixed m) i : ℚ))
    (fun g => by
      rw [prod_single_eval fi 1
        (fun l n => ((widthCount (g • fixed m) (l.val + 1)).descFactorial n : ℚ)) (by simp)]
      simp [hfi])
    (1 / (2 * (i : ℚ)))
    (by rw [prod_single_eval fi 1 (fun l n => intensity l ^ n) (by simp), pow_one,
      intensity_eq fi hfi])
    i (by simp only [size_single, mul_one, hfi]) (by omega)
  rw [h]
  ring

theorem pair_diag {m r : ℕ} (hr : 8 ≤ r) (hrm : r ≤ m) {w : Equiv.Perm (Vertices m) → ℚ}
    (hw : PermutationFallingMoments m r w) {i : ℕ} (hi : i ∈ Icc 1 4) :
    (∑ g, w g * ((widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) i : ℚ))) =
      momentRatio m i / (2 * i) + momentRatio m (i + i) / (4 * i * i) := by
  obtain ⟨fi, hfi⟩ := exists_index hr hi
  obtain ⟨_, h4⟩ := mem_Icc.mp hi
  have h := moment_of_profile hw (Finsupp.single fi 2) (by simp only [size_single]; omega)
    (fun g => (widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) i : ℚ) -
      (widthCount (g • fixed m) i : ℚ))
    (fun g => by
      rw [prod_single_eval fi 2
        (fun l n => ((widthCount (g • fixed m) (l.val + 1)).descFactorial n : ℚ)) (by simp)]
      simp only [hfi, cast_descFactorial_two])
    ((1 / (2 * (i : ℚ))) ^ 2)
    (by rw [prod_single_eval fi 2 (fun l n => intensity l ^ n) (by simp), intensity_eq fi hfi])
    (i + i) (by simp only [size_single, hfi]; ring) (by omega)
  have hsplit : (∑ g, w g * ((widthCount (g • fixed m) i : ℚ) *
      (widthCount (g • fixed m) i : ℚ))) =
      (∑ g, w g * ((widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) i : ℚ) -
        (widthCount (g • fixed m) i : ℚ))) +
      ∑ g, w g * (widthCount (g • fixed m) i : ℚ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ => by ring
  rw [hsplit, h, pair_first hr hrm hw hi]
  ring

theorem pair_off {m r : ℕ} (hr : 8 ≤ r) (hrm : r ≤ m) {w : Equiv.Perm (Vertices m) → ℚ}
    (hw : PermutationFallingMoments m r w) {i j : ℕ} (hi : i ∈ Icc 1 4) (hj : j ∈ Icc 1 4)
    (hij : i ≠ j) :
    (∑ g, w g * ((widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) j : ℚ))) =
      momentRatio m (i + j) / (4 * i * j) := by
  obtain ⟨fi, hfi⟩ := exists_index hr hi
  obtain ⟨fj, hfj⟩ := exists_index hr hj
  obtain ⟨_, hi4⟩ := mem_Icc.mp hi
  obtain ⟨_, hj4⟩ := mem_Icc.mp hj
  have hne : fi ≠ fj := fun h => hij (by rw [← hfi, ← hfj, h])
  have hsize : size (Finsupp.single fi 1 + Finsupp.single fj 1 : Profile r) = i + j := by
    rw [MatchingProfileLaw.size_add, size_single, size_single, hfi, hfj, mul_one, mul_one]
  have h := moment_of_profile hw (Finsupp.single fi 1 + Finsupp.single fj 1) (by omega)
    (fun g => (widthCount (g • fixed m) i : ℚ) * (widthCount (g • fixed m) j : ℚ))
    (fun g => by
      rw [prod_pair_eval fi fj hne
        (fun l n => ((widthCount (g • fixed m) (l.val + 1)).descFactorial n : ℚ)) (by simp)]
      simp [hfi, hfj])
    (1 / (2 * (i : ℚ)) * (1 / (2 * (j : ℚ))))
    (by rw [prod_pair_eval fi fj hne (fun l n => intensity l ^ n) (by simp), pow_one, pow_one,
      intensity_eq fi hfi, intensity_eq fj hfj])
    (i + j) hsize (by omega)
  rw [h]
  ring

/-- The bridge: exact falling-factorial moments through size `r ≥ 8` give the pair moments. -/
theorem pairMoments_of_falling {m r : ℕ} (hr : 8 ≤ r) (hrm : r ≤ m)
    {w : Equiv.Perm (Vertices m) → ℚ} (hw : PermutationFallingMoments m r w) :
    PairMoments m w := by
  refine ⟨fun i hi => pair_first hr hrm hw hi, fun i hi j hj => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact pair_diag hr hrm hw hi
  · rw [if_neg hij, zero_add]
    exact pair_off hr hrm hw hi hj hij

/-! ## Main statement -/

/-- For `r ≥ 8` and `m ≥ r(r+2)`, the exact falling-factorial moments of the actual law
give `E Z ≥ 25/24` and `E Z² ≤ (25/24 + (25/24)²) m/(m-8)` for `Z = C₁ + C₂ + C₃ + C₄`. -/
theorem fourCount_moment_bounds {m r : ℕ} (hr : 8 ≤ r) (hm : r * (r + 2) ≤ m)
    {w : Equiv.Perm (Vertices m) → ℚ} (hw : PermutationFallingMoments m r w) :
    (25 / 24 : ℚ) ≤ (∑ g, w g * (fourCount (g • fixed m) : ℚ)) ∧
      (∑ g, w g * (fourCount (g • fixed m) : ℚ) ^ 2) ≤
        ((25 / 24 : ℚ) + (25 / 24) ^ 2) * m / ((m : ℚ) - 8) := by
  have hrm : r ≤ m := (Nat.le_mul_of_pos_right r (by omega)).trans hm
  have h80 : 8 * 10 ≤ r * (r + 2) := Nat.mul_le_mul hr (by omega)
  have hp := pairMoments_of_falling hr hrm hw
  exact ⟨mean_fourCount_ge (by omega) hp, sq_mean_fourCount_le (by omega) hp⟩

end MatchingFourCycleMoments
