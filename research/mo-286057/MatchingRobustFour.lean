import MatchingZeroResidue
import MatchingFourCycleMoments

/-!
# The zero residue at strength 100 with relative moment error `ε = 1/256`

Real finite laws. Write `C_j` for the number of components of red width `j`,
`Z = C₁ + C₂ + C₃ + C₄`, `μ = 25/24`, `R_t = momentRatio m t`, `d = 51` (`r = 50`).

Input (`RobustPairMoments ε`): the first moments `E C_i` and the second falling moments
`E C_i^{(2)}`, `E C_i C_j` (`i ≠ j`), `1 ≤ i, j ≤ 4`, lie within the factors `1 ± ε` of
the exact values `R_i/(2i)`, `R_{2i}/(4i²)`, `R_{i+j}/(4ij)`.

Output:
* `E Z ≥ (1-ε) μ` and `E Z² ≤ (1+ε)(μ+μ²) m/(m-8)` (`fourCount_robust_bounds`);
* with `ε = 1/256`, `m ≥ 2600`, `E S₅₀ ≤ (257/256)·51/2` and the pointwise event support
  `51 · 1[Z>0] ≤ S₅₀`, a contradiction (`robust_scalar_contradiction`), via weighted
  Cauchy–Schwarz `(E Z)² ≤ E Z² · P(Z>0)`;
* the support inequality on the zero residue `51 ∣ m` for every capped outcome, and
  the bridge to the actual permutation law with `widthCount` (`not_realBoundedLaw_robust`).
-/

open scoped BigOperators Classical
open Finset

namespace MatchingRobustFour

open MatchingConfigurationLaw (Matching)
open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingCapLower (shortMass momentRatio momentRatio_lt_telescope)
open MatchingZeroResidue (lowCount)
open MatchingSharpLower (widthCount)

/-! ## Weighted Cauchy–Schwarz over an event, over `ℝ` -/

theorem weighted_cauchy_pos {A : Type*} [Fintype A] (p f : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, p a * f a) ^ 2 ≤
      (∑ a, p a * f a ^ 2) * ∑ a, p a * (if 0 < f a then 1 else 0) := by
  set E1 := ∑ a, p a * f a
  set E2 := ∑ a, p a * f a ^ 2
  set P := ∑ a, p a * (if 0 < f a then (1 : ℝ) else 0)
  have hP : 0 ≤ P := sum_nonneg fun a _ => mul_nonneg (hp a) (by split_ifs <;> norm_num)
  rcases hP.lt_or_eq with hP | hP
  · have hind (a : A) : f a * (if 0 < f a then (1 : ℝ) else 0) = f a := by
      split_ifs with h
      · ring
      · have : f a = 0 := le_antisymm (not_lt.mp h) (hf a)
        simp [this]
    have hsq (a : A) : (if 0 < f a then (1 : ℝ) else 0) ^ 2 = if 0 < f a then 1 else 0 := by
      split_ifs <;> norm_num
    have hexp : ∑ a, p a * (P * f a - E1 * (if 0 < f a then 1 else 0)) ^ 2 =
        P ^ 2 * E2 - 2 * P * E1 * E1 + E1 ^ 2 * P := by
      have (a : A) : p a * (P * f a - E1 * (if 0 < f a then 1 else 0)) ^ 2 =
          P ^ 2 * (p a * f a ^ 2) - 2 * P * E1 * (p a * (f a * (if 0 < f a then 1 else 0)))
            + E1 ^ 2 * (p a * (if 0 < f a then 1 else 0) ^ 2) := by ring
      simp_rw [this, hind, hsq]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have hnn : 0 ≤ ∑ a, p a * (P * f a - E1 * (if 0 < f a then 1 else 0)) ^ 2 :=
      sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _)
    rw [hexp] at hnn
    nlinarith
  · have hzero (a : A) : p a * f a = 0 := by
      have hterm : p a * (if 0 < f a then (1 : ℝ) else 0) = 0 :=
        (sum_eq_zero_iff_of_nonneg (s := univ)
          (fun a _ => mul_nonneg (hp a) (by split_ifs <;> norm_num :
            (0 : ℝ) ≤ if 0 < f a then 1 else 0))).mp hP.symm a (mem_univ a)
      by_cases h : 0 < f a
      · simp [h] at hterm; simp [hterm]
      · simp [le_antisymm (not_lt.mp h) (hf a)]
    have : E1 = 0 := sum_eq_zero fun a _ => hzero a
    rw [this, ← hP]; norm_num

/-! ## The scalar contradiction at `ε = 1/256`, `m ≥ 2600` -/

/-- Abstract scalar form: nonnegative weights `p`, a nonnegative variable `Z`, a variable
`S` with `51 · 1[Z>0] ≤ S` on the support, and the three robust scalar bounds. -/
theorem robust_scalar_contradiction {A : Type*} [Fintype A] (m : ℕ) (hm : 2600 ≤ m)
    (p Z S : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hZ : ∀ a, 0 ≤ Z a)
    (hsupp : ∀ a, 0 < p a → 51 * (if 0 < Z a then (1 : ℝ) else 0) ≤ S a)
    (hZ1 : (255 / 256 : ℝ) * (25 / 24) ≤ ∑ a, p a * Z a)
    (hZ2 : ∑ a, p a * Z a ^ 2 ≤
      (257 / 256 : ℝ) * ((25 / 24) + (25 / 24) ^ 2) * ((m : ℝ) / ((m : ℝ) - 8)))
    (hS : ∑ a, p a * S a ≤ (257 / 256 : ℝ) * 51 / 2) : False := by
  set P := ∑ a, p a * (if 0 < Z a then (1 : ℝ) else 0)
  have hPS : 51 * P ≤ ∑ a, p a * S a := by
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rcases (hp a).lt_or_eq with ha | ha
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hsupp a ha) (hp a)
    · simp [← ha]
  have hP : P ≤ 257 / 512 := by linarith
  have hP0 : 0 ≤ P := sum_nonneg fun a _ => mul_nonneg (hp a) (by split_ifs <;> norm_num)
  have hCS := weighted_cauchy_pos p Z hp hZ
  change (∑ a, p a * Z a) ^ 2 ≤ (∑ a, p a * Z a ^ 2) * P at hCS
  have hE2 : 0 ≤ ∑ a, p a * Z a ^ 2 := sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _)
  have hmq : (2600 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : (m : ℝ) / ((m : ℝ) - 8) ≤ 325 / 324 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hE2' : ∑ a, p a * Z a ^ 2 ≤ (257 / 256 : ℝ) * ((25 / 24) + (25 / 24) ^ 2) * (325 / 324) :=
    hZ2.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  have h1 : ((255 / 256 : ℝ) * (25 / 24)) ^ 2 ≤ (∑ a, p a * Z a) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hZ1 2
  have h2 : (∑ a, p a * Z a ^ 2) * P ≤
      ((257 / 256 : ℝ) * ((25 / 24) + (25 / 24) ^ 2) * (325 / 324)) * (257 / 512) :=
    mul_le_mul hE2' hP hP0 (by norm_num)
  have := h1.trans (hCS.trans h2)
  norm_num at this

/-! ## Robust pair moments and the two scalar bounds -/

/-- The correction ratio as a real number. -/
noncomputable def ratioR (m t : ℕ) : ℝ := (momentRatio m t : ℝ)

theorem one_le_ratioR (m t : ℕ) (ht : t ≤ m) : 1 ≤ ratioR m t := by
  unfold ratioR; exact_mod_cast MatchingFourCycleMoments.one_le_momentRatio m t ht

theorem ratioR_le_eight (m t : ℕ) (ht : 0 < t) (ht8 : t ≤ 8) (hm : 8 < m) :
    ratioR m t ≤ (m : ℝ) / ((m : ℝ) - 8) := by
  have h := MatchingFourCycleMoments.momentRatio_le_eight m t ht ht8 hm
  have hm8 : (8 : ℚ) < m := by exact_mod_cast hm
  unfold ratioR
  have : ((((m : ℚ) / ((m : ℚ) - 8)) : ℚ) : ℝ) = (m : ℝ) / ((m : ℝ) - 8) := by push_cast; ring
  rw [← this]; exact_mod_cast h

/-- First and second falling moments of the widths `1..4`, each within the relative
factors `1 ± ε` of its exact value. `C a j` is the count of width-`j` components. -/
structure RobustPairMoments {A : Type*} [Fintype A] (ε : ℝ) (m : ℕ) (p : A → ℝ)
    (C : A → ℕ → ℕ) : Prop where
  first_lo : ∀ i ∈ Icc 1 4,
    (1 - ε) * (ratioR m i / (2 * i)) ≤ ∑ a, p a * (C a i : ℝ)
  first_hi : ∀ i ∈ Icc 1 4,
    ∑ a, p a * (C a i : ℝ) ≤ (1 + ε) * (ratioR m i / (2 * i))
  diag_lo : ∀ i ∈ Icc 1 4,
    (1 - ε) * (ratioR m (i + i) / (4 * i * i)) ≤
      ∑ a, p a * ((C a i).descFactorial 2 : ℝ)
  diag_hi : ∀ i ∈ Icc 1 4,
    ∑ a, p a * ((C a i).descFactorial 2 : ℝ) ≤
      (1 + ε) * (ratioR m (i + i) / (4 * i * i))
  off_lo : ∀ i ∈ Icc 1 4, ∀ j ∈ Icc 1 4, i ≠ j →
    (1 - ε) * (ratioR m (i + j) / (4 * i * j)) ≤ ∑ a, p a * ((C a i : ℝ) * (C a j : ℝ))
  off_hi : ∀ i ∈ Icc 1 4, ∀ j ∈ Icc 1 4, i ≠ j →
    ∑ a, p a * ((C a i : ℝ) * (C a j : ℝ)) ≤ (1 + ε) * (ratioR m (i + j) / (4 * i * j))

theorem cast_descFactorial_two (n : ℕ) :
    ((n.descFactorial 2 : ℕ) : ℝ) = (n : ℝ) * n - n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.add_sub_cancel, mul_one]
    push_cast
    ring

private theorem m1 : (1 : ℕ) ∈ Icc 1 4 := by decide
private theorem m2 : (2 : ℕ) ∈ Icc 1 4 := by decide
private theorem m3 : (3 : ℕ) ∈ Icc 1 4 := by decide
private theorem m4 : (4 : ℕ) ∈ Icc 1 4 := by decide

theorem mean_lowCount_eq {A : Type*} [Fintype A] (p : A → ℝ) (C : A → ℕ → ℕ) :
    ∑ a, p a * (lowCount (C a) : ℝ) =
      (∑ a, p a * (C a 1 : ℝ)) + (∑ a, p a * (C a 2 : ℝ)) +
        (∑ a, p a * (C a 3 : ℝ)) + (∑ a, p a * (C a 4 : ℝ)) := by
  simp only [lowCount, Nat.cast_add, mul_add, sum_add_distrib]

theorem sq_lowCount_eq {A : Type*} [Fintype A] (p : A → ℝ) (C : A → ℕ → ℕ) :
    ∑ a, p a * (lowCount (C a) : ℝ) ^ 2 =
      ((∑ a, p a * (C a 1 : ℝ)) + (∑ a, p a * (C a 2 : ℝ)) +
        (∑ a, p a * (C a 3 : ℝ)) + (∑ a, p a * (C a 4 : ℝ))) +
      ((∑ a, p a * ((C a 1).descFactorial 2 : ℝ)) + (∑ a, p a * ((C a 2).descFactorial 2 : ℝ)) +
        (∑ a, p a * ((C a 3).descFactorial 2 : ℝ)) +
        (∑ a, p a * ((C a 4).descFactorial 2 : ℝ))) +
      2 * ((∑ a, p a * ((C a 1 : ℝ) * (C a 2 : ℝ))) + (∑ a, p a * ((C a 1 : ℝ) * (C a 3 : ℝ))) +
        (∑ a, p a * ((C a 1 : ℝ) * (C a 4 : ℝ))) + (∑ a, p a * ((C a 2 : ℝ) * (C a 3 : ℝ))) +
        (∑ a, p a * ((C a 2 : ℝ) * (C a 4 : ℝ))) +
        (∑ a, p a * ((C a 3 : ℝ) * (C a 4 : ℝ)))) := by
  simp only [← sum_add_distrib, mul_sum, cast_descFactorial_two]
  refine sum_congr rfl fun a _ => ?_
  simp only [lowCount, Nat.cast_add]
  ring

/-- `E Z ≥ (1-ε) μ` and `E Z² ≤ (1+ε)(μ+μ²) m/(m-8)` from robust pair moments. -/
theorem fourCount_robust_bounds {A : Type*} [Fintype A] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {m : ℕ} (hm : 8 < m) {p : A → ℝ} {C : A → ℕ → ℕ} (h : RobustPairMoments ε m p C) :
    (1 - ε) * (25 / 24) ≤ ∑ a, p a * (lowCount (C a) : ℝ) ∧
      ∑ a, p a * (lowCount (C a) : ℝ) ^ 2 ≤
        (1 + ε) * ((25 / 24) + (25 / 24) ^ 2) * ((m : ℝ) / ((m : ℝ) - 8)) := by
  constructor
  · rw [mean_lowCount_eq]
    have f1 := h.first_lo 1 m1; have f2 := h.first_lo 2 m2
    have f3 := h.first_lo 3 m3; have f4 := h.first_lo 4 m4
    have r1 := one_le_ratioR m 1 (by omega); have r2 := one_le_ratioR m 2 (by omega)
    have r3 := one_le_ratioR m 3 (by omega); have r4 := one_le_ratioR m 4 (by omega)
    push_cast at f1 f2 f3 f4
    have he : 0 ≤ 1 - ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left r1 he, mul_le_mul_of_nonneg_left r2 he,
      mul_le_mul_of_nonneg_left r3 he, mul_le_mul_of_nonneg_left r4 he]
  · rw [sq_lowCount_eq]
    have f1 := h.first_hi 1 m1; have f2 := h.first_hi 2 m2
    have f3 := h.first_hi 3 m3; have f4 := h.first_hi 4 m4
    have d1 := h.diag_hi 1 m1; have d2 := h.diag_hi 2 m2
    have d3 := h.diag_hi 3 m3; have d4 := h.diag_hi 4 m4
    have o12 := h.off_hi 1 m1 2 m2 (by decide); have o13 := h.off_hi 1 m1 3 m3 (by decide)
    have o14 := h.off_hi 1 m1 4 m4 (by decide); have o23 := h.off_hi 2 m2 3 m3 (by decide)
    have o24 := h.off_hi 2 m2 4 m4 (by decide); have o34 := h.off_hi 3 m3 4 m4 (by decide)
    set q := (m : ℝ) / ((m : ℝ) - 8)
    have hb (t : ℕ) (ht : 0 < t) (ht8 : t ≤ 8) : (1 + ε) * ratioR m t ≤ (1 + ε) * q :=
      mul_le_mul_of_nonneg_left (ratioR_le_eight m t ht ht8 hm) (by linarith)
    have b1 := hb 1 (by norm_num) (by norm_num); have b2 := hb 2 (by norm_num) (by norm_num)
    have b3 := hb 3 (by norm_num) (by norm_num); have b4 := hb 4 (by norm_num) (by norm_num)
    have b5 := hb 5 (by norm_num) (by norm_num); have b6 := hb 6 (by norm_num) (by norm_num)
    have b7 := hb 7 (by norm_num) (by norm_num); have b8 := hb 8 (by norm_num) (by norm_num)
    simp only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd] at f1 f2 f3 f4 d1 d2 d3 d4 o12 o13 o14 o23 o24 o34
    linarith

/-! ## Event support on the zero residue -/

/-- On a capped outcome with `51 ∣ m`, `51 · 1[Z>0] ≤ S₅₀`. -/
theorem indicator_le_shortMass_real (m : ℕ) (cycles : ℕ → ℕ) (hrm : 51 ≤ m)
    (hres : m % 51 = 0) (htotal : shortMass m cycles = m)
    (hcap : ∀ j, 51 < j → cycles j = 0) :
    51 * (if 0 < (lowCount cycles : ℝ) then (1 : ℝ) else 0) ≤ (shortMass 50 cycles : ℝ) := by
  split_ifs with h
  · have hpos := MatchingZeroResidue.shortMass_pos_of_lowCount_pos 50 cycles (by norm_num)
      (by exact_mod_cast h)
    have hdvd := MatchingZeroResidue.dvd_shortMass_of_cap 50 m cycles hrm hres htotal hcap
    have : 51 ≤ shortMass 50 cycles := Nat.le_of_dvd hpos hdvd
    rw [mul_one]; exact_mod_cast this
  · rw [mul_zero]; exact Nat.cast_nonneg _

/-! ## The robust contradiction for abstract count data -/

/-- Abstract counts: robust pair moments at `ε = 1/256`, `m ≥ 2600`, `51 ∣ m`, the
global bound on `E S₅₀`, total mass `m` and widths `≤ 51` on the support: impossible. -/
theorem robust_zero_residue_contradiction {A : Type*} [Fintype A] (m : ℕ)
    (hm : 2600 ≤ m) (hres : m % 51 = 0) (p : A → ℝ) (C : A → ℕ → ℕ) (hp : ∀ a, 0 ≤ p a)
    (htotal : ∀ a, 0 < p a → shortMass m (C a) = m)
    (hcap : ∀ a, 0 < p a → ∀ j, 51 < j → C a j = 0)
    (hmom : RobustPairMoments (1 / 256) m p C)
    (hS : ∑ a, p a * (shortMass 50 (C a) : ℝ) ≤ (257 / 256 : ℝ) * 51 / 2) : False := by
  obtain ⟨h1, h2⟩ := fourCount_robust_bounds (by norm_num) (by norm_num) (by omega) hmom
  refine robust_scalar_contradiction m hm p (fun a => (lowCount (C a) : ℝ))
    (fun a => (shortMass 50 (C a) : ℝ)) hp (fun a => by positivity)
    (fun a ha => indicator_le_shortMass_real m (C a) (by omega) hres (htotal a ha)
      (hcap a ha)) ?_ ?_ hS
  · linarith
  · linarith

/-! ## The actual permutation law with real weights -/

/-- `BoundedLaw` with real weights: every charged permutation has reach sets `≤ cap`. -/
def RealBoundedLaw {m : ℕ} (w : Equiv.Perm (Vertices m) → ℝ) (cap : ℕ) : Prop :=
  ∀ g, w g ≠ 0 → ∀ x, Nat.card {y // MatchingCyclePartition.Reach (fixed m).val
    (g • fixed m).val x y} ≤ cap

/-- A rational bounded law is a real bounded law after casting. -/
theorem realBoundedLaw_of_boundedLaw {m cap : ℕ} {w : Equiv.Perm (Vertices m) → ℚ}
    (h : MatchingGraphComponents.BoundedLaw (fixed m) w cap) :
    RealBoundedLaw (fun g => (w g : ℝ)) cap :=
  fun g hg => h g (fun h0 => hg (by simp only [h0, Rat.cast_zero]))

/-- Zero residue, strength `100`, relative error `1/256`, `m ≥ 2600`: no real permutation
law with cap below `104 = 2(r+2)` has robust four-width pair moments together with the
global first-moment bound `E S₅₀ ≤ (257/256) · 51/2`. -/
theorem not_realBoundedLaw_robust {m cap : ℕ} (hm : 2600 ≤ m) (hres : m % 51 = 0)
    (hcap : cap < 104) (w : Equiv.Perm (Vertices m) → ℝ) (hw : ∀ g, 0 ≤ w g)
    (hmom : RobustPairMoments (1 / 256) m w (fun g => widthCount (g • fixed m)))
    (hS : ∑ g, w g * (shortMass 50 (widthCount (g • fixed m)) : ℝ) ≤
      (257 / 256 : ℝ) * 51 / 2) :
    ¬ RealBoundedLaw w cap := by
  intro hlaw
  -- transfer to the rational indicator law to reuse the width-vanishing lemma
  let v : Equiv.Perm (Vertices m) → ℚ := fun g => if w g = 0 then 0 else 1
  have hv : MatchingGraphComponents.BoundedLaw (fixed m) v cap := by
    intro g hg
    have : w g ≠ 0 := by intro h0; exact hg (by simp [v, h0])
    exact hlaw g this
  refine robust_zero_residue_contradiction m hm hres w _ hw
    (fun g _ => MatchingSharpLower.widthCount_mass (g • fixed m)) ?_ hmom hS
  intro g hg j hj
  have hvg : v g ≠ 0 := by simp [v, hg.ne']
  exact MatchingZeroResidue.widthCount_eq_zero_of_boundedLaw (r := 50) (by omega) hv hvg hj

end MatchingRobustFour

#print axioms MatchingRobustFour.robust_scalar_contradiction
#print axioms MatchingRobustFour.fourCount_robust_bounds
#print axioms MatchingRobustFour.robust_zero_residue_contradiction
#print axioms MatchingRobustFour.not_realBoundedLaw_robust
