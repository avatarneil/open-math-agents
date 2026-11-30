import MatchingApproximateCopies
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Independent relative permutations multiply the relative cylinder errors. -/

namespace HelfgottRelativeCylinder

open scoped BigOperators Classical
open MatchingConfigurationLaw (Marked marked_card)
open MatchingApproximateCopies (RelativeAt RelativeUpTo tupleMass)
open MatchingExactEmbeddings (uniformWeight uniformWeight_exact)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pushforward of the product of the two weights under `(p,q) ↦ q⁻¹ * p`. -/
noncomputable def relativeWeight (w₁ w₂ : Equiv.Perm V → ℚ) (g : Equiv.Perm V) : ℚ :=
  ∑ p : Equiv.Perm V, ∑ q : Equiv.Perm V, if q⁻¹ * p = g then w₁ p * w₂ q else 0

theorem relativeWeight_expectation (w₁ w₂ : Equiv.Perm V → ℚ) (f : Equiv.Perm V → ℚ) :
    (∑ g, relativeWeight w₁ w₂ g * f g) =
      ∑ p : Equiv.Perm V, ∑ q : Equiv.Perm V, w₁ p * w₂ q * f (q⁻¹ * p) := by
  simp only [relativeWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp [ite_mul]

theorem relativeWeight_nonneg {w₁ w₂ : Equiv.Perm V → ℚ}
    (h₁ : ∀ p, 0 ≤ w₁ p) (h₂ : ∀ q, 0 ≤ w₂ q) (g : Equiv.Perm V) :
    0 ≤ relativeWeight w₁ w₂ g := by
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    ite_nonneg (mul_nonneg (h₁ p) (h₂ q)) le_rfl

theorem relativeWeight_total {w₁ w₂ : Equiv.Perm V → ℚ}
    (h₁ : ∑ p, w₁ p = 1) (h₂ : ∑ q, w₂ q = 1) :
    ∑ g, relativeWeight w₁ w₂ g = 1 := by
  simpa only [mul_one, ← Finset.mul_sum, h₂, h₁] using
    relativeWeight_expectation w₁ w₂ (fun _ => 1)

theorem tupleMass_total {t : ℕ} {w : Equiv.Perm V → ℚ}
    (hw : ∑ p, w p = 1) (x : Marked V t) : ∑ z, tupleMass w x z = 1 := by
  simp only [tupleMass]
  rw [Finset.sum_comm]
  simpa using hw

/-- The relative permutation carries `x` to `y` precisely when their independent images agree. -/
theorem tupleMass_relativeWeight {t : ℕ} (w₁ w₂ : Equiv.Perm V → ℚ)
    (x y : Marked V t) :
    tupleMass (relativeWeight w₁ w₂) x y = ∑ z, tupleMass w₁ x z * tupleMass w₂ y z := by
  have image_eq (p q : Equiv.Perm V) : (q⁻¹ * p) • x = y ↔ p • x = q • y := by
    rw [mul_smul, inv_smul_eq_iff]
  have split (p q : Equiv.Perm V) :
      w₁ p * w₂ q * (if (q⁻¹ * p) • x = y then 1 else 0) =
        ∑ z : Marked V t, (if p • x = z then w₁ p else 0) *
          (if q • y = z then w₂ q else 0) := by
    rw [image_eq]
    simp [ite_mul, eq_comm]
  calc
    _ = ∑ g, relativeWeight w₁ w₂ g * (if g • x = y then 1 else 0) := by
      simp [tupleMass, mul_ite]
    _ = _ := by
      rw [relativeWeight_expectation]
      simp_rw [split]
      have swap (p : Equiv.Perm V) :
          (∑ q : Equiv.Perm V, ∑ z : Marked V t, (if p • x = z then w₁ p else 0) *
            (if q • y = z then w₂ q else 0)) =
          ∑ z : Marked V t, ∑ q : Equiv.Perm V, (if p • x = z then w₁ p else 0) *
            (if q • y = z then w₂ q else 0) := Finset.sum_comm
      simp_rw [swap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp only [tupleMass, ← Finset.mul_sum, ← Finset.sum_mul]

/-- At each ordered tuple width the product law has relative error at most `ε₁ * ε₂`.
The two marginal normalizations cancel both linear error terms. -/
theorem relativeAt_relativeWeight {t : ℕ} {w₁ w₂ : Equiv.Perm V → ℚ} {ε₁ ε₂ : ℚ}
    (h₁ : ∑ p, w₁ p = 1) (h₂ : ∑ q, w₂ q = 1)
    (hw₁ : RelativeAt t ε₁ w₁) (hw₂ : RelativeAt t ε₂ w₂) :
    RelativeAt t (ε₁ * ε₂) (relativeWeight w₁ w₂) := by
  intro x y
  let d : ℚ := (Fintype.card (Marked V t) : ℚ)
  let u : ℚ := 1 / d
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have hdu : d * u = 1 := by simp [u, hd]
  have hconst : (∑ _z : Marked V t, u * u) = u := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change d * (u * u) = u
    rw [← mul_assoc, hdu, one_mul]
  have centered {w : Equiv.Perm V → ℚ} {ε : ℚ} (hw : RelativeAt t ε w)
      (a z : Marked V t) : |tupleMass w a z - u| ≤ ε / d := by
    obtain ⟨hl, hu⟩ := hw a z
    rw [← marked_card (V := V)] at hl hu
    change (1 - ε) / d ≤ tupleMass w a z at hl
    change tupleMass w a z ≤ (1 + ε) / d at hu
    rw [sub_div] at hl
    rw [add_div] at hu
    apply abs_le.mpr
    change _ ≤ tupleMass w a z - 1 / d ∧ tupleMass w a z - 1 / d ≤ _
    constructor <;> linarith
  have hexpand :
      (∑ z, (tupleMass w₁ x z - u) * (tupleMass w₂ y z - u)) =
        tupleMass (relativeWeight w₁ w₂) x y - u := by
    have expand (a b : ℚ) : (a - u) * (b - u) = a * b - a * u - u * b + u * u := by
      ring
    simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← tupleMass_relativeWeight, ← Finset.sum_mul, ← Finset.mul_sum,
      tupleMass_total h₁, tupleMass_total h₂, hconst]
    ring
  have hbound : |tupleMass (relativeWeight w₁ w₂) x y - u| ≤ ε₁ * ε₂ / d := by
    rw [← hexpand]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _z : Marked V t, (ε₁ / d) * (ε₂ / d) :=
        Finset.sum_le_sum fun z _ => by
          rw [abs_mul]
          exact mul_le_mul (centered hw₁ x z) (centered hw₂ y z)
            (abs_nonneg _) ((abs_nonneg _).trans (centered hw₁ x z))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change d * ((ε₁ / d) * (ε₂ / d)) = _
        field_simp [hd]
  rw [← marked_card (V := V)]
  change (1 - ε₁ * ε₂) / d ≤ _ ∧ _ ≤ (1 + ε₁ * ε₂) / d
  rw [sub_div, add_div]
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  change -(ε₁ * ε₂ / d) ≤ tupleMass (relativeWeight w₁ w₂) x y - 1 / d at hl
  change tupleMass (relativeWeight w₁ w₂) x y - 1 / d ≤ ε₁ * ε₂ / d at hu
  constructor <;> linarith

theorem relativeUpTo_relativeWeight {k : ℕ} {w₁ w₂ : Equiv.Perm V → ℚ} {ε₁ ε₂ : ℚ}
    (h₁ : ∑ p, w₁ p = 1) (h₂ : ∑ q, w₂ q = 1)
    (hw₁ : RelativeUpTo k ε₁ w₁) (hw₂ : RelativeUpTo k ε₂ w₂) :
    RelativeUpTo k (ε₁ * ε₂) (relativeWeight w₁ w₂) :=
  fun t ht => relativeAt_relativeWeight h₁ h₂ (hw₁ t ht) (hw₂ t ht)

/-- A nonnegative weighted count of ordered tuple patterns. Different summands
may use different widths. Unit weights on disjoint cylinders count their union. -/
noncomputable def patternCount {ι : Type*} (s : Finset ι) {width : ι → ℕ}
    (x y : (i : ι) → Marked V (width i)) (c : ι → ℚ) (g : Equiv.Perm V) : ℚ :=
  ∑ i ∈ s, if g • x i = y i then c i else 0

theorem patternCount_expectation {ι : Type*} (s : Finset ι) {width : ι → ℕ}
    (x y : (i : ι) → Marked V (width i)) (c : ι → ℚ) (w : Equiv.Perm V → ℚ) :
    (∑ g, w g * patternCount s x y c g) =
      ∑ i ∈ s, c i * tupleMass w (x i) (y i) := by
  simp only [patternCount, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tupleMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : g • x i = y i <;> simp [h, mul_comm]

/-- Expected nonnegative pattern counts inherit the relative cylinder bounds,
with the expectation under a literally uniform permutation as the baseline. -/
theorem patternCount_bounds {ι : Type*} (s : Finset ι) {width : ι → ℕ}
    (x y : (i : ι) → Marked V (width i)) (c : ι → ℚ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {w : Equiv.Perm V → ℚ} {ε : ℚ} (hw : ∀ i ∈ s, RelativeAt (width i) ε w) :
    let u := ∑ g, uniformWeight V g * patternCount s x y c g
    let a := ∑ g, w g * patternCount s x y c g
    (1 - ε) * u ≤ a ∧ a ≤ (1 + ε) * u := by
  dsimp only
  simp only [patternCount_expectation, Finset.mul_sum]
  have hUniform (i : ι) : tupleMass (uniformWeight V) (x i) (y i) =
      1 / ((Fintype.card V).descFactorial (width i) : ℚ) :=
    uniformWeight_exact (width i) (width i) le_rfl (x i) (y i)
  simp_rw [hUniform]
  constructor <;> apply Finset.sum_le_sum <;> intro i hi
  · rw [mul_left_comm, mul_one_div]
    exact mul_le_mul_of_nonneg_left (hw i hi (x i) (y i)).1 (hc i hi)
  · rw [mul_left_comm, mul_one_div]
    exact mul_le_mul_of_nonneg_left (hw i hi (x i) (y i)).2 (hc i hi)

/-- Counted patterns under the two independent draws, compared with one uniform
relative permutation. Each pattern needs tuple control only at its own width. -/
theorem relative_patternCount_bounds {ι : Type*} (s : Finset ι) {width : ι → ℕ}
    (x y : (i : ι) → Marked V (width i)) (c : ι → ℚ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {w₁ w₂ : Equiv.Perm V → ℚ} {ε₁ ε₂ : ℚ}
    (h₁ : ∑ p, w₁ p = 1) (h₂ : ∑ q, w₂ q = 1)
    (hw₁ : ∀ i ∈ s, RelativeAt (width i) ε₁ w₁)
    (hw₂ : ∀ i ∈ s, RelativeAt (width i) ε₂ w₂) :
    let u := ∑ g, uniformWeight V g * patternCount s x y c g
    let a := ∑ p : Equiv.Perm V, ∑ q : Equiv.Perm V,
      w₁ p * w₂ q * patternCount s x y c (q⁻¹ * p)
    (1 - ε₁ * ε₂) * u ≤ a ∧ a ≤ (1 + ε₁ * ε₂) * u := by
  dsimp only
  rw [← relativeWeight_expectation]
  exact patternCount_bounds s x y c hc
    (fun i hi => relativeAt_relativeWeight h₁ h₂ (hw₁ i hi) (hw₂ i hi))

end HelfgottRelativeCylinder
