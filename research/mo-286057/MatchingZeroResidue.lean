import MatchingSharpLower

/-!
# The zero residue class: a second-moment obstruction to a cap of `2(r+1)`

Write `d = r + 1` and suppose `d ∣ m`. If every component has width at most `d`,
then the short mass `S_r = ∑_{j ≤ r} j C_j` is a multiple of `d`. Put
`Z = C_1 + C_2 + C_3 + C_4`; whenever `Z > 0`, `S_r` is a positive multiple of `d`,
hence `d · 1[Z > 0] ≤ S_r`. Weighted Cauchy–Schwarz over the event `0 < Z` gives
`(E Z)^2 ≤ E Z^2 · P(Z > 0)`. With `E Z ≥ 25/24` and
`E Z^2 ≤ (25/24 + (25/24)^2) · m/(m-8)` this forces `P(Z > 0) > 1/2` once `m > 400`,
contradicting `d · P(Z > 0) ≤ E S_r < d/2`.

The second-moment bound is a hypothesis here; the first moments (hence `E Z ≥ 25/24`
and `E S_r < d/2`) are derived from `PermutationFirstMoments`.
-/

open scoped BigOperators Classical
open Finset

namespace MatchingZeroResidue

open MatchingConfigurationLaw (Matching)
open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingCapLower (shortMass momentRatio)
open MatchingGraphComponents (unionGraph BoundedLaw)
open MatchingSharpLower (widthCount PermutationFirstMoments)

/-! ## Weighted Cauchy–Schwarz over an event -/

/-- `(∑ p f)^2 ≤ (∑ p f^2) · (∑_{0 < f} p)` for nonnegative weights and values. -/
theorem weighted_cauchy_pos {A : Type*} [Fintype A] (p f : A → ℚ)
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, p a * f a) ^ 2 ≤
      (∑ a, p a * f a ^ 2) * ∑ a, p a * (if 0 < f a then 1 else 0) := by
  set E1 := ∑ a, p a * f a
  set E2 := ∑ a, p a * f a ^ 2
  set P := ∑ a, p a * (if 0 < f a then (1 : ℚ) else 0)
  have hP : 0 ≤ P := sum_nonneg fun a _ => mul_nonneg (hp a) (by split_ifs <;> norm_num)
  rcases hP.lt_or_eq with hP | hP
  · -- expand `∑ p (P f - E1 · 1)^2 ≥ 0`
    have hind (a : A) : f a * (if 0 < f a then (1 : ℚ) else 0) = f a := by
      split_ifs with h
      · ring
      · have : f a = 0 := le_antisymm (not_lt.mp h) (hf a)
        simp [this]
    have hsq (a : A) : (if 0 < f a then (1 : ℚ) else 0) ^ 2 = if 0 < f a then 1 else 0 := by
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
      have hterm : p a * (if 0 < f a then (1 : ℚ) else 0) = 0 := by
        have := (sum_eq_zero_iff_of_nonneg (s := univ)
          (fun a _ => mul_nonneg (hp a) (by split_ifs <;> norm_num :
            (0 : ℚ) ≤ if 0 < f a then 1 else 0))).mp hP.symm a (mem_univ a)
        exact this
      by_cases h : 0 < f a
      · simp [h] at hterm; simp [hterm]
      · simp [le_antisymm (not_lt.mp h) (hf a)]
    have : E1 = 0 := sum_eq_zero fun a _ => hzero a
    rw [this, ← hP]; norm_num

/-! ## Arithmetic and graph support implications -/

/-- Number of components with at most four red edges. -/
def lowCount (cycles : ℕ → ℕ) : ℕ := cycles 1 + cycles 2 + cycles 3 + cycles 4

theorem shortMass_succ (r : ℕ) (cycles : ℕ → ℕ) :
    shortMass (r + 1) cycles = shortMass r cycles + (r + 1) * cycles (r + 1) := by
  have hs : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
    ext j; simp only [mem_insert, mem_Icc]; omega
  rw [shortMass, hs, sum_insert (by simp), add_comm]; rfl

/-- Under a cap `2(r+1)` on a zero residue, the short mass is a multiple of `r+1`. -/
theorem dvd_shortMass_of_cap (r m : ℕ) (cycles : ℕ → ℕ) (hrm : r + 1 ≤ m)
    (hres : m % (r + 1) = 0) (htotal : shortMass m cycles = m)
    (hcap : ∀ j, r + 1 < j → cycles j = 0) :
    r + 1 ∣ shortMass r cycles := by
  have hEq : shortMass (r + 1) cycles = shortMass m cycles := by
    apply sum_subset
    · intro j hj; exact mem_Icc.mpr ((mem_Icc.mp hj).imp_right (fun h => h.trans hrm))
    · intro j hjm hj
      have : r + 1 < j := by
        by_contra h; exact hj (mem_Icc.mpr ⟨(mem_Icc.mp hjm).1, by omega⟩)
      simp [hcap j this]
  rw [htotal, shortMass_succ] at hEq
  have hd : r + 1 ∣ m := Nat.dvd_of_mod_eq_zero hres
  rw [← hEq] at hd
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hd

/-- A positive low count forces a positive short mass when `r ≥ 4`. -/
theorem shortMass_pos_of_lowCount_pos (r : ℕ) (cycles : ℕ → ℕ) (hr : 4 ≤ r)
    (hZ : 0 < lowCount cycles) : 0 < shortMass r cycles := by
  have : ∃ j ∈ Icc 1 r, 0 < cycles j := by
    unfold lowCount at hZ
    by_cases h1 : 0 < cycles 1
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, h1⟩
    by_cases h2 : 0 < cycles 2
    · exact ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩
    by_cases h3 : 0 < cycles 3
    · exact ⟨3, mem_Icc.mpr ⟨by omega, by omega⟩, h3⟩
    exact ⟨4, mem_Icc.mpr ⟨by omega, hr⟩, by omega⟩
  obtain ⟨j, hj, hc⟩ := this
  have hj1 := (mem_Icc.mp hj).1
  have : j * cycles j ≤ shortMass r cycles :=
    single_le_sum (f := fun j => j * cycles j) (fun _ _ => Nat.zero_le _) hj
  have : 0 < j * cycles j := Nat.mul_pos hj1 hc
  omega

/-- Pointwise: `(r+1) · 1[Z > 0] ≤ S_r` for a capped outcome on the zero residue. -/
theorem indicator_le_shortMass (r m : ℕ) (cycles : ℕ → ℕ) (hr : 4 ≤ r) (hrm : r + 1 ≤ m)
    (hres : m % (r + 1) = 0) (htotal : shortMass m cycles = m)
    (hcap : ∀ j, r + 1 < j → cycles j = 0) :
    ((r : ℚ) + 1) * (if 0 < (lowCount cycles : ℚ) then 1 else 0) ≤ shortMass r cycles := by
  split_ifs with h
  · have hpos := shortMass_pos_of_lowCount_pos r cycles hr (by exact_mod_cast h)
    have hdvd := dvd_shortMass_of_cap r m cycles hrm hres htotal hcap
    have : r + 1 ≤ shortMass r cycles := Nat.le_of_dvd hpos hdvd
    rw [mul_one]; exact_mod_cast this
  · simp

/-! ## The abstract contradiction for a finite rational law -/

/-- The scalar mean of `Z`. -/
def meanLow {A : Type*} [Fintype A] (p : A → ℚ) (cycles : A → ℕ → ℕ) : ℚ :=
  ∑ a, p a * (lowCount (cycles a) : ℚ)

/-- The scalar second moment of `Z`. -/
def secondLow {A : Type*} [Fintype A] (p : A → ℚ) (cycles : A → ℕ → ℕ) : ℚ :=
  ∑ a, p a * (lowCount (cycles a) : ℚ) ^ 2

/-- The scalar mean of `S_r`. -/
def meanShort {A : Type*} [Fintype A] (r : ℕ) (p : A → ℚ) (cycles : A → ℕ → ℕ) : ℚ :=
  ∑ a, p a * (shortMass r (cycles a) : ℚ)

/-- The second-moment bound `E Z^2 ≤ (μ + μ^2) m/(m-8)` with `μ = 25/24`. -/
def SecondMomentBound {A : Type*} [Fintype A] (m : ℕ) (p : A → ℚ) (cycles : A → ℕ → ℕ) :
    Prop :=
  secondLow p cycles ≤ ((25 : ℚ) / 24 + (25 / 24) ^ 2) * ((m : ℚ) / ((m : ℚ) - 8))

theorem zero_residue_contradiction {A : Type*} [Fintype A] (r m : ℕ)
    (hr : 4 ≤ r) (hm : 400 < m) (hres : m % (r + 1) = 0)
    (p : A → ℚ) (cycles : A → ℕ → ℕ) (hp : ∀ a, 0 ≤ p a)
    (htotal : ∀ a, 0 < p a → shortMass m (cycles a) = m)
    (hcap : ∀ a, 0 < p a → ∀ j, r + 1 < j → cycles a j = 0)
    (hZ1 : (25 : ℚ) / 24 ≤ meanLow p cycles)
    (hZ2 : SecondMomentBound m p cycles)
    (hS : meanShort r p cycles < ((r : ℚ) + 1) / 2) : False := by
  have hrm : r + 1 ≤ m := by
    have := Nat.dvd_of_mod_eq_zero hres
    exact Nat.le_of_dvd (by omega) this
  set P := ∑ a, p a * (if 0 < (lowCount (cycles a) : ℚ) then (1 : ℚ) else 0)
  -- `(r+1) P ≤ E S_r`
  have hPS : ((r : ℚ) + 1) * P ≤ meanShort r p cycles := by
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rcases (hp a).lt_or_eq with ha | ha
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (indicator_le_shortMass r m (cycles a) hr hrm hres (htotal a ha) (hcap a ha)) (hp a)
    · simp [← ha]
  have hr1 : (0 : ℚ) < r + 1 := by positivity
  have hPhalf : P < 1 / 2 := by
    by_contra h; have h := not_lt.mp h; nlinarith
  have hCS := weighted_cauchy_pos p (fun a => (lowCount (cycles a) : ℚ)) hp
    (fun a => by positivity)
  change meanLow p cycles ^ 2 ≤ secondLow p cycles * P at hCS
  have hP0 : 0 ≤ P := sum_nonneg fun a _ => mul_nonneg (hp a) (by split_ifs <;> norm_num)
  have hmq : (400 : ℚ) < m := by exact_mod_cast hm
  set q := (m : ℚ) / ((m : ℚ) - 8) with hqdef
  have hq : q * ((m : ℚ) - 8) = m := by
    rw [hqdef, div_mul_cancel₀]; linarith
  have hq0 : 0 ≤ q := by rw [hqdef]; apply div_nonneg <;> linarith
  -- (25/24)^2 ≤ E Z^2 · P ≤ (μ + μ²) q P < (μ + μ²) q / 2
  have h1 : ((25 : ℚ) / 24) ^ 2 ≤ meanLow p cycles ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num) hZ1
  have h2 : secondLow p cycles * P ≤ ((25 : ℚ) / 24 + (25 / 24) ^ 2) * q * P := by
    exact mul_le_mul_of_nonneg_right hZ2 hP0
  have h3 : ((25 : ℚ) / 24 + (25 / 24) ^ 2) * q * P ≤
      ((25 : ℚ) / 24 + (25 / 24) ^ 2) * q * (1 / 2) := by
    apply mul_le_mul_of_nonneg_left hPhalf.le; positivity
  -- hence 625/576 ≤ (1225/1152) q, i.e. 50 (m-8) ≤ 49 m, i.e. m ≤ 400
  have hfin : (625 : ℚ) / 576 ≤ 1225 / 1152 * q := by nlinarith
  nlinarith

/-! ## First-moment consequences -/

theorem one_le_momentRatio (m j : ℕ) (hjm : j ≤ m) : 1 ≤ momentRatio m j := by
  induction j with
  | zero => simp [momentRatio]
  | succ j ih =>
    rw [momentRatio, prod_range_succ]
    have hj : (j : ℚ) + 1 ≤ m := by exact_mod_cast hjm
    have hfac : 1 ≤ ((m : ℚ) - j) / ((m : ℚ) - j - 1 / 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have := ih (by omega)
    change 1 ≤ momentRatio m j * _
    nlinarith

theorem meanLow_of_firstMoments {A : Type*} [Fintype A] (r m : ℕ) (hr : 4 ≤ r) (hrm : r ≤ m)
    (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Icc 1 r, (∑ a, p a * (cycles a j : ℚ)) = momentRatio m j / (2 * j)) :
    (25 : ℚ) / 24 ≤ meanLow p cycles := by
  have hsplit : meanLow p cycles = (∑ a, p a * (cycles a 1 : ℚ)) + (∑ a, p a * (cycles a 2 : ℚ))
      + (∑ a, p a * (cycles a 3 : ℚ)) + (∑ a, p a * (cycles a 4 : ℚ)) := by
    simp only [meanLow, lowCount, Nat.cast_add, mul_add, sum_add_distrib]
  rw [hsplit, hmom 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩), hmom 2 (mem_Icc.mpr ⟨by omega, by omega⟩),
    hmom 3 (mem_Icc.mpr ⟨by omega, by omega⟩), hmom 4 (mem_Icc.mpr ⟨by omega, hr⟩)]
  have := one_le_momentRatio m 1 (by omega)
  have := one_le_momentRatio m 2 (by omega)
  have := one_le_momentRatio m 3 (by omega)
  have := one_le_momentRatio m 4 (by omega)
  push_cast
  linarith

theorem meanShort_lt_half_of_firstMoments {A : Type*} [Fintype A] (r m : ℕ) (hr : 0 < r)
    (hm : r * (r + 2) ≤ m) (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Icc 1 r, (∑ a, p a * (cycles a j : ℚ)) = momentRatio m j / (2 * j)) :
    meanShort r p cycles < ((r : ℚ) + 1) / 2 := by
  unfold meanShort
  rw [MatchingCapLower.meanShortMass_eq_sum_momentRatio r m p cycles hmom]
  have hr1 : (0 : ℚ) < r + 1 := by positivity
  have hterm (j : ℕ) (hj : j ∈ Icc 1 r) :
      momentRatio m j / 2 < ((r : ℚ) + 2) / (2 * ((r : ℚ) + 1)) := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
    have hjm : j < m := by nlinarith
    have hpos : 0 < (m : ℚ) - j := sub_pos.mpr (by exact_mod_cast hjm)
    have hjr : (j : ℚ) ≤ r := by exact_mod_cast hhi
    have hmq : (r : ℚ) * (r + 2) ≤ m := by exact_mod_cast hm
    have hbound : (m : ℚ) / ((m : ℚ) - j) ≤ ((r : ℚ) + 2) / ((r : ℚ) + 1) := by
      rw [div_le_div_iff₀ hpos hr1]; nlinarith
    have := (MatchingCapLower.momentRatio_lt_telescope m j hlo hjm).trans_le hbound
    rw [show ((r : ℚ) + 2) / (2 * ((r : ℚ) + 1)) = ((r : ℚ) + 2) / ((r : ℚ) + 1) / 2 by
      field_simp]
    linarith
  calc
    (∑ j ∈ Icc 1 r, momentRatio m j / 2) <
        ∑ _j ∈ Icc 1 r, ((r : ℚ) + 2) / (2 * ((r : ℚ) + 1)) :=
      sum_lt_sum_of_nonempty ⟨1, mem_Icc.mpr ⟨le_rfl, hr⟩⟩ hterm
    _ = (r : ℚ) * (((r : ℚ) + 2) / (2 * ((r : ℚ) + 1))) := by simp
    _ ≤ ((r : ℚ) + 1) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-! ## The actual permutation law -/

/-- A cap below `2(r+2)` kills every width beyond `r+1` on the support. -/
theorem widthCount_eq_zero_of_boundedLaw {m r cap : ℕ} (hcap : cap < 2 * (r + 2))
    {w : Equiv.Perm (Vertices m) → ℚ} (hlaw : BoundedLaw (fixed m) w cap)
    {g : Equiv.Perm (Vertices m)} (hg : w g ≠ 0) {j : ℕ} (hj : r + 1 < j) :
    widthCount (g • fixed m) j = 0 := by
  by_contra h
  obtain ⟨c, hc⟩ := MatchingSharpLower.exists_component_of_count_pos (g • fixed m)
    (Nat.pos_of_ne_zero h)
  have := hlaw.component_le hg c
  omega

/-- Zero residue, with all three scalar inequalities as hypotheses. -/
theorem not_boundedLaw_of_scalar_moments {m r cap : ℕ}
    (hr : 4 ≤ r) (hm : 400 < m) (hres : m % (r + 1) = 0) (hcap : cap < 2 * (r + 2))
    (w : Equiv.Perm (Vertices m) → ℚ) (hw : ∀ g, 0 ≤ w g)
    (hZ1 : (25 : ℚ) / 24 ≤ meanLow w (fun g => widthCount (g • fixed m)))
    (hZ2 : SecondMomentBound m w (fun g => widthCount (g • fixed m)))
    (hS : meanShort r w (fun g => widthCount (g • fixed m)) < ((r : ℚ) + 1) / 2) :
    ¬ BoundedLaw (fixed m) w cap := by
  intro hlaw
  exact zero_residue_contradiction r m hr hm hres w (fun g => widthCount (g • fixed m)) hw
    (fun g _ => MatchingSharpLower.widthCount_mass (g • fixed m))
    (fun g hg j hj => widthCount_eq_zero_of_boundedLaw hcap hlaw hg.ne' hj) hZ1 hZ2 hS

/-- Zero residue at `r ≥ 20`, `m ≥ r(r+2)`: the exact first moments plus the
second-moment bound rule out any cap below `2(r+2)`. -/
theorem not_boundedLaw_of_firstMoments_zero {m r cap : ℕ}
    (hr : 20 ≤ r) (hm : r * (r + 2) ≤ m) (hres : m % (r + 1) = 0) (hcap : cap < 2 * (r + 2))
    (w : Equiv.Perm (Vertices m) → ℚ) (hw : ∀ g, 0 ≤ w g)
    (hmean : PermutationFirstMoments m r w)
    (hZ2 : SecondMomentBound m w (fun g => widthCount (g • fixed m))) :
    ¬ BoundedLaw (fixed m) w cap := by
  have hm400 : 400 < m := by nlinarith
  have hrm : r ≤ m := by nlinarith
  exact not_boundedLaw_of_scalar_moments (by omega) hm400 hres hcap w hw
    (meanLow_of_firstMoments r m (by omega) hrm w _ hmean) hZ2
    (meanShort_lt_half_of_firstMoments r m (by omega) hm w _ hmean)

end MatchingZeroResidue
