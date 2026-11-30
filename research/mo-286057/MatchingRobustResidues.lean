import MatchingResidueObstruction

/-!
# Robust residue obstruction for real laws with approximate first moments

Real-valued version of `MatchingResidueObstruction`: the law is a real
probability vector and the short-cycle expectations are only bounded
*above* by `(1+ε)` times their uniform values `R_j/(2j)`.

* `meanShortMass_le` : `E S_s ≤ (1+ε) ∑_{j≤s} R_j/2`.
* `meanShortMass_lt` : for `m ≥ r(r+2)`, `E S_s < (1+ε) s (r+2)/(2(r+1))`.
* `exists_long_cycle_of_nonzero_residue_robust` : for `c = m % (r+1) > 0` and
  `(1+ε)(2r+1) ≤ 2(r+1)`, some supported outcome has a cycle of half-length `≥ r+2`.
* `meanShortMass_lt_half_succ` : `E S_r < (1+ε)(r+1)/2` (reusable for `c = 0`).
* Graph bridges for actual permutation laws on `Fin m × Bool`, and the
  `r = 50`, `ε = 1/256`, `m ≥ 2600` specializations.
-/

namespace MatchingRobustResidues

open scoped BigOperators Classical
open Finset
open MatchingCapLower (shortMass momentRatio)

/-! ## Abstract finite real probability space -/

theorem meanShortMass_le {A : Type*} [Fintype A] (s m : ℕ) (ε : ℝ)
    (p : A → ℝ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Icc 1 s,
      (∑ a, p a * (cycles a j : ℝ)) ≤ (1 + ε) * ((momentRatio m j : ℝ) / (2 * j))) :
    (∑ a, p a * (shortMass s (cycles a) : ℝ)) ≤
      (1 + ε) * ∑ j ∈ Icc 1 s, (momentRatio m j : ℝ) / 2 := by
  simp only [shortMass, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (mem_Icc.mp hj).1
  have hrw : (∑ a, p a * ((j : ℝ) * (cycles a j : ℝ))) =
      (j : ℝ) * ∑ a, p a * (cycles a j : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  rw [hrw]
  calc (j : ℝ) * ∑ a, p a * (cycles a j : ℝ)
      ≤ (j : ℝ) * ((1 + ε) * ((momentRatio m j : ℝ) / (2 * j))) :=
        mul_le_mul_of_nonneg_left (hmom j hj) hjpos.le
    _ = (1 + ε) * ((momentRatio m j : ℝ) / 2) := by
        field_simp

theorem momentRatio_lt_bound_real {m r j : ℕ} (hr : 0 < r) (hm : r * (r + 2) ≤ m)
    (hj : 0 < j) (hjr : j ≤ r) :
    (momentRatio m j : ℝ) < ((r : ℝ) + 2) / ((r : ℝ) + 1) := by
  have hm₁ : 3 * r ≤ m := by
    have hs := Nat.mul_le_mul_left r (show 3 ≤ r + 2 by omega)
    simpa only [Nat.mul_comm r 3] using hs.trans hm
  have hjm : j < m := by omega
  have hbound : j * (r + 2) ≤ m := (Nat.mul_le_mul_right (r + 2) hjr).trans hm
  have hboundQ : (j : ℚ) * ((r : ℚ) + 2) ≤ (m : ℚ) := by exact_mod_cast hbound
  have hden : 0 < (m : ℚ) - j := sub_pos.mpr (by exact_mod_cast hjm)
  have hden' : 0 < (r : ℚ) + 1 := by positivity
  have hq : momentRatio m j < ((r : ℚ) + 2) / ((r : ℚ) + 1) := by
    apply (MatchingCapLower.momentRatio_lt_telescope m j hj hjm).trans_le
    apply (div_le_div_iff₀ hden hden').2
    nlinarith
  have := (Rat.cast_lt (K := ℝ)).mpr hq
  simpa using this

theorem meanShortMass_lt {A : Type*} [Fintype A] {m r s : ℕ} {ε : ℝ}
    (hε : -1 < ε) (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hs : 0 < s) (hsr : s ≤ r)
    (p : A → ℝ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Icc 1 r,
      (∑ a, p a * (cycles a j : ℝ)) ≤ (1 + ε) * ((momentRatio m j : ℝ) / (2 * j))) :
    (∑ a, p a * (shortMass s (cycles a) : ℝ)) <
      (1 + ε) * ((s : ℝ) * (((r : ℝ) + 2) / (2 * ((r : ℝ) + 1)))) := by
  have hle := meanShortMass_le s m ε p cycles (fun j hj =>
    hmom j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans hsr⟩))
  have hterm (j : ℕ) (hj : j ∈ Icc 1 s) :
      (momentRatio m j : ℝ) / 2 < ((r : ℝ) + 2) / (2 * ((r : ℝ) + 1)) := by
    obtain ⟨hjl, hju⟩ := mem_Icc.1 hj
    rw [mul_comm (2 : ℝ), ← div_div]
    exact div_lt_div_of_pos_right (momentRatio_lt_bound_real hr hm hjl (hju.trans hsr))
      (by norm_num)
  have hsum : (∑ j ∈ Icc 1 s, (momentRatio m j : ℝ) / 2) <
      (s : ℝ) * (((r : ℝ) + 2) / (2 * ((r : ℝ) + 1))) := by
    calc
      _ < ∑ _j ∈ Icc 1 s, (((r : ℝ) + 2) / (2 * ((r : ℝ) + 1))) :=
        sum_lt_sum_of_nonempty ⟨1, mem_Icc.2 ⟨le_rfl, hs⟩⟩ hterm
      _ = _ := by simp [nsmul_eq_mul]
  exact hle.trans_lt (mul_lt_mul_of_pos_left hsum (by linarith))

/-- Reusable zero-residue bound: `E S_r < (1+ε)(r+1)/2`. -/
theorem meanShortMass_lt_half_succ {A : Type*} [Fintype A] {m r : ℕ} {ε : ℝ}
    (hε : -1 < ε) (hr : 0 < r) (hm : r * (r + 2) ≤ m)
    (p : A → ℝ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Icc 1 r,
      (∑ a, p a * (cycles a j : ℝ)) ≤ (1 + ε) * ((momentRatio m j : ℝ) / (2 * j))) :
    (∑ a, p a * (shortMass r (cycles a) : ℝ)) < (1 + ε) * (((r : ℝ) + 1) / 2) := by
  refine (meanShortMass_lt hε hr hm hr le_rfl p cycles hmom).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Robust nonzero-residue obstruction in a finite real probability space. -/
theorem exists_long_cycle_of_nonzero_residue_robust {A : Type*} [Fintype A] (r m : ℕ) (ε : ℝ)
    (hε : -1 < ε) (hεr : (1 + ε) * (2 * (r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1))
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hres : 0 < m % (r + 1))
    (p : A → ℝ) (cycles : A → ℕ → ℕ) (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (htotal : ∀ a, shortMass m (cycles a) = m)
    (hmom : ∀ j ∈ Icc 1 r,
      (∑ a, p a * (cycles a j : ℝ)) ≤ (1 + ε) * ((momentRatio m j : ℝ) / (2 * j))) :
    ∃ a, 0 < p a ∧ ∃ j, r + 1 < j ∧ j ≤ m ∧ 0 < cycles a j := by
  by_contra hn
  set c := m % (r + 1) with hcdef
  have hc : 0 < c := hres
  have hcr : c ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos r))
  have hm₁ : r + 1 ≤ m := by
    have h := Nat.mul_le_mul_left r (show 3 ≤ r + 2 by omega)
    rw [Nat.mul_comm r 3] at h
    omega
  have hcap (a : A) (ha : 0 < p a) :
      shortMass r (cycles a) + (r + 1) * cycles a (r + 1) = m := by
    have hs : shortMass (r + 1) (cycles a) =
        shortMass r (cycles a) + (r + 1) * cycles a (r + 1) := by
      have hI : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      simp only [shortMass, hI]
      rw [sum_insert (by simp), Nat.add_comm]
    rw [← hs]
    have hle : shortMass (r + 1) (cycles a) ≤ shortMass m (cycles a) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl, hu⟩ := mem_Icc.1 hi
        exact mem_Icc.2 ⟨hl, hu.trans hm₁⟩
      · intros; exact Nat.zero_le _
    rw [htotal a] at hle
    by_contra hh
    have hlt := lt_of_le_of_ne hle hh
    exact hn ⟨a, ha, MatchingCapLower.exists_long_cycle_of_shortMass_lt
      (r + 1) m (cycles a) hm₁ (htotal a) hlt⟩
  have hterm (a : A) :
      p a * ((c : ℝ) * ((c : ℝ) + ((r : ℝ) + 1))) ≤
      p a * ((c : ℝ) * shortMass r (cycles a) + ((r : ℝ) + 1) * shortMass c (cycles a)) := by
    by_cases ha : 0 < p a
    · apply mul_le_mul_of_nonneg_left _ (h0 a)
      have := MatchingResidueObstruction.pointwise_residue r m (cycles a) (hcap a ha)
      exact_mod_cast this
    · have hz := le_antisymm (le_of_not_gt ha) (h0 a)
      simp [hz]
  have hlower := sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
  rw [← Finset.sum_mul, h1, one_mul] at hlower
  have hlinear :
      (∑ a, p a * ((c : ℝ) * shortMass r (cycles a) + ((r : ℝ) + 1) * shortMass c (cycles a))) =
      (c : ℝ) * (∑ a, p a * shortMass r (cycles a)) +
        ((r : ℝ) + 1) * (∑ a, p a * shortMass c (cycles a)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  rw [hlinear] at hlower
  set u : ℝ := ((r : ℝ) + 2) / (2 * ((r : ℝ) + 1)) with hu
  have hcQ : 0 < (c : ℝ) := by exact_mod_cast hc
  have hdQ : 0 < (r : ℝ) + 1 := by positivity
  have hrmean := meanShortMass_lt hε hr hm hr le_rfl p cycles hmom
  have hcmean := meanShortMass_lt hε hr hm hc hcr p cycles hmom
  have hupper :
      (c : ℝ) * (∑ a, p a * shortMass r (cycles a)) +
          ((r : ℝ) + 1) * (∑ a, p a * shortMass c (cycles a)) <
        (c : ℝ) * ((1 + ε) * (((2 : ℝ) * r + 1) * u)) := by
    calc
      _ < (c : ℝ) * ((1 + ε) * ((r : ℝ) * u)) + ((r : ℝ) + 1) * ((1 + ε) * ((c : ℝ) * u)) :=
        add_lt_add (mul_lt_mul_of_pos_left hrmean hcQ) (mul_lt_mul_of_pos_left hcmean hdQ)
      _ = _ := by ring
  have hsmall : (1 + ε) * (((2 : ℝ) * r + 1) * u) ≤ (r : ℝ) + 2 := by
    rw [hu, ← mul_assoc, ← mul_div_assoc,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((r : ℝ) + 1))]
    have hp : 0 ≤ (r : ℝ) + 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hεr hp]
  have hcOne : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcmp : (r : ℝ) + 2 ≤ (c : ℝ) + ((r : ℝ) + 1) := by linarith
  exact (not_lt_of_ge hlower) (hupper.trans_le
    (mul_le_mul_of_nonneg_left (hsmall.trans hcmp) hcQ.le))

/-! ## Bridge to actual permutation laws on `Fin m × Bool` -/

open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingGraphComponents (unionGraph)
open MatchingSharpLower (widthCount widthCount_mass exists_component_of_count_pos)

/-- Real permutation law whose short-width expectations are at most `(1+ε) R_j/(2j)`. -/
def RobustFirstMoments (m r : ℕ) (ε : ℝ) (w : Equiv.Perm (Vertices m) → ℝ) : Prop :=
  ∀ j ∈ Icc 1 r,
    (∑ g, w g * (widthCount (g • fixed m) j : ℝ)) ≤
      (1 + ε) * ((momentRatio m j : ℝ) / (2 * j))

/-- Every supported permutation has all overlay components of size `≤ cap`. -/
def RealBoundedLaw (m : ℕ) (w : Equiv.Perm (Vertices m) → ℝ) (cap : ℕ) : Prop :=
  ∀ g, w g ≠ 0 → ∀ c : (unionGraph (fixed m) (g • fixed m)).ConnectedComponent,
    c.supp.ncard ≤ cap

theorem exists_large_component_robust {m r : ℕ} {ε : ℝ}
    (hε : -1 < ε) (hεr : (1 + ε) * (2 * (r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1))
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hres : 0 < m % (r + 1))
    (w : Equiv.Perm (Vertices m) → ℝ) (h0 : ∀ g, 0 ≤ w g) (h1 : ∑ g, w g = 1)
    (hmean : RobustFirstMoments m r ε w) :
    ∃ g, 0 < w g ∧
      ∃ c : (unionGraph (fixed m) (g • fixed m)).ConnectedComponent,
        2 * (r + 2) ≤ c.supp.ncard := by
  obtain ⟨g, hg, j, hj, _, hcount⟩ := exists_long_cycle_of_nonzero_residue_robust
    r m ε hε hεr hr hm hres w (fun g => widthCount (g • fixed m)) h0 h1
    (fun g => widthCount_mass (g • fixed m)) hmean
  obtain ⟨c, hc⟩ := exists_component_of_count_pos (g • fixed m) hcount
  exact ⟨g, hg, c, by omega⟩

theorem not_realBoundedLaw_robust {m r cap : ℕ} {ε : ℝ}
    (hε : -1 < ε) (hεr : (1 + ε) * (2 * (r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1))
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hres : 0 < m % (r + 1))
    (hcap : cap < 2 * (r + 2))
    (w : Equiv.Perm (Vertices m) → ℝ) (h0 : ∀ g, 0 ≤ w g) (h1 : ∑ g, w g = 1)
    (hmean : RobustFirstMoments m r ε w) :
    ¬ RealBoundedLaw m w cap := by
  intro hB
  obtain ⟨g, hg, c, hc⟩ := exists_large_component_robust hε hεr hr hm hres w h0 h1 hmean
  exact (not_le_of_gt hcap) (hc.trans (hB g hg.ne' c))

/-- Reusable zero-residue mean bound for the actual law. -/
theorem meanShortMass_lt_half_succ_actual {m r : ℕ} {ε : ℝ}
    (hε : -1 < ε) (hr : 0 < r) (hm : r * (r + 2) ≤ m)
    (w : Equiv.Perm (Vertices m) → ℝ) (hmean : RobustFirstMoments m r ε w) :
    (∑ g, w g * (shortMass r (widthCount (g • fixed m)) : ℝ)) <
      (1 + ε) * (((r : ℝ) + 1) / 2) :=
  meanShortMass_lt_half_succ hε hr hm w (fun g => widthCount (g • fixed m)) hmean

/-! ## Strength 100 specialization: `r = 50`, `ε = 1/256`, `m ≥ 2600` -/

theorem no_cap_lt_104_robust {m cap : ℕ} (hm : 2600 ≤ m) (hres : 0 < m % 51)
    (hcap : cap < 104)
    (w : Equiv.Perm (Vertices m) → ℝ) (h0 : ∀ g, 0 ≤ w g) (h1 : ∑ g, w g = 1)
    (hmean : RobustFirstMoments m 50 (1 / 256) w) :
    ¬ RealBoundedLaw m w cap :=
  not_realBoundedLaw_robust (r := 50) (ε := 1 / 256) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hres (by omega) w h0 h1 hmean

theorem meanS50_le_robust {m : ℕ} (hm : 2600 ≤ m)
    (w : Equiv.Perm (Vertices m) → ℝ)
    (hmean : RobustFirstMoments m 50 (1 / 256) w) :
    (∑ g, w g * (shortMass 50 (widthCount (g • fixed m)) : ℝ)) ≤ (257 / 256) * (51 / 2) := by
  have h := meanShortMass_lt_half_succ_actual (r := 50) (ε := 1 / 256) (by norm_num)
    (by norm_num) (by omega) w hmean
  have hc : (1 + (1 / 256 : ℝ)) * ((((50 : ℕ) : ℝ) + 1) / 2) = (257 / 256) * (51 / 2) := by
    push_cast; norm_num
  exact (hc ▸ h).le

end MatchingRobustResidues

#print axioms MatchingRobustResidues.no_cap_lt_104_robust
#print axioms MatchingRobustResidues.meanS50_le_robust
#print axioms MatchingRobustResidues.exists_long_cycle_of_nonzero_residue_robust
#print axioms MatchingRobustResidues.meanShortMass_lt_half_succ
