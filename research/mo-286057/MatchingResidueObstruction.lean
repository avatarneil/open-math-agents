import MatchingSharpLower
import MatchingCapLower

/-!
# The sharp cap obstruction in every nonzero residue

Write `d = r+1`, `c = m % d > 0`, and let `S_j` be the total
half-length in components with half-length at most `j`. Under a cap
of `2d`, either `S_r = c`, and hence `S_c = c`, or
`S_r ≥ c+d`. In either case `c S_r + d S_c ≥ c(c+d)`.
The prescribed first moments contradict this inequality when
`m ≥ r(r+2)`.
-/

namespace MatchingResidueObstruction

open scoped BigOperators Classical
open Finset
open MatchingCapLower (shortMass momentRatio)

private theorem shortMass_mono (a b : ℕ) (hab : a ≤ b) (cycles : ℕ → ℕ) :
    shortMass a cycles ≤ shortMass b cycles := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.1 hi
    exact mem_Icc.2 ⟨hl, hu.trans hab⟩
  · intros
    exact Nat.zero_le _

private theorem shortMass_succ (r : ℕ) (cycles : ℕ → ℕ) :
    shortMass (r + 1) cycles = shortMass r cycles + (r + 1) * cycles (r + 1) := by
  have hs : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  simp only [shortMass, hs]
  rw [sum_insert (by simp), Nat.add_comm]

private theorem shortMass_eq_of_mass_eq {c r : ℕ} (hcr : c ≤ r) (cycles : ℕ → ℕ)
    (h : shortMass r cycles = c) : shortMass c cycles = c := by
  calc
    shortMass c cycles = shortMass r cycles := by
      apply sum_subset
      · intro j hj
        exact mem_Icc.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans hcr⟩
      · intro j hj hjc
        have hjgt : c < j := by
          exact lt_of_not_ge (fun hh => hjc (mem_Icc.2 ⟨(mem_Icc.1 hj).1, hh⟩))
        have hterm : j * cycles j ≤ shortMass r cycles :=
          single_le_sum (f := fun i => i * cycles i) (fun i _ => Nat.zero_le _) hj
        rw [h] at hterm
        have hz : cycles j = 0 := by
          by_contra hne
          have hjle : j ≤ j * cycles j := by
            simpa using Nat.mul_le_mul_left j (Nat.pos_of_ne_zero hne)
          omega
        simp [hz]
    _ = c := h

/-- A single profile under the cap obeys a stronger, two-cutoff residue inequality. -/
theorem pointwise_residue (r m : ℕ) (cycles : ℕ → ℕ)
    (hcap : shortMass r cycles + (r + 1) * cycles (r + 1) = m) :
    let c := m % (r + 1)
    c * (c + (r + 1)) ≤ c * shortMass r cycles + (r + 1) * shortMass c cycles := by
  let c := m % (r + 1)
  have hc : c ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos r))
  have hmod : shortMass r cycles % (r + 1) = c := by
    change shortMass r cycles % (r + 1) = m % (r + 1)
    rw [← hcap, Nat.add_mul_mod_self_left]
  have hdiv := Nat.mod_add_div (shortMass r cycles) (r + 1)
  rw [hmod] at hdiv
  change c * (c + (r + 1)) ≤ c * shortMass r cycles + (r + 1) * shortMass c cycles
  by_cases hq : shortMass r cycles / (r + 1) = 0
  · have hsr : shortMass r cycles = c := by simpa [hq] using hdiv.symm
    have hsc := shortMass_eq_of_mass_eq hc cycles hsr
    rw [hsr, hsc, Nat.mul_add, Nat.mul_comm c (r + 1)]
  · have hmul : r + 1 ≤ (r + 1) * (shortMass r cycles / (r + 1)) := by
      simpa using Nat.mul_le_mul_left (r + 1) (Nat.pos_of_ne_zero hq)
    exact (Nat.mul_le_mul_left c (by omega : c + (r + 1) ≤ shortMass r cycles)).trans
      (Nat.le_add_right _ _)

private theorem momentRatio_lt_bound {m r j : ℕ} (hr : 0 < r) (hm : r * (r + 2) ≤ m)
    (hj : 0 < j) (hjr : j ≤ r) :
    momentRatio m j < ((r : ℚ) + 2) / ((r : ℚ) + 1) := by
  have hm₁ : 3 * r ≤ m := by
    have hs := Nat.mul_le_mul_left r (show 3 ≤ r + 2 by omega)
    simpa only [Nat.mul_comm r 3] using hs.trans hm
  have hjm : j < m := by omega
  have hbound : j * (r + 2) ≤ m := (Nat.mul_le_mul_right (r + 2) hjr).trans hm
  have hboundQ : (j : ℚ) * ((r : ℚ) + 2) ≤ (m : ℚ) := by exact_mod_cast hbound
  have hden : 0 < (m : ℚ) - j := sub_pos.mpr (by exact_mod_cast hjm)
  have hden' : 0 < (r : ℚ) + 1 := by positivity
  apply (MatchingCapLower.momentRatio_lt_telescope m j hj hjm).trans_le
  apply (div_le_div_iff₀ hden hden').2
  nlinarith

private theorem meanShortMass_lt_bound {A : Type*} [Fintype A] {m r s : ℕ}
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hs : 0 < s) (hsr : s ≤ r)
    (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Icc 1 r, (∑ a, p a * (cycles a j : ℚ)) = momentRatio m j / (2 * j)) :
    (∑ a, p a * (shortMass s (cycles a) : ℚ)) <
      (s : ℚ) * (((r : ℚ) + 2) / (2 * ((r : ℚ) + 1))) := by
  rw [MatchingCapLower.meanShortMass_eq_sum_momentRatio s m p cycles (fun j hj =>
    hmom j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans hsr⟩))]
  have hterm (j : ℕ) (hj : j ∈ Icc 1 s) :
      momentRatio m j / 2 < ((r : ℚ) + 2) / (2 * ((r : ℚ) + 1)) := by
    obtain ⟨hjl, hju⟩ := mem_Icc.1 hj
    rw [mul_comm (2 : ℚ), ← div_div]
    exact div_lt_div_of_pos_right (momentRatio_lt_bound hr hm hjl (hju.trans hsr)) (by norm_num)
  calc
    _ < ∑ _j ∈ Icc 1 s, (((r : ℚ) + 2) / (2 * ((r : ℚ) + 1))) :=
      sum_lt_sum_of_nonempty ⟨1, mem_Icc.2 ⟨le_rfl, hs⟩⟩ hterm
    _ = _ := by simp [nsmul_eq_mul]

/-- The given first moments force a supported cycle of half-length
at least `r+2`, in every nonzero residue class modulo `r+1`. -/
theorem exists_long_cycle_of_nonzero_residue {A : Type*} [Fintype A] (r m : ℕ)
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hres : 0 < m % (r + 1))
    (p : A → ℚ) (cycles : A → ℕ → ℕ) (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (htotal : ∀ a, shortMass m (cycles a) = m)
    (hmom : ∀ j ∈ Icc 1 r, (∑ a, p a * (cycles a j : ℚ)) = momentRatio m j / (2 * j)) :
    ∃ a, 0 < p a ∧ ∃ j, r + 1 < j ∧ j ≤ m ∧ 0 < cycles a j := by
  by_contra hn
  let c := m % (r + 1)
  have hc : 0 < c := hres
  have hcr : c ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos r))
  have hm₁ : r + 1 ≤ m := by
    have h := Nat.mul_le_mul_left r (show 3 ≤ r + 2 by omega)
    rw [Nat.mul_comm r 3] at h
    omega
  have hcap (a : A) (ha : 0 < p a) :
      shortMass r (cycles a) + (r + 1) * cycles a (r + 1) = m := by
    rw [← shortMass_succ]
    have hle := shortMass_mono (r + 1) m hm₁ (cycles a)
    rw [htotal a] at hle
    by_contra hh
    have hlt := lt_of_le_of_ne hle hh
    exact hn ⟨a, ha, MatchingCapLower.exists_long_cycle_of_shortMass_lt
      (r + 1) m (cycles a) hm₁ (htotal a) hlt⟩
  have hterm (a : A) :
      p a * ((c : ℚ) * ((c : ℚ) + ((r : ℚ) + 1))) ≤
      p a * ((c : ℚ) * shortMass r (cycles a) + ((r : ℚ) + 1) * shortMass c (cycles a)) := by
    by_cases ha : 0 < p a
    · apply mul_le_mul_of_nonneg_left _ (h0 a)
      exact_mod_cast (pointwise_residue r m (cycles a) (hcap a ha))
    · have hz := le_antisymm (le_of_not_gt ha) (h0 a)
      simp [hz]
  have hlower := sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
  rw [← Finset.sum_mul, h1, one_mul] at hlower
  have hlinear :
      (∑ a, p a * ((c : ℚ) * shortMass r (cycles a) + ((r : ℚ) + 1) * shortMass c (cycles a))) =
      (c : ℚ) * (∑ a, p a * shortMass r (cycles a)) +
        ((r : ℚ) + 1) * (∑ a, p a * shortMass c (cycles a)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  rw [hlinear] at hlower
  let u : ℚ := ((r : ℚ) + 2) / (2 * ((r : ℚ) + 1))
  have hcQ : 0 < (c : ℚ) := by exact_mod_cast hc
  have hdQ : 0 < (r : ℚ) + 1 := by positivity
  have hrmean := meanShortMass_lt_bound hr hm hr le_rfl p cycles hmom
  have hcmean := meanShortMass_lt_bound hr hm hc hcr p cycles hmom
  have hupper :
      (c : ℚ) * (∑ a, p a * shortMass r (cycles a)) +
          ((r : ℚ) + 1) * (∑ a, p a * shortMass c (cycles a)) <
        (c : ℚ) * (((2 : ℚ) * r + 1) * u) := by
    calc
      _ < (c : ℚ) * ((r : ℚ) * u) + ((r : ℚ) + 1) * ((c : ℚ) * u) :=
        add_lt_add (mul_lt_mul_of_pos_left hrmean hcQ) (mul_lt_mul_of_pos_left hcmean hdQ)
      _ = _ := by ring
  have hsmall : ((2 : ℚ) * r + 1) * u < (r : ℚ) + 2 := by
    unfold u
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * ((r : ℚ) + 1))).2
    have hp : 0 < (r : ℚ) + 2 := by positivity
    nlinarith
  have hcOne : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have hcmp : (r : ℚ) + 2 ≤ (c : ℚ) + ((r : ℚ) + 1) := by linarith
  exact (not_lt_of_ge hlower) (hupper.trans
    (mul_lt_mul_of_pos_left (hsmall.trans_le hcmp) hcQ))

open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingGraphComponents (unionGraph BoundedLaw)
open MatchingSharpLower (PermutationFirstMoments widthCount widthCount_mass exists_component_of_count_pos)

/-- The obstruction for actual supported permutation images. -/
theorem exists_large_component_of_firstMoments {m r : ℕ}
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hres : 0 < m % (r + 1))
    (w : Equiv.Perm (Vertices m) → ℚ) (h0 : ∀ g, 0 ≤ w g) (h1 : ∑ g, w g = 1)
    (hmean : PermutationFirstMoments m r w) :
    ∃ g, 0 < w g ∧
      ∃ c : (unionGraph (fixed m) (g • fixed m)).ConnectedComponent,
        2 * (r + 2) ≤ c.supp.ncard := by
  obtain ⟨g, hg, j, hj, _, hcount⟩ := exists_long_cycle_of_nonzero_residue
    r m hr hm hres w (fun g => widthCount (g • fixed m)) h0 h1
    (fun g => widthCount_mass (g • fixed m)) hmean
  obtain ⟨c, hc⟩ := exists_component_of_count_pos (g • fixed m) hcount
  exact ⟨g, hg, c, by omega⟩

theorem not_boundedLaw_of_firstMoments {m r cap : ℕ}
    (hr : 0 < r) (hm : r * (r + 2) ≤ m) (hres : 0 < m % (r + 1))
    (hcap : cap < 2 * (r + 2))
    (w : Equiv.Perm (Vertices m) → ℚ) (h0 : ∀ g, 0 ≤ w g) (h1 : ∑ g, w g = 1)
    (hmean : PermutationFirstMoments m r w) :
    ¬ BoundedLaw (fixed m) w cap := by
  intro hBounded
  obtain ⟨g, hg, c, hc⟩ := exists_large_component_of_firstMoments hr hm hres w h0 h1 hmean
  exact (not_le_of_gt hcap) (hc.trans (hBounded.component_le hg.ne' c))

end MatchingResidueObstruction
