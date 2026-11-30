import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat

/-!
# Factorial moments of the uniform matching cycle-profile law

`MatchingCapLower.lean` uses (in prose) the law of the alternating-cycle profile
`C = (C₁, C₂, …)` of a uniform blue matching against a fixed red perfect matching
on `2m` vertices:

    P_m(c) = ∏ⱼ (1/(2j))^{cⱼ}/cⱼ!  /  h_m,     Σⱼ j cⱼ = m,
    h_m = [z^m](1-z)^{-1/2} = binom(2m,m)/4^m,

and its factorial moments `E[∏ (Cⱼ)_{aⱼ}] = (∏ (1/(2j))^{aⱼ}) R_t(m)`, where
`t = Σ j aⱼ` and `R_t(m) = ∏_{i<t} (m-i)/(m-i-1/2)`. This file kernel-checks
every statement about that *profile law*.

## Contents (all `sorry`-free; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `profiles m`: the finite set of `c : ℕ →₀ ℕ` with `c 0 = 0` and `mass c = m`
  (`mem_profiles`); `sum_partitions` identifies the profile sum with the sum over
  `Nat.Partition m` (`cⱼ` = multiplicity of part `j`).
* `sum_weight_fallingMoment` (**deletion/shift**, arbitrary intensities `λ`):
  `Σ_{mass c = m} W_λ(c) ∏ (cⱼ)_{aⱼ} = λ^a · Z_λ(m - mass a)`, proved by the
  bijection `c ↦ c - a` and `(x+y)!/x! = (x+y)_y`; `..._of_lt` gives `0` when
  `mass a > m`.
* `partitionSum_recurrence` (**Pólya/Ewens recurrence**):
  `m Z_m = Σ_{j=1}^m j λⱼ Z_{m-j}`, from the first moments and `Σ j cⱼ = m`.
* `partitionSum_matchingLam` (**normalizer**): for `λⱼ = 1/(2j)`, `Z_m = h_m`,
  by strong induction against `centralMoment_recurrence : n h_n = ½ Σ_{i<n} h_i`.
* `centralMoment_ratio`: `h_{m-t}/h_m = R_t(m)` for `t ≤ m`.
* `law_nonneg`, `law_total`, `law_fallingMoment` (the explicit moment formula),
  `law_fallingMoment_of_lt`, and `law_mean`:
  `E[Cⱼ] = R_j(m)/(2j)`, which is exactly the hypothesis `hmom` of
  `MatchingCapLower.exists_long_cycle_of_worst_residue` (there stated for a
  `Fintype` outcome space; take the subtype of `profiles m`).

`centralMoment` and `momentRatio` are restated verbatim from
`MatchingMomentInversion` and `MatchingCapLower` (the files are standalone, not a
Lake library, so they cannot import each other); the definitions are identical
so the results transfer by `rfl`-level unfolding. Truncated polynomial inversion
and coefficient positivity are deliberately *not* treated here.

## What is NOT proved: the bridge to actual perfect matchings

Nothing here formalizes that the cycle profile of a *uniformly random perfect
matching* `B` on `2m` labelled vertices (relative to a fixed red matching `R`)
has law `P_m`. That bridge is the counting identity

    #{B : profile(R ∪ B) = c} = 2^m m! ∏ⱼ (1/(2j))^{cⱼ}/cⱼ!,

together with `(2m-1)!! = 2^m m! h_m` (the latter is elementary; the former needs
a bijection between blue matchings and set partitions of the `m` red edges into
blocks, each decorated with one of `2^{j-1}(j-1)!` oriented cyclic orders). Only
once that count is formalized do the results above become statements about
`E[F_a(C)]` for a uniform matching. Until then, every theorem here is about the
abstract profile law `P_m`, which in the prose of `MatchingCapLower` is the
reference law.
-/

open scoped BigOperators
open Finset

namespace MatchingUniformMoments

/-- Total red mass `∑ j c_j` of a cycle profile. -/
def mass (c : ℕ →₀ ℕ) : ℕ := c.sum fun j n => j * n

theorem mass_add (c d : ℕ →₀ ℕ) : mass (c + d) = mass c + mass d := by
  unfold mass
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem term_le_mass (c : ℕ →₀ ℕ) (j : ℕ) : j * c j ≤ mass c := by
  by_cases hj : c j = 0
  · simp [hj]
  · unfold mass Finsupp.sum
    exact Finset.single_le_sum (f := fun j => j * c j) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hj)

/-- The finite set of cycle profiles with total mass `m` (indices start at `1`). -/
noncomputable def profiles (m : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.Icc 1 m).finsupp fun _ => Finset.range (m + 1)).filter fun c => mass c = m

theorem support_subset_of_mass {c : ℕ →₀ ℕ} {m : ℕ} (h0 : c 0 = 0) (hm : mass c = m) :
    c.support ⊆ Finset.Icc 1 m := by
  intro j hj
  have hc := Finsupp.mem_support_iff.mp hj
  have hle := term_le_mass c j
  rw [hm] at hle
  have hj0 : j ≠ 0 := fun h => hc (h ▸ h0)
  have : j ≤ j * c j := Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hc)
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, by omega⟩

theorem mem_profiles {c : ℕ →₀ ℕ} {m : ℕ} : c ∈ profiles m ↔ c 0 = 0 ∧ mass c = m := by
  constructor
  · intro h
    obtain ⟨hbox, hm⟩ := Finset.mem_filter.mp h
    obtain ⟨hsupp, _⟩ := Finset.mem_finsupp_iff.mp hbox
    refine ⟨?_, hm⟩
    by_contra h0
    have := hsupp (Finsupp.mem_support_iff.mpr h0)
    simp at this
  · rintro ⟨h0, hm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_finsupp_iff.mpr ⟨support_subset_of_mass h0 hm, ?_⟩, hm⟩
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hle := term_le_mass c j
    have : c j ≤ j * c j := Nat.le_mul_of_pos_left (c j) hj1
    exact Finset.mem_range.mpr (by omega)

theorem support_subset_range {c : ℕ →₀ ℕ} {m : ℕ} (hc : c ∈ profiles m) :
    c.support ⊆ Finset.range (m + 1) := by
  obtain ⟨h0, hm⟩ := mem_profiles.mp hc
  intro j hj
  have := Finset.mem_Icc.mp (support_subset_of_mass h0 hm hj)
  exact Finset.mem_range.mpr (by omega)

/-- The Poisson-type weight `∏ λ_j^{c_j} / c_j!` of a profile. -/
noncomputable def weight (lam : ℕ → ℚ) (c : ℕ →₀ ℕ) : ℚ :=
  c.prod fun j n => lam j ^ n / (n.factorial : ℚ)

/-- The monomial `∏ λ_j^{a_j}`. -/
noncomputable def lamPow (lam : ℕ → ℚ) (a : ℕ →₀ ℕ) : ℚ :=
  a.prod fun j n => lam j ^ n

/-- The product of falling factorials `F_a(c) = ∏ (c_j)_{a_j}`. -/
noncomputable def fallingMoment (a c : ℕ →₀ ℕ) : ℚ :=
  a.prod fun j n => ((c j).descFactorial n : ℚ)

theorem weight_eq_prod (lam : ℕ → ℚ) {c : ℕ →₀ ℕ} {s : Finset ℕ} (hs : c.support ⊆ s) :
    weight lam c = ∏ j ∈ s, lam j ^ c j / ((c j).factorial : ℚ) :=
  Finsupp.prod_of_support_subset c hs _ (fun _ _ => by simp)

theorem lamPow_eq_prod (lam : ℕ → ℚ) {a : ℕ →₀ ℕ} {s : Finset ℕ} (hs : a.support ⊆ s) :
    lamPow lam a = ∏ j ∈ s, lam j ^ a j :=
  Finsupp.prod_of_support_subset a hs _ (fun _ _ => by simp)

theorem fallingMoment_eq_prod {a c : ℕ →₀ ℕ} {s : Finset ℕ} (hs : a.support ⊆ s) :
    fallingMoment a c = ∏ j ∈ s, ((c j).descFactorial (a j) : ℚ) :=
  Finsupp.prod_of_support_subset a hs _ (fun _ _ => by simp)

/-- The partition function `Z_m = ∑_{mass c = m} ∏ λ_j^{c_j}/c_j!`. -/
noncomputable def partitionSum (lam : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ c ∈ profiles m, weight lam c

private theorem local_shift (l : ℚ) (x y : ℕ) :
    l ^ (x + y) / ((x + y).factorial : ℚ) * ((x + y).descFactorial y : ℚ) =
      l ^ y * (l ^ x / (x.factorial : ℚ)) := by
  have h := Nat.factorial_mul_descFactorial (show y ≤ x + y by omega)
  rw [Nat.add_sub_cancel] at h
  have hq : ((x.factorial : ℚ)) * ((x + y).descFactorial y : ℚ) = ((x + y).factorial : ℚ) := by
    exact_mod_cast h
  have hx : (x.factorial : ℚ) ≠ 0 := by positivity
  have hxy : ((x + y).factorial : ℚ) ≠ 0 := by positivity
  rw [← hq, pow_add]
  field_simp

/-- **Deletion/shift identity.** For arbitrary weights `λ`, the unnormalized
falling-factorial moment of index `a` at mass `m` is `λ^a` times the partition
function at mass `m - mass a`. -/
theorem sum_weight_fallingMoment (lam : ℕ → ℚ) (m : ℕ) (a : ℕ →₀ ℕ)
    (ha0 : a 0 = 0) (ham : mass a ≤ m) :
    (∑ c ∈ profiles m, weight lam c * fallingMoment a c) =
      lamPow lam a * partitionSum lam (m - mass a) := by
  classical
  set s := Finset.range (m + 1)
  have has : a.support ⊆ s := by
    have := support_subset_of_mass ha0 rfl
    intro j hj
    have := Finset.mem_Icc.mp (this hj)
    exact Finset.mem_range.mpr (by omega)
  have hfilter : (∑ c ∈ (profiles m).filter (fun c => a ≤ c),
      weight lam c * fallingMoment a c) = ∑ c ∈ profiles m, weight lam c * fallingMoment a c := by
    apply Finset.sum_filter_of_ne
    intro c _ hne j
    by_contra hlt
    apply hne
    rw [fallingMoment_eq_prod has]
    have hj : j ∈ s := by
      by_contra hjs
      have : a j = 0 := Finsupp.notMem_support_iff.mp (fun h => hjs (has h))
      omega
    rw [Finset.prod_eq_zero hj (by
      exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)), mul_zero]
  rw [← hfilter, partitionSum, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun c => c + a) (fun c => c - a)
  · intro c hc
    obtain ⟨h0, hm⟩ := mem_profiles.mp (Finset.mem_coe.mp hc)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_profiles.mpr ⟨?_, ?_⟩, ?_⟩)
    · simp [h0, ha0]
    · rw [mass_add, hm]; omega
    · exact le_add_self
  · intro c hc
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hc)
    obtain ⟨h0, hm⟩ := mem_profiles.mp hmem
    refine Finset.mem_coe.mpr (mem_profiles.mpr ⟨?_, ?_⟩)
    · simp [h0]
    · have h := mass_add (c - a) a
      rw [tsub_add_cancel_of_le hle, hm] at h
      omega
  · intro c _
    exact add_tsub_cancel_right c a
  · intro c hc
    exact tsub_add_cancel_of_le (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
  · intro c hc
    have hcs : c.support ⊆ s := by
      have := support_subset_range hc
      intro j hj; exact Finset.mem_range.mpr
        (by have := Finset.mem_range.mp (this hj); omega)
    have hcas : (c + a).support ⊆ s :=
      Finsupp.support_add.trans (Finset.union_subset hcs has)
    rw [lamPow_eq_prod lam has, weight_eq_prod lam hcs, weight_eq_prod lam hcas,
      fallingMoment_eq_prod has, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Finsupp.add_apply]
    exact (local_shift (lam j) (c j) (a j)).symm

/-- Profiles of mass `m` with a nonzero entry beyond `m` do not exist. -/
theorem apply_eq_zero_of_lt {c : ℕ →₀ ℕ} {m j : ℕ} (hc : c ∈ profiles m) (hj : m < j) :
    c j = 0 := by
  by_contra h
  exact absurd (Finset.mem_range.mp (support_subset_range hc (Finsupp.mem_support_iff.mpr h)))
    (by omega)

theorem mass_single (j : ℕ) : mass (Finsupp.single j 1) = j := by
  simp [mass, Finsupp.sum_single_index]

theorem fallingMoment_single (j : ℕ) (c : ℕ →₀ ℕ) :
    fallingMoment (Finsupp.single j 1) c = c j := by
  simp [fallingMoment, Finsupp.prod_single_index]

theorem lamPow_single (lam : ℕ → ℚ) (j : ℕ) : lamPow lam (Finsupp.single j 1) = lam j := by
  simp [lamPow, Finsupp.prod_single_index]

/-- First moments: `∑ W(c) c_j = λ_j Z_{m-j}` for `1 ≤ j ≤ m`. -/
theorem sum_weight_apply (lam : ℕ → ℚ) (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (∑ c ∈ profiles m, weight lam c * (c j : ℚ)) = lam j * partitionSum lam (m - j) := by
  have h := sum_weight_fallingMoment lam m (Finsupp.single j 1)
    (by simp [Finsupp.single_apply]; omega) (by rw [mass_single]; exact hjm)
  simpa only [fallingMoment_single, lamPow_single, mass_single] using h

/-- **Pólya/Ewens recurrence.** `m Z_m = ∑_{j=1}^m j λ_j Z_{m-j}`. -/
theorem partitionSum_recurrence (lam : ℕ → ℚ) (m : ℕ) :
    (m : ℚ) * partitionSum lam m =
      ∑ j ∈ Finset.Icc 1 m, (j : ℚ) * lam j * partitionSum lam (m - j) := by
  have hmass : ∀ c ∈ profiles m, (m : ℚ) = ∑ j ∈ Finset.Icc 1 m, (j : ℚ) * (c j : ℚ) := by
    intro c hc
    obtain ⟨h0, hm⟩ := mem_profiles.mp hc
    have : mass c = ∑ j ∈ Finset.Icc 1 m, j * c j :=
      Finsupp.sum_of_support_subset c (support_subset_of_mass h0 hm) _ (fun _ _ => by simp)
    have e : ((mass c : ℕ) : ℚ) = ∑ j ∈ Finset.Icc 1 m, (j : ℚ) * (c j : ℚ) := by
      rw [this]; push_cast; rfl
    rw [← e, hm]
  calc (m : ℚ) * partitionSum lam m
      = ∑ c ∈ profiles m, weight lam c * ∑ j ∈ Finset.Icc 1 m, (j : ℚ) * (c j : ℚ) := by
        rw [partitionSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc; rw [← hmass c hc, mul_comm]
    _ = ∑ j ∈ Finset.Icc 1 m, (j : ℚ) * ∑ c ∈ profiles m, weight lam c * (c j : ℚ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro c _
        ring
    _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        rw [sum_weight_apply lam m j h1 h2]; ring

theorem profiles_zero : profiles 0 = {0} := by
  ext c
  rw [mem_profiles, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, hm⟩
    ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h0
    · have := term_le_mass c j
      rw [hm] at this
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      exact Nat.eq_zero_of_le_zero (le_trans (Nat.le_mul_of_pos_left _ hj) this)
  · rintro rfl
    simp [mass]

@[simp]
theorem partitionSum_zero (lam : ℕ → ℚ) : partitionSum lam 0 = 1 := by
  simp [partitionSum, profiles_zero, weight]

theorem mass_le_of_le {a c : ℕ →₀ ℕ} (h : a ≤ c) : mass a ≤ mass c := by
  have := mass_add (c - a) a
  rw [tsub_add_cancel_of_le h] at this
  omega

/-- Falling-factorial moments vanish when the index mass exceeds the profile mass. -/
theorem sum_weight_fallingMoment_of_lt (lam : ℕ → ℚ) (m : ℕ) (a : ℕ →₀ ℕ)
    (ham : m < mass a) :
    (∑ c ∈ profiles m, weight lam c * fallingMoment a c) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro c hc
  have hnot : ¬ a ≤ c := fun h => by
    have := mass_le_of_le h
    rw [(mem_profiles.mp hc).2] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, c j < a j := by
    by_contra! h
    exact hnot h
  have hja : j ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [fallingMoment_eq_prod (subset_refl _),
    Finset.prod_eq_zero hja (by exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr hj),
    mul_zero]

/-- The cycle profile of an integer partition: `c_j` is the multiplicity of part `j`. -/
noncomputable def partitionProfile {m : ℕ} (p : Nat.Partition m) : ℕ →₀ ℕ :=
  Multiset.toFinsupp p.parts

theorem mass_eq_sum_toMultiset (c : ℕ →₀ ℕ) : mass c = (Finsupp.toMultiset c).sum := by
  rw [Finsupp.sum_toMultiset, mass]
  apply Finsupp.sum_congr
  intro j _
  simp [mul_comm]

theorem partitionProfile_mem {m : ℕ} (p : Nat.Partition m) : partitionProfile p ∈ profiles m := by
  classical
  refine mem_profiles.mpr ⟨?_, ?_⟩
  · rw [partitionProfile, Multiset.toFinsupp_apply, Multiset.count_eq_zero]
    exact fun h => lt_irrefl 0 (p.parts_pos h)
  · rw [mass_eq_sum_toMultiset, partitionProfile, Multiset.toFinsupp_toMultiset, p.parts_sum]

/-- The profile sum is literally the sum over integer partitions of `m`. -/
theorem sum_partitions (lam : ℕ → ℚ) (m : ℕ) :
    (∑ p : Nat.Partition m, weight lam (partitionProfile p)) = partitionSum lam m := by
  classical
  apply Finset.sum_bij (fun p _ => partitionProfile p)
  · intro p _; exact partitionProfile_mem p
  · intro p _ q _ h
    have : p.parts = q.parts := by
      have h' := congrArg Finsupp.toMultiset h
      simpa [partitionProfile, Multiset.toFinsupp_toMultiset] using h'
    cases p; cases q; simp_all
  · intro c hc
    obtain ⟨h0, hm⟩ := mem_profiles.mp hc
    refine ⟨⟨Finsupp.toMultiset c, fun {i} hi => ?_, ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [Finsupp.mem_toMultiset] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact absurd h0 (Finsupp.mem_support_iff.mp hi)
      · exact hpos
    · rw [← mass_eq_sum_toMultiset, hm]
    · simp [partitionProfile]
  · intro p _; rfl

section Matching

/-- The uniform-matching intensities `λ_j = 1/(2j)`. -/
noncomputable def matchingLam (j : ℕ) : ℚ := 1 / (2 * (j : ℚ))

/-- `h_n = [z^n](1-z)^{-1/2} = binom(2n,n)/4^n`; identical to
`MatchingMomentInversion.centralMoment`. -/
def centralMoment (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ) / (4 : ℚ) ^ n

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

theorem centralMoment_recurrence (n : ℕ) :
    (n : ℚ) * centralMoment n = (1 / 2) * ∑ i ∈ Finset.range n, centralMoment i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    push_cast
    rw [centralMoment_step]; ring

/-- **Partition normalizer.** For `λ_j = 1/(2j)`, `Z_m = h_m = binom(2m,m)/4^m`. -/
theorem partitionSum_matchingLam (m : ℕ) :
    partitionSum matchingLam m = centralMoment m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [centralMoment]
    · have hrec := partitionSum_recurrence matchingLam m
      have hsum : (∑ j ∈ Finset.Icc 1 m, (j : ℚ) * matchingLam j * partitionSum matchingLam (m - j))
          = (1 / 2) * ∑ i ∈ Finset.range m, centralMoment i := by
        rw [Finset.mul_sum]
        have : ∀ j ∈ Finset.Icc 1 m, (j : ℚ) * matchingLam j * partitionSum matchingLam (m - j)
            = (1 / 2) * centralMoment (m - j) := by
          intro j hj
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          rw [ih (m - j) (by omega), matchingLam]
          have : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
          field_simp
        rw [Finset.sum_congr rfl this]
        apply Finset.sum_nbij' (fun j => m - j) (fun i => m - i)
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro i hi; simp only [Finset.mem_range] at hi; omega
        · intro j _; rfl
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      apply mul_left_cancel₀ hm'
      rw [hrec, hsum, centralMoment_recurrence]

/-- `R_t(m) = ∏_{i<t} (m-i)/(m-i-1/2)`; identical to `MatchingCapLower.momentRatio`. -/
def momentRatio (m j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, ((m : ℚ) - i) / ((m : ℚ) - i - 1 / 2)

/-- `h_{m-t}/h_m = R_t(m)` for `t ≤ m`. -/
theorem centralMoment_ratio (m t : ℕ) (ht : t ≤ m) :
    centralMoment (m - t) / centralMoment m = momentRatio m t := by
  induction t with
  | zero => simp [momentRatio, (centralMoment_pos m).ne']
  | succ t ih =>
    rw [momentRatio, Finset.prod_range_succ, ← momentRatio, ← ih (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, m - t = n + 1 := ⟨m - t - 1, by omega⟩
    have hn' : m - (t + 1) = n := by omega
    have hcast : (m : ℚ) - t = n + 1 := by
      have h : ((m - t : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by rw [hn]
      push_cast [Nat.cast_sub (show t ≤ m by omega)] at h
      exact h
    rw [hn, hn', hcast]
    have hstep := centralMoment_step n
    have h3 := (centralMoment_pos m).ne'
    have h4 : (n : ℚ) + 1 - 1 / 2 ≠ 0 := by
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      exact ne_of_gt (by linarith)
    rw [div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h3 h4)]
    linear_combination (-centralMoment m) * hstep

/-- The uniform-matching cycle-profile law `P_m(c) = ∏ (1/(2j))^{c_j}/c_j! / h_m`. -/
noncomputable def law (m : ℕ) (c : ℕ →₀ ℕ) : ℚ := weight matchingLam c / centralMoment m

theorem weight_matchingLam_nonneg (c : ℕ →₀ ℕ) : 0 ≤ weight matchingLam c := by
  unfold weight Finsupp.prod
  apply Finset.prod_nonneg
  intro j _
  unfold matchingLam
  positivity

theorem law_nonneg (m : ℕ) (c : ℕ →₀ ℕ) : 0 ≤ law m c :=
  div_nonneg (weight_matchingLam_nonneg c) (centralMoment_pos m).le

theorem law_total (m : ℕ) : (∑ c ∈ profiles m, law m c) = 1 := by
  unfold law
  rw [← Finset.sum_div, ← partitionSum, partitionSum_matchingLam,
    div_self (centralMoment_pos m).ne']

/-- **Explicit factorial moments.** For `a₀ = 0` and `t = ∑ j a_j ≤ m`,
`E[∏ (C_j)_{a_j}] = (∏ (1/(2j))^{a_j}) · ∏_{i<t} (m-i)/(m-i-1/2)`. -/
theorem law_fallingMoment (m : ℕ) (a : ℕ →₀ ℕ) (ha0 : a 0 = 0) (ham : mass a ≤ m) :
    (∑ c ∈ profiles m, law m c * fallingMoment a c) =
      lamPow matchingLam a * momentRatio m (mass a) := by
  unfold law
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_weight_fallingMoment matchingLam m a ha0 ham,
    partitionSum_matchingLam, mul_div_assoc, centralMoment_ratio m _ ham]

theorem law_fallingMoment_of_lt (m : ℕ) (a : ℕ →₀ ℕ) (ham : m < mass a) :
    (∑ c ∈ profiles m, law m c * fallingMoment a c) = 0 := by
  unfold law
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_weight_fallingMoment_of_lt matchingLam m a ham, zero_div]

/-- First moments in the exact form used by `MatchingCapLower.exists_long_cycle_of_worst_residue`. -/
theorem law_mean (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (∑ c ∈ profiles m, law m c * (c j : ℚ)) = momentRatio m j / (2 * j) := by
  have h := law_fallingMoment m (Finsupp.single j 1)
    (by simp [Finsupp.single_apply]; omega) (by rw [mass_single]; exact hjm)
  simp only [fallingMoment_single, lamPow_single, mass_single, matchingLam] at h
  rw [h]; ring

end Matching

end MatchingUniformMoments
