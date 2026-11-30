import MatchingRelativeCycleTests
import MatchingSmallStrengthCaps
import MatchingOptimalCap
import MatchingZeroResidue

/-!
# The lattice certificate under an exact law, for every strength `r ≥ 2`

Let `C_j = widthCount (g • fixed m) j` and `S_t = ∑_{j ≤ t} j C_j`. The certificate
`P_r = r C_r + C_1 (S_{r-1} - (r+1))` is nonnegative on every capped outcome with
`(r+1) ∣ m` (`MatchingSmallStrengthCaps.lattice_nonneg`). Under an actual real law whose
ordered-tuple marginals are uniform through length `k ≥ 2r`, the exact moments
(`cycle_first`, `cycle_diag`, `cycle_off` at `ε = 0`) give

  `E P_r = R_r/2 + (∑_{j=2}^r R_j)/4 - r R_1/2 = MatchingSmallStrengthCaps.EP m r`,

which is negative for `m ≥ r+2`. Hence no cap below `2(r+2)` is `RealAttainable` when
`(r+1) ∣ m`, and together with the nonzero residue the optimum is `2(r+2)` for all `r ≥ 2`.
-/

open scoped BigOperators Classical
open Finset

namespace MatchingLatticeMoments

open MatchingConcreteSurgery (Vertices)
open MatchingCounterexample (fixed)
open MatchingSharpLower (widthCount)
open MatchingCapLower (momentRatio shortMass)
open MatchingRelativeCycleTests (cycle_first cycle_diag cycle_off)
open MatchingOptimalCap (RealAttainable)

/-- The two ratio conventions agree. -/
theorem momentRatio_eq_R (m t : ℕ) : momentRatio m t = MatchingSmallStrengthCaps.R m t := by
  induction t with
  | zero => simp [momentRatio, MatchingSmallStrengthCaps.R]
  | succ t ih =>
    unfold momentRatio at ih ⊢
    rw [prod_range_succ, ih]
    simp only [MatchingSmallStrengthCaps.R]
    have h := MatchingSmallStrengthCaps.den_ne m t
    have h2 : ((m : ℚ) - t - 1 / 2) ≠ 0 := by
      intro h0; apply h; linarith
    field_simp

theorem shortMass_eq_range (k : ℕ) (c : ℕ → ℕ) :
    shortMass k c = ∑ j ∈ range k, (j + 1) * c (j + 1) := by
  induction k with
  | zero => simp [shortMass]
  | succ k ih => rw [MatchingZeroResidue.shortMass_succ, ih, sum_range_succ]

private theorem cast_desc_two (n : ℕ) : ((n.descFactorial 2 : ℕ) : ℝ) = (n : ℝ) * n - n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.add_sub_cancel, mul_one]
    push_cast
    ring

/-- The certificate `P_r` on a width profile. -/
noncomputable def latticeTest (r : ℕ) (c : ℕ → ℕ) : ℝ :=
  (r : ℝ) * c r + (c 1 : ℝ) * ((shortMass (r - 1) c : ℝ) - (r + 1))

/-- Exact tuple marginals are the case `ε = 0` of relative marginals. -/
theorem relativeUpTo_zero {m k : ℕ} {w : Equiv.Perm (Vertices m) → ℝ}
    (ht : ∀ t ≤ k, ∀ x y : MatchingConfigurationLaw.Marked (Vertices m) t,
      (∑ g : Equiv.Perm (Vertices m), if g • x = y then w g else 0) =
        1 / ((Fintype.card (Vertices m)).descFactorial t : ℝ)) :
    MatchingApproximateCopies.RelativeUpTo k (0 : ℝ) w := by
  intro t htk x y
  have h := ht t htk x y
  simp only [MatchingApproximateCopies.tupleMass, sub_zero, add_zero]
  rw [h]
  exact ⟨le_rfl, le_rfl⟩

/-- Exact expectation of the certificate under an actual exact real law. -/
theorem exact_lattice_mean {m k n : ℕ} (hk : 2 * (n + 2) ≤ k) (hm : n + 2 ≤ m)
    {w : Equiv.Perm (Vertices m) → ℝ}
    (ht : ∀ t ≤ k, ∀ x y : MatchingConfigurationLaw.Marked (Vertices m) t,
      (∑ g : Equiv.Perm (Vertices m), if g • x = y then w g else 0) =
        1 / ((Fintype.card (Vertices m)).descFactorial t : ℝ)) :
    ∑ g, w g * latticeTest (n + 2) (widthCount (g • fixed m)) =
      (MatchingSmallStrengthCaps.EP m (n + 2) : ℝ) := by
  have hf := MatchingRelativeFalling.relativeFallingMoments_of_relativeUpTo hm hk
    (relativeUpTo_zero ht)
  set C : Equiv.Perm (Vertices m) → ℕ → ℝ := fun g j => (widthCount (g • fixed m) j : ℝ)
    with hC
  -- exact first moments
  have f1 : ∑ g, w g * C g 1 = (momentRatio m 1 : ℝ) / (2 * 1) := by
    have h := cycle_first hm hf (i := 1) (by norm_num) (by omega)
    dsimp only at h
    simp only [sub_zero, add_zero, one_mul, Nat.cast_one] at h
    exact le_antisymm h.2 h.1
  have fr : ∑ g, w g * C g (n + 2) = (momentRatio m (n + 2) : ℝ) / (2 * ((n : ℝ) + 2)) := by
    have h := cycle_first hm hf (i := n + 2) (by omega) le_rfl
    dsimp only at h
    simp only [sub_zero, add_zero, one_mul] at h
    push_cast at h
    exact le_antisymm h.2 h.1
  have d1 : ∑ g, w g * ((widthCount (g • fixed m) 1).descFactorial 2 : ℝ) =
      (momentRatio m 2 : ℝ) / 4 := by
    have h := cycle_diag hm hf (i := 1) (by norm_num) (by omega)
    dsimp only at h
    simp only [sub_zero, add_zero, one_mul, Nat.cast_one, mul_one] at h
    exact le_antisymm h.2 h.1
  have off : ∀ j ∈ range n, ∑ g, w g * (C g 1 * C g (j + 2)) =
      (momentRatio m (j + 3) : ℝ) / (4 * ((j : ℝ) + 2)) := by
    intro j hj
    have hj' := mem_range.mp hj
    have h := cycle_off hm hf (i := 1) (j := j + 2) (by norm_num) (by omega) (by omega)
      (by omega)
    dsimp only at h
    simp only [sub_zero, add_zero, one_mul, Nat.cast_one, mul_one,
      show 1 + (j + 2) = j + 3 by omega] at h
    push_cast at h
    exact le_antisymm h.2 h.1
  -- pointwise expansion of the certificate
  have hpt : ∀ g, latticeTest (n + 2) (widthCount (g • fixed m)) =
      ((n : ℝ) + 2) * C g (n + 2) +
        ((((widthCount (g • fixed m) 1).descFactorial 2 : ℕ) : ℝ) + C g 1) +
        ∑ j ∈ range n, ((j : ℝ) + 2) * (C g 1 * C g (j + 2)) - ((n : ℝ) + 3) * C g 1 := by
    intro g
    unfold latticeTest
    rw [show n + 2 - 1 = n + 1 by omega, shortMass_eq_range, sum_range_succ']
    rw [cast_desc_two]
    simp only [hC]
    push_cast
    rw [mul_sub, mul_add, mul_sum]
    have : ∀ i ∈ range n, ((widthCount (g • fixed m) 1 : ℝ)) *
        (((i : ℝ) + 1 + 1) * (widthCount (g • fixed m) (i + 1 + 1) : ℝ)) =
        ((i : ℝ) + 2) * ((widthCount (g • fixed m) 1 : ℝ) *
          (widthCount (g • fixed m) (i + 2) : ℝ)) := fun i _ => by ring
    rw [sum_congr rfl this]
    ring
  simp_rw [hpt]
  have hlin : ∑ g, w g * (((n : ℝ) + 2) * C g (n + 2) +
        ((((widthCount (g • fixed m) 1).descFactorial 2 : ℕ) : ℝ) + C g 1) +
        ∑ j ∈ range n, ((j : ℝ) + 2) * (C g 1 * C g (j + 2)) - ((n : ℝ) + 3) * C g 1) =
      ((n : ℝ) + 2) * (∑ g, w g * C g (n + 2)) +
        ((∑ g, w g * ((widthCount (g • fixed m) 1).descFactorial 2 : ℝ)) +
          ∑ g, w g * C g 1) +
        ∑ j ∈ range n, ((j : ℝ) + 2) * (∑ g, w g * (C g 1 * C g (j + 2))) -
        ((n : ℝ) + 3) * ∑ g, w g * C g 1 := by
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
    rw [sum_comm (s := (univ : Finset (Equiv.Perm (Vertices m)))) (t := range n)]
    congr 1
    congr 1
    · congr 1
      · apply sum_congr rfl; intro g _; ring
    · apply sum_congr rfl; intro j _; apply sum_congr rfl; intro g _; ring
    · apply sum_congr rfl; intro g _; ring
  rw [hlin, f1, fr, d1, sum_congr rfl (fun j hj => by rw [off j hj])]
  -- the closed form `EP`
  unfold MatchingSmallStrengthCaps.EP
  rw [sum_range_succ', sum_range_succ']
  simp only [← momentRatio_eq_R]
  push_cast
  have hsum : ∑ j ∈ range n, ((j : ℝ) + 2) * ((momentRatio m (j + 3) : ℝ) / (4 * ((j : ℝ) + 2))) =
      ∑ j ∈ range n, (momentRatio m (j + 1 + 1 + 1) : ℝ) / 4 := by
    apply sum_congr rfl
    intro j _
    have : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    field_simp
  rw [hsum, ← sum_div]
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  field_simp
  ring

/-- Zero residue: no cap below `2(r+2)` for any `r = k/2 ≥ 2` and `m ≥ r+2`. -/
theorem not_realAttainable_zero {m k cap : ℕ} (hr : 2 ≤ k / 2) (hm : k / 2 + 2 ≤ m)
    (hres : m % (k / 2 + 1) = 0) (hcap : cap < 2 * (k / 2 + 2)) :
    ¬ RealAttainable m k cap := by
  rintro ⟨w, h0, _, ht, hb⟩
  obtain ⟨n, hn⟩ : ∃ n, k / 2 = n + 2 := ⟨k / 2 - 2, by omega⟩
  rw [hn] at hm hres hcap
  have hmean := exact_lattice_mean (n := n) (by omega) (by omega) ht
  have hneg := MatchingSmallStrengthCaps.EP_neg m (n + 2) (by omega) hm
  have hnegR : (MatchingSmallStrengthCaps.EP m (n + 2) : ℝ) < 0 := by exact_mod_cast hneg
  -- rational indicator law of the support
  let v : Equiv.Perm (Vertices m) → ℚ := fun g => if w g = 0 then 0 else 1
  have hv : MatchingGraphComponents.BoundedLaw (fixed m) v cap := by
    intro g hg x
    have : w g ≠ 0 := by intro h; exact hg (by simp [v, h])
    exact MatchingGraphComponents.reach_card_le _ _ _ (hb g this) x
  have hnonneg : ∀ g, 0 ≤ w g * latticeTest (n + 2) (widthCount (g • fixed m)) := by
    intro g
    by_cases hwg : w g = 0
    · simp [hwg]
    refine mul_nonneg (h0 g) ?_
    set c := widthCount (g • fixed m)
    have hvg : v g ≠ 0 := by simp [v, hwg]
    have hcapj : ∀ j, n + 2 + 1 < j → c j = 0 := fun j hj =>
      MatchingZeroResidue.widthCount_eq_zero_of_boundedLaw (r := n + 2)
        (by omega) hv hvg hj
    have hdvd := MatchingZeroResidue.dvd_shortMass_of_cap (n + 2) m c (by omega) hres
      (MatchingSharpLower.widthCount_mass _) hcapj
    rw [MatchingZeroResidue.shortMass_succ] at hdvd
    have hc1 : c 1 ≤ shortMass (n + 1) c := by
      have h := single_le_sum (f := fun j => j * c j) (fun j _ => Nat.zero_le _)
        (show 1 ∈ Icc 1 (n + 1) from mem_Icc.mpr ⟨le_rfl, by omega⟩)
      simpa [shortMass] using h
    have key := MatchingSmallStrengthCaps.lattice_nonneg (n + 2) (c 1) (shortMass (n + 1) c)
      (c (n + 2)) hc1 (by simpa [add_assoc] using hdvd)
    have keyR : ((c 1 : ℝ)) * ((n : ℝ) + 3) ≤
        ((n : ℝ) + 2) * c (n + 2) + c 1 * (shortMass (n + 1) c : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr key
      push_cast at this
      linarith
    unfold latticeTest
    rw [show n + 2 - 1 = n + 1 by omega]
    push_cast
    nlinarith
  have := sum_nonneg (fun g (_ : g ∈ univ) => hnonneg g)
  linarith

/-- The least real-attainable cap is `2(r+2)` for every `r = k/2 ≥ 2` and `m ≥ r(r+2)`,
in every residue class of `m` modulo `r+1`. -/
theorem optimal_all_ge_two {m k : ℕ} (hr : 2 ≤ k / 2) (hm : (k / 2) * (k / 2 + 2) ≤ m) :
    IsLeast {cap | RealAttainable m k cap} (2 * (k / 2 + 2)) := by
  by_cases hz : m % (k / 2 + 1) = 0
  · have hs : (k / 2 + 1) ^ 2 = (k / 2) * (k / 2 + 2) + 1 := by ring
    refine ⟨MatchingOptimalCap.real_iff.mpr
      (MatchingSharpMoments.sharp_matching_law m k (by omega)), ?_⟩
    intro cap hc
    by_contra! hcap
    have hm2 : k / 2 + 2 ≤ m := by nlinarith
    exact not_realAttainable_zero hr hm2 hz hcap hc
  · exact MatchingOptimalCap.optimal_nonzero (by omega) hm (Nat.pos_of_ne_zero hz)

end MatchingLatticeMoments

#print axioms MatchingLatticeMoments.exact_lattice_mean
#print axioms MatchingLatticeMoments.not_realAttainable_zero
#print axioms MatchingLatticeMoments.optimal_all_ge_two
