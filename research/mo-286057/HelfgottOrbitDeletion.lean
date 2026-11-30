import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import MatchingRationalSupport

/-! Deleting rare points while preserving a finite family of rational moments. -/

namespace HelfgottOrbitDeletion

open scoped BigOperators

private theorem vanishes_of_small_deletion {A : Type*} [Fintype A]
    (bad : Finset A) (f : A → ℝ) (D : ℝ)
    (hsmall : 2 * bad.card * D < Fintype.card A)
    (hmean : ∑ a, f a = 0)
    (hgood : ∀ a ∉ bad, 0 ≤ f a)
    (heval : ∀ a, f a ^ 2 ≤ D * ((∑ x, f x ^ 2) / Fintype.card A)) :
    ∀ a, f a = 0 := by
  classical
  intro a
  have hn : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  let S : ℝ := ∑ x, f x ^ 2
  let C : ℝ := Real.sqrt (D * (S / Fintype.card A))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC2 : C ^ 2 = D * (S / Fintype.card A) :=
    Real.sq_sqrt ((sq_nonneg _).trans (heval a))
  have hb (x : A) : |f x| ≤ C := by
    apply nonneg_le_nonneg_of_sq_le_sq hC
    simp only [← pow_two]
    rw [sq_abs, hC2]
    exact heval x
  have hpoint (x : A) :
      f x ^ 2 ≤ C * (f x + if x ∈ bad then 2 * C else 0) := by
    have hx := abs_le.mp (hb x)
    by_cases hx' : x ∈ bad
    · rw [if_pos hx']
      nlinarith [mul_nonneg (sub_nonneg.mpr (hb x)) (add_nonneg (abs_nonneg (f x)) hC),
        sq_abs (f x), mul_nonneg hC (show 0 ≤ f x + C by linarith)]
    · rw [if_neg hx', add_zero]
      nlinarith [mul_nonneg (hgood x hx') (sub_nonneg.mpr hx.2)]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ hpoint x)
  have hs : S ≤ 2 * bad.card * C ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hmean, zero_add,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hsum
    calc
      S ≤ C * ((bad.card : ℝ) * (2 * C)) := hsum
      _ = _ := by ring
  rw [hC2] at hs
  have hSn : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hS : S = 0 := by
    by_contra h
    have hSp : 0 < S := lt_of_le_of_ne hSn (Ne.symm h)
    have hdiv : S / (Fintype.card A : ℝ) * Fintype.card A = S :=
      div_mul_cancel₀ _ hn.ne'
    have hh := mul_lt_mul_of_pos_right hsmall (div_pos hSp hn)
    nlinarith only [hh, hs, hdiv]
  have ha : f a ^ 2 ≤ S :=
    Finset.single_le_sum (fun x _ ↦ sq_nonneg (f x)) (Finset.mem_univ a)
  rw [hS] at ha
  nlinarith

/-- An evaluation bound for centered linear tests makes their exact rational
moments reproducible outside any sufficiently small deleted set. -/
theorem rational_reweight {A J : Type*} [Fintype A] [Fintype J]
    (bad : Finset A) (z : A → J → ℚ) (D : ℝ)
    (hsurvives : ∃ a, a ∉ bad)
    (hsmall : 2 * bad.card * D < Fintype.card A)
    (hmean : ∑ a, (fun j ↦ (z a j : ℝ)) = 0)
    (heval : ∀ L : (J → ℝ) →L[ℝ] ℝ, ∀ a,
      (L (fun j ↦ (z a j : ℝ))) ^ 2 ≤
        D * ((∑ x, (L (fun j ↦ (z x j : ℝ))) ^ 2) / Fintype.card A)) :
    ∃ q : A → ℚ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧
      (∀ a ∈ bad, q a = 0) ∧ ∀ j, (∑ a, z a j * q a) = 0 := by
  classical
  let v (a : A) (j : J) : ℝ := z a j
  let good := {a : A // a ∉ bad}
  let u (a : good) := v a.val
  let K := convexHull ℝ (Set.range u)
  have hK : 0 ∈ K := by
    by_contra h
    have hclosed : IsClosed K := ((Set.finite_range u).isCompact_convexHull ℝ).isClosed
    obtain ⟨L, c, hc, hL⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed h
    have hc' : 0 < c := by simpa using hc
    have hgood (a : A) (ha : a ∉ bad) : c < L (v a) :=
      hL _ (subset_convexHull ℝ _ ⟨⟨a, ha⟩, rfl⟩)
    have hz : ∑ a, L (v a) = 0 := by rw [← map_sum, show ∑ a, v a = 0 from hmean, map_zero]
    have hall := vanishes_of_small_deletion bad (fun a ↦ L (v a)) D hsmall hz
      (fun a ha ↦ (hc'.trans (hgood a ha)).le) (heval L)
    obtain ⟨a, ha⟩ := hsurvives
    linarith [hgood a ha, hall a]
  rw [show K = convexHull ℝ (Set.range u) from rfl,
    convexHull_range_eq_exists_affineCombination] at hK
  obtain ⟨s, w, hw, hsum, hvec⟩ := hK
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hvec
  let r (a : A) : ℝ := if h : a ∉ bad then if ⟨a, h⟩ ∈ s then w ⟨a, h⟩ else 0 else 0
  have hr (a : A) : 0 ≤ r a := by
    unfold r
    by_cases ha : a ∉ bad
    · rw [dif_pos ha]
      split_ifs with hm
      · exact hw _ hm
      · exact le_rfl
    · rw [dif_neg ha]
  have transfer (g : A → ℝ) :
      ∑ a, g a * r a = ∑ a ∈ s, g a.val * w a := by
    let e : good ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
    calc
      _ = ∑ a ∈ s.map e, g a * r a := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        unfold r
        by_cases hb : a ∉ bad
        · rw [dif_pos hb]
          split_ifs with hm
          · exact (ha (Finset.mem_map.mpr ⟨⟨a, hb⟩, hm, rfl⟩)).elim
          · exact mul_zero _
        · rw [dif_neg hb, mul_zero]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro a ha
        change g a.val * r a.val = _
        simp [r, a.property, ha]
  have hrone : ∑ a, r a = 1 := by simpa using (transfer (fun _ ↦ 1)).trans (by simpa using hsum)
  have hm (j : J) : (∑ a, (z a j : ℝ) * r a) = (0 : ℚ) := by
    rw [transfer]
    simpa [u, v, Finset.sum_apply, mul_comm] using congrFun hvec j
  obtain ⟨q, hq, hqone, hsupp, hmom⟩ :=
    MatchingRationalSupport.rationalize_probability (fun j a ↦ z a j) (fun _ ↦ 0) r hr hrone hm
  exact ⟨q, hq, hqone, fun a ha ↦ (hsupp a).2 (by simp [r, ha]), hmom⟩

end HelfgottOrbitDeletion

#print axioms HelfgottOrbitDeletion.rational_reweight
