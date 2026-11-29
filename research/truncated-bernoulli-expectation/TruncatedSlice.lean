import Mathlib

namespace TruncatedSlice

open Set

abbrev closedSlice (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Icc 0 1) ∧ ∑ i, x i = m}

abbrev openSlice (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 1) ∧ ∑ i, x i = m}

lemma sum_mix {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) :
    ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

lemma closed_convex (n : ℕ) (m : ℝ) : Convex ℝ (closedSlice n m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => convex_Icc (0:ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  rw [sum_mix, hx.2, hy.2, ← add_mul, hab, one_mul]

lemma open_convex (n : ℕ) (m : ℝ) : Convex ℝ (openSlice n m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => convex_Ioo (0:ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  rw [sum_mix, hx.2, hy.2, ← add_mul, hab, one_mul]

theorem closed_subset_closure {n : ℕ} {m : ℝ} (hm : 0 < m) (hmn : m < n) :
    closedSlice n m ⊆ closure (openSlice n m) := by
  intro x hx
  have hn : 0 < (n : ℝ) := hm.trans hmn
  let c : Fin n → ℝ := fun _ => m/n
  have hc : c ∈ openSlice n m := by
    refine ⟨fun _ => ⟨div_pos hm hn, (div_lt_one hn).2 hmn⟩, ?_⟩
    simp [c, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀, hn.ne']
  have hseg : openSegment ℝ x c ⊆ openSlice n m := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · change 0 < a * x i + b * c i ∧ a * x i + b * c i < 1
      obtain ⟨hx0,hx1⟩ := hx.1 i
      obtain ⟨hc0,hc1⟩ := hc.1 i
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx0) (mul_pos hb hc0)
      · nlinarith [mul_le_mul_of_nonneg_left hx1 ha.le, mul_lt_mul_of_pos_left hc1 hb]
    · rw [sum_mix, hx.2, hc.2, ← add_mul, hab, one_mul]
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x c))

theorem extend_to_closed {n : ℕ} {m : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hm : 0 < m) (hmn : m < n) (hf : Continuous f)
    (h : ConvexOn ℝ (openSlice n m) f) : ConvexOn ℝ (closedSlice n m) f := by
  refine ⟨closed_convex n m, ?_⟩
  intro x hx y hy a b ha hb hab
  let U := openSlice n m
  let good : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {z | f (a • z.1 + b • z.2) ≤ a * f z.1 + b * f z.2}
  have hg : IsClosed good := by
    apply isClosed_le <;> fun_prop
  have hu : U ×ˢ U ⊆ good := fun _ hz => h.2 hz.1 hz.2 ha hb hab
  have hxy : (x,y) ∈ closure (U ×ˢ U) := by
    rw [closure_prod_eq]
    exact ⟨closed_subset_closure hm hmn hx, closed_subset_closure hm hmn hy⟩
  exact (closure_minimal hu hg) hxy

/-- A polynomial certificate along each line suffices for convexity. -/
theorem convex_of_polynomial_lines {n : ℕ} {m : ℝ} (f : (Fin n → ℝ) → ℝ)
    (cert : ∀ x ∈ openSlice n m, ∀ y ∈ openSlice n m, ∃ p : Polynomial ℝ,
      (∀ t : ℝ, p.eval t = f ((1-t) • x + t • y)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ p.derivative.derivative.eval t) :
    ConvexOn ℝ (openSlice n m) f := by
  refine ⟨open_convex n m, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨p, path, pos⟩ := cert x hx y hy
  have h : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => p.eval t) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) p.continuous.continuousOn
      (fun t _ => (p.hasDerivAt t).hasDerivWithinAt)
      (fun t _ => (p.derivative.hasDerivAt t).hasDerivWithinAt)
    simpa only [interior_Icc] using pos
  have j := h.2 (x := (0:ℝ)) (y := 1) (by simp) (by simp) ha hb hab
  have ha' : 1-b=a := by linarith
  simpa [smul_eq_mul, path, ha'] using j

end TruncatedSlice
