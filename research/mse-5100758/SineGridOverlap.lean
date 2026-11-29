import Mathlib

/-!
# Overlap of two fractional-part grids (metric ingredient for mse-5100758.R1.H2)

For `q > 0` and `t`, write `E(q,t) = {x | Int.fract (q*x) < t}`.  For natural `P, Q > 0`
and `0 ≤ s, t ≤ 1` we prove

  `|volume ({x ∈ [0,1) | fract (P x) < s} ∩ E(Q,t)).toReal - s*t| ≤ P * t * (1-t) / Q`,

hence also `≤ 2 * P * t / Q`.

Proof: `[0,1) ∩ E(P,s)` is the disjoint union of the `P` intervals `[k/P, (k+s)/P)`.
On any interval `[a,b) ⊆ [0,∞)` the set `{u | fract u < t}` has measure
`t*(b-a) + (h b - h a)` with `0 ≤ h ≤ t(1-t)` (complete periods contribute exactly `t`,
the partial end period is controlled by `h y = min (fract y) t - t * fract y`).
Rescaling by `Q` gives an error `≤ t(1-t)/Q` per interval; summing `P` intervals.
-/

open MeasureTheory Set

namespace SineGridOverlap

/-- `S t = {u | fract u < t}`. -/
def S (t : ℝ) : Set ℝ := {u | Int.fract u < t}

lemma measurableSet_S (t : ℝ) : MeasurableSet (S t) :=
  measurableSet_lt measurable_fract measurable_const

/-- Exact count: complete periods plus a partial end period. -/
lemma volume_S_Ico_zero (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (n : ℕ) :
    volume (S t ∩ Ico 0 ((n : ℝ) + r)) = ENNReal.ofReal (n * t + min r t) := by
  induction n with
  | zero =>
    have : S t ∩ Ico 0 (((0 : ℕ) : ℝ) + r) = Ico 0 (min r t) := by
      ext u
      simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ico, Nat.cast_zero, zero_add, lt_min_iff]
      constructor
      · rintro ⟨h, h0, hr⟩
        have hf : Int.fract u = u := Int.fract_eq_self.2 ⟨h0, by linarith⟩
        exact ⟨h0, hr, hf ▸ h⟩
      · rintro ⟨h0, hr, ht⟩
        have hf : Int.fract u = u := Int.fract_eq_self.2 ⟨h0, by linarith⟩
        exact ⟨hf.symm ▸ ht, h0, hr⟩
    rw [this, Real.volume_Ico]; simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsplit : S t ∩ Ico 0 (((n + 1 : ℕ) : ℝ) + r) =
        Ico 0 t ∪ ((fun u => u + (-1)) ⁻¹' (S t ∩ Ico 0 ((n : ℝ) + r))) := by
      ext u
      simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, mem_preimage,
        Nat.cast_succ]
      constructor
      · rintro ⟨h, h0, hr⟩
        by_cases hu : u < 1
        · left
          have hf : Int.fract u = u := Int.fract_eq_self.2 ⟨h0, hu⟩
          exact ⟨h0, hf ▸ h⟩
        · right
          push Not at hu
          refine ⟨?_, by linarith, by linarith⟩
          rw [show u + -1 = u - 1 by ring, Int.fract_sub_one]; exact h
      · rintro (⟨h0, ht⟩ | ⟨h, h0, hr⟩)
        · have hf : Int.fract u = u := Int.fract_eq_self.2 ⟨h0, by linarith⟩
          exact ⟨hf.symm ▸ ht, h0, by linarith⟩
        · rw [show u + -1 = u - 1 by ring, Int.fract_sub_one] at h
          exact ⟨h, by linarith, by linarith⟩
    have hdisj : Disjoint (Ico 0 t) ((fun u => u + (-1)) ⁻¹' (S t ∩ Ico 0 ((n : ℝ) + r))) := by
      rw [Set.disjoint_left]
      rintro u ⟨_, hu⟩ ⟨_, h0, _⟩
      linarith
    have hmeas : MeasurableSet ((fun u => u + (-1)) ⁻¹' (S t ∩ Ico 0 ((n : ℝ) + r))) :=
      ((measurableSet_S t).inter measurableSet_Ico).preimage (measurable_add_const _)
    rw [hsplit, measure_union hdisj hmeas, measure_preimage_add_right, ih, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1
    push_cast; ring

lemma volume_S_Ico_zero_ne_top (t y : ℝ) : volume (S t ∩ Ico 0 y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono inter_subset_right)

/-- `t*y ≤ |S t ∩ [0,y)| ≤ t*y + t(1-t)` for `y ≥ 0`. -/
lemma volume_S_Ico_zero_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : ℝ) (hy : 0 ≤ y) :
    t * y ≤ (volume (S t ∩ Ico 0 y)).toReal ∧
      (volume (S t ∩ Ico 0 y)).toReal ≤ t * y + t * (1 - t) := by
  set n := ⌊y⌋₊
  set r := y - n
  have hr0 : 0 ≤ r := by simp only [r]; linarith [Nat.floor_le hy]
  have hr1 : r < 1 := by simp only [r]; linarith [Nat.lt_floor_add_one y]
  have hy' : y = (n : ℝ) + r := by simp only [r]; ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hy', volume_S_Ico_zero t ht0 ht1 r hr0 hr1 n,
    ENNReal.toReal_ofReal (by positivity)]
  rcases le_total r t with h | h
  · rw [min_eq_left h]; constructor <;> nlinarith
  · rw [min_eq_right h]; constructor <;> nlinarith

/-- Single interval `[a,b) ⊆ [0,∞)`: error at most `t(1-t)`. -/
lemma abs_volume_S_Ico_sub (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    |(volume (S t ∩ Ico a b)).toReal - t * (b - a)| ≤ t * (1 - t) := by
  have hsplit : S t ∩ Ico 0 b = (S t ∩ Ico 0 a) ∪ (S t ∩ Ico a b) := by
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico ha hab]
  have hdisj : Disjoint (S t ∩ Ico 0 a) (S t ∩ Ico a b) := by
    rw [Set.disjoint_left]
    rintro u ⟨_, _, hu⟩ ⟨_, hu', _⟩
    linarith
  have hb := volume_S_Ico_zero_bounds t ht0 ht1 b (ha.trans hab)
  have ha' := volume_S_Ico_zero_bounds t ht0 ht1 a ha
  have heq : (volume (S t ∩ Ico 0 b)).toReal =
      (volume (S t ∩ Ico 0 a)).toReal + (volume (S t ∩ Ico a b)).toReal := by
    rw [hsplit, measure_union hdisj ((measurableSet_S t).inter measurableSet_Ico),
      ENNReal.toReal_add (volume_S_Ico_zero_ne_top t a)
        (ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono inter_subset_right))]
  rw [abs_le]
  constructor <;> nlinarith [hb.1, hb.2, ha'.1, ha'.2]

/-- Rescaled single interval: `{x | fract (Q x) < t} ∩ [a,b)`. -/
lemma abs_volume_scaled_Ico_sub (Q : ℝ) (hQ : 0 < Q) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    |(volume ({x | Int.fract (Q * x) < t} ∩ Ico a b)).toReal - t * (b - a)| ≤
      t * (1 - t) / Q := by
  have hset : {x | Int.fract (Q * x) < t} ∩ Ico a b =
      (fun x => Q * x) ⁻¹' (S t ∩ Ico (Q * a) (Q * b)) := by
    ext x
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_preimage,
      mul_le_mul_iff_right₀ hQ, mul_lt_mul_iff_right₀ hQ]
  rw [hset, Real.volume_preimage_mul_left hQ.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hQ)]
  have h := abs_volume_S_Ico_sub t ht0 ht1 (Q * a) (Q * b) (by positivity)
    (by nlinarith)
  rw [le_div_iff₀ hQ]
  calc |Q⁻¹ * (volume (S t ∩ Ico (Q * a) (Q * b))).toReal - t * (b - a)| * Q
      = |(volume (S t ∩ Ico (Q * a) (Q * b))).toReal - t * (Q * b - Q * a)| := by
        rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ]
        congr 1
        field_simp
    _ ≤ t * (1 - t) := h

/-- `[0,1) ∩ E(P,s)` as a disjoint union of `P` intervals. -/
lemma Ico_inter_eq_iUnion (P : ℕ) (hP : 0 < P) (s : ℝ) (hs1 : s ≤ 1) :
    {x ∈ Ico (0 : ℝ) 1 | Int.fract ((P : ℝ) * x) < s} =
      ⋃ k ∈ Finset.range P, Ico ((k : ℝ) / P) ((k + s) / P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  ext x
  simp only [mem_ofPred_eq, mem_Ico, mem_iUnion, Finset.mem_range, exists_prop,
    div_le_iff₀ hP', lt_div_iff₀ hP']
  constructor
  · rintro ⟨⟨h0, h1⟩, hs⟩
    have hPx : 0 ≤ (P : ℝ) * x := by positivity
    refine ⟨⌊(P : ℝ) * x⌋₊, ?_, ?_, ?_⟩
    · have : (P : ℝ) * x < P := by nlinarith
      exact (Nat.floor_lt hPx).2 this
    · have := Nat.floor_le hPx; linarith
    · have hfl : ((⌊(P : ℝ) * x⌋₊ : ℕ) : ℝ) = ((⌊(P : ℝ) * x⌋ : ℤ) : ℝ) := by
        rw [← Int.natCast_floor_eq_floor hPx]; rfl
      have := Int.floor_add_fract ((P : ℝ) * x)
      rw [hfl]; linarith
  · rintro ⟨k, hk, h0, h1⟩
    have hk' : (k : ℝ) + 1 ≤ P := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hfr : Int.fract ((P : ℝ) * x) = (P : ℝ) * x - k := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, k, by push_cast; ring⟩
    rw [hfr]; linarith

/-- **Main lemma.** Overlap of two fractional-part grids on `[0,1)`. -/
theorem abs_volume_grid_overlap_sub (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q) (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(volume ({x ∈ Ico (0 : ℝ) 1 | Int.fract ((P : ℝ) * x) < s} ∩
        {x | Int.fract ((Q : ℝ) * x) < t})).toReal - s * t| ≤ P * t * (1 - t) / Q := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set I : ℕ → Set ℝ := fun k => {x | Int.fract ((Q : ℝ) * x) < t} ∩ Ico ((k : ℝ) / P) ((k + s) / P)
  have hset : {x ∈ Ico (0 : ℝ) 1 | Int.fract ((P : ℝ) * x) < s} ∩
      {x | Int.fract ((Q : ℝ) * x) < t} = ⋃ k ∈ Finset.range P, I k := by
    rw [Ico_inter_eq_iUnion P hP s hs1, iUnion₂_inter]
    simp only [I, inter_comm]
  have hdisj : (↑(Finset.range P) : Set ℕ).PairwiseDisjoint I := by
    intro k _ j _ hkj
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, h0, h1⟩ ⟨_, h0', h1'⟩
    rw [div_le_iff₀ hP'] at h0 h0'
    rw [lt_div_iff₀ hP'] at h1 h1'
    have a1 : (k : ℝ) < j + 1 := by linarith
    have a2 : (j : ℝ) < k + 1 := by linarith
    have b1 : k < j + 1 := by exact_mod_cast a1
    have b2 : j < k + 1 := by exact_mod_cast a2
    exact hkj (by omega)
  have hmeas : ∀ k ∈ Finset.range P, MeasurableSet (I k) := fun k _ =>
    (measurableSet_lt (measurable_fract.comp (measurable_const_mul _)) measurable_const).inter
      measurableSet_Ico
  have hfin : ∀ k ∈ Finset.range P, volume (I k) ≠ ⊤ := fun k _ =>
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono inter_subset_right)
  rw [hset, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum hfin]
  have hterm : ∀ k ∈ Finset.range P,
      |(volume (I k)).toReal - s * t / P| ≤ t * (1 - t) / Q := by
    intro k _
    have h := abs_volume_scaled_Ico_sub (Q : ℝ) hQ' t ht0 ht1 ((k : ℝ) / P) ((k + s) / P)
      (by positivity) (div_le_div_of_nonneg_right (by linarith) hP'.le)
    have e : t * ((k + s) / P - k / P) = s * t / P := by field_simp; ring
    rw [e] at h
    exact h
  have hst : s * t = ∑ _k ∈ Finset.range P, s * t / P := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rw [hst, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range P, ((volume (I k)).toReal - s * t / P)|
      ≤ ∑ k ∈ Finset.range P, |(volume (I k)).toReal - s * t / P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range P, t * (1 - t) / Q := Finset.sum_le_sum hterm
    _ = P * t * (1 - t) / Q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Requested form: error at most `2 P t / Q`. -/
theorem abs_volume_grid_overlap_sub_le (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q) (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(volume ({x ∈ Ico (0 : ℝ) 1 | Int.fract ((P : ℝ) * x) < s} ∩
        {x | Int.fract ((Q : ℝ) * x) < t})).toReal - s * t| ≤ 2 * P * t / Q := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  refine (abs_volume_grid_overlap_sub P Q hP hQ s t hs0 hs1 ht0 ht1).trans ?_
  apply div_le_div_of_nonneg_right _ hQ'.le
  nlinarith [mul_nonneg hP0 ht0]

end SineGridOverlap
