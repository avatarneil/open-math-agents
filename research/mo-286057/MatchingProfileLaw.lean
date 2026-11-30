import MatchingMomentInversion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finsupp.Order

/-!
# Explicit weights on short alternating-cycle profiles

Coordinates in `Fin r` count cycles of red length `j.val + 1`.
The weighted cutoff retains profiles of total red size at most `r`.
-/

open scoped BigOperators
open Finset MatchingMomentInversion

namespace MatchingProfileLaw

abbrev Profile (r : ℕ) := Fin r →₀ ℕ

def size {r : ℕ} (a : Profile r) : ℕ :=
  ∑ j, (j.val + 1) * a j

@[simp]
theorem size_zero (r : ℕ) : size (0 : Profile r) = 0 := by simp [size]

theorem size_mono {r : ℕ} {a b : Profile r} (h : ∀ j, a j ≤ b j) :
    size a ≤ size b :=
  Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j)

theorem count_le_size {r : ℕ} (a : Profile r) (j : Fin r) : a j ≤ size a := by
  calc
    a j ≤ (j.val + 1) * a j := by
      have hj : 1 ≤ j.val + 1 := by omega
      simpa only [one_mul] using Nat.mul_le_mul_right (a j) hj
    _ ≤ size a := Finset.single_le_sum
      (f := fun i : Fin r => (i.val + 1) * a i) (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem size_add {r : ℕ} (a b : Profile r) : size (a + b) = size a + size b := by
  simp [size, Nat.mul_add, Finset.sum_add_distrib]

@[simp]
theorem size_single {r : ℕ} (j : Fin r) (a : ℕ) :
    size (Finsupp.single j a : Profile r) = (j.val + 1) * a := by
  classical
  simp [size, Finsupp.single_apply, mul_ite]

/-- A finite box is first imposed only to enumerate the cutoff. -/
noncomputable def cutoff (r bound : ℕ) : Finset (Profile r) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin r => range (bound + 1))).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun a => size a ≤ bound)

@[simp]
theorem mem_cutoff {r bound : ℕ} (a : Profile r) : a ∈ cutoff r bound ↔ size a ≤ bound := by
  classical
  constructor
  · intro ha
    exact (mem_filter.mp ha).2
  · intro ha
    apply mem_filter.mpr
    refine ⟨mem_map.mpr ⟨Finsupp.equivFunOnFinite a, ?_, by simp⟩, ha⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_range.mpr (Nat.lt_succ_of_le ((count_le_size a j).trans ha))

noncomputable def fiber (r n : ℕ) : Finset (Profile r) := by
  classical
  exact (cutoff r n).filter (fun a => size a = n)

@[simp]
theorem mem_fiber {r n : ℕ} (a : Profile r) : a ∈ fiber r n ↔ size a = n := by
  classical
  simp only [fiber, mem_filter, mem_cutoff, and_iff_right_iff_imp]
  exact fun h => h.le

def intensity {r : ℕ} (j : Fin r) : ℚ := 1 / (2 * ((j.val : ℚ) + 1))

theorem intensity_pos {r : ℕ} (j : Fin r) : 0 < intensity j := by
  unfold intensity
  positivity

def profileFactor {r : ℕ} (c : ℚ) (a : Profile r) : ℚ :=
  ∏ j, (c * intensity j) ^ a j / ((a j).factorial : ℚ)

@[simp]
theorem profileFactor_zero {r : ℕ} (c : ℚ) : profileFactor c (0 : Profile r) = 1 := by
  simp [profileFactor]

theorem profileFactor_one_pos {r : ℕ} (a : Profile r) : 0 < profileFactor 1 a := by
  unfold profileFactor
  apply prod_pos
  intro j _
  exact div_pos (pow_pos (by simpa using intensity_pos j) _) (by positivity)

def ratio (m s : ℕ) : ℚ := centralMoment (m - s) / centralMoment m

noncomputable def targetMoment (m : ℕ) {r : ℕ} (a : Profile r) : ℚ :=
  profileFactor 1 a * ratio m (size a)

@[simp]
theorem targetMoment_zero (m r : ℕ) : targetMoment m (0 : Profile r) = 1 := by
  simp [targetMoment, ratio, (centralMoment_pos m).ne']

noncomputable def profileWeight (m r : ℕ) (p : Profile r) : ℚ :=
  MvPolynomial.coeff p (inversionPolynomial (cutoff r r) (targetMoment m))

theorem profileWeight_sum (m r : ℕ) : (∑ p ∈ cutoff r r, profileWeight m r p) = 1 := by
  classical
  let Q := inversionPolynomial (cutoff r r) (targetMoment (r := r) m)
  have hsubset : Q.support ⊆ cutoff r r := by
    apply support_inversion_subset
    intro a ha p hle
    exact (mem_cutoff p).mpr ((size_mono hle).trans ((mem_cutoff a).mp ha))
  change (∑ p ∈ cutoff r r, MvPolynomial.coeff p Q) = 1
  rw [← sum_subset hsubset (fun p _ hp => MvPolynomial.notMem_support_iff.mp hp)]
  simpa only [targetMoment_zero] using
    sum_profile_weights (cutoff r r) (targetMoment m) ((mem_cutoff _).mpr (by simp))

theorem profileWeight_moments (m r : ℕ) (a : Profile r) (ha : size a ≤ r) :
    (∑ p ∈ cutoff r r, profileWeight m r p * ∏ j, ((p j).choose (a j) : ℚ)) =
      targetMoment m a := by
  classical
  let Q := inversionPolynomial (cutoff r r) (targetMoment (r := r) m)
  have hsubset : Q.support ⊆ cutoff r r := by
    apply support_inversion_subset
    intro b hb p hle
    exact (mem_cutoff p).mpr ((size_mono hle).trans ((mem_cutoff b).mp hb))
  change (∑ p ∈ cutoff r r, MvPolynomial.coeff p Q * ∏ j, ((p j).choose (a j) : ℚ)) = _
  rw [← sum_subset hsubset (fun p _ hp => by
    rw [MvPolynomial.notMem_support_iff.mp hp, zero_mul])]
  exact sum_binomial_moments (cutoff r r) (targetMoment m) a ((mem_cutoff a).mpr ha)

/-- The signed profile weights summed at one red size. -/
noncomputable def groupedWeight (r n : ℕ) : ℚ :=
  ∑ a ∈ fiber r n, profileFactor (-1) a

@[simp]
theorem groupedWeight_zero (r : ℕ) : groupedWeight r 0 = 1 := by
  classical
  have h : fiber r 0 = {0} := by
    ext a
    rw [mem_fiber, mem_singleton]
    constructor
    · intro ha
      ext j
      have hj := count_le_size a j
      simp only [ha, Nat.le_zero] at hj
      simpa using hj
    · rintro rfl
      exact size_zero r
  simp [groupedWeight, h]

private theorem coordinateFactor_step (x : ℚ) (q : ℕ) :
    ((q : ℚ) + 1) * (x ^ (q + 1) / ((q + 1).factorial : ℚ)) =
      x * (x ^ q / (q.factorial : ℚ)) := by
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem profileFactor_step {r : ℕ} (c : ℚ) (a : Profile r) (j : Fin r) :
    ((a j : ℚ) + 1) * profileFactor c (a + Finsupp.single j 1) =
      (c * intensity j) * profileFactor c a := by
  classical
  let term (b : Profile r) (i : Fin r) := (c * intensity i) ^ b i / ((b i).factorial : ℚ)
  have hterm : (∏ i ∈ (univ : Finset (Fin r)).erase j, term (a + Finsupp.single j 1) i) =
      ∏ i ∈ (univ : Finset (Fin r)).erase j, term a i := by
    apply prod_congr rfl
    intro i hi
    simp [term, Ne.symm (ne_of_mem_erase hi)]
  change ((a j : ℚ) + 1) * (∏ i, term (a + Finsupp.single j 1) i) =
    (c * intensity j) * ∏ i, term a i
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j), hterm]
  simp only [term, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [← mul_assoc, ← mul_assoc, coordinateFactor_step]

private theorem coordinateContribution {r n : ℕ} (j : Fin r) (hj : j.val + 1 ≤ n) :
    (∑ a ∈ fiber r n, (a j : ℚ) * profileFactor (-1) a) =
      (-intensity j) * groupedWeight r (n - (j.val + 1)) := by
  classical
  let unitProfile : Profile r := Finsupp.single j 1
  have hfiltered :
      (∑ a ∈ (fiber r n).filter (fun a => 0 < a j), (a j : ℚ) * profileFactor (-1) a) =
      ∑ a ∈ fiber r n, (a j : ℚ) * profileFactor (-1) a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : 0 < a j
    · simp [ha]
    · simp [Nat.eq_zero_of_not_pos ha]
  rw [← hfiltered, groupedWeight, mul_sum]
  symm
  refine sum_bij (fun a _ => a + unitProfile) ?_ ?_ ?_ ?_
  · intro a ha
    have has := (mem_fiber a).mp ha
    apply mem_filter.mpr
    exact ⟨(mem_fiber _).mpr (by
      rw [size_add, has]
      simp [unitProfile, Nat.sub_add_cancel hj]), by simp [unitProfile]⟩
  · intro a _ b _ hab
    exact add_right_cancel hab
  · intro a ha
    have ha' := mem_filter.mp ha
    have hle : unitProfile ≤ a := Finsupp.single_le_iff.mpr (by omega)
    have hcancel : a - unitProfile + unitProfile = a := tsub_add_cancel_of_le hle
    have hs := congrArg size hcancel
    have hunit : size unitProfile = j.val + 1 := by simp [unitProfile]
    rw [size_add, hunit, (mem_fiber a).mp ha'.1] at hs
    exact ⟨a - unitProfile, (mem_fiber _).mpr (by omega), hcancel⟩
  · intro a _
    simpa [unitProfile, Nat.cast_add] using (profileFactor_step (-1) a j).symm

private theorem coordinateContribution_zero {r n : ℕ} (j : Fin r) (hj : n < j.val + 1) :
    (∑ a ∈ fiber r n, (a j : ℚ) * profileFactor (-1) a) = 0 := by
  apply sum_eq_zero
  intro a ha
  have hle : (j.val + 1) * a j ≤ n := by
    rw [← (mem_fiber a).mp ha]
    exact Finset.single_le_sum
      (f := fun i : Fin r => (i.val + 1) * a i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have haj : a j = 0 := by
    by_contra h
    have hj' : 1 ≤ a j := by omega
    have := Nat.mul_le_mul_left (j.val + 1) hj'
    simp only [mul_one] at this
    omega
  simp [haj]

private theorem size_mul_negative_intensity {r : ℕ} (j : Fin r) :
    (((j.val + 1 : ℕ) : ℚ)) * (-intensity j) = -(1 / 2 : ℚ) := by
  unfold intensity
  rw [Nat.cast_add, Nat.cast_one]
  field_simp

private theorem groupedWeight_step (r n : ℕ) (hn : n ≤ r) :
    (n : ℚ) * groupedWeight r n = -(1 / 2 : ℚ) * ∑ i ∈ range n, groupedWeight r i := by
  classical
  let indices : Finset (Fin r) := univ.filter (fun j => j.val < n)
  calc
    (n : ℚ) * groupedWeight r n = ∑ a ∈ fiber r n, (size a : ℚ) * profileFactor (-1) a := by
      rw [groupedWeight, mul_sum]
      exact sum_congr rfl (fun a ha => by rw [(mem_fiber a).mp ha])
    _ = ∑ j : Fin r, (↑(j.val + 1 : ℕ) : ℚ) *
          (∑ a ∈ fiber r n, (a j : ℚ) * profileFactor (-1) a) := by
      simp only [size, Nat.cast_sum, Nat.cast_mul, sum_mul]
      rw [sum_comm]
      simp_rw [mul_assoc, ← mul_sum]
    _ = ∑ j ∈ indices, -(1 / 2 : ℚ) * groupedWeight r (n - (j.val + 1)) := by
      rw [show indices = univ.filter (fun j : Fin r => j.val < n) by rfl, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : j.val < n
      · rw [if_pos hj, coordinateContribution j (by omega),
          ← mul_assoc, size_mul_negative_intensity]
      · rw [if_neg hj, coordinateContribution_zero j (by omega), mul_zero]
    _ = ∑ i ∈ range n, -(1 / 2 : ℚ) * groupedWeight r (n - (i + 1)) := by
      refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        exact mem_range.mpr (mem_filter.mp hj).2
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro i hi
        have hi' := mem_range.mp hi
        exact ⟨⟨i, hi'.trans_le hn⟩, mem_filter.mpr ⟨mem_univ _, hi'⟩, rfl⟩
      · intro _ _
        rfl
    _ = _ := by
      rw [← mul_sum, ← sum_range_reflect (groupedWeight r) n]
      congr 1
      apply sum_congr rfl
      intro i _
      congr 1
      omega

private theorem signedMoment_partial (n : ℕ) :
    (∑ i ∈ range (n + 1), signedMoment i) = centralMoment n := by
  induction n with
  | zero => simp [signedMoment]
  | succ n ih =>
    rw [sum_range_succ, ih]
    change centralMoment n + (centralMoment (n + 1) - centralMoment n) = _
    ring

private theorem signedMoment_weighted_succ (n : ℕ) :
    ((n : ℚ) + 1) * signedMoment (n + 1) = -(1 / 2 : ℚ) * centralMoment n := by
  change ((n : ℚ) + 1) * (centralMoment (n + 1) - centralMoment n) = _
  rw [mul_sub, centralMoment_step]
  ring

/-- Grouping the signed products of cycle intensities by weighted size
gives the signed central binomial coefficients through the cutoff. -/
theorem groupedWeight_eq_signedMoment (r n : ℕ) (hn : n ≤ r) :
    groupedWeight r n = signedMoment n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [signedMoment]
    | succ n =>
      have hsum :
          (∑ i ∈ range (n + 1), groupedWeight r i) =
            ∑ i ∈ range (n + 1), signedMoment i := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        exact ih i hi' (hi'.le.trans hn)
      have h := groupedWeight_step r (n + 1) hn
      rw [hsum, signedMoment_partial, ← signedMoment_weighted_succ n] at h
      have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by simpa only [Nat.cast_add, Nat.cast_one] using h)

private theorem ratio_add (m s t : ℕ) : ratio m (s + t) = ratio m s * ratio (m - s) t := by
  unfold ratio
  rw [show m - (s + t) = (m - s) - t by omega]
  field_simp [(centralMoment_pos m).ne', (centralMoment_pos (m - s)).ne']

private theorem coordinateFactor_choose (l : ℚ) (u v : ℕ) :
    l ^ (u + v) / ((u + v).factorial : ℚ) *
      (((u + v).choose u : ℚ) * (-1 : ℚ) ^ (u + v - u)) =
      l ^ u / (u.factorial : ℚ) * (((-1 : ℚ) * l) ^ v / (v.factorial : ℚ)) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u v)
  rw [Nat.add_sub_cancel_left] at hnat ⊢
  have hcast : ((u + v).choose u : ℚ) * (u.factorial : ℚ) * (v.factorial : ℚ) =
      ((u + v).factorial : ℚ) := by exact_mod_cast hnat
  have hchoose : ((u + v).choose u : ℚ) / ((u + v).factorial : ℚ) =
      1 / ((u.factorial : ℚ) * (v.factorial : ℚ)) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    simpa [← mul_assoc] using hcast
  calc
    _ = (l ^ (u + v) * (-1 : ℚ) ^ v) *
        (((u + v).choose u : ℚ) / ((u + v).factorial : ℚ)) := by ring
    _ = _ := by
      rw [hchoose, pow_add, mul_pow]
      field_simp

private theorem profileFactor_choose {r : ℕ} (p b : Profile r) :
    profileFactor 1 (p + b) * shiftFactor (-1) p (p + b) =
      profileFactor 1 p * profileFactor (-1) b := by
  simp only [profileFactor, shiftFactor, ← prod_mul_distrib, Finsupp.add_apply, one_mul]
  apply prod_congr rfl
  intro j _
  exact coordinateFactor_choose (intensity j) (p j) (b j)

private theorem inversionSummand_zero {r : ℕ} (m : ℕ) (p a : Profile r) (h : ¬ p ≤ a) :
    targetMoment m a * shiftFactor (-1) p a = 0 := by
  classical
  have hbig : ∃ j, a j < p j := by
    by_contra! hf
    exact h (Finsupp.le_def.mpr hf)
  obtain ⟨j, hj⟩ := hbig
  have hfactor : shiftFactor (-1) p a = 0 := by
    unfold shiftFactor
    apply prod_eq_zero (mem_univ j)
    simp [Nat.choose_eq_zero_of_lt hj]
  simp [hfactor]

private theorem profileSum_translate {r bound : ℕ} (p : Profile r) (hp : size p ≤ bound)
    (f : Profile r → ℚ) :
    (∑ a ∈ (cutoff r bound).filter (fun a => p ≤ a), f a) =
      ∑ b ∈ cutoff r (bound - size p), f (p + b) := by
  classical
  symm
  refine sum_bij (fun b _ => p + b) ?_ ?_ ?_ ?_
  · intro b hb
    refine mem_filter.mpr ⟨(mem_cutoff _).mpr ?_, le_add_right le_rfl⟩
    rw [size_add]
    have := (mem_cutoff b).mp hb
    omega
  · intro a _ b _ he
    exact add_left_cancel he
  · intro a ha
    have ha' := mem_filter.mp ha
    have hcancel : p + (a - p) = a := add_tsub_cancel_of_le ha'.2
    have hsize := congrArg size hcancel
    rw [size_add] at hsize
    have := (mem_cutoff a).mp ha'.1
    exact ⟨a - p, (mem_cutoff _).mpr (by omega), hcancel⟩
  · intro _ _
    rfl

private theorem profileSum_grouped (r q n : ℕ) :
    (∑ b ∈ cutoff r q, profileFactor (-1) b * ratio n (size b)) =
      ∑ u ∈ range (q + 1), groupedWeight r u * ratio n u := by
  classical
  have hgroup := sum_fiberwise_of_maps_to
    (s := cutoff r q) (t := range (q + 1)) (g := size)
    (fun b hb => mem_range.mpr (Nat.lt_succ_of_le ((mem_cutoff b).mp hb)))
    (fun b => profileFactor (-1) b * ratio n (size b))
  refine hgroup.symm.trans ?_
  apply sum_congr rfl
  intro u hu
  have hu' : u ≤ q := Nat.le_of_lt_succ (mem_range.mp hu)
  have he : (cutoff r q).filter (fun b => size b = u) = fiber r u := by
    ext b
    simp only [mem_filter, mem_cutoff, mem_fiber]
    exact ⟨And.right, fun h => ⟨h.trans_le hu', h⟩⟩
  rw [he, groupedWeight, sum_mul]
  exact sum_congr rfl (fun b hb => by rw [(mem_fiber b).mp hb])

/-- The actual multivariate inversion coefficient equals the strictly positive
truncated signed convolution, with the mass already used by the profile removed. -/
theorem profileWeight_eq_truncated_convolution (m r : ℕ) (p : Profile r)
    (hp : size p ≤ r) :
    profileWeight m r p =
      targetMoment m p * ∑ u ∈ range (r - size p + 1),
        signedMoment u * ratio (m - size p) u := by
  classical
  calc
    profileWeight m r p =
        ∑ a ∈ cutoff r r, targetMoment m a * shiftFactor (-1) p a :=
      inversion_coeff_eq_sum _ _ _
    _ = ∑ a ∈ (cutoff r r).filter (fun a => p ≤ a),
        targetMoment m a * shiftFactor (-1) p a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases ha : p ≤ a
      · rw [if_pos ha]
      · rw [if_neg ha, inversionSummand_zero m p a ha]
    _ = ∑ b ∈ cutoff r (r - size p), targetMoment m (p + b) * shiftFactor (-1) p (p + b) :=
      profileSum_translate p hp _
    _ = targetMoment m p *
        ∑ b ∈ cutoff r (r - size p), profileFactor (-1) b * ratio (m - size p) (size b) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      unfold targetMoment
      rw [size_add, ratio_add]
      calc
        _ = (profileFactor 1 (p + b) * shiftFactor (-1) p (p + b)) *
            (ratio m (size p) * ratio (m - size p) (size b)) := by ring
        _ = _ := by rw [profileFactor_choose]; ring
    _ = _ := by
      rw [profileSum_grouped]
      congr 1
      apply sum_congr rfl
      intro u hu
      have hu' : u ≤ r := (Nat.le_of_lt_succ (mem_range.mp hu)).trans (Nat.sub_le _ _)
      rw [groupedWeight_eq_signedMoment r u hu']

theorem profileWeight_pos (m r : ℕ) (hm : r < m) (p : Profile r) (hp : size p ≤ r) :
    0 < profileWeight m r p := by
  rw [profileWeight_eq_truncated_convolution m r p hp]
  have hscale : 0 < targetMoment m p :=
    mul_pos (profileFactor_one_pos p) (div_pos (centralMoment_pos _) (centralMoment_pos _))
  exact positive_central_inversion_weight (m - size p) (r - size p) (targetMoment m p)
    (by omega) hscale

/-- The exact finite short-profile law has positive weights, total weight one,
and matches the binomial moments at every index in the weighted cutoff. -/
theorem explicitProfileLaw (m r : ℕ) (hm : r < m) :
    (∀ p ∈ cutoff r r, 0 < profileWeight m r p) ∧
    (∑ p ∈ cutoff r r, profileWeight m r p) = 1 ∧
    ∀ a ∈ cutoff r r,
      (∑ p ∈ cutoff r r, profileWeight m r p * ∏ j, ((p j).choose (a j) : ℚ)) =
        targetMoment m a :=
  ⟨fun p hp => profileWeight_pos m r hm p ((mem_cutoff p).mp hp), profileWeight_sum m r,
    fun a ha => profileWeight_moments m r a ((mem_cutoff a).mp ha)⟩

end MatchingProfileLaw
