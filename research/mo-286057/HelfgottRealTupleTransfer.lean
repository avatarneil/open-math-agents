import HelfgottAlternatingGiant
import MatchingRationalSupport
import Mathlib.Topology.Order.Compact

/-!
# Strict bounds for real tuple laws

A feasible probability vector is the midpoint of a rational feasible vector
and another real feasible vector. At a minimum of a linear objective, both
endpoints therefore have the same value as the midpoint. Applying this
in each coordinate preserves strict bounds for bilinear objectives.
-/

namespace HelfgottRealTupleTransfer

open scoped BigOperators Classical

/-- Probability simplex cut out by weak rational linear inequalities. -/
def Feasible {K A J : Type*} [Field K] [LinearOrder K] [Fintype A]
    (coeff : J → A → ℚ) (rhs : J → ℚ) (w : A → K) : Prop :=
  (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
    ∀ j, (∑ a, (coeff j a : K) * w a) ≤ (rhs j : K)

private theorem feasible_cast {A J : Type*} [Fintype A]
    {coeff : J → A → ℚ} {rhs : J → ℚ} {q : A → ℚ} (hq : Feasible coeff rhs q) :
    Feasible coeff rhs (fun a => (q a : ℝ)) := by
  refine ⟨fun a => ?_, ?_, fun j => ?_⟩
  · dsimp only
    exact_mod_cast hq.1 a
  · dsimp only
    exact_mod_cast hq.2.1
  · dsimp only
    exact_mod_cast hq.2.2 j

private theorem exists_bounded_functional (S : Finset ℝ) (hS : ∀ s ∈ S, 0 ≤ s) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ s ∈ S, 0 ≤ f s ∧ (f s : ℝ) ≤ 2 * s := by
  classical
  have bounds (s : ℝ) (hs : 0 < s) : ∃ r : ℚ, s < r ∧ (r : ℝ) < 2 * s :=
    exists_rat_btwn (by linarith)
  let r (s : ℝ) : ℚ := if hs : 0 < s then (bounds s hs).choose else 0
  have hr (s : ℝ) (hs : 0 < s) : s < (r s : ℝ) ∧ (r s : ℝ) < 2 * s := by
    simpa only [r, dif_pos hs] using (bounds s hs).choose_spec
  let P := S.filter (0 < ·)
  obtain ⟨f, hf, hfpos⟩ := MatchingRationalSupport.exists_functional_positive
    (P ∪ P.image (fun s => (r s : ℝ) - s)) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact sub_pos.mpr (hr s (Finset.mem_filter.mp hs).2).1)
  refine ⟨f, hf, fun s hs => ?_⟩
  rcases (hS s hs).eq_or_lt with h | h
  · simp [← h]
  have hP : s ∈ P := Finset.mem_filter.mpr ⟨hs, h⟩
  have hupper := hfpos _ (Finset.mem_union_right P (Finset.mem_image_of_mem _ hP))
  have hfix : f (r s : ℝ) = r s := by
    simpa [hf] using f.map_smul (r s) (1 : ℝ)
  rw [map_sub, hfix] at hupper
  exact ⟨(hfpos s (Finset.mem_union_left _ hP)).le,
    ((show (f s : ℝ) < (r s : ℝ) by exact_mod_cast sub_pos.mp hupper).trans
      (hr s h).2).le⟩

private theorem sum_reflection {A : Type*} [Fintype A] (c x y : A → ℝ) :
    (∑ a, c a * (2 * x a - y a)) = 2 * (∑ a, c a * x a) - ∑ a, c a * y a := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Find a rational feasible vector whose reflection across the given real
vector is also feasible. The bounds on the functional apply to coordinates
and inequality slacks, including slacks that vanish. -/
theorem rational_reflection {A J : Type*} [Fintype A] [Fintype J]
    (coeff : J → A → ℚ) (rhs : J → ℚ) (w : A → ℝ) (hw : Feasible coeff rhs w) :
    ∃ q : A → ℚ, Feasible coeff rhs q ∧
      Feasible coeff rhs (fun a => 2 * w a - (q a : ℝ)) := by
  classical
  let slack (j : J) : ℝ := rhs j - ∑ a, (coeff j a : ℝ) * w a
  obtain ⟨f, hf, hb⟩ := exists_bounded_functional
    (Finset.univ.image w ∪ Finset.univ.image slack) (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
        exact hw.1 a
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
        exact sub_nonneg.mpr (hw.2.2 j))
  have hfix (r : ℚ) : f (r : ℝ) = r := by
    simpa [hf] using f.map_smul r (1 : ℝ)
  let q (a : A) := f (w a)
  have hqsum : ∑ a, q a = 1 := by rw [← map_sum f, hw.2.1, hf]
  have hq (a : A) := hb _ (Finset.mem_union_left (Finset.univ.image slack)
    (Finset.mem_image_of_mem w (Finset.mem_univ a)))
  have hs (j : J) :
      0 ≤ rhs j - ∑ a, coeff j a * q a ∧
        ((rhs j - ∑ a, coeff j a * q a : ℚ) : ℝ) ≤ 2 * slack j := by
    have he : f (slack j) = rhs j - ∑ a, coeff j a * q a := by
      simp only [slack, map_sub, map_sum, hfix, ← Rat.smul_def, LinearMap.map_smul,
        smul_eq_mul, q]
    rw [← he]
    exact hb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem slack (Finset.mem_univ j)))
  have hsum : (∑ a, (q a : ℝ)) = 1 := by exact_mod_cast hqsum
  refine ⟨q, ⟨fun a => (hq a).1, hqsum, fun j => sub_nonneg.mp (hs j).1⟩,
    ⟨fun a => sub_nonneg.mpr (hq a).2, ?_, ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.1, hsum]
    norm_num
  · intro j
    have h := (hs j).2
    push_cast at h
    rw [sum_reflection (fun a => (coeff j a : ℝ)) w (fun a => (q a : ℝ))]
    dsimp only [slack] at h
    linarith

private theorem compact_feasible {A J : Type*} [Fintype A]
    (coeff : J → A → ℚ) (rhs : J → ℚ) :
    IsCompact {w : A → ℝ | Feasible coeff rhs w} := by
  classical
  have hclosed : IsClosed {w : A → ℝ | Feasible coeff rhs w} := by
    have he : {w : A → ℝ | Feasible coeff rhs w} =
        (⋂ a, {w : A → ℝ | 0 ≤ w a}) ∩
        ({w : A → ℝ | (∑ a, w a) = 1} ∩
        ⋂ j, {w : A → ℝ | (∑ a, (coeff j a : ℝ) * w a) ≤ (rhs j : ℝ)}) := by
      ext w
      simp [Feasible]
    rw [he]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      ((isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a)
        continuous_const).inter (isClosed_iInter fun j =>
        isClosed_le (continuous_finsetSum _ fun a _ =>
          continuous_const.mul (continuous_apply a)) continuous_const))
  apply isCompact_Icc.of_isClosed_subset hclosed
  intro w hw
  change Feasible coeff rhs w at hw
  refine ⟨hw.1, fun a => ?_⟩
  change w a ≤ 1
  rw [← hw.2.1]
  exact Finset.single_le_sum (f := w) (fun i _ => hw.1 i) (Finset.mem_univ a)

/-- Any real linear objective on a nonempty rational probability polytope
attains its minimum at a rational vector. The objective coefficients
may be real, as needed when the other coordinates are fixed. -/
theorem exists_rational_minimizer {A J : Type*} [Fintype A] [Fintype J]
    (coeff : J → A → ℚ) (rhs : J → ℚ) (c : A → ℝ)
    (w : A → ℝ) (hw : Feasible coeff rhs w) :
    ∃ q : A → ℚ, Feasible coeff rhs q ∧ ∀ v : A → ℝ, Feasible coeff rhs v →
      (∑ a, c a * (q a : ℝ)) ≤ ∑ a, c a * v a := by
  classical
  let obj (v : A → ℝ) := ∑ a, c a * v a
  have hc : Continuous obj :=
    continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)
  obtain ⟨m, hm, hmin⟩ := (compact_feasible coeff rhs).exists_isMinOn ⟨w, hw⟩ hc.continuousOn
  obtain ⟨q, hq, href⟩ := rational_reflection coeff rhs m hm
  have hcast := feasible_cast hq
  have he : obj (fun a => 2 * m a - (q a : ℝ)) = 2 * obj m - obj (fun a => (q a : ℝ)) := by
    exact sum_reflection c m (fun a => (q a : ℝ))
  have hleft : obj m ≤ obj (fun a => (q a : ℝ)) := hmin hcast
  have hright : obj m ≤ obj (fun a => 2 * m a - (q a : ℝ)) := hmin href
  rw [he] at hright
  have heq : obj (fun a => (q a : ℝ)) = obj m := by linarith
  exact ⟨q, hq, fun v hv => heq.le.trans (hmin hv)⟩

/-- Transfer a strict bound for any finite family of probability polytopes.
Each coordinate section of the objective must be a real linear form, with
coefficients that may depend on all the other coordinates. -/
theorem strict_coordinatewise_linear_transfer {I : Type*} [Fintype I]
    {A J : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
    (coeff : ∀ i, J i → A i → ℚ) (rhs : ∀ i, J i → ℚ)
    (obj : (∀ i, A i → ℝ) → ℝ)
    (hlinear : ∀ (v : ∀ i, A i → ℝ) (i : I), ∃ c : A i → ℝ,
      ∀ u : ∀ j, A j → ℝ, (∀ j, j ≠ i → u j = v j) →
        obj u = ∑ a, c a * u i a)
    (bound : ℝ)
    (hq : ∀ q : ∀ i, A i → ℚ, (∀ i, Feasible (coeff i) (rhs i) (q i)) →
      bound < obj (fun i a => (q i a : ℝ)))
    (x : ∀ i, A i → ℝ) (hx : ∀ i, Feasible (coeff i) (rhs i) (x i)) :
    bound < obj x := by
  classical
  have step (s : Finset I) :
      ∃ v : ∀ i, A i → ℝ, (∀ i, Feasible (coeff i) (rhs i) (v i)) ∧
        obj v ≤ obj x ∧ ∀ i ∈ s, ∃ q : A i → ℚ,
          Feasible (coeff i) (rhs i) q ∧ v i = fun a => (q a : ℝ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, le_rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
      obtain ⟨v, hv, hle, hrat⟩ := ih
      obtain ⟨c, hc⟩ := hlinear v i
      obtain ⟨q, hq', hmin⟩ := exists_rational_minimizer (coeff i) (rhs i) c (v i) (hv i)
      let u := Function.update v i (fun a => (q a : ℝ))
      have hui : u i = fun a => (q a : ℝ) := Function.update_self i _ _
      have huj (j : I) (hj : j ≠ i) : u j = v j := Function.update_of_ne hj _ _
      have hqc := feasible_cast hq'
      refine ⟨u, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          rwa [hui]
        · rw [huj j hj]
          exact hv j
      · apply le_trans _ hle
        rw [hc u huj, hc v (fun _ _ => rfl), hui]
        exact hmin (v i) (hv i)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨q, hq', hui⟩
        · rw [huj j (fun he => hi (he ▸ hj))]
          exact hrat j hj
  obtain ⟨v, _, hv, hrat⟩ := step Finset.univ
  choose q hq' he using fun i => hrat i (Finset.mem_univ i)
  have hve : v = fun i a => (q i a : ℝ) := funext he
  rw [hve] at hv
  exact (hq q hq').trans_le hv

/-- A strict rational lower bound for a bilinear form on two rational
probability polytopes holds on the corresponding real polytopes. -/
theorem strict_bilinear_transfer {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (ca : I → A → ℚ) (ra : I → ℚ) (cb : J → B → ℚ) (rb : J → ℚ)
    (kernel : A → B → ℚ) (bound : ℚ)
    (hq : ∀ p : A → ℚ, ∀ q : B → ℚ, Feasible ca ra p → Feasible cb rb q →
      bound < ∑ a, ∑ b, kernel a b * p a * q b)
    (x : A → ℝ) (y : B → ℝ) (hx : Feasible ca ra x) (hy : Feasible cb rb y) :
    (bound : ℝ) < ∑ a, ∑ b, (kernel a b : ℝ) * x a * y b := by
  classical
  let obj (p : A → ℝ) (q : B → ℝ) := ∑ a, ∑ b, (kernel a b : ℝ) * p a * q b
  have hl (p : A → ℝ) (q : B → ℝ) :
      obj p q = ∑ a, (∑ b, (kernel a b : ℝ) * q b) * p a := by
    simp only [obj, Finset.sum_mul]
    congr 1
    funext a
    congr 1
    funext b
    ring
  have hr (p : A → ℝ) (q : B → ℝ) :
      obj p q = ∑ b, (∑ a, (kernel a b : ℝ) * p a) * q b := by
    simp only [obj, Finset.sum_mul]
    exact Finset.sum_comm
  obtain ⟨p, hp, hpx⟩ := exists_rational_minimizer ca ra
    (fun a => ∑ b, (kernel a b : ℝ) * y b) x hx
  obtain ⟨q, hq', hqy⟩ := exists_rational_minimizer cb rb
    (fun b => ∑ a, (kernel a b : ℝ) * (p a : ℝ)) y hy
  have hpq : (bound : ℝ) < obj (fun a => (p a : ℝ)) (fun b => (q b : ℝ)) := by
    dsimp only [obj]
    exact_mod_cast hq p q hp hq'
  have hleft : obj (fun a => (p a : ℝ)) y ≤ obj x y := by
    rw [hl, hl]
    exact hpx x hx
  have hright : obj (fun a => (p a : ℝ)) (fun b => (q b : ℝ)) ≤
      obj (fun a => (p a : ℝ)) y := by
    rw [hr, hr]
    exact hqy y hy
  exact hpq.trans_le (hright.trans hleft)

end HelfgottRealTupleTransfer

namespace HelfgottRealTupleTransfer

open MatchingConfigurationLaw (Marked)
open MatchingApproximateCopies (RelativeAt RelativeUpTo tupleMass)
open scoped BigOperators Classical

private abbrev TupleRow (V : Type*) (k : ℕ) :=
  Σ t : Fin (k + 1), Marked V t.val × Marked V t.val

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def tupleCoeff (k : ℕ)
    (j : TupleRow V k × Bool) (g : Equiv.Perm V) : ℚ :=
  if g • j.1.2.1 = j.1.2.2 then (if j.2 then 1 else -1) else 0

private def tupleRhs (k : ℕ) (ε : ℚ) (j : TupleRow V k × Bool) : ℚ :=
  if j.2 then (1 + ε) / ((Fintype.card V).descFactorial j.1.1.val : ℚ)
  else -((1 - ε) / ((Fintype.card V).descFactorial j.1.1.val : ℚ))

private theorem tuple_constraints_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k : ℕ) (ε : ℚ) (w : Equiv.Perm V → K) :
    (∀ j : TupleRow V k × Bool,
      (∑ g, (tupleCoeff k j g : K) * w g) ≤ (tupleRhs k ε j : K)) ↔
      RelativeUpTo k (ε : K) w := by
  have upper (j : TupleRow V k) :
      ((∑ g, (tupleCoeff k (j, true) g : K) * w g) ≤ (tupleRhs k ε (j, true) : K)) ↔
        tupleMass w j.2.1 j.2.2 ≤ (1 + (ε : K)) / ((Fintype.card V).descFactorial j.1.val : K) := by
    simp [tupleCoeff, tupleRhs, tupleMass, apply_ite (Rat.cast : ℚ → K), ite_mul]
  have lower (j : TupleRow V k) :
      ((∑ g, (tupleCoeff k (j, false) g : K) * w g) ≤ (tupleRhs k ε (j, false) : K)) ↔
        (1 - (ε : K)) / ((Fintype.card V).descFactorial j.1.val : K) ≤ tupleMass w j.2.1 j.2.2 := by
    have he : (∑ g, (tupleCoeff k (j, false) g : K) * w g) = -tupleMass w j.2.1 j.2.2 := by
      rw [tupleMass, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : g • j.2.1 = j.2.2 <;> simp [tupleCoeff, hg]
    rw [he]
    simp [tupleRhs]
  constructor
  · intro h t ht x y
    let j : TupleRow V k := ⟨⟨t, Nat.lt_succ_of_le ht⟩, x, y⟩
    exact ⟨(lower j).mp (h (j, false)), (upper j).mp (h (j, true))⟩
  · intro h j
    have hj := h _ (Nat.le_of_lt_succ j.1.1.isLt) j.1.2.1 j.1.2.2
    obtain ⟨j, flag⟩ := j
    cases flag
    · exact (lower j).mpr hj.1
    · exact (upper j).mpr hj.2

end HelfgottRealTupleTransfer

namespace HelfgottAlternatingGiant

open MatchingApproximateCopies (RelativeUpTo)
open HelfgottRealTupleTransfer
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- The two-image giant bound for independent real probability laws at
individual relative error at most `1/16` through tuple size 100. -/
theorem two_images_giant_037_real (G : SimpleGraph V) (noIsolated : ∀ x, ∃ y, G.Adj x y)
    (hN : 1000000 ≤ Fintype.card V)
    (hLarge : (3 / 100 : ℝ) * Fintype.card V ≤
      ((Finset.univ.filter fun x => (98 + 10 * Real.sqrt (Fintype.card V : ℝ)) ≤
        ((component G x).card : ℝ)).card : ℝ))
    (wR wB : Equiv.Perm V → ℝ)
    (hwR₀ : ∀ q, 0 ≤ wR q) (hwB₀ : ∀ q, 0 ≤ wB q)
    (hwR₁ : ∑ q, wR q = 1) (hwB₁ : ∑ q, wB q = 1)
    (hwR : RelativeUpTo 100 (1 / 16 : ℝ) wR)
    (hwB : RelativeUpTo 100 (1 / 16 : ℝ) wB) :
    (37 / 1000 : ℝ) <
      ∑ r, ∑ b, if ∃ x, (9 / 10 : ℝ) <
        ((component (G.map r.toEmbedding ⊔ G.map b.toEmbedding) x).card : ℝ) /
          Fintype.card V then wR r * wB b else 0 := by
  classical
  let giant (r b : Equiv.Perm V) : Prop :=
    ∃ x, (9 / 10 : ℚ) <
      ((component (G.map r.toEmbedding ⊔ G.map b.toEmbedding) x).card : ℚ) / Fintype.card V
  let kernel (r b : Equiv.Perm V) : ℚ := if giant r b then 1 else 0
  let c := tupleCoeff (V := V) 100
  let d := tupleRhs (V := V) 100 (1 / 16)
  have hRel := tuple_constraints_iff (V := V) (K := ℝ) 100 (1 / 16)
  have hR : Feasible c d wR := ⟨hwR₀, hwR₁, (hRel wR).mpr (by push_cast; exact hwR)⟩
  have hB : Feasible c d wB := ⟨hwB₀, hwB₁, (hRel wB).mpr (by push_cast; exact hwB)⟩
  have hLargeQ : (3 / 100 : ℚ) * Fintype.card V ≤
      ((Finset.univ.filter fun x => (98 + 10 * Real.sqrt (Fintype.card V : ℝ)) ≤
        ((component G x).card : ℝ)).card : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hLarge
  have hStrict := strict_bilinear_transfer c d c d kernel (37 / 1000)
    (fun p q hp hq => by
      have hp' : RelativeUpTo 100 (1 / 16 : ℚ) p :=
        (tuple_constraints_iff 100 (1 / 16) p).mp hp.2.2
      have hq' : RelativeUpTo 100 (1 / 16 : ℚ) q :=
        (tuple_constraints_iff 100 (1 / 16) q).mp hq.2.2
      have h := two_images_giant_037 G noIsolated hN hLargeQ p q hp.1 hq.1 hp.2.1 hq.2.1
        (1 / 16) (1 / 16) (by norm_num) (by norm_num) le_rfl le_rfl hp' hq'
      simpa only [ite_mul, one_mul, zero_mul, kernel, giant] using h)
    wR wB hR hB
  push_cast at hStrict
  convert hStrict using 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  have he : giant r b ↔ ∃ x, (9 / 10 : ℝ) <
      ((component (G.map r.toEmbedding ⊔ G.map b.toEmbedding) x).card : ℝ) /
        Fintype.card V := by
    unfold giant
    apply exists_congr
    intro x
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_lt (K := ℝ) (p := (9 / 10 : ℚ))
        (q := ((component (G.map r.toEmbedding ⊔ G.map b.toEmbedding) x).card : ℚ) /
          Fintype.card V)).symm
  simp only [← he, kernel, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
    ite_mul, one_mul, zero_mul]

end HelfgottAlternatingGiant
