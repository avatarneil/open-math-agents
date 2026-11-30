import MatchingTupleObservables
import MatchingUniformEmbeddingLaw
import MatchingSharpLower

/-!
# Prescribed matching copies are determined by exact tuple marginals

An embedding of a prescribed red/blue overlay on `2t` vertices asks only
about the inverse images of one marked `2t`-tuple. The expected number of
such embeddings under an exact law therefore equals the expectation for
a uniformly sampled perfect matching.
-/

open scoped BigOperators Classical
open Finset

namespace MatchingExactEmbeddings

open MatchingConfigurationLaw (Matching Marked marked_card)
open MatchingCounterexample (ExactUpTo fixed)
open MatchingPrescribedEdges (RedEmb)
open MatchingUniformEmbeddingLaw (copies)
open MatchingTupleObservables (realizes mean_realizes)

def uniformWeight (V : Type*) [Fintype V] [DecidableEq V] : Equiv.Perm V → ℚ :=
  fun _ => 1 / (Fintype.card (Equiv.Perm V) : ℚ)

private theorem marked_trans {V : Type*} {n : ℕ} (x y : Marked V n) :
    ∃ g : Equiv.Perm V, g • x = y := by
  obtain ⟨g,h⟩ := Equiv.Perm.exists_extending_pair _ _ x.embedding.injective y.embedding.injective
  refine ⟨g, ?_⟩
  cases x with | mk xf =>
    cases y with | mk yf =>
      exact congrArg Marked.mk (Function.Embedding.ext h : xf.trans g.toEmbedding = yf)

/-- The literal uniform distribution over permutations is exact for every tuple size. -/
theorem uniformWeight_exact {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    ExactUpTo k (uniformWeight V) := by
  classical
  intro n _ x y
  let fiber (u : Marked V n) :=
    (univ : Finset (Equiv.Perm V)).filter (fun g => g • x = u)
  have hcards (u : Marked V n) : (fiber u).card = (fiber y).card := by
    obtain ⟨a,ha⟩ := marked_trans u y
    apply Finset.card_nbij' (fun g => a * g) (fun g => a⁻¹ * g)
    · intro g hg
      have h := (mem_filter.mp hg).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, h, ha]⟩
    · intro g hg
      have h := (mem_filter.mp hg).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, h, ← ha, inv_smul_smul]⟩
    · intro g _
      exact inv_mul_cancel_left _ _
    · intro g _
      exact mul_inv_cancel_left _ _
  have htotal : Fintype.card (Equiv.Perm V) = Fintype.card (Marked V n) * (fiber y).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise
      (f := fun g : Equiv.Perm V => g • x) (t := univ)]
    · change (∑ u : Marked V n, (fiber u).card) = _
      simp [hcards]
    · exact fun _ _ => mem_univ _
  obtain ⟨a,ha⟩ := marked_trans x y
  have hny : ((fiber y).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (mem_filter.mpr ⟨mem_univ a,ha⟩))
  rw [← sum_filter]
  change (∑ _g ∈ fiber y, uniformWeight V _g) =
    1 / ((Fintype.card V).descFactorial n : ℚ)
  simp only [uniformWeight, sum_const, nsmul_eq_mul, htotal, Nat.cast_mul, ← marked_card (V := V)]
  rw [mul_one_div, mul_comm ((Fintype.card (Marked V n) : ℚ))]
  simpa only [mul_one] using
    (mul_div_mul_left (1 : ℚ) (Fintype.card (Marked V n) : ℚ) hny)

private noncomputable def vertexLabels (t : ℕ) : Fin (2 * t) ≃ Fin t × Bool :=
  (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])).symm

private theorem edge_test_agrees {m t : ℕ} (C : Matching (Fin t × Bool))
    (B : Matching (Fin m × Bool)) (e : RedEmb t m) :
    let v := vertexLabels t
    let y : Marked (Fin m × Bool) (2 * t) := ⟨v.toEmbedding.trans e.val⟩
    let p := fun i => v.symm (C.val (v i))
    realizes B p y ↔ ∀ x, B.val (e.val x) = e.val (C.val x) := by
  dsimp only
  unfold realizes
  constructor
  · intro h x
    obtain ⟨i,rfl⟩ := (vertexLabels t).surjective x
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      using h i
  · intro h i
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      using h (vertexLabels t i)

private theorem mean_one_copy {m t k : ℕ} (hkt : 2 * t ≤ k)
    (C : Matching (Fin t × Bool)) (e : RedEmb t m)
    {w : Equiv.Perm (Fin m × Bool) → ℚ} (hw : ExactUpTo k w) :
    (∑ g : Equiv.Perm (Fin m × Bool),
      if ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x) then w g else 0) =
        ∑ g : Equiv.Perm (Fin m × Bool),
          if ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x)
          then uniformWeight (Fin m × Bool) g else 0 := by
  classical
  let v := vertexLabels t
  let y : Marked (Fin m × Bool) (2 * t) := ⟨v.toEmbedding.trans e.val⟩
  let p := fun i => v.symm (C.val (v i))
  have h := mean_realizes hw hkt (fixed m) p y
  have hU := mean_realizes (uniformWeight_exact (V := Fin m × Bool) k) hkt (fixed m) p y
  simpa only [show ∀ g : Equiv.Perm (Fin m × Bool), realizes (g • fixed m) p y ↔
    ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x) from
      fun g => edge_test_agrees C (g • fixed m) e] using h.trans hU.symm

private theorem sum_copies_as_events {m t : ℕ} (C : Matching (Fin t × Bool))
    (w : Equiv.Perm (Fin m × Bool) → ℚ) :
    (∑ g, w g * (copies C (g • fixed m) : ℚ)) =
      ∑ e : RedEmb t m, ∑ g : Equiv.Perm (Fin m × Bool),
        if ∀ x, (g • fixed m).val (e.val x) = e.val (C.val x) then w g else 0 := by
  classical
  have hcopy (B : Matching (Fin m × Bool)) :
      (copies C B : ℚ) =
        ∑ e : RedEmb t m, if ∀ x, B.val (e.val x) = e.val (C.val x) then 1 else 0 := by
    unfold copies
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    simp
  simp_rw [hcopy, mul_sum, mul_ite, mul_one, mul_zero]
  exact sum_comm

/-- Every exact tuple law has the uniform-matching expectation for prescribed copies. -/
theorem expected_copies_eq_uniform {m t k : ℕ} (hkt : 2 * t ≤ k)
    (C : Matching (Fin t × Bool)) {w : Equiv.Perm (Fin m × Bool) → ℚ}
    (hw : ExactUpTo k w) :
    (∑ g, w g * (copies C (g • fixed m) : ℚ)) =
      (∑ B : Matching (Fin m × Bool), (copies C B : ℚ)) /
        Fintype.card (Matching (Fin m × Bool)) := by
  calc
    _ = ∑ g, uniformWeight (Fin m × Bool) g * (copies C (g • fixed m) : ℚ) := by
      rw [sum_copies_as_events C w, sum_copies_as_events C (uniformWeight _)]
      exact sum_congr rfl (fun e _ => mean_one_copy hkt C e hw)
    _ = _ := by
      simp only [uniformWeight, one_div_mul_eq_div]
      rw [← sum_div]
      exact MatchingUniformImage.expectation_canonical (m := m) (fun B => (copies C B : ℚ))

open MatchingProfileLaw (Profile size)
open MatchingSharpLaw (referenceShort)
open MatchingSharpLower (UniformFirstMomentTransfer widthCount widthCount_eq_referenceShort)

set_option maxHeartbeats 800000 in
/-- The copy formula for profile matchings transfers all first cycle moments
of widths at most `r` from the uniform matching law to any exact permutation law. -/
theorem uniformFirstMomentTransfer {m r k : ℕ} (hrk : 2 * r ≤ k)
    (source : (a : Profile r) → Matching (Fin (size a) × Bool))
    (hcopies : ∀ (a : Profile r) (B : Matching (Fin m × Bool)),
      copies (source a) B =
        ∏ j : Fin r, (referenceShort B j).descFactorial (a j) * (2 * (j.val + 1)) ^ a j)
    {w : Equiv.Perm (Fin m × Bool) → ℚ} (hw : ExactUpTo k w) :
    UniformFirstMomentTransfer m r w := by
  classical
  intro j hj
  obtain ⟨hj₁, hjr⟩ := mem_Icc.mp hj
  let i : Fin r := ⟨j - 1, by omega⟩
  have hi : i.val + 1 = j := by dsimp [i]; omega
  let a : Profile r := Finsupp.single i 1
  have ha : size a = j := by
    rw [show a = Finsupp.single i 1 from rfl, MatchingProfileLaw.size_single, mul_one, hi]
  have hcopy (B : Matching (Fin m × Bool)) :
      copies (source a) B = (2 * j) * widthCount B j := by
    rw [hcopies, Finset.prod_eq_single i]
    · rw [show a i = 1 by simp [a], Nat.descFactorial_one, pow_one,
        ← widthCount_eq_referenceShort, hi, mul_comm]
    · intro l _ hl
      have hz : a l = 0 := Finsupp.single_eq_of_ne hl
      simp [hz]
    · simp
  have hmean := expected_copies_eq_uniform
    (m := m) (t := size a) (k := k)
    (show 2 * size a ≤ k by rw [ha]; omega) (source a) hw
  simp only [hcopy, Nat.cast_mul, Nat.cast_ofNat] at hmean
  let q : ℚ := 2 * j
  have hq : q ≠ 0 := by dsimp [q]; positivity
  apply mul_left_cancel₀ hq
  rw [mul_sum, ← mul_div_assoc, mul_sum]
  calc
    _ = ∑ g, w g * (q * (widthCount (g • fixed m) j : ℚ)) := by
      exact sum_congr rfl fun g _ => by ring
    _ = _ := hmean

end MatchingExactEmbeddings
