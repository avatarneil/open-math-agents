import MatchingEmbeddingTransport
import MatchingCycleEmbeddings
import MatchingSharpLaw
import MatchingMeanTransport

/-! # Exact short-cycle moments of a uniform perfect matching

Count copies of a labelled source matching with prescribed cycle lengths in
two ways. Its red pairs can be placed first and its blue pairs completed,
or its cycles can be assigned to distinct target cycles of equal length,
with a choice of one initial vertex per cycle.
-/

namespace MatchingSharpMoments

open MatchingConfigurationLaw (Matching)
open MatchingConcreteSurgery (Vertices)
open MatchingProfileLaw (Profile size)
open MatchingEmbeddingTransport MatchingUniformEmbeddingLaw MatchingSharpLaw
open scoped BigOperators Classical

theorem copies_profile {m r : ℕ} (a : Profile r) (B : Matching (Vertices m)) :
    copies (profileMatching a) B = ∏ j : Fin r,
      (referenceShort B j).descFactorial (a j) * (2 * (j.val + 1)) ^ a j := by
  classical
  let S := profileModel a
  let T := referenceModel B
  let f (j : Fin r) := 2 * (j.val + 1)
  let H (L : ℕ) := (Nat.card {i // T.evenLength i = L}).descFactorial
    (Nat.card {i // S.evenLength i = L}) * L ^ Nat.card {i // S.evenLength i = L}
  have hinj : Function.Injective f := fun x y h => Fin.ext (by dsimp [f] at h; omega)
  have hS (j : Fin r) : Nat.card {i // S.evenLength i = f j} = a j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change MatchingHomPolynomial.shortCount S.evenLength j = a j
    rw [MatchingHomPolynomial.shortCount_eq_lengths_count]
    exact profileModel_lengths_count a j
  have hT (j : Fin r) : Nat.card {i // T.evenLength i = f j} = referenceShort B j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hsub : MatchingCycleEmbeddings.lengthSet S.evenLength ⊆ Finset.univ.image f := by
    rintro L hL
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hL
    have hi : S.widths.get i ∈ profileWidths a := List.get_mem _ _
    obtain ⟨j,_,hj⟩ := mem_profileWidths.mp hi
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by
      change 2 * (j.val + 1) = 2 * S.widths.get i
      rw [hj]⟩
  calc
    copies (profileMatching a) B =
        Nat.card (MatchingCycleEmbeddings.Emb S.evenLength T.evenLength) :=
      copies_eq_natCard_hom S T
    _ = ∏ L ∈ MatchingCycleEmbeddings.lengthSet S.evenLength, H L :=
      MatchingCycleEmbeddings.card_emb _ _ (fun i => ⟨_,rfl⟩) (fun i => ⟨_,rfl⟩)
    _ = ∏ L ∈ Finset.univ.image f, H L := by
      apply Finset.prod_subset hsub
      intro L _ hL
      let : IsEmpty {i // S.evenLength i = L} :=
        ⟨fun i => hL (Finset.mem_image.mpr ⟨i.val, Finset.mem_univ _, i.property⟩)⟩
      simp [H, Nat.card_eq_fintype_card]
    _ = _ := by
      rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
      exact Finset.prod_congr rfl fun j _ => by simp only [H, hS, hT, f]

theorem cast_copies_profile {m r : ℕ} (a : Profile r) (B : Matching (Vertices m)) :
    (∏ j : Fin r, (2 * ((j.val : ℚ) + 1)) ^ a j) *
      (∏ j : Fin r, ((referenceShort B j).descFactorial (a j) : ℚ)) =
        (copies (profileMatching a) B : ℚ) := by
  rw [copies_profile, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  push_cast
  exact mul_comm _ _

theorem uniform_falling_moments {m r : ℕ} (hm : r ≤ m) : UniformFallingMoments m r := by
  intro a ha
  refine MatchingEmbeddingMoment.remove_root_choices a _ _ ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  calc
    _ = (∑ B : Matching (Vertices m), (copies (profileMatching a) B : ℚ)) /
        Fintype.card (Matching (Vertices m)) := by
      exact congrArg (fun z : ℚ => z / Fintype.card (Matching (Vertices m)))
        (Finset.sum_congr rfl (fun B _ => cast_copies_profile a B))
    _ = _ := MatchingMeanTransport.uniform_copies_ratio (m := m) (ha.trans hm) (profileMatching a)

theorem sharp_matching_law (m k : ℕ) (hm : (k / 2 + 1)^2 - 1 ≤ m) :
    ∃ law : Equiv.Perm (Vertices m) → ℚ,
      (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧ MatchingCounterexample.ExactUpTo k law ∧
        MatchingGraphComponents.BoundedLaw (MatchingCounterexample.fixed m) law (2 * (k/2+2)) := by
  apply MatchingSharpLaw.sharp_matching_law m k hm
  apply UniformFallingMoments.binomial
  apply uniform_falling_moments
  have h : k / 2 ≤ (k / 2 + 1)^2 - 1 := by
    rw [pow_two, Nat.add_mul, Nat.mul_add]
    omega
  exact h.trans hm

end MatchingSharpMoments
