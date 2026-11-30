import MatchingPermutationLaw
import MatchingTupleExtension
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-! # From matching-pattern probabilities to exactly uniform permutation tuples -/

namespace MatchingConfigurationLaw

open scoped BigOperators Classical

abbrev Matching (V : Type*) := {p : V → V // Function.Involutive p ∧ ∀ v, p v ≠ v}

def relabel {V : Type*} (g : Equiv.Perm V) (M : Matching V) : Matching V :=
  ⟨fun v => g (M.val (g.symm v)), by
    constructor
    · intro v
      simp [M.property.1 _]
    · intro v h
      have he := congrArg g.symm h
      simp only [Equiv.symm_apply_apply] at he
      exact M.property.2 _ he⟩

instance matchingAction {V : Type*} : MulAction (Equiv.Perm V) (Matching V) where
  smul := relabel
  one_smul _ := by apply Subtype.ext; rfl
  mul_smul _ _ _ := by apply Subtype.ext; rfl

/-- Using a distinct type keeps this action separate from other actions on embeddings. -/
structure Marked (V : Type*) (t : ℕ) where
  embedding : Fin t ↪ V

private def markedEquiv (V : Type*) (t : ℕ) : Marked V t ≃ (Fin t ↪ V) where
  toFun := Marked.embedding
  invFun := Marked.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {V : Type*} [Fintype V] {t : ℕ} : Fintype (Marked V t) := by
  classical
  exact Fintype.ofEquiv _ (markedEquiv V t).symm

instance {V : Type*} {t : ℕ} : MulAction (Equiv.Perm V) (Marked V t) where
  smul g x := ⟨x.embedding.trans g.toEmbedding⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {V : Type*} [Fintype V] {t : ℕ}

theorem marked_card : Fintype.card (Marked V t) = (Fintype.card V).descFactorial t := by
  classical
  rw [Fintype.card_congr (markedEquiv V t), Fintype.card_embedding_eq, Fintype.card_fin]

def samePattern (R B : Matching V) (x y : Marked V t) : Prop :=
  ∀ i j, R.val (x.embedding i) = x.embedding j ↔ B.val (y.embedding i) = y.embedding j

omit [Fintype V] in
private theorem conjugates_iff (g : Equiv.Perm V) (R B : Matching V) :
    g • R = B ↔ ∀ v, g (R.val v) = B.val (g v) := by
  constructor
  · rintro rfl v
    change g (R.val v) = g (R.val (g.symm (g v)))
    rw [Equiv.symm_apply_apply]
  · intro h
    apply Subtype.ext
    funext v
    exact (h (g.symm v)).trans (congrArg B.val (g.apply_symm_apply _))

omit [Fintype V] in
private theorem carries_iff (g : Equiv.Perm V) (x y : Marked V t) :
    g • x = y ↔ ∀ i, g (x.embedding i) = y.embedding i := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    apply (markedEquiv V t).injective
    exact Function.Embedding.ext h

theorem compatible_iff_pattern (R B : Matching V) (x y : Marked V t)
    (hb : ∃ g : Equiv.Perm V, g • R = B) :
    MatchingOrbitLift.Compatible (G := Equiv.Perm V) R B x y ↔ samePattern R B x y := by
  constructor
  · rintro ⟨g, hR, hx⟩ i j
    have hc := (conjugates_iff g R B).mp hR
    have ht := (carries_iff g x y).mp hx
    rw [← ht i, ← ht j, ← hc, g.injective.eq_iff]
  · intro h
    obtain ⟨g, hg⟩ := hb
    have hc := (conjugates_iff g R B).mp hg
    let z (i : Fin t) := g.symm (y.embedding i)
    have hz : Function.Injective z := g.symm.injective.comp y.embedding.injective
    have hr (i j : Fin t) : R.val (x.embedding i) = x.embedding j ↔ R.val (z i) = z j := by
      rw [← g.injective.eq_iff (a := R.val (z i)) (b := z j), hc]
      simpa [z] using h i j
    obtain ⟨e, he, hxe⟩ :=
      (MatchingTupleExtension.same_pattern_iff_exists_perm_of_involution R.property.1
        R.property.2 x.embedding.injective hz).mp hr
    refine ⟨e.trans g, (conjugates_iff _ _ _).mpr ?_, (carries_iff _ _ _).mpr ?_⟩
    · intro v
      change g (e (R.val v)) = B.val (g (e v))
      rw [he, hc]
    · intro i
      change g (e (x.embedding i)) = y.embedding i
      rw [hxe, g.apply_symm_apply]

/-- The same nonnegative, normalized group law works simultaneously for any tuple
length where the matching-pattern probability is independent of the target tuple. -/
theorem exact_tuple [DecidableEq V] (R : Matching V) (w : Matching V → ℚ)
    (hs : ∀ B, w B ≠ 0 → ∃ g : Equiv.Perm V, g • R = B)
    (hw : ∑ B, w B = 1) (x y : Marked V t)
    (h : ∀ y z : Marked V t,
      (∑ B : Matching V, if samePattern R B x y then w B else 0) =
      (∑ B : Matching V, if samePattern R B x z then w B else 0)) :
    (∑ g : Equiv.Perm V, if g • x = y then MatchingPermutationLaw.lift R w g else 0) =
        1 / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  rw [← marked_card (V := V) (t := t)]
  apply MatchingPermutationLaw.tuple_uniform R w x y hs hw
  intro y z
  have hsum (u : Marked V t) :
      (∑ B ∈ Finset.univ.filter (fun B => MatchingOrbitLift.Compatible
        (G := Equiv.Perm V) R B x u), w B) =
      ∑ B : Matching V, if samePattern R B x u then w B else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hz : w B = 0
    · simp [hz]
    · simp only [compatible_iff_pattern R B x u (hs B hz)]
  rw [hsum, hsum, h]

end MatchingConfigurationLaw
