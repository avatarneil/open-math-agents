import MatchingExactEmbeddings

/-!
# Uniform matching expectations across finite enumerations

The two matching presentations have the same underlying subtype. Their
finite enumerations can differ in elaborated expressions, so the uniform
mean below exposes its enumeration argument explicitly.
-/

open scoped BigOperators Classical

namespace MatchingMeanTransport

open MatchingConfigurationLaw (Matching)
open MatchingUniformEmbeddingLaw (copies)
open MatchingCounterexample (ExactUpTo fixed)

private noncomputable def mean {α : Type*} (e : Fintype α) (f : α → ℚ) : ℚ :=
  (∑ a ∈ @Finset.univ α e, f a) / (@Fintype.card α e : ℚ)

private theorem mean_eq {α : Type*} (f : α → ℚ) (e₁ e₂ : Fintype α) :
    mean e₁ f = mean e₂ f :=
  congrArg (fun e => mean e f) (Subsingleton.elim e₁ e₂)

/-- The uniform copy count with the finite enumeration used for
`MatchingConfigurationLaw.Matching`. -/
theorem uniform_copies_ratio {m t : ℕ} (ht : t ≤ m) (C : Matching (Fin t × Bool)) :
    (∑ B : Matching (Fin m × Bool), (copies C B : ℚ)) /
      (Fintype.card (Matching (Fin m × Bool)) : ℚ) = MatchingProfileLaw.ratio m t := by
  let f := fun B : Matching (Fin m × Bool) => (copies C B : ℚ)
  let e₁ : Fintype (Matching (Fin m × Bool)) := inferInstance
  let e₂ : Fintype (MatchingActualProfile.Matching (Fin m × Bool)) := inferInstance
  have hactual : mean e₂ f = MatchingProfileLaw.ratio m t :=
    MatchingUniformEmbeddingLaw.expected_copies (m := m) (t := t) ht C
  change mean e₁ f = MatchingProfileLaw.ratio m t
  exact (mean_eq f e₁ e₂).trans hactual

/-- The explicit copy expectation for any exact law with the required tuple marginal. -/
theorem expected_copies_eq_ratio {m t k : ℕ} (hkt : 2 * t ≤ k) (ht : t ≤ m)
    (C : Matching (Fin t × Bool)) {w : Equiv.Perm (Fin m × Bool) → ℚ}
    (hw : ExactUpTo k w) :
    (∑ g, w g * (copies C (g • fixed m) : ℚ)) = MatchingProfileLaw.ratio m t :=
  (MatchingExactEmbeddings.expected_copies_eq_uniform hkt C hw).trans (uniform_copies_ratio ht C)

end MatchingMeanTransport
