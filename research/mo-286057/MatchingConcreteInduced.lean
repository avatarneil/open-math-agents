import MatchingSurgeryCounts
import MatchingHomTransport
import MatchingSourceComponents
import MatchingCyclePartition
import MatchingConcreteSurgery

/-!
# Induced pattern counts are unchanged by cycle surgery (deterministic hinge)

Reusable link for MathOverflow 286057(a).

If two partner-map families `σ : Bool → V → V`, `τ : Bool → W → W` are each intertwined,
by an equivalence, with a disjoint union of even alternating cycles (`MatchingSurgeryCounts`),
and the two cycle families have the same short lengths (`≤ n`) and the same total long
length (`> n`) for every `n ≤ k`, then the coloured relations `fun c x y => σ c x = y` and
`fun c x y => τ c x = y` have equal labelled induced counts for every loopless pattern on
`t ≤ k` labels.

`indCount_eq_of_models` is the abstract statement; `indCount_red_eq` specializes it to
relations of the shape `(if c then MatchingCyclePartition.red x else b x) = y`, the shape of
`MatchingPatternShuffle.graph`.
-/

namespace MatchingConcreteInduced

open MatchingSurgeryCounts MatchingPatternCounts

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Hom counts transport along a modular model intertwining the partner maps. -/
theorem homCount_model {ι : Type*} [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (σ : Bool → V → V) (e : Cycles N ≃ V) (he : ∀ c x, σ c (e x) = e (sigP N c x))
    {n : ℕ} (P : Pattern Bool n) :
    homCount (fun c x y => σ c x = y) P = homCount (rel (sigP N)) P := by
  refine MatchingHomTransport.homCount_congr _ _ e.symm ?_ P
  intro c v u
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [he, Equiv.symm_apply_apply]
  change e (sigP N c x) = u ↔ e.symm u = sigP N c x
  constructor
  · rintro rfl; simp
  · intro h; rw [← h]; simp

/-- **Deterministic hinge (abstract form).** -/
theorem indCount_eq_of_models {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (N : ι → ℕ) (N' : ι' → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (N' i)]
    (h2 : ∀ i, 2 ∣ N i) (h2' : ∀ i, 2 ∣ N' i)
    (σ : Bool → V → V) (τ : Bool → W → W)
    (e : Cycles N ≃ V) (e' : Cycles N' ≃ W)
    (he : ∀ c x, σ c (e x) = e (sigP N c x)) (he' : ∀ c x, τ c (e' x) = e' (sigP N' c x))
    (k : ℕ)
    (hshort : ∀ n ≤ k, (lengths N).filter (· ≤ n) = (lengths N').filter (· ≤ n))
    (hlong : ∀ n ≤ k, ((lengths N).filter (n < ·)).sum = ((lengths N').filter (n < ·)).sum) :
    ∀ t ≤ k, ∀ Q ⊆ offDiag Bool t,
      indCount (fun c x y => σ c x = y) Q = indCount (fun c x y => τ c x = y) Q := by
  refine MatchingSourceComponents.indCount_eq_of_connected_homCount_eq _ _ k ?_
  intro n hn P i₀ hc
  rw [homCount_model N σ e he, homCount_model N' τ e' he']
  exact homCount_surgery_rel h2 h2' (hshort n hn) (hlong n hn) hc

/-- **Deterministic hinge (red/blue form).**  The relations are stated exactly in the shape
`(if c then MatchingCyclePartition.red x else b x) = y` of `MatchingPatternShuffle.graph`.
The hypotheses are the concrete model ingredients: color-preserving modular equivalences
for both overlays and equality of the short length multisets / long length totals below
every threshold `n ≤ k`. -/
theorem indCount_red_eq {m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (N : ι → ℕ) (N' : ι' → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (N' i)]
    (h2 : ∀ i, 2 ∣ N i) (h2' : ∀ i, 2 ∣ N' i)
    (b b' : Fin m × Bool → Fin m × Bool)
    (e : Cycles N ≃ Fin m × Bool) (e' : Cycles N' ≃ Fin m × Bool)
    (he : ∀ c x, (if c then MatchingCyclePartition.red else b) (e x) = e (sigP N c x))
    (he' : ∀ c x, (if c then MatchingCyclePartition.red else b') (e' x) = e' (sigP N' c x))
    (k : ℕ)
    (hshort : ∀ n ≤ k, (lengths N).filter (· ≤ n) = (lengths N').filter (· ≤ n))
    (hlong : ∀ n ≤ k, ((lengths N).filter (n < ·)).sum = ((lengths N').filter (n < ·)).sum) :
    ∀ t ≤ k, ∀ Q ⊆ offDiag Bool t,
      indCount (fun c x y => (if c then MatchingCyclePartition.red x else b x) = y) Q =
        indCount (fun c x y => (if c then MatchingCyclePartition.red x else b' x) = y) Q := by
  have key := indCount_eq_of_models N N' h2 h2'
    (fun c x => if c then MatchingCyclePartition.red x else b x)
    (fun c x => if c then MatchingCyclePartition.red x else b' x) e e'
    (fun c x => by have := he c x; cases c <;> simpa using this)
    (fun c x => by have := he' c x; cases c <;> simpa using this) k hshort hlong
  exact key

/-- **Deterministic hinge for Helfgott (a).**  For a surgery with parameter `k/2+1`, the
red/blue relations before and after (shape of `MatchingPatternShuffle.graph`) have equal
labelled induced counts for every loopless pattern on `t ≤ k` labels. -/
theorem surgery_indCount_eq {m : ℕ} (b : MatchingConcreteSurgery.Vertices m →
      MatchingConcreteSurgery.Vertices m) {k : ℕ}
    (s : MatchingConcreteSurgery.Surgery b (k/2+1)) :
    ∀ t ≤ k, ∀ Q ⊆ offDiag Bool t,
      indCount (fun c x y => (if c then MatchingCyclePartition.red x else b x) = y) Q =
        indCount (fun c x y =>
          (if c then MatchingCyclePartition.red x else s.replacement x) = y) Q := by
  have := s.before.evenLength_neZero
  have := s.after.evenLength_neZero
  exact indCount_red_eq s.before.evenLength s.after.evenLength
    (fun _ => dvd_mul_right 2 _) (fun _ => dvd_mul_right 2 _) b s.replacement
    s.before.modEquiv s.after.modEquiv
    (fun c x => s.before.modEquiv_partner c x) (fun c x => s.after.modEquiv_partner c x) k
    (fun n hn => s.short_lengths_eq (by omega))
    (fun n hn => s.long_lengths_sum_eq (by omega))

end MatchingConcreteInduced

#print axioms MatchingConcreteInduced.indCount_eq_of_models
#print axioms MatchingConcreteInduced.indCount_red_eq
#print axioms MatchingConcreteInduced.surgery_indCount_eq
