import MatchingConcreteInduced
import MatchingSurgeryLaw
import MatchingGraphComponents

/-!
# A counterexample to the fixed-matching question

The law on permutations is nonnegative, rational and normalized. Every ordered
tuple of up to k distinct vertices has exactly its uniform distribution; every
permutation of positive weight has uniformly bounded matching components.
-/

namespace MatchingCounterexample

open MatchingConfigurationLaw MatchingConcreteSurgery MatchingGraphComponents
open scoped BigOperators Classical

def fixed (m : ℕ) : Matching (Vertices m) :=
  ⟨MatchingCyclePartition.red, MatchingCyclePartition.red_involutive, MatchingCyclePartition.red_ne_self⟩

noncomputable def surgery {m : ℕ} (k : ℕ) (B : Matching (Vertices m)) :
    Surgery B.val (k/2+1) :=
  Classical.choice (exists_surgery B.val B.property.1 B.property.2 _ (by omega))

noncomputable def replacement {m : ℕ} (k : ℕ) (B : Matching (Vertices m)) : Matching (Vertices m) :=
  ⟨(surgery k B).replacement, (surgery k B).involutive, (surgery k B).fixedPointFree⟩

def ExactUpTo {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (law : Equiv.Perm V → ℚ) : Prop :=
  ∀ t ≤ k, ∀ x y : Marked V t,
    (∑ g : Equiv.Perm V, if g • x = y then law g else 0) =
      1 / ((Fintype.card V).descFactorial t : ℚ)

private theorem probe_subset {V : Type*} {t : ℕ} (R : Matching V) (x y : Marked V t) :
    MatchingPatternShuffle.probe R x y ⊆ MatchingPatternCounts.offDiag Bool t :=
  Finset.filter_subset _ _

theorem ExactUpTo.prob_tuple {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {law : Equiv.Perm V → ℚ} (h : ExactUpTo k law) {t : ℕ}
    (ht : t ≤ k) (x y : Marked V t) :
    prob law (fun g => g • x = y) = 1 / ((Fintype.card V).descFactorial t : ℚ) := by
  unfold prob
  convert! h t ht x y using 1
  apply Finset.sum_congr (Finset.ext fun g => by simp)
  intro g _
  by_cases hg : g • x = y <;> simp [hg]

theorem bounded_matching_law (m k : ℕ) :
    ∃ law : Equiv.Perm (Vertices m) → ℚ,
      (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧ ExactUpTo k law ∧
        BoundedLaw (fixed m) law (4*(k/2)+2) := by
  classical
  let R := fixed m
  let S := @replacement m k
  have hrel (g : Equiv.Perm (Vertices m)) : ∃ p : Equiv.Perm (Vertices m), p • R = S (g • R) := by
    let s := surgery k (g • R)
    refine ⟨s.lift, Subtype.ext (funext fun v => ?_)⟩
    change s.lift (MatchingCyclePartition.red (s.lift.symm v)) = s.replacement v
    simpa only [Equiv.apply_symm_apply] using s.lift_red (s.lift.symm v)
  have hcounts (g : Equiv.Perm (Vertices m)) :
      ∀ t ≤ k, ∀ x y : Marked (Vertices m) t,
        MatchingPatternCounts.indCount (MatchingPatternShuffle.graph R (S (g • R)))
          (MatchingPatternShuffle.probe R x y) =
        MatchingPatternCounts.indCount (MatchingPatternShuffle.graph R (g • R))
          (MatchingPatternShuffle.probe R x y) := by
    intro t ht x y
    have hq : MatchingPatternShuffle.probe R x y ⊆ MatchingPatternCounts.offDiag Bool t :=
      probe_subset R x y
    exact (MatchingConcreteInduced.surgery_indCount_eq (g • R).val
      (surgery k (g • R)) t ht _ hq).symm
  obtain ⟨law,h0,h1,hs,hk⟩ := MatchingSurgeryLaw.exists_law R S k hrel hcounts
  refine ⟨law,h0,h1,hk,?_⟩
  intro g hg v
  obtain ⟨p,h,heq⟩ := hs g hg
  have hb (u : Vertices m) :
      Nat.card {w // MatchingCyclePartition.Reach R.val (S (p • R)).val u w} ≤ 4*(k/2)+2 := by
    have he := (surgery k (p • R)).reachable_bound u
    change Nat.card {w // MatchingCyclePartition.Reach MatchingCyclePartition.red
        (surgery k (p • R)).replacement u w} ≤ _
    omega
  have e := reach_bound_smul h.val R (S (p • R)) _ hb v
  rw [show h.val • R = R from h.property, heq] at e
  exact e

/-- An exactly 100-wise law on 1,000 vertices assigns probability zero to
connectivity and to the existence of a component containing more than 900 vertices. -/
theorem no_giant_1000 :
    ∃ law : Equiv.Perm (Vertices 500) → ℚ,
      (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧ ExactUpTo 100 law ∧
      BoundedLaw (fixed 500) law 202 ∧
      prob law (fun g => LargeComponent (unionGraph (fixed 500) (g • fixed 500)) 1000) = 0 ∧
      prob law (fun g => (unionGraph (fixed 500) (g • fixed 500)).Connected) = 0 := by
  obtain ⟨law,h0,h1,hk,hb⟩ := bounded_matching_law 500 100
  have hcap : BoundedLaw (fixed 500) law 202 := hb
  refine ⟨law,h0,h1,hk,hcap,largeComponent_prob_zero hcap 1000 (by norm_num),
    connected_prob_zero hcap ?_⟩
  norm_num [Vertices, Fintype.card_prod]

/-- The single-copy counterexample with the relative-error inequalities and
permutation image written in the notation of Helfgott's question. -/
theorem helfgott_a :
    ∃ (G : SimpleGraph (Vertices 500)) (law : Equiv.Perm (Vertices 500) → ℚ),
      (∀ v, ∃! u, G.Adj v u) ∧ (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧
      (∀ t ≤ 100, ∀ x y : Marked (Vertices 500) t, ∀ ε : ℝ, 0 < ε →
        let D : ℝ := (1000 : ℕ).descFactorial t
        (1 - ε)/D < (prob law (fun g => g • x = y) : ℝ) ∧
          (prob law (fun g => g • x = y) : ℝ) < (1 + ε)/D) ∧
      prob law (fun g => LargeComponent (G ⊔ G.map g.toEmbedding) 1000) = 0 ∧
      prob law (fun g => (G ⊔ G.map g.toEmbedding).Connected) = 0 := by
  obtain ⟨law, h0, h1, hk, _, hlarge, hconnected⟩ := no_giant_1000
  refine ⟨graph (fixed 500), law, existsUnique_adj _, h0, h1, ?_, ?_, ?_⟩
  · intro t ht x y ε hε
    have hc : Fintype.card (Vertices 500) = 1000 := by norm_num [Vertices, Fintype.card_prod]
    have hd : (0 : ℝ) < (1000 : ℕ).descFactorial t := by
      exact_mod_cast Nat.descFactorial_pos.mpr (show t ≤ 1000 by omega)
    have hp : prob law (fun g => g • x = y) =
        1 / ((1000 : ℕ).descFactorial t : ℚ) := by
      rw [hk.prob_tuple ht x y, hc]
    dsimp only
    rw [hp]
    push_cast
    exact ⟨(div_lt_div_iff_of_pos_right hd).mpr (by linarith),
      (div_lt_div_iff_of_pos_right hd).mpr (by linarith)⟩
  · simpa only [map_graph, unionGraph] using hlarge
  · simpa only [map_graph, unionGraph] using hconnected

end MatchingCounterexample

#print axioms MatchingCounterexample.bounded_matching_law
#print axioms MatchingCounterexample.no_giant_1000
#print axioms MatchingCounterexample.helfgott_a
