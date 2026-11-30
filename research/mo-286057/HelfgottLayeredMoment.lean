import MatchingApproximateCopies

/-!
# Second moments of prescribed edges in a uniform bijection

After relabeling the right stubs by a fixed bijection, the random bijection is
a uniform permutation. A template is a finite set of prescribed ordered
pairs. Compatibility and the number of shared equations are read from the
union and intersection of these sets.
-/

namespace HelfgottLayeredMoment

open scoped BigOperators Classical
open MatchingConfigurationLaw (Marked)
open MatchingApproximateCopies (tupleMass)
open MatchingExactEmbeddings (uniformWeight uniformWeight_exact)

variable {V : Type*} [Fintype V] [DecidableEq V]

def Realizes (g : Equiv.Perm V) (edges : Finset (V × V)) : Prop :=
  ∀ e ∈ edges, g e.1 = e.2

omit [Fintype V] in
theorem realizes_union (g : Equiv.Perm V) (A B : Finset (V × V)) :
    Realizes g (A ∪ B) ↔ Realizes g A ∧ Realizes g B := by
  simp only [Realizes, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨hA, hB⟩ e (he | he)
    · exact hA e he
    · exact hB e he

noncomputable def expectation (f : Equiv.Perm V → ℚ) : ℚ :=
  ∑ g, uniformWeight V g * f g

noncomputable def cylinder (edges : Finset (V × V)) (g : Equiv.Perm V) : ℚ :=
  if Realizes g edges then 1 else 0

/-- A consistent set of equations is precisely one ordered-tuple cylinder. -/
theorem expectation_cylinder (edges : Finset (V × V)) :
    expectation (cylinder edges) =
      if ∃ g, Realizes g edges then
        1 / ((Fintype.card V).descFactorial edges.card : ℚ)
      else 0 := by
  classical
  by_cases h : ∃ g, Realizes g edges
  · rw [if_pos h]
    obtain ⟨g₀, hg₀⟩ := h
    let enumerate : Fin edges.card ≃ ↥edges :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe edges)).symm
    let edge (i : Fin edges.card) : V × V := enumerate i
    have he (i : Fin edges.card) : g₀ (edge i).1 = (edge i).2 :=
      hg₀ _ (enumerate i).property
    have inj : Function.Injective edge :=
      fun _ _ hij => enumerate.injective (Subtype.ext hij)
    have inj₁ : Function.Injective (fun i => (edge i).1) := by
      intro i j hij
      apply inj
      exact Prod.ext hij ((he i).symm.trans ((congrArg g₀ hij).trans (he j)))
    have inj₂ : Function.Injective (fun i => (edge i).2) := by
      intro i j hij
      apply inj₁
      exact g₀.injective ((he i).trans (hij.trans (he j).symm))
    let x : Marked V edges.card := ⟨⟨fun i => (edge i).1, inj₁⟩⟩
    let y : Marked V edges.card := ⟨⟨fun i => (edge i).2, inj₂⟩⟩
    have image_iff (g : Equiv.Perm V) : Realizes g edges ↔ g • x = y := by
      constructor
      · intro hr
        exact congrArg Marked.mk (Function.Embedding.ext
          (fun i => hr (edge i) (enumerate i).property))
      · intro hxy e he'
        obtain ⟨i, hi⟩ := enumerate.surjective ⟨e, he'⟩
        have hi' : edge i = e := congrArg Subtype.val hi
        rw [← hi']
        exact congrArg (fun m : Marked V edges.card => m.embedding i) hxy
    simpa only [expectation, cylinder, image_iff, mul_ite, mul_one, mul_zero, tupleMass]
      using uniformWeight_exact edges.card edges.card le_rfl x y
  · rw [if_neg h]
    have hn (g : Equiv.Perm V) : ¬ Realizes g edges := fun hr => h ⟨g, hr⟩
    simp [expectation, cylinder, hn]

variable {ι : Type*} (templates : ι → Finset (V × V))

noncomputable def count (s : Finset ι) (g : Equiv.Perm V) : ℚ :=
  ∑ i ∈ s, cylinder (templates i) g

theorem expectation_count (s : Finset ι) (L : ℕ)
    (hcard : ∀ i ∈ s, (templates i).card = L)
    (hreal : ∀ i ∈ s, ∃ g, Realizes g (templates i)) :
    expectation (count templates s) = (s.card : ℚ) /
      ((Fintype.card V).descFactorial L : ℚ) := by
  simp only [expectation, count, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ s, 1 / ((Fintype.card V).descFactorial L : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← expectation, expectation_cylinder, if_pos (hreal i hi), hcard i hi]
    _ = _ := by simp [div_eq_mul_inv]

/-- The square of the template count includes every ordered pair, including
the diagonal and any distinct indices that prescribe the same edges. -/
theorem expectation_count_sq (s : Finset ι) :
    expectation (fun g => count templates s g ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s,
        if ∃ g, Realizes g (templates i ∪ templates j) then
          1 / ((Fintype.card V).descFactorial (templates i ∪ templates j).card : ℚ)
        else 0 := by
  classical
  have hz (A B : Finset (V × V)) (g : Equiv.Perm V) :
      cylinder A g * cylinder B g = cylinder (A ∪ B) g := by
    by_cases hA : Realizes g A <;> by_cases hB : Realizes g B <;>
      simp [cylinder, realizes_union, hA, hB]
  have expand (g : Equiv.Perm V) :
      count templates s g ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, cylinder (templates i ∪ templates j) g := by
    simp only [pow_two, count, Finset.sum_mul, Finset.mul_sum, hz]
    exact Finset.sum_comm
  simp only [expectation, expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact expectation_cylinder _

/-- Bound the contribution of a pair by all agreement subsets, of which its
full intersection is one. The denominator uses the union size for that full
intersection. Incompatible pairs contribute zero to the second moment. -/
theorem expectation_count_sq_le_agreements (s : Finset ι) (L : ℕ)
    (hcard : ∀ i ∈ s, (templates i).card = L) :
    expectation (fun g => count templates s g ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, ∑ J ∈ (templates i).powerset,
        if J ⊆ templates j then
          1 / ((Fintype.card V).descFactorial (2 * L - J.card) : ℚ)
        else 0 := by
  classical
  rw [expectation_count_sq]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have nonneg (J : Finset (V × V)) :
      0 ≤ (if J ⊆ templates j then
        1 / ((Fintype.card V).descFactorial (2 * L - J.card) : ℚ) else 0) := by
    split <;> positivity
  split
  · have hu := Finset.card_union_add_card_inter (s := templates i) (t := templates j)
    rw [hcard i hi, hcard j hj] at hu
    have hwidth : (templates i ∪ templates j).card =
        2 * L - (templates i ∩ templates j).card := by omega
    have hmem : templates i ∩ templates j ∈ (templates i).powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_left
    rw [hwidth]
    simpa only [if_pos (Finset.inter_subset_right :
      templates i ∩ templates j ⊆ templates j)] using
      (Finset.single_le_sum (fun J _ => nonneg J) hmem)
  · exact Finset.sum_nonneg fun J _ => nonneg J

/-- In the overlap bound, each subset is weighted by the number of templates
containing it. Dividing that count by the family size gives its agreement
probability for a uniformly drawn second template. -/
theorem expectation_count_sq_le_overlap_counts (s : Finset ι) (L : ℕ)
    (hcard : ∀ i ∈ s, (templates i).card = L) :
    expectation (fun g => count templates s g ^ 2) ≤
      ∑ i ∈ s, ∑ J ∈ (templates i).powerset,
        ((s.filter fun j => J ⊆ templates j).card : ℚ) /
          ((Fintype.card V).descFactorial (2 * L - J.card) : ℚ) := by
  classical
  refine (expectation_count_sq_le_agreements templates s L hcard).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

end HelfgottLayeredMoment
