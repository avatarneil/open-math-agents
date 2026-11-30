import MatchingExactEmbeddings
import Mathlib.Tactic.Ring

/-!
# Exact tuple laws transfer tree-count variance

The moment-transfer step of the uniform confidence audit applies to any
rational weighted sum of cylinders. A cylinder is represented by its finite
graph of prescribed source–image pairs. In a product, shared pairs occur only
once. If the union can be realized, enumerate its distinct sources and read
their images under a realizing permutation. These give the two ordered tuples
whose marginal determines the expectation of the product.
-/

namespace HelfgottTreeVarianceTransfer

open scoped BigOperators Classical
open MatchingConfigurationLaw (Marked)
open MatchingCounterexample (ExactUpTo)
open MatchingExactEmbeddings (uniformWeight uniformWeight_exact)

variable {V : Type*}

/-- A permutation realizes all prescribed pairs. The predicate also makes
sense for graphs with contradictory prescriptions. -/
def Realizes (A : Finset (V × V)) (g : Equiv.Perm V) : Prop :=
  ∀ e ∈ A, g e.1 = e.2

noncomputable def cylinder (A : Finset (V × V)) (g : Equiv.Perm V) : ℚ :=
  if Realizes A g then 1 else 0

variable [DecidableEq V]

theorem cylinder_union (A B : Finset (V × V)) (g : Equiv.Perm V) :
    cylinder A g * cylinder B g = cylinder (A ∪ B) g := by
  have h : Realizes (A ∪ B) g ↔ Realizes A g ∧ Realizes B g := by
    simp only [Realizes, Finset.mem_union, or_imp, forall_and]
  by_cases ha : Realizes A g <;> by_cases hb : Realizes B g <;>
    simp [cylinder, h, ha, hb]

omit [DecidableEq V] in
theorem cylinder_eq_zero_of_source_conflict {A : Finset (V × V)} {x y z : V}
    (hy : (x, y) ∈ A) (hz : (x, z) ∈ A) (hne : y ≠ z) (g : Equiv.Perm V) :
    cylinder A g = 0 := by
  apply if_neg
  intro h
  exact hne ((h (x, y) hy).symm.trans (h (x, z) hz))

omit [DecidableEq V] in
theorem cylinder_eq_zero_of_image_conflict {A : Finset (V × V)} {x y z : V}
    (hx : (x, z) ∈ A) (hy : (y, z) ∈ A) (hne : x ≠ y) (g : Equiv.Perm V) :
    cylinder A g = 0 := by
  apply if_neg
  intro h
  exact hne (g.injective ((h (x, z) hx).trans (h (y, z) hy).symm))

/-- Enumerate each source only once. A realizing permutation supplies an
injective target tuple and agrees with every prescription on that source. -/
private theorem realizes_iff_tuple (A : Finset (V × V)) (p : Equiv.Perm V)
    (hp : Realizes A p) :
    ∃ t ≤ A.card, ∃ x y : Marked V t, ∀ g : Equiv.Perm V, Realizes A g ↔ g • x = y := by
  let D := A.image Prod.fst
  let e : Fin D.card ≃ ↥D := (Finset.equivFin D).symm
  let x : Marked V D.card := ⟨e.toEmbedding.trans (Function.Embedding.subtype _)⟩
  refine ⟨D.card, Finset.card_image_le, x, p • x, fun g => ?_⟩
  constructor
  · intro hg
    apply congrArg Marked.mk
    apply Function.Embedding.ext
    intro i
    change g (e i).val = p (e i).val
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (e i).property
    rw [← he]
    exact (hg a ha).trans (hp a ha).symm
  · intro hg a ha
    let d : ↥D := ⟨a.1, Finset.mem_image_of_mem _ ha⟩
    have hi := congrArg (fun m : Marked V D.card => m.embedding (e.symm d)) hg
    change g (e (e.symm d)).val = p (e (e.symm d)).val at hi
    rw [e.apply_symm_apply] at hi
    exact hi.trans (hp a ha)

variable [Fintype V]

noncomputable def expectation (w : Equiv.Perm V → ℚ) (f : Equiv.Perm V → ℚ) : ℚ :=
  ∑ g, w g * f g

/-- For a normalized law, this is the expected squared deviation from the mean. -/
noncomputable def variance (w : Equiv.Perm V → ℚ) (f : Equiv.Perm V → ℚ) : ℚ :=
  expectation w (fun g => f g ^ 2) - (expectation w f) ^ 2

theorem variance_eq_centered (w : Equiv.Perm V → ℚ) (h : ∑ g, w g = 1)
    (f : Equiv.Perm V → ℚ) :
    variance w f = expectation w (fun g => (f g - expectation w f) ^ 2) := by
  let μ := expectation w f
  change expectation w (fun g => f g ^ 2) - μ ^ 2 =
    expectation w (fun g => (f g - μ) ^ 2)
  have expand (g : Equiv.Perm V) :
      w g * (f g - μ) ^ 2 = w g * f g ^ 2 - (w g * f g) * (2 * μ) + w g * μ ^ 2 := by
    ring
  conv_rhs =>
    unfold expectation
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h]
  change expectation w (fun g => f g ^ 2) - μ ^ 2 =
    expectation w (fun g => f g ^ 2) - μ * (2 * μ) + 1 * μ ^ 2
  ring

theorem expectation_cylinder {k : ℕ} {w : Equiv.Perm V → ℚ} (hw : ExactUpTo k w)
    (A : Finset (V × V)) (hA : A.card ≤ k) :
    expectation w (cylinder A) = expectation (uniformWeight V) (cylinder A) := by
  by_cases h : ∃ p, Realizes A p
  · obtain ⟨p, hp⟩ := h
    obtain ⟨t, ht, x, y, hxy⟩ := realizes_iff_tuple A p hp
    simpa only [expectation, cylinder, hxy, mul_ite, mul_one, mul_zero] using
      (hw t (ht.trans hA) x y).trans ((uniformWeight_exact k t (ht.trans hA) x y).symm)
  · have hz (g : Equiv.Perm V) : ¬ Realizes A g := fun hg => h ⟨g, hg⟩
    simp [expectation, cylinder, hz]

theorem expectation_cylinder_mul {k : ℕ} {w : Equiv.Perm V → ℚ} (hw : ExactUpTo k w)
    (A B : Finset (V × V)) (h : A.card + B.card ≤ k) :
    expectation w (fun g => cylinder A g * cylinder B g) =
      expectation (uniformWeight V) (fun g => cylinder A g * cylinder B g) := by
  simp only [cylinder_union]
  exact expectation_cylinder hw (A ∪ B) ((Finset.card_union_le A B).trans h)

noncomputable def weightedSum {ι : Type*} (s : Finset ι)
    (A : ι → Finset (V × V)) (c : ι → ℚ) (g : Equiv.Perm V) : ℚ :=
  ∑ i ∈ s, c i * cylinder (A i) g

private theorem expectation_weightedSum {ι : Type*} (s : Finset ι)
    (A : ι → Finset (V × V)) (c : ι → ℚ) (w : Equiv.Perm V → ℚ) :
    expectation w (weightedSum s A c) = ∑ i ∈ s, c i * expectation w (cylinder (A i)) := by
  simp only [expectation, weightedSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro g _
  ring

omit [Fintype V] in
private theorem weightedSum_sq {ι : Type*} (s : Finset ι)
    (A : ι → Finset (V × V)) (c : ι → ℚ) :
    (fun g => weightedSum s A c g ^ 2) =
      weightedSum (s ×ˢ s) (fun ij => A ij.1 ∪ A ij.2) (fun ij => c ij.1 * c ij.2) := by
  funext g
  simp only [pow_two, weightedSum, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← cylinder_union]
  ring

/-- A width-`d` weighted count has uniform mean, second moment, and variance
under every exact law through width `d + d`. The coefficients may have either sign. -/
theorem moment_transfer {ι : Type*} {d k : ℕ} {w : Equiv.Perm V → ℚ}
    (hw : ExactUpTo k w) (hdk : d + d ≤ k) (s : Finset ι)
    (A : ι → Finset (V × V)) (c : ι → ℚ) (hA : ∀ i ∈ s, (A i).card ≤ d) :
    let T := weightedSum s A c
    expectation w T = expectation (uniformWeight V) T ∧
    expectation w (fun g => T g ^ 2) = expectation (uniformWeight V) (fun g => T g ^ 2) ∧
    variance w T = variance (uniformWeight V) T := by
  dsimp only
  have hmean : expectation w (weightedSum s A c) =
      expectation (uniformWeight V) (weightedSum s A c) := by
    simp only [expectation_weightedSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [expectation_cylinder hw (A i) ((hA i hi).trans ((Nat.le_add_right d d).trans hdk))]
  have hsecond : expectation w (fun g => weightedSum s A c g ^ 2) =
      expectation (uniformWeight V) (fun g => weightedSum s A c g ^ 2) := by
    rw [weightedSum_sq]
    simp only [expectation_weightedSum]
    apply Finset.sum_congr rfl
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    rw [expectation_cylinder hw _ ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add (hA _ hi) (hA _ hj)).trans hdk))]
  exact ⟨hmean, hsecond, by rw [variance, variance, hmean, hsecond]⟩

/-- The width-50 / exact-100 transfer used by the tree variance audit. -/
theorem tree_variance_transfer {ι : Type*} {w : Equiv.Perm V → ℚ}
    (hw : ExactUpTo 100 w) (s : Finset ι) (A : ι → Finset (V × V)) (c : ι → ℚ)
    (hA : ∀ i ∈ s, (A i).card ≤ 50) :
    let T := weightedSum s A c
    expectation w T = expectation (uniformWeight V) T ∧
    expectation w (fun g => T g ^ 2) = expectation (uniformWeight V) (fun g => T g ^ 2) ∧
    variance w T = variance (uniformWeight V) T :=
  moment_transfer hw (by decide : 50 + 50 ≤ 100) s A c hA

/-- Any uniform variance estimate for this statistic applies verbatim to
an exact 100-tuple law. -/
theorem tree_variance_le_of_uniform {ι : Type*} {w : Equiv.Perm V → ℚ}
    (hw : ExactUpTo 100 w) (s : Finset ι) (A : ι → Finset (V × V)) (c : ι → ℚ)
    (hA : ∀ i ∈ s, (A i).card ≤ 50) {B : ℚ}
    (hB : variance (uniformWeight V) (weightedSum s A c) ≤ B) :
    variance w (weightedSum s A c) ≤ B :=
  (tree_variance_transfer hw s A c hA).2.2.trans_le hB

#print axioms expectation_cylinder_mul
#print axioms variance_eq_centered
#print axioms tree_variance_transfer
#print axioms tree_variance_le_of_uniform

end HelfgottTreeVarianceTransfer
