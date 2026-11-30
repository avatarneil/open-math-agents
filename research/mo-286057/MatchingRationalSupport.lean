import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.NhdsWithin
import MatchingConfigurationLaw

/-!
# Rational weights with the same support

A real solution to rational linear equations on a finite set of
nonnegative weights can be replaced by rational weights with the same
support. Choose a rational-linear functional on the reals that fixes one
and is positive on the finitely many positive weights. Apply the
functional to every equation. It fixes all rational right-hand sides
and commutes with the rational coefficients.
-/

namespace MatchingRationalSupport

open scoped BigOperators Classical

private abbrev Coordinate := Module.Basis.ofVectorSpaceIndex ℚ ℝ

private noncomputable def realBasis : Module.Basis Coordinate ℚ ℝ :=
  Module.Basis.ofVectorSpace ℚ ℝ

private theorem continuous_constr (x : ℝ) :
    Continuous (fun f : Coordinate → ℝ => realBasis.constr ℚ f x) := by
  simp only [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

private theorem constr_cast (g : Coordinate → ℚ) (x : ℝ) :
    (↑(realBasis.constr ℚ g x) : ℝ) =
      realBasis.constr ℚ (fun i => (g i : ℝ)) x := by
  simp only [Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.smul_def,
    Rat.cast_sum, Rat.cast_mul]

/-- A rational-linear functional can fix one and be positive on any
finite list of positive real numbers. -/
theorem exists_functional_positive (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ x ∈ s, 0 < f x := by
  classical
  let t := insert 1 s
  let U : Set (Coordinate → ℝ) :=
    ⋂ x ∈ t, {f | 0 < realBasis.constr ℚ f x}
  have hU : IsOpen U := by
    apply isOpen_biInter_finset
    intro x _
    exact isOpen_lt continuous_const (continuous_constr x)
  have hId : realBasis.constr ℚ realBasis = LinearMap.id (R := ℚ) := by
    apply realBasis.constr_eq
    intro i
    rfl
  have hmem : (fun i => realBasis i) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, hId, LinearMap.id_apply]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact zero_lt_one
    · exact hs x hx
  have hdense : DenseRange (fun q : Coordinate → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ : Coordinate => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hU ⟨_, hmem⟩
  let f := realBasis.constr ℚ q
  have hf (x : ℝ) (hx : x ∈ t) : 0 < f x := by
    have h : 0 < realBasis.constr ℚ (fun i => (q i : ℝ)) x := by
      exact (Set.mem_iInter.1 (Set.mem_iInter.1 hq x) hx)
    rw [← constr_cast] at h
    exact_mod_cast h
  have hf₁ : 0 < f 1 := hf 1 (Finset.mem_insert_self _ _)
  refine ⟨(f 1)⁻¹ • f, ?_, ?_⟩
  · simp [LinearMap.smul_apply, smul_eq_mul, hf₁.ne']
  · intro x hx
    change 0 < (f 1)⁻¹ * f x
    exact mul_pos (inv_pos.mpr hf₁) (hf x (Finset.mem_insert_of_mem hx))

private theorem apply_rat (f : ℝ →ₗ[ℚ] ℚ) (hf : f 1 = 1) (q : ℚ) :
    f (q : ℝ) = q := by
  simpa [hf] using f.map_smul q (1 : ℝ)

/-- A nonnegative real solution of rational linear equations on finitely
many coordinates has a nonnegative rational solution with exactly the
same zero coordinates. The family of equations may have any index type. -/
theorem rationalize {A J : Type*} [Fintype A] (coeff : J → A → ℚ) (rhs : J → ℚ)
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ j, (∑ a, (coeff j a : ℝ) * w a) = (rhs j : ℝ)) :
    ∃ q : A → ℚ, (∀ a, 0 ≤ q a) ∧ (∀ a, q a = 0 ↔ w a = 0) ∧
      ∀ j, (∑ a, coeff j a * q a) = rhs j := by
  classical
  let s := (Finset.univ.image w).filter (0 < ·)
  obtain ⟨f, hf, hpos⟩ := exists_functional_positive s
    (fun _ hx => (Finset.mem_filter.1 hx).2)
  have hp (a : A) (ha : 0 < w a) : 0 < f (w a) :=
    hpos _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), ha⟩)
  refine ⟨fun a => f (w a), ?_, ?_, ?_⟩
  · intro a
    rcases (hw a).lt_or_eq with ha | ha
    · exact (hp a ha).le
    · simp [ha.symm]
  · intro a
    constructor
    · intro ha
      by_contra hh
      exact (hp a (lt_of_le_of_ne (hw a) (Ne.symm hh))).ne' ha
    · intro ha
      simp [ha]
  · intro j
    have he : (∑ a, coeff j a • w a) = (rhs j : ℝ) := by
      simpa only [Rat.smul_def] using h j
    have hh := congrArg f he
    simpa only [map_sum, LinearMap.map_smul, smul_eq_mul, apply_rat f hf] using hh

/-- Preserve a rational target under a convex combination, along with the
exact support of its weights. -/
theorem rationalize_probability {A J : Type*} [Fintype A] (coeff : J → A → ℚ)
    (rhs : J → ℚ) (w : A → ℝ)
    (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (h : ∀ j, (∑ a, (coeff j a : ℝ) * w a) = (rhs j : ℝ)) :
    ∃ q : A → ℚ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧
      (∀ a, q a = 0 ↔ w a = 0) ∧ ∀ j, (∑ a, coeff j a * q a) = rhs j := by
  let lifted (j : Option J) (a : A) : ℚ := j.elim 1 (fun i => coeff i a)
  let target (j : Option J) : ℚ := j.elim 1 rhs
  have he : ∀ j, (∑ a, (lifted j a : ℝ) * w a) = (target j : ℝ) := by
    intro j
    cases j with
    | none => simpa [lifted, target] using h1
    | some j => exact h j
  obtain ⟨q, hq, hzero, hlin⟩ := rationalize lifted target w h0 he
  refine ⟨q, hq, ?_, hzero, fun j => hlin (some j)⟩
  simpa [lifted, target] using hlin none

/-- Rationalize a probability law while preserving all specified rational
event probabilities and its exact support. -/
theorem rationalize_events {A J : Type*} [Fintype A] (event : J → A → Prop)
    (target : J → ℚ) (w : A → ℝ)
    (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (h : ∀ j, (∑ a, if event j a then w a else 0) = (target j : ℝ)) :
    ∃ q : A → ℚ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧
      (∀ a, q a = 0 ↔ w a = 0) ∧ ∀ j, (∑ a, if event j a then q a else 0) = target j := by
  classical
  let coeff (j : J) (a : A) : ℚ := if event j a then 1 else 0
  have he (j : J) : (∑ a, (coeff j a : ℝ) * w a) = (target j : ℝ) := by
    calc
      _ = ∑ a, if event j a then w a else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : event j a <;> simp [coeff, ha]
      _ = _ := h j
  obtain ⟨q, hq, hn, hzero, hlin⟩ := rationalize_probability coeff target w h0 h1 he
  refine ⟨q, hq, hn, hzero, ?_⟩
  · intro j
    simpa [coeff, ite_mul] using hlin j

open MatchingConfigurationLaw (Marked)

/-- Real permutation weights with exact ordered tuple marginals have a
rational witness with the same support and the same marginals. -/
theorem rationalize_exact_marked_law {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (w : Equiv.Perm V → ℝ) (h0 : ∀ g, 0 ≤ w g) (h1 : ∑ g, w g = 1)
    (h : ∀ t ≤ k, ∀ x y : Marked V t,
      (∑ g : Equiv.Perm V, if g • x = y then w g else 0) =
        1 / ((Fintype.card V).descFactorial t : ℝ)) :
    ∃ q : Equiv.Perm V → ℚ, (∀ g, 0 ≤ q g) ∧ (∑ g, q g = 1) ∧
      (∀ g, q g = 0 ↔ w g = 0) ∧ ∀ t ≤ k, ∀ x y : Marked V t,
        (∑ g : Equiv.Perm V, if g • x = y then q g else 0) =
          1 / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  let J := Σ t : Fin (k + 1), Marked V t.val × Marked V t.val
  let event (j : J) (g : Equiv.Perm V) := g • j.2.1 = j.2.2
  let target (j : J) : ℚ := 1 / ((Fintype.card V).descFactorial j.1.val : ℚ)
  have he (j : J) : (∑ g, if event j g then w g else 0) = (target j : ℝ) := by
    simpa [event, target] using h j.1.val (Nat.le_of_lt_succ j.1.isLt) j.2.1 j.2.2
  obtain ⟨q, hq, hsum, hzero, hEvent⟩ := rationalize_events event target w h0 h1 he
  refine ⟨q, hq, hsum, hzero, ?_⟩
  intro t ht x y
  exact hEvent ⟨⟨t, Nat.lt_succ_of_le ht⟩, x, y⟩

end MatchingRationalSupport
