import MatchingConfigurationLaw
import MatchingCyclePartition

/-!
# The uniform relabeling of a perfect matching is a uniform perfect matching

Let a uniform permutation `g` of a finite vertex type act on one fixed perfect
matching `R`. When every perfect matching lies in the orbit of `R`, every
fiber `{g | g • R = B}` is a coset of the stabilizer, so all fibers have the
same size. Then the expectation of any rational statistic of `g • R` equals
the equally weighted mean over all perfect matchings.

For `Fin m × Bool` with the canonical red matching `(i, b) ↦ (i, !b)`,
transitivity is proved directly. Fixed-point-free involutions are classified
by the quotient by their pairs: `Q × Bool ≃ Ω`, and counting cardinalities
gives `Q ≃ Fin m`.
-/

namespace MatchingUniformImage

open scoped BigOperators Classical
open MatchingConfigurationLaw (Matching)

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All fibers of `g ↦ g • R` have the size of the stabilizer of `R`. -/
theorem fiber_card (R B : Matching V) (h : ∃ a : Equiv.Perm V, a • R = B) :
    (Finset.univ.filter (fun g : Equiv.Perm V => g • R = B)).card =
      (Finset.univ.filter (fun g : Equiv.Perm V => g • R = R)).card := by
  obtain ⟨a, ha⟩ := h
  apply Finset.card_nbij' (fun g => a⁻¹ * g) (fun g => a * g)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg, ← ha, inv_smul_smul]
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg, ha]
  · intro g _
    simp
  · intro g _
    simp

/-- Sum form: summing a statistic over all relabelings counts each matching
the same number of times. -/
theorem sum_relabel (R : Matching V) (htrans : ∀ B : Matching V, ∃ g : Equiv.Perm V, g • R = B)
    (F : Matching V → ℚ) :
    (∑ g : Equiv.Perm V, F (g • R)) =
      ((Finset.univ.filter (fun g : Equiv.Perm V => g • R = R)).card : ℚ) *
        ∑ B : Matching V, F B := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm V)) (fun g => g • R)
    (fun g => F (g • R)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
    Finset.sum_const, nsmul_eq_mul, fiber_card R B (htrans B)]

/-- Expectation under a uniform relabeling equals the mean over all perfect
matchings, given that the action on matchings is transitive. -/
theorem expectation_relabel (R : Matching V)
    (htrans : ∀ B : Matching V, ∃ g : Equiv.Perm V, g • R = B) (F : Matching V → ℚ) :
    (∑ g : Equiv.Perm V, F (g • R)) / Fintype.card (Equiv.Perm V) =
      (∑ B : Matching V, F B) / Fintype.card (Matching V) := by
  set c : ℚ := ((Finset.univ.filter (fun g : Equiv.Perm V => g • R = R)).card : ℚ)
  have hG : (Fintype.card (Equiv.Perm V) : ℚ) = c * Fintype.card (Matching V) := by
    have := sum_relabel R htrans (fun _ => (1 : ℚ))
    simpa [c] using this
  have hc : c ≠ 0 := by
    have : (1 : Equiv.Perm V) ∈ Finset.univ.filter (fun g : Equiv.Perm V => g • R = R) := by
      simp
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem this)
  have hM : (Fintype.card (Matching V) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨R⟩).ne'
  rw [sum_relabel R htrans F, hG, mul_div_mul_left _ _ hc]

end General

section Classification

variable {Ω : Type*}

/-- The unordered pairs of a fixed-point-free involution. -/
def pairSetoid {p : Ω → Ω} (hp : Function.Involutive p) : Setoid Ω where
  r a b := a = b ∨ p a = b
  iseqv := {
    refl := fun a => Or.inl rfl
    symm := by
      rintro a b (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hp a)
    trans := by
      rintro a b c (rfl | rfl) h
      · exact h
      · rcases h with (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (hp a).symm }

/-- A fixed-point-free involution is the Boolean flip on its pair quotient. -/
theorem pairModel {p : Ω → Ω} (hp : Function.Involutive p) (hn : ∀ a, p a ≠ a) :
    ∃ e : Quotient (pairSetoid hp) × Bool ≃ Ω,
      ∀ a, e (MatchingCyclePartition.red a) = p (e a) := by
  let q := Quotient.mk (pairSetoid hp)
  let pick : Quotient (pairSetoid hp) × Bool → Ω :=
    fun a => if a.2 then p a.1.out else a.1.out
  have hclass (a : Quotient (pairSetoid hp) × Bool) : q (pick a) = a.1 := by
    rcases a with ⟨c, b⟩
    cases b
    · exact c.out_eq
    · change q (p c.out) = c
      exact (Quotient.sound (Or.inr rfl : c.out = p c.out ∨ p c.out = p c.out)).symm.trans
        c.out_eq
  have hInjective : Function.Injective pick := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hac : a = c := (hclass (a, b)).symm.trans ((congrArg q h).trans (hclass (c, d)))
    subst c
    cases b <;> cases d
    · rfl
    · exact (hn a.out h.symm).elim
    · exact (hn a.out h).elim
    · rfl
  have hSurjective : Function.Surjective pick := by
    intro a
    have h : (q a).out = a ∨ p (q a).out = a := Quotient.exact (q a).out_eq
    rcases h with ha | ha
    · exact ⟨(q a, false), ha⟩
    · exact ⟨(q a, true), ha⟩
  refine ⟨Equiv.ofBijective pick ⟨hInjective, hSurjective⟩, ?_⟩
  rintro ⟨a, b⟩
  cases b
  · rfl
  · exact (hp a.out).symm

end Classification

section Concrete

variable {m : ℕ}

/-- The canonical red perfect matching on `Fin m × Bool`. -/
def canonicalRed (m : ℕ) : Matching (Fin m × Bool) :=
  ⟨MatchingCyclePartition.red, MatchingCyclePartition.red_involutive,
    MatchingCyclePartition.red_ne_self⟩

/-- Every perfect matching on `Fin m × Bool` is a relabeling of the canonical red one. -/
theorem transitive (B : Matching (Fin m × Bool)) :
    ∃ g : Equiv.Perm (Fin m × Bool), g • canonicalRed m = B := by
  obtain ⟨f, hf⟩ := pairModel B.property.1 B.property.2
  let Q := Quotient (pairSetoid B.property.1)
  have hcard : Fintype.card Q * 2 = m * 2 := by
    have := Fintype.card_congr f
    simpa using this
  let e : Q ≃ Fin m := Fintype.equivFinOfCardEq (by omega)
  let g : Equiv.Perm (Fin m × Bool) := (Equiv.prodCongr e.symm (Equiv.refl Bool)).trans f
  have hg (x : Fin m × Bool) : g (MatchingCyclePartition.red x) = B.val (g x) := by
    rcases x with ⟨i, b⟩
    exact hf (e.symm i, b)
  refine ⟨g, Subtype.ext (funext fun v => ?_)⟩
  change g (MatchingCyclePartition.red (g.symm v)) = B.val v
  rw [hg, g.apply_symm_apply]

/-- **Uniform image.** For a uniform permutation `g` of `Fin m × Bool`, the
expectation of any rational statistic of `g • canonical red` equals its equally
weighted mean over all perfect matchings. -/
theorem expectation_canonical (F : Matching (Fin m × Bool) → ℚ) :
    (∑ g : Equiv.Perm (Fin m × Bool), F (g • canonicalRed m)) /
        Fintype.card (Equiv.Perm (Fin m × Bool)) =
      (∑ B : Matching (Fin m × Bool), F B) / Fintype.card (Matching (Fin m × Bool)) :=
  expectation_relabel (canonicalRed m) transitive F

/-- The same statement with the uniform law written as explicit weights. -/
theorem expectation_canonical_weights (F : Matching (Fin m × Bool) → ℚ) :
    (∑ g : Equiv.Perm (Fin m × Bool),
        (1 / (Fintype.card (Equiv.Perm (Fin m × Bool)) : ℚ)) * F (g • canonicalRed m)) =
      ∑ B : Matching (Fin m × Bool),
        (1 / (Fintype.card (Matching (Fin m × Bool)) : ℚ)) * F B := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div]
  exact expectation_canonical F

end Concrete

end MatchingUniformImage
