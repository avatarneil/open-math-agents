import MatchingTupleExtension
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Bool
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Two fresh pins in a fixed matching

The vertices are `Fin m × Bool`, and a matching edge joins the two
vertices with the same first coordinate. An oriented edge is represented by
its first endpoint. The full sample has two leading edges followed by the
ordered pins; the second leading edge is discarded.
-/

namespace HelfgottTwoFreshPinSampling

open scoped Classical BigOperators

abbrev Vertex (m : ℕ) := Fin m × Bool

abbrev Pins (m k : ℕ) := (Fin k ↪ Fin m) × (Fin k → Bool)

abbrev Unused {m k : ℕ} (p : Pins m k) := ↥((Set.range p.1)ᶜ)

abbrev Outside {m k : ℕ} (p : Pins m k) := Unused p × Bool

/-- The second leading oriented edge must avoid the pins and the first edge. -/
abbrev Spare {m k : ℕ} (p : Pins m k) (v : Outside p) :=
  ↥(({v.1} : Set (Unused p))ᶜ) × Bool

/-- Each tuple of distinct edge indices and each orientation sequence occurs once. -/
abbrev Sample (m k : ℕ) := Σ p : Pins m k, Σ v : Outside p, Spare p v

abbrev Joint (m k : ℕ) := Σ p : Pins m k, Outside p

/-- Read the same prescribed position on every first edge. -/
def endpoint {m k : ℕ} (second : Bool) {p : Pins m k} :
    Outside p ≃ Outside p :=
  Equiv.prodCongr (Equiv.refl _) (if second then Equiv.boolNot else Equiv.refl _)

@[simp] theorem endpoint_fst {m k : ℕ} (second : Bool) (p : Pins m k) (v : Outside p) :
    (endpoint second v).1 = v.1 := by
  cases second <;> rfl

theorem endpoint_val {m k : ℕ} (second : Bool) (p : Pins m k) (v : Outside p) :
    ((endpoint second v).1.val, (endpoint second v).2) =
      if second then MatchingTupleExtension.partner (v.1.val, v.2) else (v.1.val, v.2) := by
  cases second <;> rfl

def observe {m k : ℕ} (second : Bool) (s : Sample m k) : Joint m k :=
  ⟨s.1, endpoint second s.2.1⟩

def marked {m k : ℕ} (second : Bool) (s : Sample m k) : Vertex m :=
  ((observe second s).2.1.val, (observe second s).2.2)

private theorem card_not_singleton {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card ↥(({a} : Set α)ᶜ) = Fintype.card α - 1 := by
  classical
  rw [Fintype.card_compl_set]
  simp

theorem card_pins (m k : ℕ) : Fintype.card (Pins m k) = m.descFactorial k * 2^k := by
  simp [Pins]

theorem card_unused {m k : ℕ} (p : Pins m k) :
    Fintype.card (Unused p) = m - k := by
  classical
  rw [Fintype.card_compl_set, Fintype.card_range p.1, Fintype.card_fin, Fintype.card_fin]

theorem card_outside {m k : ℕ} (p : Pins m k) :
    Fintype.card (Outside p) = (m - k) * 2 := by
  rw [Fintype.card_prod, card_unused, Fintype.card_bool]

theorem card_spare {m k : ℕ} (p : Pins m k) (v : Outside p) :
    Fintype.card (Spare p v) = (m - k - 1) * 2 := by
  rw [Fintype.card_prod, card_not_singleton, card_unused]
  simp

/-- A joint fiber has one possible first oriented edge and freely varying spare. -/
def jointFiberEquiv {m k : ℕ} (second : Bool) (j : Joint m k) :
    {s : Sample m k // observe second s = j} ≃ Spare j.1 ((endpoint second).symm j.2) where
  toFun s := by
    obtain ⟨s, hs⟩ := s
    subst j
    exact s.2.2
  invFun w := ⟨⟨j.1, (endpoint second).symm j.2, w⟩, by
    simp only [observe, Equiv.apply_symm_apply]⟩
  left_inv := by
    rintro ⟨s, hs⟩
    subst j
    cases second <;> obtain ⟨p, ⟨⟨a, b⟩, w⟩⟩ := s <;> cases b <;> rfl
  right_inv := by
    intro w
    obtain ⟨p, v⟩ := j
    cases second <;> rcases v with ⟨e, b⟩ <;> cases b <;> rfl

theorem card_joint_fiber {m k : ℕ} (second : Bool) (j : Joint m k) :
    Fintype.card {s : Sample m k // observe second s = j} = (m - k - 1) * 2 := by
  rw [Fintype.card_congr (jointFiberEquiv second j), card_spare]

theorem card_joint (m k : ℕ) :
    Fintype.card (Joint m k) = Fintype.card (Pins m k) * ((m - k) * 2) := by
  simp only [Fintype.card_sigma, card_outside, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

theorem card_sample (m k : ℕ) :
    Fintype.card (Sample m k) = Fintype.card (Joint m k) * ((m - k - 1) * 2) := by
  conv_rhs => rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, card_spare, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, card_outside, mul_assoc]

theorem card_sample_ordered (m k : ℕ) :
    Fintype.card (Sample m k) = m.descFactorial (k + 2) * 2^(k + 2) := by
  rw [card_sample, card_joint, card_pins, Nat.descFactorial_succ, Nat.descFactorial_succ,
    pow_succ, pow_succ, ← Nat.sub_sub]
  ac_rfl

/-- Point probabilities under uniform full draws agree with uniform pins
followed by a uniform outside vertex. -/
theorem joint_probability {m k : ℕ} (h : k + 2 ≤ m) (second : Bool) (j : Joint m k) :
    (Fintype.card {s : Sample m k // observe second s = j} : ℚ) /
        Fintype.card (Sample m k) =
      (1 / (Fintype.card (Pins m k) : ℚ)) * (1 / (Fintype.card (Outside j.1) : ℚ)) := by
  have hn : (m - k - 1) * 2 ≠ 0 := by omega
  rw [card_joint_fiber, card_sample, card_joint, card_outside]
  simp only [Nat.cast_mul, one_div, ← mul_inv]
  apply div_mul_cancel_right₀
  exact_mod_cast hn

/-- The pins allowed when the marked vertex lies on edge `a`. -/
abbrev Avoiding {m : ℕ} (k : ℕ) (a : Fin m) :=
  {p : Pins m k // a ∈ (Set.range p.1)ᶜ}

def avoidingEquiv {m k : ℕ} (a : Fin m) :
    Avoiding k a ≃ (Fin k ↪ ↥(({a} : Set (Fin m))ᶜ)) × (Fin k → Bool) where
  toFun p := (⟨fun i => ⟨p.val.1 i, by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro he
    exact p.property ⟨i, he⟩⟩,
    fun i j h => p.val.1.injective (congrArg Subtype.val h)⟩, p.val.2)
  invFun q := ⟨(⟨fun i => (q.1 i).val, fun i j h => q.1.injective (Subtype.ext h)⟩, q.2), by
    rintro ⟨i, he⟩
    exact (q.1 i).property (Set.mem_singleton_iff.mpr he)⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (Function.Embedding.ext fun _ => rfl) rfl
  right_inv q := by
    exact Prod.ext (Function.Embedding.ext fun _ => Subtype.ext rfl) rfl

theorem card_avoiding {m k : ℕ} (a : Fin m) :
    Fintype.card (Avoiding k a) = (m - 1).descFactorial k * 2^k := by
  rw [Fintype.card_congr (avoidingEquiv a), Fintype.card_prod,
    Fintype.card_embedding_eq, card_not_singleton]
  simp

/-- Fixing a vertex fixes the oriented first edge and restricts the pin list. -/
def vertexFiberEquiv {m k : ℕ} (second : Bool) (x : Vertex m) :
    {s : Sample m k // marked second s = x} ≃
      Σ p : Avoiding k x.1, Spare p.val ((endpoint second).symm (⟨x.1, p.property⟩, x.2)) where
  toFun s := by
    obtain ⟨s, hs⟩ := s
    subst x
    refine ⟨⟨s.1, (observe second s).2.1.property⟩, ?_⟩
    exact s.2.2
  invFun z := ⟨⟨z.1.val, (endpoint second).symm (⟨x.1, z.1.property⟩, x.2), z.2⟩, by
    simp [marked, observe]⟩
  left_inv := by
    rintro ⟨s, hs⟩
    subst x
    cases second <;> obtain ⟨p, ⟨⟨a, b⟩, w⟩⟩ := s <;> cases b <;> rfl
  right_inv := by
    rintro ⟨p, w⟩
    obtain ⟨a, b⟩ := x
    cases second <;> cases b <;> rfl

theorem card_vertex_fiber {m k : ℕ} (second : Bool) (x : Vertex m) :
    Fintype.card {s : Sample m k // marked second s = x} =
      Fintype.card (Avoiding k x.1) * ((m - k - 1) * 2) := by
  rw [Fintype.card_congr (vertexFiberEquiv second x), Fintype.card_sigma]
  simp only [card_spare, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

/-- Given the marked vertex, the retained pins are uniform among lists
avoiding that vertex's matching edge. The numerator counts precisely the
outcomes with both the given pins and the given vertex. -/
theorem pins_given_vertex {m k : ℕ} (h : k + 2 ≤ m) (second : Bool)
    (x : Vertex m) (p : Avoiding k x.1) :
    (Fintype.card {s : Sample m k // observe second s = ⟨p.val, ⟨x.1, p.property⟩, x.2⟩} : ℚ) /
        Fintype.card {s : Sample m k // marked second s = x} =
      1 / (Fintype.card (Avoiding k x.1) : ℚ) := by
  have hn : (m - k - 1) * 2 ≠ 0 := by omega
  rw [card_joint_fiber, card_vertex_fiber]
  simp only [Nat.cast_mul, one_div]
  apply div_mul_cancel_right₀
  exact_mod_cast hn

theorem card_joint_via_vertex {m k : ℕ} (x : Vertex m) :
    Fintype.card (Joint m k) = (m * 2) * Fintype.card (Avoiding k x.1) := by
  rw [card_joint, card_pins, card_avoiding]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := x.1.isLt; omega⟩
  have h := Nat.succ_descFactorial n k
  rw [Nat.add_sub_cancel]
  calc
    (n + 1).descFactorial k * 2^k * ((n + 1 - k) * 2) =
        ((n + 1 - k) * (n + 1).descFactorial k) * (2 * 2^k) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

/-- Every specified vertex has marginal mass `1/(2m)`. -/
theorem marked_probability {m k : ℕ} (h : k + 2 ≤ m) (second : Bool) (x : Vertex m) :
    (Fintype.card {s : Sample m k // marked second s = x} : ℚ) /
        Fintype.card (Sample m k) = 1 / (Fintype.card (Vertex m) : ℚ) := by
  have hs : (m - k - 1) * 2 ≠ 0 := by omega
  have hp : Fintype.card (Avoiding k x.1) ≠ 0 := by
    rw [card_avoiding]
    exact Nat.mul_ne_zero (Nat.descFactorial_pos.mpr (by omega)).ne' (pow_ne_zero _ (by decide))
  rw [card_vertex_fiber, card_sample, card_joint_via_vertex x, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_assoc (m * 2)]
  simp only [Nat.cast_mul, one_div]
  apply div_mul_cancel_right₀
  exact mul_ne_zero (by exact_mod_cast hp) (by exact_mod_cast hs)

#print axioms joint_probability
#print axioms pins_given_vertex
#print axioms marked_probability

end HelfgottTwoFreshPinSampling
