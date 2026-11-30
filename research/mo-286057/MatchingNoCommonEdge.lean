import MatchingUniformImage
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A supported image sharing no red edge

Pairwise uniformity makes each red edge occur in a random image with
probability `1/(2m−1)`. The expected number of common edges is
`m/(2m−1)`, strictly below one for `m ≥ 2`. The support therefore
contains an image with no common edge. The support argument also applies
to a direct law on matchings whenever the sum of the edge marginals is
below one.
-/

namespace MatchingNoCommonEdge

open MatchingConfigurationLaw
open MatchingUniformImage (canonicalRed)
open scoped BigOperators Classical

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Vertices (m : ℕ) := Fin m × Bool

/-- Whether blue contains the red edge with index `i`. -/
def Shared {m : ℕ} (B : Matching (Vertices m)) (i : Fin m) : Prop :=
  B.val (i, false) = (i, true)

/-- Pointwise formulation of the absence of a shared edge. -/
def NoCommonEdge {m : ℕ} (B : Matching (Vertices m)) : Prop :=
  ∀ v, B.val v ≠ (canonicalRed m).val v

theorem noCommonEdge_iff {m : ℕ} (B : Matching (Vertices m)) :
    NoCommonEdge B ↔ ∀ i, ¬ Shared B i := by
  constructor
  · intro h i
    exact h (i, false)
  · rintro h ⟨i, b⟩
    cases b
    · exact h i
    · intro ht
      change B.val (i, true) = (i, false) at ht
      have hh := congrArg B.val ht
      rw [B.property.1 (i, true)] at hh
      exact h i hh.symm

/-- Sum of the marginal probabilities of all common red edges. -/
noncomputable def meanShared {m : ℕ} {A : Type*} [Fintype A]
    (B : A → Matching (Vertices m)) (w : A → K) : K :=
  ∑ i : Fin m, ∑ a : A, if Shared (B a) i then w a else 0

/-- Any nonnegative law with expected number of common edges below one
has a supported outcome with no common edge. -/
theorem exists_supported_of_mean_lt_one {m : ℕ} {A : Type*} [Fintype A]
    (B : A → Matching (Vertices m)) (w : A → K) (h0 : ∀ a, 0 ≤ w a)
    (h1 : ∑ a, w a = 1) (hmean : meanShared B w < 1) :
    ∃ a, 0 < w a ∧ NoCommonEdge (B a) := by
  by_contra h
  have hs (a : A) (ha : 0 < w a) : ∃ i, Shared (B a) i := by
    by_contra! hi
    exact h ⟨a, ha, (noCommonEdge_iff _).2 hi⟩
  have hle : (∑ a, w a) ≤ meanShared B w := by
    rw [meanShared, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : 0 < w a
    · obtain ⟨i, hi⟩ := hs a ha
      have he := Finset.single_le_sum
        (f := fun j : Fin m => if Shared (B a) j then w a else 0)
        (fun j _ => by split_ifs <;> simp [h0 a]) (Finset.mem_univ i)
      simpa only [if_pos hi] using he
    · have hz : w a = 0 := le_antisymm (le_of_not_gt ha) (h0 a)
      simp [hz]
  rw [h1] at hle
  exact (not_lt_of_ge hle) hmean

/-- The exact ordered pair marginals, stated using the existing marked-tuple action. -/
def ExactPairs {m : ℕ} (w : Equiv.Perm (Vertices m) → K) : Prop :=
  ∀ x y : Marked (Vertices m) 2,
    (∑ g : Equiv.Perm (Vertices m), if g • x = y then w g else 0) =
      1 / ((Fintype.card (Vertices m)).descFactorial 2 : K)

private def edgeMark {m : ℕ} (v : Vertices m) : Marked (Vertices m) 2 :=
  ⟨⟨fun i => if i = 0 then v else (canonicalRed m).val v, by
    intro i j h
    have hn := (canonicalRed m).property.2 v
    have hn' := Ne.symm hn
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

private theorem carry_edgeMark {m : ℕ} (g : Equiv.Perm (Vertices m)) (v z : Vertices m) :
    g • edgeMark v = edgeMark z ↔ g v = z ∧
      g ((canonicalRed m).val v) = (canonicalRed m).val z := by
  constructor
  · intro h
    have h0 := congrArg (fun x : Marked (Vertices m) 2 => x.embedding 0) h
    have h1 := congrArg (fun x : Marked (Vertices m) 2 => x.embedding 1) h
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    apply congrArg Marked.mk
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1

private theorem carries_to_red_edge {m : ℕ} (g : Equiv.Perm (Vertices m))
    (v : Vertices m) (i : Fin m) :
    g • edgeMark v = edgeMark (i, false) ↔
      v = g.symm (i, false) ∧ Shared (g • canonicalRed m) i := by
  rw [carry_edgeMark, ← g.eq_symm_apply (x := (i, false)) (y := v)]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem edge_indicator_split {m : ℕ} (w : Equiv.Perm (Vertices m) → K)
    (g : Equiv.Perm (Vertices m)) (i : Fin m) :
    (if Shared (g • canonicalRed m) i then w g else 0) =
      ∑ v : Vertices m, if g • edgeMark v = edgeMark (i, false) then w g else 0 := by
  simp_rw [carries_to_red_edge]
  by_cases h : Shared (g • canonicalRed m) i <;> simp [h]

/-- Each fixed red edge has marginal probability `1/(2m−1)`. -/
theorem red_edge_marginal {m : ℕ} (hm : 2 ≤ m)
    (w : Equiv.Perm (Vertices m) → K) (hw : ExactPairs w) (i : Fin m) :
    (∑ g : Equiv.Perm (Vertices m), if Shared (g • canonicalRed m) i then w g else 0) =
      1 / (2 * (m : K) - 1) := by
  simp_rw [edge_indicator_split w]
  rw [Finset.sum_comm]
  unfold ExactPairs at hw
  simp_rw [hw]
  have hmq : (2 : K) ≤ m := by exact_mod_cast hm
  have hpos : (0 : K) < (m : K) * 2 := by linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  rw [Nat.cast_descFactorial_two, Nat.cast_mul]
  push_cast
  rw [mul_one_div]
  simpa only [mul_one, mul_comm (m : K) 2] using
    mul_div_mul_left (1 : K) ((m : K) * 2 - 1) hpos.ne'

/-- An upper bound for all ordered-pair marginals bounds the total expected
overlap. This only uses the upper half of an approximate uniformity condition. -/
theorem meanShared_le_of_pair_upper {m : ℕ} (w : Equiv.Perm (Vertices m) → K)
    (b : K) (hb : ∀ x y : Marked (Vertices m) 2,
      (∑ g : Equiv.Perm (Vertices m), if g • x = y then w g else 0) ≤ b) :
    meanShared (fun g => g • canonicalRed m) w ≤ (m : K) * ((m : K) * 2) * b := by
  classical
  unfold meanShared
  simp_rw [edge_indicator_split w]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Vertices m, b := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun v _ => hb (edgeMark v) (edgeMark (i,false))
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem meanShared_lt_one_of_approx_pairs {m : ℕ} (hm : 2 ≤ m)
    (w : Equiv.Perm (Vertices m) → K) (ε : K) (hε : ε < 1 - 1 / (m : K))
    (hw : ∀ x y : Marked (Vertices m) 2,
      (∑ g : Equiv.Perm (Vertices m), if g • x = y then w g else 0) ≤
        (1 + ε) / ((Fintype.card (Vertices m)).descFactorial 2 : K)) :
    meanShared (fun g => g • canonicalRed m) w < 1 := by
  refine lt_of_le_of_lt (meanShared_le_of_pair_upper w _ hw) ?_
  simp only [Vertices, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_descFactorial_two, Nat.cast_mul, Nat.cast_ofNat]
  have hmq : (2 : K) ≤ m := by exact_mod_cast hm
  have hp : (0 : K) < (m : K) := by linarith
  have hs : (0 : K) < (m : K) * 2 - 1 := by linarith
  have he : ε * m < (m : K) - 1 := by
    have hh := (mul_lt_mul_of_pos_right hε hp)
    simpa [sub_mul, one_div, hp.ne'] using hh
  rw [← mul_div_assoc, div_lt_one (mul_pos (by positivity) hs)]
  nlinarith [mul_pos (show (0 : K) < m * 2 by positivity)
    (show (0 : K) < (m : K) - 1 - ε * m by linarith)]

/-- Exact expected number of shared edges for a pairwise uniform law. -/
theorem meanShared_canonical {m : ℕ} (hm : 2 ≤ m)
    (w : Equiv.Perm (Vertices m) → K) (hw : ExactPairs w) :
    meanShared (fun g => g • canonicalRed m) w = (m : K) / (2 * (m : K) - 1) := by
  unfold meanShared
  simp_rw [red_edge_marginal hm w hw]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Every normalized nonnegative pairwise uniform law contains a permutation
whose image of canonical red shares no edge with canonical red. -/
theorem exists_supported_no_common_edge {m : ℕ} (hm : 2 ≤ m)
    (w : Equiv.Perm (Vertices m) → K) (h0 : ∀ g, 0 ≤ w g)
    (h1 : ∑ g, w g = 1) (hw : ExactPairs w) :
    ∃ g, 0 < w g ∧ NoCommonEdge (g • canonicalRed m) := by
  apply exists_supported_of_mean_lt_one (fun g => g • canonicalRed m) w h0 h1
  rw [meanShared_canonical hm w hw]
  have hmq : (2 : K) ≤ m := by exact_mod_cast hm
  exact (div_lt_one (by linarith)).2 (by linarith)

end MatchingNoCommonEdge
