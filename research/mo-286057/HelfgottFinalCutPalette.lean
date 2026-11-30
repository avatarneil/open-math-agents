import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Closed-cut counting and the independent final draw estimate. -/

namespace HelfgottFinalCutPalette

open Finset

/-- For a fixed vertex, exactly one side of a nontrivial unordered cut omits
that vertex. Store that side as a nonempty finset. -/
abbrev Cut {V : Type*} (root : V) :=
  {S : Finset V // S.Nonempty ∧ root ∉ S}

section Cuts

variable {V : Type*} {root : V}

/-- Closure under a partition means that membership is constant on each fiber. -/
def PartitionClosed {B : Type*} (block : V → B) (S : Cut root) : Prop :=
  ∀ u v, block u = block v → (u ∈ S.val ↔ v ∈ S.val)

/-- Graph closure means that no edge crosses the cut. -/
def Closed (G : SimpleGraph V) (S : Cut root) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → (u ∈ S.val ↔ v ∈ S.val)

theorem closed_iff_partitionClosed (G : SimpleGraph V) (S : Cut root) :
    Closed G S ↔ PartitionClosed G.connectedComponentMk S := by
  constructor
  · intro h u v huv
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact huv
    clear huv
    induction walk with
    | nil => rfl
    | cons adj _ ih => exact (h adj).trans ih
  · intro h u v adj
    exact h u v (SimpleGraph.ConnectedComponent.sound adj.reachable)

theorem closed_sup (H X : SimpleGraph V) (S : Cut root) :
    Closed (H ⊔ X) S ↔ Closed H S ∧ Closed X S := by
  constructor
  · intro h
    constructor
    · intro u v adj
      exact h (Or.inl adj)
    · intro u v adj
      exact h (Or.inr adj)
  · rintro ⟨hH, hX⟩ u v (adj | adj)
    · exact hH adj
    · exact hX adj

/-- A family of distinct partition-closed cuts injects into the nonempty subsets
of blocks other than the root block. Surjective labels give the actual block count. -/
theorem partition_card_le {B : Type*} [Fintype B] (block : V → B)
    (family : Finset (Cut root)) (h : ∀ S ∈ family, PartitionClosed block S) :
    family.card ≤ 2 ^ (Fintype.card B - 1) - 1 := by
  classical
  let palette := ((univ : Finset B).erase (block root)).powerset.erase ∅
  have recover (S : Cut root) (hS : S ∈ family) (v : V) :
      block v ∈ S.val.image block ↔ v ∈ S.val := by
    constructor
    · rintro hv
      obtain ⟨u, hu, huv⟩ := mem_image.mp hv
      exact (h S hS u v huv).mp hu
    · intro hv
      exact mem_image_of_mem block hv
  have inj : Set.InjOn (fun S : Cut root => S.val.image block) family := by
    intro S hS T hT eq
    apply Subtype.ext
    ext v
    change S.val.image block = T.val.image block at eq
    rw [← recover S hS v, ← recover T hT v, eq]
  have sub : family.image (fun S => S.val.image block) ⊆ palette := by
    intro t ht
    obtain ⟨S, hS, rfl⟩ := mem_image.mp ht
    apply mem_erase.mpr
    refine ⟨(S.property.1.image _).ne_empty, mem_powerset.mpr ?_⟩
    intro b hb
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact S.property.2 ((recover S hS root).mp hb)
  calc
    family.card = (family.image fun S => S.val.image block).card :=
      (card_image_of_injOn inj).symm
    _ ≤ palette.card := card_le_card sub
    _ = 2 ^ (Fintype.card B - 1) - 1 := by
      simp [palette, card_erase_of_mem, card_powerset]

/-- For arbitrary labels, count only the blocks that occur. -/
theorem partition_card_le_image [Fintype V] {B : Type*} [DecidableEq B] (block : V → B)
    (family : Finset (Cut root)) (h : ∀ S ∈ family, PartitionClosed block S) :
    family.card ≤ 2 ^ (((univ : Finset V).image block).card - 1) - 1 := by
  let blocks := (univ : Finset V).image block
  let label (v : V) : blocks := ⟨block v, mem_image_of_mem block (mem_univ v)⟩
  have hb : ∀ S ∈ family, PartitionClosed label S := by
    intro S hS u v huv
    exact h S hS u v (congrArg Subtype.val huv)
  simpa only [Fintype.card_coe] using partition_card_le label family hb

/-- The number of actual connected components, including isolated vertices. -/
noncomputable def componentCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

theorem graph_card_le [Fintype V] (G : SimpleGraph V) (family : Finset (Cut root))
    (h : ∀ S ∈ family, Closed G S) :
    family.card ≤ 2 ^ (componentCount G - 1) - 1 := by
  let := Fintype.ofFinite G.ConnectedComponent
  rw [componentCount, Nat.card_eq_fintype_card]
  exact partition_card_le G.connectedComponentMk family fun S hS =>
    (closed_iff_partitionClosed G S).mp (h S hS)

end Cuts

/-- Rational probability weights on a finite outcome type, with zero weights allowed. -/
structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℚ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

section Probability

variable {Ω Λ I : Type*} [Fintype Ω] [Fintype Λ]

open scoped Classical in
noncomputable def indicator (P : Prop) : ℚ := if P then 1 else 0

noncomputable def Law.expect (μ : Law Ω) (f : Ω → ℚ) : ℚ :=
  ∑ x, μ.weight x * f x

noncomputable def Law.prob (μ : Law Ω) (P : Ω → Prop) : ℚ :=
  μ.expect fun x => indicator (P x)

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem Law.expect_mono (μ : Law Ω) {f g : Ω → ℚ} (h : ∀ x, f x ≤ g x) :
    μ.expect f ≤ μ.expect g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem Law.expect_add (μ : Law Ω) (f g : Ω → ℚ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  simp [Law.expect, mul_add, sum_add_distrib]

theorem Law.expect_const (μ : Law Ω) (c : ℚ) :
    μ.expect (fun _ => c) = c := by
  rw [Law.expect, ← sum_mul, μ.total, one_mul]

theorem Law.expect_sum (μ : Law Ω) (s : Finset I) (f : Ω → I → ℚ) :
    μ.expect (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, μ.expect (fun x => f x i) := by
  simp only [Law.expect, mul_sum]
  exact sum_comm

theorem Law.prob_nonneg (μ : Law Ω) (P : Ω → Prop) : 0 ≤ μ.prob P :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (indicator_nonneg (P x))

theorem Law.prob_le_one (μ : Law Ω) (P : Ω → Prop) : μ.prob P ≤ 1 := by
  rw [← μ.expect_const 1]
  exact μ.expect_mono fun x => indicator_le_one (P x)

theorem Law.prob_mono (μ : Law Ω) {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  classical
  apply μ.expect_mono
  intro x
  by_cases hp : P x
  · simp [indicator, hp, h x hp]
  · simpa [indicator, hp] using indicator_nonneg (Q x)

theorem Law.prob_union_le (μ : Law Ω) (s : Finset I) (P : I → Ω → Prop) :
    μ.prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, μ.prob (P i) := by
  classical
  unfold Law.prob
  rw [← μ.expect_sum s]
  apply μ.expect_mono
  intro x
  by_cases hx : ∃ i ∈ s, P i x
  · obtain ⟨i, hi, hp⟩ := hx
    have hs := single_le_sum (f := fun i => indicator (P i x))
      (fun j _ => indicator_nonneg (P j x)) hi
    simpa [indicator, hp, show (∃ j ∈ s, P j x) from ⟨i, hi, hp⟩] using hs
  · simp only [indicator, hx, if_false]
    exact sum_nonneg fun j _ => indicator_nonneg (P j x)

theorem Law.prob_or_le (μ : Law Ω) (P Q : Ω → Prop) :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  classical
  unfold Law.prob
  rw [← μ.expect_add]
  apply μ.expect_mono
  intro x
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [indicator, hp, hq]

/-- Independent draws are represented by iterated expectation over the two laws. -/
noncomputable def joint (μ : Law Ω) (ν : Law Λ) (P : Ω → Λ → Prop) : ℚ :=
  μ.expect fun x => ν.prob (P x)

theorem joint_and (μ : Law Ω) (ν : Law Λ) (P : Ω → Prop) (Q : Λ → Prop) :
    joint μ ν (fun x y => P x ∧ Q y) = μ.prob P * ν.prob Q := by
  classical
  change (∑ x, μ.weight x * ν.prob (fun y => P x ∧ Q y)) =
    (∑ x, μ.weight x * indicator (P x)) * ν.prob Q
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx, indicator, Law.prob, Law.expect]

theorem joint_union_le (μ : Law Ω) (ν : Law Λ) (s : Finset I)
    (P : I → Ω → Λ → Prop) :
    joint μ ν (fun x y => ∃ i ∈ s, P i x y) ≤ ∑ i ∈ s, joint μ ν (P i) := by
  simp only [joint, ← μ.expect_sum]
  exact μ.expect_mono fun x => ν.prob_union_le s (fun i => P i x)

section FinalDraw

variable {V : Type*} {root : V}
variable (μ : Law Ω) (ν : Law Λ) (H : Ω → SimpleGraph V) (X : Λ → SimpleGraph V)

noncomputable def prefixClosure (S : Cut root) : ℚ :=
  μ.prob fun x => Closed (H x) S

noncomputable def finalClosure (S : Cut root) : ℚ :=
  ν.prob fun y => Closed (X y) S

noncomputable def commonClosure (family : Finset (Cut root)) : ℚ :=
  joint μ ν fun x y => ∃ S ∈ family, Closed (H x ⊔ X y) S

open scoped Classical in
/-- The upper bound uses any nonnegative upper bound on the fixed-cut products.
The cutoff list contains cuts whose final closure probability is at least a. -/
theorem commonClosure_le [Fintype V] (family : Finset (Cut root)) (K M : ℕ) (a Δ : ℚ)
    (ha : 0 ≤ a) (hΔ : 0 ≤ Δ)
    (hprod : ∀ S ∈ family, prefixClosure μ H S * finalClosure ν X S ≤ Δ)
    (hlist : (family.filter (fun S => a ≤ finalClosure ν X S)).card ≤ M) :
    commonClosure μ ν H X family ≤
      μ.prob (fun x => K < componentCount (H x)) +
        ((2 ^ (K - 1) - 1 : ℕ) : ℚ) * a + (M : ℚ) * Δ := by
  classical
  let high := family.filter fun S => a ≤ finalClosure ν X S
  let low := family.filter fun S => finalClosure ν X S < a
  let P (S : Cut root) (x : Ω) (y : Λ) := Closed (H x) S ∧ Closed (X y) S
  have hsplit : commonClosure μ ν H X family ≤
      joint μ ν (fun x y => ∃ S ∈ low, P S x y) +
      joint μ ν (fun x y => ∃ S ∈ high, P S x y) := by
    unfold commonClosure joint
    rw [← μ.expect_add]
    apply μ.expect_mono
    intro x
    refine (ν.prob_mono ?_).trans (ν.prob_or_le _ _)
    rintro y ⟨S, hS, hclosed⟩
    have hc := (closed_sup (H x) (X y) S).mp hclosed
    rcases lt_or_ge (finalClosure ν X S) a with h | h
    · exact Or.inl ⟨S, mem_filter.mpr ⟨hS, h⟩, hc⟩
    · exact Or.inr ⟨S, mem_filter.mpr ⟨hS, h⟩, hc⟩
  have hhigh : joint μ ν (fun x y => ∃ S ∈ high, P S x y) ≤ (M : ℚ) * Δ := by
    refine (joint_union_le μ ν high P).trans ?_
    calc
      ∑ S ∈ high, joint μ ν (P S) ≤ ∑ _S ∈ high, Δ := by
        apply sum_le_sum
        intro S hS
        rw [show joint μ ν (P S) = prefixClosure μ H S * finalClosure ν X S
          from joint_and μ ν _ _]
        exact hprod S (mem_filter.mp hS).1
      _ = (high.card : ℚ) * Δ := by simp
      _ ≤ (M : ℚ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlist) hΔ
  let budget : ℚ := ((2 ^ (K - 1) - 1 : ℕ) : ℚ) * a
  have hbudget : 0 ≤ budget := mul_nonneg (by positivity) ha
  have hlow : joint μ ν (fun x y => ∃ S ∈ low, P S x y) ≤
      μ.prob (fun x => K < componentCount (H x)) + budget := by
    unfold joint Law.prob
    -- Keep the inner expectation in probability form.
    change μ.expect (fun x => ν.prob (fun y => ∃ S ∈ low, P S x y)) ≤
      μ.expect (fun x => indicator (K < componentCount (H x))) + budget
    rw [← μ.expect_const budget, ← μ.expect_add]
    apply μ.expect_mono
    intro x
    by_cases hx : K < componentCount (H x)
    · simpa [indicator, hx] using
        (ν.prob_le_one (fun y => ∃ S ∈ low, P S x y)).trans
          (le_add_of_nonneg_right hbudget)
    · simp only [indicator, hx, if_false, zero_add]
      let candidates := low.filter fun S => Closed (H x) S
      have hc : candidates.card ≤ 2 ^ (K - 1) - 1 :=
        (graph_card_le (H x) candidates fun S hS => (mem_filter.mp hS).2).trans
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega)
            (Nat.sub_le_sub_right (Nat.le_of_not_gt hx) 1)) 1)
      calc
        ν.prob (fun y => ∃ S ∈ low, P S x y) ≤
            ν.prob (fun y => ∃ S ∈ candidates, Closed (X y) S) :=
          ν.prob_mono fun _ ⟨S, hs, hh, hh'⟩ => ⟨S, mem_filter.mpr ⟨hs, hh⟩, hh'⟩
        _ ≤ ∑ S ∈ candidates, finalClosure ν X S := ν.prob_union_le _ _
        _ ≤ ∑ _S ∈ candidates, a := sum_le_sum fun _ hS =>
          le_of_lt (mem_filter.mp (mem_filter.mp hS).1).2
        _ = (candidates.card : ℚ) * a := by simp
        _ ≤ budget := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
  exact hsplit.trans (add_le_add hlow hhigh)

/-- Each eligible cut gives a lower bound by independence. This includes the
maximizing cut whenever the eligible family is nonempty. -/
theorem fixedCut_le_commonClosure (family : Finset (Cut root)) {S : Cut root}
    (hS : S ∈ family) :
    prefixClosure μ H S * finalClosure ν X S ≤ commonClosure μ ν H X family := by
  unfold prefixClosure finalClosure
  rw [← joint_and μ ν (fun x => Closed (H x) S) (fun y => Closed (X y) S)]
  unfold commonClosure joint
  exact μ.expect_mono fun x => ν.prob_mono fun y h =>
    ⟨S, hS, (closed_sup (H x) (X y) S).mpr h⟩

theorem commonClosure_nonneg (family : Finset (Cut root)) :
    0 ≤ commonClosure μ ν H X family :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (ν.prob_nonneg _)

/-- The largest product of the two fixed-cut closure probabilities.
The empty family has maximum zero by convention. -/
noncomputable def maxCutProduct (family : Finset (Cut root)) : ℚ :=
  if h : family.Nonempty then
    family.sup' h (fun S => prefixClosure μ H S * finalClosure ν X S)
  else 0

theorem maxCutProduct_le_commonClosure (family : Finset (Cut root)) :
    maxCutProduct μ ν H X family ≤ commonClosure μ ν H X family := by
  unfold maxCutProduct
  split
  · exact sup'_le _ _ fun _ hS => fixedCut_le_commonClosure μ ν H X family hS
  · exact commonClosure_nonneg μ ν H X family

open scoped Classical in
/-- The two-sided finite estimate, with zero as the maximum for an empty family. -/
theorem final_draw_estimate [Fintype V] (family : Finset (Cut root)) (K M : ℕ) (a : ℚ)
    (ha : 0 ≤ a) (hlist : (family.filter (fun S => a ≤ finalClosure ν X S)).card ≤ M) :
    maxCutProduct μ ν H X family ≤ commonClosure μ ν H X family ∧
    commonClosure μ ν H X family ≤
      μ.prob (fun x => K < componentCount (H x)) +
        ((2 ^ (K - 1) - 1 : ℕ) : ℚ) * a + (M : ℚ) * maxCutProduct μ ν H X family := by
  refine ⟨maxCutProduct_le_commonClosure μ ν H X family,
    commonClosure_le μ ν H X family K M a _ ha ?_ ?_ hlist⟩
  · unfold maxCutProduct
    split
    · rename_i h
      obtain ⟨S, hS⟩ := h
      have hn : 0 ≤ prefixClosure μ H S * finalClosure ν X S :=
        mul_nonneg (μ.prob_nonneg _) (ν.prob_nonneg _)
      exact hn.trans (le_sup' (fun T => prefixClosure μ H T * finalClosure ν X T) hS)
    · exact le_rfl
  · intro S hS
    rw [maxCutProduct, dif_pos ⟨S, hS⟩]
    exact le_sup' (fun T => prefixClosure μ H T * finalClosure ν X T) hS

end FinalDraw

end Probability

#print axioms partition_card_le
#print axioms partition_card_le_image
#print axioms graph_card_le
#print axioms commonClosure_le
#print axioms fixedCut_le_commonClosure
#print axioms final_draw_estimate

end HelfgottFinalCutPalette
