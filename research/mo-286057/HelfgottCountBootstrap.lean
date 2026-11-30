import HelfgottGraphIncidence
import MatchingApproximateCopies
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! One bootstrap step for the component count under an upper two-tuple cap. -/

namespace HelfgottCountBootstrap

open scoped BigOperators Classical
open HelfgottGraphIncidence (NoIsolates relabel)
open MatchingConfigurationLaw (Marked)
open MatchingApproximateCopies (tupleMass)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An upper bound on every ordered two-tuple cylinder. -/
def UpperTwo (w : Equiv.Perm V → ℚ) (κ : ℚ) : Prop :=
  ∀ x y : Marked V 2,
    tupleMass w x y ≤ κ / ((Fintype.card V).descFactorial 2 : ℚ)

private theorem inverse_two_expansion (w : Equiv.Perm V → ℚ)
    (y : Marked V 2) (test : Marked V 2 → ℚ) :
    (∑ p : Equiv.Perm V, w p * test (p⁻¹ • y)) =
      ∑ x, tupleMass w x y * test x := by
  unfold tupleMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [smul_eq_iff_eq_inv_smul, ite_mul]

/-- Nonnegative tests of the inverse image of a fixed ordered pair inherit the
upper cylinder factor relative to a uniform permutation. -/
theorem inverse_two_mean_le {w : Equiv.Perm V → ℚ} {κ : ℚ} (hw : UpperTwo w κ)
    (y : Marked V 2) (test : Marked V 2 → ℚ) (htest : ∀ x, 0 ≤ test x) :
    (∑ p : Equiv.Perm V, w p * test (p⁻¹ • y)) ≤
      κ * ∑ p : Equiv.Perm V, MatchingExactEmbeddings.uniformWeight V p * test (p⁻¹ • y) := by
  rw [inverse_two_expansion, inverse_two_expansion, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have huniform : tupleMass (MatchingExactEmbeddings.uniformWeight V) x y =
      1 / ((Fintype.card V).descFactorial 2 : ℚ) :=
    MatchingExactEmbeddings.uniformWeight_exact 2 2 le_rfl x y
  rw [← mul_assoc, huniform, mul_one_div]
  exact mul_le_mul_of_nonneg_right (hw x y) (htest x)

/-- The mate of a target vertex, obtained by transporting a fixed source selector. -/
def mate (m : V → V) (p : Equiv.Perm V) (x : V) : V :=
  p (m (p.symm x))

def orderedPair (x y : V) (h : x ≠ y) : Marked V 2 :=
  ⟨⟨![x,y], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem carries_pair (p : Equiv.Perm V) {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    p • orderedPair a b hab = orderedPair x y hxy ↔ p a = x ∧ p b = y := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Marked V 2 => z.embedding 0) h,
      congrArg (fun z : Marked V 2 => z.embedding 1) h⟩
  · rintro ⟨h₀, h₁⟩
    apply congrArg Marked.mk
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁

/-- The relabeled mate event is the disjoint union of its two-tuple cylinders. -/
theorem mate_mass_eq (w : Equiv.Perm V → ℚ) (m : V → V) (hm : ∀ u, u ≠ m u)
    {x y : V} (hxy : x ≠ y) :
    (∑ p, if mate m p x = y then w p else 0) =
      ∑ u, tupleMass w (orderedPair u (m u) (hm u)) (orderedPair x y hxy) := by
  unfold tupleMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [carries_pair, ← p.eq_symm_apply, ite_and]
  simp [mate, ← p.eq_symm_apply]

theorem mate_mass_le (w : Equiv.Perm V → ℚ) {κ : ℚ} (hw : UpperTwo w κ)
    (hN : 2 ≤ Fintype.card V) (m : V → V) (hm : ∀ u, u ≠ m u)
    {x y : V} (hxy : x ≠ y) :
    (∑ p, if mate m p x = y then w p else 0) ≤ κ / ((Fintype.card V : ℚ) - 1) := by
  rw [mate_mass_eq w m hm hxy]
  refine (Finset.sum_le_sum fun u _ => hw (orderedPair u (m u) (hm u)) (orderedPair x y hxy)).trans_eq ?_
  have hpos : (1 : ℚ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have hc : (Fintype.card V : ℚ) ≠ 0 := by linarith
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.mul_one, Nat.sub_zero, Nat.cast_mul]
  rw [Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one]
  field_simp

/-- The map sending each old component to the component containing it after the union. -/
def componentMap (A B : SimpleGraph V) :
    A.ConnectedComponent → (A ⊔ B).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map (.ofLE le_sup_left)

omit [Fintype V] [DecidableEq V] in
private theorem componentMap_surjective (A B : SimpleGraph V) :
    Function.Surjective (componentMap A B) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x => exact ⟨A.connectedComponentMk x, rfl⟩

/-- An old component is unmerged if it alone maps to its new component. -/
def Unmerged (A B : SimpleGraph V) (c : A.ConnectedComponent) : Prop :=
  ∀ d, componentMap A B d = componentMap A B c → d = c

noncomputable def unmergedCount (A B : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (Unmerged A B)).card

/-- The deterministic count inequality, in doubled form to avoid natural division. -/
theorem component_count_step (A B : SimpleGraph V) :
    2 * Fintype.card (A ⊔ B).ConnectedComponent ≤
      Fintype.card A.ConnectedComponent + unmergedCount A B := by
  let f := componentMap A B
  let s (b) := Finset.univ.filter (fun a => f a = b)
  have total : (∑ b, (s b).card) = Fintype.card A.ConnectedComponent := by
    exact (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have isolated : (∑ b, ((s b).filter (Unmerged A B)).card) = unmergedCount A B := by
    rw [unmergedCount, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [s]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    ext a
    simp [and_comm]
  rw [← total, ← isolated, ← Finset.sum_add_distrib]
  have hcount : (∑ _ : (A ⊔ B).ConnectedComponent, 2) =
      2 * Fintype.card (A ⊔ B).ConnectedComponent := by simp [mul_comm]
  rw [← hcount]
  apply Finset.sum_le_sum
  intro b _
  obtain ⟨a, ha⟩ := componentMap_surjective A B b
  have ham : a ∈ s b := by simp [s, f, ha]
  by_cases h : Unmerged A B a
  · have h₁ := Finset.card_pos.mpr ⟨a, ham⟩
    have h₂ := Finset.card_pos.mpr
      (show (((s b).filter (Unmerged A B))).Nonempty from ⟨a, Finset.mem_filter.mpr ⟨ham, h⟩⟩)
    omega
  · unfold Unmerged at h
    push Not at h
    obtain ⟨d, hd, hne⟩ := h
    have hdm : d ∈ s b := by simp [s, f, hd, ha]
    have hbound : 2 ≤ (s b).card := by
      have hsub : ({a, d} : Finset A.ConnectedComponent) ⊆ s b :=
        Finset.insert_subset_iff.mpr ⟨ham, Finset.singleton_subset_iff.mpr hdm⟩
      simpa [Ne.symm hne] using Finset.card_le_card hsub
    omega


omit [Fintype V] [DecidableEq V] in
private theorem old_mk_eq_of_unmerged {A B : SimpleGraph V}
    {x y : V} (h : Unmerged A B (A.connectedComponentMk x)) (hy : B.Adj x y) :
    A.connectedComponentMk y = A.connectedComponentMk x :=
  h _ (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (A ⊔ B).Adj y x from Or.inr hy.symm))

private theorem mass_mem_eq (w : Equiv.Perm V → ℚ) (m : V → V) (x : V)
    (s : Finset V) :
    (∑ p, if mate m p x ∈ s then w p else 0) =
      ∑ y ∈ s, ∑ p, if mate m p x = y then w p else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp

/-- Sharp expected number of old components that remain unmerged. -/
theorem expected_unmerged_le_sharp (A G : SimpleGraph V) (hG : NoIsolates G)
    (w : Equiv.Perm V → ℚ) (hw₀ : ∀ p, 0 ≤ w p) {κ : ℚ} (hw : UpperTwo w κ)
    (hN : 2 ≤ Fintype.card V) :
    (∑ p, w p * (unmergedCount A (relabel p G) : ℚ)) ≤
      κ * ((Fintype.card V : ℚ) - Fintype.card A.ConnectedComponent) /
        ((Fintype.card V : ℚ) - 1) := by
  let m (u : V) := Classical.choose (hG u)
  have hm (u : V) : G.Adj u (m u) := Classical.choose_spec (hG u)
  have hmne (u : V) : u ≠ m u := (hm u).ne
  have exrep (c : A.ConnectedComponent) : ∃ x, A.connectedComponentMk x = c :=
    c.ind fun x => ⟨x, rfl⟩
  let rep (c : A.ConnectedComponent) := Classical.choose (exrep c)
  have hrep (c : A.ConnectedComponent) : A.connectedComponentMk (rep c) = c :=
    Classical.choose_spec (exrep c)
  let block (c : A.ConnectedComponent) := Finset.univ.filter (fun x => A.connectedComponentMk x = c)
  let others (c : A.ConnectedComponent) := (block c).erase (rep c)
  have hadj (p : Equiv.Perm V) (x : V) : (relabel p G).Adj x (mate m p x) := by
    change G.Adj (p.symm x) (p.symm (p (m (p.symm x))))
    simpa only [Equiv.symm_apply_apply] using hm (p.symm x)
  have hmem (p : Equiv.Perm V) (c : A.ConnectedComponent)
      (h : Unmerged A (relabel p G) c) : mate m p (rep c) ∈ others c := by
    rw [← hrep c] at h
    exact Finset.mem_erase.mpr ⟨(hadj p (rep c)).ne.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (old_mk_eq_of_unmerged h (hadj p (rep c))).trans (hrep c)⟩⟩
  have size (c : A.ConnectedComponent) : (others c).card + 1 = (block c).card :=
    Finset.card_erase_add_one (by simp [block, hrep])
  have total : (∑ c, (block c).card) = Fintype.card V :=
    (Finset.card_eq_sum_card_fiberwise (f := A.connectedComponentMk) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have totalOthers : (∑ c, ((others c).card : ℚ)) =
      (Fintype.card V : ℚ) - Fintype.card A.ConnectedComponent := by
    have ht : (∑ c, (others c).card) + Fintype.card A.ConnectedComponent =
        Fintype.card V := by
      have ones : (∑ _ : A.ConnectedComponent, (1 : ℕ)) =
          Fintype.card A.ConnectedComponent := by simp
      rw [← ones, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun c _ => size c).trans total
    exact eq_sub_of_add_eq (by exact_mod_cast ht)
  have expand (p : Equiv.Perm V) :
      w p * (unmergedCount A (relabel p G) : ℚ) =
        ∑ c, if Unmerged A (relabel p G) c then w p else 0 := by
    rw [← Finset.sum_filter]
    simp [unmergedCount, mul_comm]
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ c, ∑ p, if mate m p (rep c) ∈ others c then w p else 0 := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro p _
      by_cases h : Unmerged A (relabel p G) c
      · simp [h, hmem p c h]
      · simp only [h, if_false]
        exact ite_nonneg (hw₀ p) le_rfl
    _ ≤ ∑ c, ((others c).card : ℚ) * (κ / ((Fintype.card V : ℚ) - 1)) := by
      apply Finset.sum_le_sum
      intro c _
      rw [mass_mem_eq, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro y hy
      exact mate_mass_le w hw hN m hmne (Finset.mem_erase.mp hy).1.symm
    _ = _ := by rw [← Finset.sum_mul, totalOthers]; ring

/-- In particular, the expected number of unmerged components is at most the cap factor. -/
theorem expected_unmerged_le (A G : SimpleGraph V) (hG : NoIsolates G)
    (w : Equiv.Perm V → ℚ) (hw₀ : ∀ p, 0 ≤ w p) {κ : ℚ} (hκ : 0 ≤ κ)
    (hw : UpperTwo w κ) (hN : 2 ≤ Fintype.card V) :
    (∑ p, w p * (unmergedCount A (relabel p G) : ℚ)) ≤ κ := by
  apply (expected_unmerged_le_sharp A G hG w hw₀ hw hN).trans
  have hpos : (1 : ℚ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hC : (1 : ℚ) ≤ Fintype.card A.ConnectedComponent := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨A.connectedComponentMk x⟩)
  apply (div_le_iff₀ (by linarith : (0 : ℚ) < (Fintype.card V : ℚ) - 1)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith) hκ

/-- The one-step bound for a normalized law, retaining the sharp correction. -/
theorem expected_component_count_step (A G : SimpleGraph V) (hG : NoIsolates G)
    (w : Equiv.Perm V → ℚ) (hw₀ : ∀ p, 0 ≤ w p) (hw₁ : ∑ p, w p = 1)
    {κ : ℚ} (hw : UpperTwo w κ) (hN : 2 ≤ Fintype.card V) :
    (∑ p, w p * (Fintype.card (A ⊔ relabel p G).ConnectedComponent : ℚ)) ≤
      ((Fintype.card A.ConnectedComponent : ℚ) +
        κ * ((Fintype.card V : ℚ) - Fintype.card A.ConnectedComponent) /
          ((Fintype.card V : ℚ) - 1)) / 2 := by
  have h := expected_unmerged_le_sharp A G hG w hw₀ hw hN
  have step (p : Equiv.Perm V) :
      2 * (Fintype.card (A ⊔ relabel p G).ConnectedComponent : ℚ) ≤
        Fintype.card A.ConnectedComponent + (unmergedCount A (relabel p G) : ℚ) := by
    exact_mod_cast component_count_step A (relabel p G)
  have summed := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    mul_le_mul_of_nonneg_left (step p) (hw₀ p)
  simp_rw [mul_left_comm (w _) 2, mul_add] at summed
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul] at summed
  linarith

end HelfgottCountBootstrap

#print axioms HelfgottCountBootstrap.inverse_two_mean_le
#print axioms HelfgottCountBootstrap.mate_mass_eq
#print axioms HelfgottCountBootstrap.mate_mass_le
#print axioms HelfgottCountBootstrap.component_count_step
#print axioms HelfgottCountBootstrap.expected_unmerged_le_sharp
#print axioms HelfgottCountBootstrap.expected_unmerged_le
#print axioms HelfgottCountBootstrap.expected_component_count_step
