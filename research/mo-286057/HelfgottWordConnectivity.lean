import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite word codebook bounds connectivity through its pairwise agreement count. -/

namespace HelfgottWordConnectivity

open scoped BigOperators
open Finset

variable {V W : Type*} [Fintype V] [Fintype W]

noncomputable section

open Classical

/-- The entry of the averaged permutation transition from vertex `x` to vertex `y`. -/
def transition (g : W → Equiv.Perm V) (x y : V) : ℝ :=
  (∑ w : W, if g w x = y then (1 : ℝ) else 0) / Fintype.card W

/-- Squared Frobenius norm of the averaged transition. -/
def energy (g : W → Equiv.Perm V) : ℝ := ∑ x, ∑ y, transition g x y ^ 2

/-- Pairwise fixed-point count normalized by the square of the codebook size. -/
def fixedPointScore (g : W → Equiv.Perm V) : ℝ :=
  (∑ u : W, ∑ v : W, ((univ.filter fun x : V => (g u).symm (g v x) = x).card : ℝ)) /
    (Fintype.card W : ℝ) ^ 2

theorem energy_eq_fixedPointScore (g : W → Equiv.Perm V) :
    energy g = fixedPointScore g := by
  let hit (x y : V) (w : W) : ℝ := if g w x = y then 1 else 0
  have hpair (x : V) (u v : W) :
      (∑ y : V, hit x y u * hit x y v) =
        if (g u).symm (g v x) = x then 1 else 0 := by
    have heq : (g u).symm (g v x) = x ↔ g v x = g u x := by
      constructor
      · intro h
        simpa using congrArg (g u) h
      · intro h
        rw [h, Equiv.symm_apply_apply]
    rw [if_congr heq rfl rfl]
    simp only [hit, ite_mul, one_mul, zero_mul]
    simp
  have hrow (x : V) :
      (∑ y : V, (∑ w : W, hit x y w) ^ 2) =
        ∑ u : W, ∑ v : W, ∑ y : V, hit x y u * hit x y v := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  unfold energy transition fixedPointScore
  simp only [div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]
  change (∑ x : V, ∑ y : V, (∑ w : W, hit x y w) ^ 2) * ((Fintype.card W : ℝ) ^ 2)⁻¹ = _
  congr 1
  simp_rw [hrow, hpair]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  simp

/-- A row has mass one on the connected component of its starting vertex. -/
private theorem row_sum (H : SimpleGraph V) (g : W → Equiv.Perm V) [Nonempty W]
    (reach : ∀ w x, H.Reachable x (g w x)) (x : V) (c : H.ConnectedComponent)
    (hx : H.connectedComponentMk x = c) :
    ∑ y ∈ univ.filter (fun y => H.connectedComponentMk y = c), transition g x y = 1 := by
  unfold transition
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have hmem (w : W) : g w x ∈ univ.filter (fun y => H.connectedComponentMk y = c) :=
    mem_filter.mpr ⟨mem_univ _, (SimpleGraph.ConnectedComponent.sound (reach w x)).symm.trans hx⟩
  simp [hmem, Fintype.card_ne_zero]

private theorem row_energy (H : SimpleGraph V) (g : W → Equiv.Perm V) [Nonempty W]
    (reach : ∀ w x, H.Reachable x (g w x)) (x : V) (c : H.ConnectedComponent)
    (hx : H.connectedComponentMk x = c) :
    1 / ((univ.filter fun y => H.connectedComponentMk y = c).card : ℝ) ≤
      ∑ y : V, transition g x y ^ 2 := by
  let s : Finset V := univ.filter fun y => H.connectedComponentMk y = c
  have hxs : x ∈ s := mem_filter.mpr ⟨mem_univ _, hx⟩
  have hs : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨x, hxs⟩
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := transition g x)
  rw [row_sum H g reach x c hx, one_pow] at h
  exact ((div_le_iff₀ hs).2 (by simpa [mul_comm] using h)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sq_nonneg _)

/-- Cauchy–Schwarz on the rows supported by each component yields one unit per component. -/
theorem componentCount_le_energy (H : SimpleGraph V) (g : W → Equiv.Perm V) [Nonempty W]
    (reach : ∀ w x, H.Reachable x (g w x)) :
    (Nat.card H.ConnectedComponent : ℝ) ≤ energy g := by
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  unfold energy
  rw [Nat.card_eq_fintype_card, ← sum_fiberwise_of_maps_to
    (g := H.connectedComponentMk) (t := univ) (fun _ _ => mem_univ _)
    (fun x => ∑ y : V, transition g x y ^ 2)]
  have hcard : (Fintype.card H.ConnectedComponent : ℝ) =
      ∑ _ : H.ConnectedComponent, (1 : ℝ) := by simp
  rw [hcard]
  apply sum_le_sum
  intro c _
  let s : Finset V := univ.filter fun y => H.connectedComponentMk y = c
  obtain ⟨x, hx⟩ := c.exists_rep
  have hs : s.card ≠ 0 := card_ne_zero.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  calc
    (1 : ℝ) = ∑ _ ∈ s, 1 / (s.card : ℝ) := by simp [hs]
    _ ≤ ∑ x ∈ s, ∑ y : V, transition g x y ^ 2 :=
      sum_le_sum fun x hx => row_energy H g reach x c (mem_filter.mp hx).2

theorem componentCount_le_fixedPointScore (H : SimpleGraph V) (g : W → Equiv.Perm V)
    [Nonempty W] (reach : ∀ w x, H.Reachable x (g w x)) :
    (Nat.card H.ConnectedComponent : ℝ) ≤ fixedPointScore g :=
  energy_eq_fixedPointScore g ▸ componentCount_le_energy H g reach

variable {A : Type*} [Fintype A] [Nonempty V] [Nonempty W]

/-- Under a normalized nonnegative law, connectivity has mass at least two minus the score bound. -/
theorem connected_mass_ge (H : A → SimpleGraph V) (g : A → W → Equiv.Perm V)
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hnorm : ∑ a, p a = 1)
    (reach : ∀ a w x, (H a).Reachable x (g a w x)) (bound : ℝ)
    (hbound : ∑ a, p a * fixedPointScore (g a) ≤ bound) :
    2 - bound ≤ ∑ a, if (H a).Connected then p a else 0 := by
  have hpoint (a : A) :
      2 - (if (H a).Connected then (1 : ℝ) else 0) ≤ fixedPointScore (g a) := by
    let : Fintype (H a).ConnectedComponent := Fintype.ofFinite _
    refine le_trans ?_ (componentCount_le_fixedPointScore (H a) (g a) (reach a))
    rw [Nat.card_eq_fintype_card]
    by_cases hc : (H a).Connected
    · have : Nonempty (H a).ConnectedComponent :=
        ⟨(H a).connectedComponentMk (Classical.arbitrary V)⟩
      have h := Fintype.card_pos (α := (H a).ConnectedComponent)
      simp only [if_pos hc]
      norm_num
      exact_mod_cast h
    · have hn : ¬ Subsingleton (H a).ConnectedComponent := by
        intro h
        apply hc
        constructor
        intro x y
        exact SimpleGraph.ConnectedComponent.exact
          (h.elim ((H a).connectedComponentMk x) ((H a).connectedComponentMk y))
      have : Nontrivial (H a).ConnectedComponent := not_subsingleton_iff_nontrivial.mp hn
      have h := Fintype.one_lt_card (α := (H a).ConnectedComponent)
      simp only [if_neg hc, sub_zero]
      exact_mod_cast h
  have hsum : (∑ a, (2 * p a - (if (H a).Connected then p a else 0))) ≤ bound :=
    (sum_le_sum fun a _ => calc
      2 * p a - (if (H a).Connected then p a else 0) =
          p a * (2 - (if (H a).Connected then (1 : ℝ) else 0)) := by
        split <;> ring
      _ ≤ p a * fixedPointScore (g a) := mul_le_mul_of_nonneg_left (hpoint a) (hp a)).trans hbound
  rw [sum_sub_distrib, ← mul_sum, hnorm, mul_one] at hsum
  linarith

/-- An expected score strictly below two gives a connected configuration of positive weight. -/
theorem exists_connected_of_expected_lt_two (H : A → SimpleGraph V)
    (g : A → W → Equiv.Perm V) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hnorm : ∑ a, p a = 1) (reach : ∀ a w x, (H a).Reachable x (g a w x))
    (h : ∑ a, p a * fixedPointScore (g a) < 2) :
    ∃ a, 0 < p a ∧ (H a).Connected := by
  have hm := connected_mass_ge H g p hp hnorm reach _ le_rfl
  by_contra! hn
  have hz (a : A) : (if (H a).Connected then p a else 0) = 0 := by
    by_cases hc : (H a).Connected
    · exact if_pos hc |>.trans (le_antisymm (le_of_not_gt fun ha => hn a ha hc) (hp a))
    · exact if_neg hc
  simp [hz] at hm
  linarith

end

/-- Apply the letters from left to right. A true sign denotes the inverse letter. -/
def evalWord {I : Type*} (generator : I → Equiv.Perm V) :
    List (I × Bool) → Equiv.Perm V
  | [] => Equiv.refl V
  | (i, inverse) :: tail =>
      (if inverse then (generator i).symm else generator i).trans (evalWord generator tail)

omit [Fintype V] in
/-- Each letter stays within its own graph component, so every word stays within the
components of any common supergraph, including the union of three graph images. -/
theorem evalWord_reachable {I : Type*} (H : SimpleGraph V) (G : I → SimpleGraph V)
    (hle : ∀ i, G i ≤ H) (generator : I → Equiv.Perm V)
    (stays : ∀ i x, (G i).Reachable x (generator i x))
    (word : List (I × Bool)) (x : V) : H.Reachable x (evalWord generator word x) := by
  induction word generalizing x with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons letter tail ih =>
    obtain ⟨i, inverse⟩ := letter
    cases inverse
    · exact ((stays i x).mono (hle i)).trans (ih (generator i x))
    · have hr := ((stays i ((generator i).symm x)).mono (hle i)).symm
      simpa [evalWord] using hr.trans (by simpa using ih ((generator i).symm x))

omit [Fintype V] in
/-- In particular, words in three component-cycling permutations follow paths in
the union of the three graph images. -/
theorem threeImage_word_reachable (G : Fin 3 → SimpleGraph V)
    (generator : Fin 3 → Equiv.Perm V)
    (stays : ∀ i x, (G i).connectedComponentMk (generator i x) = (G i).connectedComponentMk x)
    (word : List (Fin 3 × Bool)) (x : V) :
    (⨆ i, G i).Reachable x (evalWord generator word x) :=
  evalWord_reachable _ G (le_iSup G) generator
    (fun i x => SimpleGraph.ConnectedComponent.exact (stays i x).symm) word x

#print axioms energy_eq_fixedPointScore
#print axioms componentCount_le_energy
#print axioms componentCount_le_fixedPointScore
#print axioms connected_mass_ge
#print axioms exists_connected_of_expected_lt_two
#print axioms evalWord_reachable
#print axioms threeImage_word_reachable

end HelfgottWordConnectivity
