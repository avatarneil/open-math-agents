import HelfgottBlockSwitch
import MatchingApproximateCopies
import MatchingInvariantPair

/-! Ordered-tuple positivity supplies the alternate edges of a path through
the blocks, including singleton blocks. -/

namespace HelfgottTupleBlockPath

open MatchingConfigurationLaw HelfgottBlockSwitch
open MatchingApproximateCopies (tupleMass RelativeUpTo)
open MatchingInvariantPair (imageMass imageMass_pos_iff)
open MatchingUniformImage (canonicalRed)
open scoped BigOperators Classical

abbrev Vertex (m : ℕ) := Fin m × Bool
abbrev Perm (m : ℕ) := Equiv.Perm (Vertex m)

/-- Every injection-to-injection tuple event of length at most `k` has positive mass. -/
def PositiveTuples {m : ℕ} (k : ℕ) (w : Perm m → ℝ) : Prop :=
  ∀ t ≤ k, ∀ x y : Fin t ↪ Vertex m, 0 < tupleMass w ⟨x⟩ ⟨y⟩

theorem positiveTuples_of_relativeUpTo {m k : ℕ} {ε : ℝ} {w : Perm m → ℝ}
    (hε : ε < 1) (hw : RelativeUpTo k ε w) : PositiveTuples k w := by
  intro t ht x y
  have hc : t ≤ Fintype.card (Vertex m) := by
    simpa using Fintype.card_le_of_injective x x.injective
  have hd : 0 < (Fintype.card (Vertex m)).descFactorial t :=
    Nat.descFactorial_pos.mpr hc
  exact (div_pos (sub_pos.mpr hε) (Nat.cast_pos.mpr hd)).trans_le (hw t ht ⟨x⟩ ⟨y⟩).1

private theorem exists_supported_tuple {m k t : ℕ} {w : Perm m → ℝ}
    (hw : ∀ g, 0 ≤ w g) (htuple : PositiveTuples k w) (ht : t ≤ k)
    (x y : Fin t ↪ Vertex m) :
    ∃ g, 0 < w g ∧ ∀ j, g (x j) = y j := by
  have h := htuple t ht x y
  unfold tupleMass at h
  rw [Finset.sum_pos_iff_of_nonneg (fun g _ => by split_ifs <;> simp [hw g])] at h
  obtain ⟨g, _, hg⟩ := h
  split_ifs at hg with he
  · exact ⟨g, hg, fun j => congrArg (fun a : Marked (Vertex m) t => a.embedding j) he⟩
  · exact (lt_irrefl _ hg).elim

private theorem imageMass_nonneg {m : ℕ} {w : Perm m → ℝ} (hw : ∀ g, 0 ≤ w g)
    (B : Matching (Vertex m)) : 0 ≤ imageMass w B := by
  unfold imageMass
  exact Finset.sum_nonneg fun g _ => by split_ifs <;> simp [hw g]

private theorem supported_path_edges {m k n : ℕ} (p : Vertex m → Fin (n + 1))
    (rep : Fin (n + 1) ↪ Vertex m) (hrep : ∀ i, p (rep i) = i)
    (hn : n ≤ 2 * (k / 2)) (w : Perm m → ℝ)
    (hw : ∀ g, 0 ≤ w g) (htuple : PositiveTuples k w)
    (offset : ℕ) (hoffset : offset ≤ 1) :
    ∃ B, 0 < imageMass w B ∧ ∀ i : Fin n, i.val % 2 = offset →
      ProjectedEdge p B i.castSucc i.succ := by
  let r := (n + 1 - offset) / 2
  have hr : 2 * r + offset ≤ n + 1 := by dsimp [r]; omega
  have hk : 2 * r ≤ k := by dsimp [r]; omega
  have hcard : n + 1 ≤ m * 2 := by
    simpa using Fintype.card_le_of_injective rep rep.injective
  have hm : r ≤ m := by omega
  -- Read the first r canonical pairs consecutively, false endpoint first.
  let x : Fin (2 * r) ↪ Vertex m :=
    ⟨fun j => (⟨j.val / 2, by have := j.isLt; omega⟩, decide (j.val % 2 = 1)), by
      intro a b hab
      have hdiv := congrArg (fun v : Vertex m => v.1.val) hab
      have hmod := congrArg Prod.snd hab
      change a.val / 2 = b.val / 2 at hdiv
      change decide (a.val % 2 = 1) = decide (b.val % 2 = 1) at hmod
      have hmod' := decide_eq_decide.mp hmod
      exact Fin.ext (by omega)⟩
  -- Offset zero starts at block 0, and offset one starts at block 1.
  let y : Fin (2 * r) ↪ Vertex m :=
    ⟨fun j => rep ⟨j.val + offset, by have := j.isLt; omega⟩, by
      intro a b hab
      have he := congrArg Fin.val (rep.injective hab)
      exact Fin.ext (by change a.val + offset = b.val + offset at he; omega)⟩
  obtain ⟨g, hg, hmap⟩ := exists_supported_tuple hw htuple hk x y
  refine ⟨g • canonicalRed m, (imageMass_pos_iff w hw _).2 ⟨g, hg, rfl⟩, ?_⟩
  intro i hi
  have hiLt := i.isLt
  have hpair : i.val - offset + 1 < 2 * r := by dsimp [r]; omega
  let a : Fin (2 * r) := ⟨i.val - offset, by omega⟩
  let b : Fin (2 * r) := ⟨i.val - offset + 1, hpair⟩
  have hred : (canonicalRed m).val (x a) = x b := by
    have ha : a.val % 2 = 0 := by dsimp [a]; omega
    have hb : b.val % 2 = 1 := by dsimp [b]; omega
    have hab : a.val / 2 = b.val / 2 := by dsimp [a, b]; omega
    change ((⟨a.val / 2, _⟩ : Fin m), !decide (a.val % 2 = 1)) =
      ((⟨b.val / 2, _⟩ : Fin m), decide (b.val % 2 = 1))
    exact Prod.ext (Fin.ext hab) (by simp [ha, hb])
  have ha : p (y a) = i.castSucc := by
    change p (rep _) = _
    rw [hrep]
    exact Fin.ext (by change i.val - offset + offset = i.val; omega)
  have hb : p (y b) = i.succ := by
    change p (rep _) = _
    rw [hrep]
    exact Fin.ext (by change i.val - offset + 1 + offset = i.val + 1; omega)
  refine ⟨g (x a), (congrArg p (hmap a)).trans ha, ?_⟩
  change p (g ((canonicalRed m).val (g.symm (g (x a))))) = i.succ
  rw [Equiv.symm_apply_apply, hred, hmap b, hb]

/-- With at most `2 * (k / 2) + 1` blocks, the independent matching images
have positive connected mass if the second image support is block-closed. -/
theorem connectedMass_pos_of_positiveTuples {m k n : ℕ}
    (p : Vertex m → Fin (n + 1)) (hp : Function.Surjective p)
    (hn : n ≤ 2 * (k / 2)) (w z : Perm m → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hclosed : BlockSupportClosed p (imageMass z))
    (hwt : PositiveTuples k w) (hzt : PositiveTuples k z) :
    0 < connectedMass (imageMass w) (imageMass z) := by
  let rep : Fin (n + 1) ↪ Vertex m :=
    ⟨fun i => Classical.choose (hp i), fun {i j} h =>
      (Classical.choose_spec (hp i)).symm.trans
        ((congrArg p h).trans (Classical.choose_spec (hp j)))⟩
  have hrep : ∀ i, p (rep i) = i := fun i => Classical.choose_spec (hp i)
  apply @connectedMass_pos_of_alternating_path _ inferInstance ⟨rep 0⟩ _ p hp _ _
    (imageMass_nonneg hw) (imageMass_nonneg hz) hclosed
  · exact supported_path_edges p rep hrep hn w hw hwt 0 (by omega)
  · obtain ⟨B, hB, hedge⟩ := supported_path_edges p rep hrep hn z hz hzt 1 (by omega)
    exact ⟨B, hB, fun i hi => hedge i (by omega)⟩

/-- Relative tuple bounds through size 100 with error below 1 suffice for
any surjective labelling by up to 101 blocks. -/
theorem connectedMass_pos_100_tuples_101_blocks {m n : ℕ} {ε δ : ℝ}
    (p : Vertex m → Fin (n + 1)) (hp : Function.Surjective p)
    (hn : n + 1 ≤ 101) (w z : Perm m → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hclosed : BlockSupportClosed p (imageMass z))
    (hε : ε < 1) (hδ : δ < 1) (hwt : RelativeUpTo 100 ε w)
    (hzt : RelativeUpTo 100 δ z) :
    0 < connectedMass (imageMass w) (imageMass z) :=
  connectedMass_pos_of_positiveTuples p hp (k := 100) (by omega) w z hw hz hclosed
    (positiveTuples_of_relativeUpTo hε hwt) (positiveTuples_of_relativeUpTo hδ hzt)

end HelfgottTupleBlockPath
