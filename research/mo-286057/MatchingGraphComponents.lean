import MatchingConfigurationLaw
import MatchingCyclePartition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Matchings as simple graphs, and their union components

For a partner involution `R : MatchingConfigurationLaw.Matching V`:

* `graph R` is the actual `SimpleGraph` with `u ~ v ↔ R u = v`; every vertex has exactly
  one neighbour (`existsUnique_adj`, `neighborSet_eq`, `degree_eq_one`).
* `map_graph`: the `SimpleGraph.map` image along a permutation is the relabelled matching.
* `reachable_union_iff`: reachability in `graph R ⊔ graph B` is
  `MatchingCyclePartition.Reach R B`.
* `component_ncard_le`: a cap on every reach set bounds the support of every connected
  component; `component_ncard_le_of_fix` transports it along permutations fixing `R`.
* `BoundedLaw` is the conditional interface: a weight on permutations whose charged
  permutations all have reach sets of size `≤ cap`.  Under it the source event
  "some component has more than `9 * N / 10` vertices" has probability zero
  (`largeComponent_prob_zero`), and so has connectivity when `cap < |V|`
  (`connected_prob_zero`).  `boundedLaw_lift` supplies the interface from a bounded law
  on blue matchings through `MatchingPermutationLaw.lift`.
-/

namespace MatchingGraphComponents

open MatchingConfigurationLaw MatchingCyclePartition
open scoped BigOperators Classical

variable {V : Type*}

/-! ### The graph of one matching -/

/-- The simple graph whose edges are the pairs `{v, R v}`. -/
def graph (R : Matching V) : SimpleGraph V where
  Adj u v := R.val u = v
  symm := ⟨fun u v h => by
    subst h
    exact R.property.1 u⟩
  loopless := ⟨fun v h => R.property.2 v h⟩

theorem graph_adj (R : Matching V) (u v : V) : (graph R).Adj u v ↔ R.val u = v := Iff.rfl

theorem existsUnique_adj (R : Matching V) (v : V) : ∃! w, (graph R).Adj v w :=
  ⟨R.val v, rfl, fun _ (h : R.val v = _) => h.symm⟩

theorem neighborSet_eq (R : Matching V) (v : V) : (graph R).neighborSet v = {R.val v} := by
  ext w
  change R.val v = w ↔ w = R.val v
  exact eq_comm

theorem degree_eq_one (R : Matching V) (v : V) [Fintype ((graph R).neighborSet v)] :
    (graph R).degree v = 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_one_iff]
  exact ⟨⟨R.val v, rfl⟩, fun ⟨_, hw⟩ => Subtype.ext (Eq.symm (α := V) hw)⟩

private theorem smul_val (g : Equiv.Perm V) (M : Matching V) (v : V) :
    (g • M).val v = g (M.val (g.symm v)) := rfl

/-- Pushing the graph forward along a permutation gives the graph of the relabelled
matching. -/
theorem map_graph (g : Equiv.Perm V) (R : Matching V) :
    (graph R).map g.toEmbedding = graph (g • R) := by
  ext u v
  rw [SimpleGraph.map_adj, graph_adj, smul_val]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    rw [graph_adj] at hab
    simp [hab]
  · intro h
    refine ⟨g.symm u, g.symm v, ?_, by simp, by simp⟩
    rw [graph_adj, ← h, Equiv.symm_apply_apply]

/-! ### Union graphs -/

/-- The red/blue union graph. -/
def unionGraph (R B : Matching V) : SimpleGraph V := graph R ⊔ graph B

theorem unionGraph_adj (R B : Matching V) (u v : V) :
    (unionGraph R B).Adj u v ↔ R.val u = v ∨ B.val u = v := by
  simp [unionGraph, SimpleGraph.sup_adj, graph_adj]

theorem reachable_union_iff (R B : Matching V) (x y : V) :
    (unionGraph R B).Reachable x y ↔ Reach R.val B.val x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have : (unionGraph R B).Adj = fun u v => R.val u = v ∨ B.val u = v := by
    funext u v
    exact propext (unionGraph_adj R B u v)
  rw [this]
  rfl

theorem map_unionGraph (g : Equiv.Perm V) (R B : Matching V) :
    (unionGraph R B).map g.toEmbedding = unionGraph (g • R) (g • B) := by
  unfold unionGraph
  rw [← map_graph, ← map_graph]
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨a, b, hab | hab, rfl, rfl⟩
    · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr ⟨a, b, hab, rfl, rfl⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
    · exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨a, b, Or.inr hab, rfl, rfl⟩

theorem supp_eq (R B : Matching V) (x : V) :
    ((unionGraph R B).connectedComponentMk x).supp = {y | Reach R.val B.val x y} := by
  ext y
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm, reachable_union_iff]
  rfl

/-- A cap on every reach set bounds the support of every connected component. -/
theorem component_ncard_le (R B : Matching V) (cap : ℕ)
    (h : ∀ x, Nat.card {y // Reach R.val B.val x y} ≤ cap)
    (c : (unionGraph R B).ConnectedComponent) : c.supp.ncard ≤ cap := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h x =>
      rw [supp_eq, ← Nat.card_coe_set_eq]
      exact h x

/-- Conversely, a cap on component supports bounds every reach set. -/
theorem reach_card_le (R B : Matching V) (cap : ℕ)
    (h : ∀ c : (unionGraph R B).ConnectedComponent, c.supp.ncard ≤ cap) (x : V) :
    Nat.card {y // Reach R.val B.val x y} ≤ cap := by
  have := h ((unionGraph R B).connectedComponentMk x)
  rw [supp_eq, ← Nat.card_coe_set_eq] at this
  exact this

/-! ### Transport along permutations -/

theorem reach_smul (h : Equiv.Perm V) (A B : Matching V) (x y : V) :
    Reach (h • A).val (h • B).val (h x) (h y) ↔ Reach A.val B.val x y := by
  constructor
  · intro hr
    have hl := Relation.ReflTransGen.lift h.symm
      (r := fun u v => (h • A).val u = v ∨ (h • B).val u = v)
      (p := fun u v => A.val u = v ∨ B.val u = v) (fun u v (huv : _ ∨ _) => by
        rcases huv with e | e
        · left
          rw [← e, smul_val, Equiv.symm_apply_apply]
        · right
          rw [← e, smul_val, Equiv.symm_apply_apply]) _ _ hr
    have hl' : Reach A.val B.val (h.symm (h x)) (h.symm (h y)) := hl
    simpa only [Equiv.symm_apply_apply] using hl'
  · intro hr
    exact Relation.ReflTransGen.lift h
      (r := fun u v => A.val u = v ∨ B.val u = v)
      (p := fun u v => (h • A).val u = v ∨ (h • B).val u = v) (fun u v (huv : _ ∨ _) => by
        rcases huv with e | e
        · left
          rw [smul_val, Equiv.symm_apply_apply, e]
        · right
          rw [smul_val, Equiv.symm_apply_apply, e]) _ _ hr

theorem reach_card_smul (h : Equiv.Perm V) (A B : Matching V) (x : V) :
    Nat.card {y // Reach (h • A).val (h • B).val (h x) y} =
      Nat.card {y // Reach A.val B.val x y} :=
  (Nat.card_congr (h.subtypeEquiv fun y => (reach_smul h A B x y).symm)).symm

theorem reach_bound_smul (h : Equiv.Perm V) (A B : Matching V) (cap : ℕ)
    (hb : ∀ x, Nat.card {y // Reach A.val B.val x y} ≤ cap) (x : V) :
    Nat.card {y // Reach (h • A).val (h • B).val x y} ≤ cap := by
  have := reach_card_smul h A B (h.symm x)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  exact hb _

/-- Left multiplication by a permutation fixing `R` is a graph relabelling of the union
graph. -/
theorem unionGraph_fix (R : Matching V) (h g : Equiv.Perm V) (hR : h • R = R) :
    unionGraph R ((h * g) • R) = (unionGraph R (g • R)).map h.toEmbedding := by
  rw [map_unionGraph, hR, mul_smul]

theorem reach_bound_fix (R : Matching V) (h g : Equiv.Perm V) (hR : h • R = R) (cap : ℕ)
    (hb : ∀ x, Nat.card {y // Reach R.val (g • R).val x y} ≤ cap) (x : V) :
    Nat.card {y // Reach R.val ((h * g) • R).val x y} ≤ cap := by
  have := reach_bound_smul h R (g • R) cap hb x
  rwa [hR, ← mul_smul] at this

/-- The component bound survives left multiplication by permutations fixing `R`. -/
theorem component_ncard_le_of_fix (R : Matching V) (h g : Equiv.Perm V) (hR : h • R = R)
    (cap : ℕ) (hb : ∀ x, Nat.card {y // Reach R.val (g • R).val x y} ≤ cap)
    (c : (unionGraph R ((h * g) • R)).ConnectedComponent) : c.supp.ncard ≤ cap :=
  component_ncard_le _ _ cap (reach_bound_fix R h g hR cap hb) c

/-! ### Events under finite weights on permutations -/

/-- The source event: some component has more than `9 * N / 10` vertices. -/
def LargeComponent (G : SimpleGraph V) (N : ℕ) : Prop :=
  ∃ c : G.ConnectedComponent, (9 * N / 10 : ℚ) < c.supp.ncard

/-- Total weight of the permutations satisfying `P`. -/
noncomputable def prob [Fintype V] (w : Equiv.Perm V → ℚ) (P : Equiv.Perm V → Prop) : ℚ :=
  ∑ g, if P g then w g else 0

/-- Conditional interface: every permutation charged by `w` yields reach sets of size at
most `cap` in the union with `R`. -/
def BoundedLaw (R : Matching V) (w : Equiv.Perm V → ℚ) (cap : ℕ) : Prop :=
  ∀ g, w g ≠ 0 → ∀ x, Nat.card {y // Reach R.val (g • R).val x y} ≤ cap

theorem prob_eq_zero [Fintype V] (w : Equiv.Perm V → ℚ) (P : Equiv.Perm V → Prop)
    (hP : ∀ g, w g ≠ 0 → ¬ P g) : prob w P = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  by_cases hw : w g = 0
  · simp [hw]
  · simp [hP g hw]

theorem prob_eq_total [Fintype V] (w : Equiv.Perm V → ℚ) (P : Equiv.Perm V → Prop)
    (hP : ∀ g, w g ≠ 0 → P g) : prob w P = ∑ g, w g := by
  apply Finset.sum_congr rfl
  intro g _
  by_cases hw : w g = 0
  · simp [hw]
  · simp [hP g hw]

theorem BoundedLaw.component_le {R : Matching V} {w : Equiv.Perm V → ℚ} {cap : ℕ}
    (hb : BoundedLaw R w cap) {g : Equiv.Perm V} (hg : w g ≠ 0)
    (c : (unionGraph R (g • R)).ConnectedComponent) : c.supp.ncard ≤ cap :=
  component_ncard_le _ _ cap (hb g hg) c

/-- The law stays bounded after left-translating its weights by a permutation fixing `R`. -/
theorem BoundedLaw.translate {R : Matching V} {w : Equiv.Perm V → ℚ} {cap : ℕ}
    (hb : BoundedLaw R w cap) (h : Equiv.Perm V) (hR : h • R = R) :
    BoundedLaw R (fun g => w (h⁻¹ * g)) cap := by
  intro g hg
  have := reach_bound_fix R h (h⁻¹ * g) hR cap (hb _ hg)
  rwa [mul_inv_cancel_left] at this

/-- With nonnegative normalized weights, all components are bounded with probability one. -/
theorem bounded_prob_one [Fintype V] {R : Matching V} {w : Equiv.Perm V → ℚ} {cap : ℕ}
    (hb : BoundedLaw R w cap) (hw : ∑ g, w g = 1) :
    prob w (fun g => ∀ c : (unionGraph R (g • R)).ConnectedComponent,
      c.supp.ncard ≤ cap) = 1 := by
  rw [prob_eq_total _ _ (fun g hg => hb.component_le hg), hw]

/-- The source event has probability zero once `cap ≤ 9 * N / 10`. -/
theorem largeComponent_prob_zero [Fintype V] {R : Matching V} {w : Equiv.Perm V → ℚ}
    {cap : ℕ} (hb : BoundedLaw R w cap) (N : ℕ) (hcap : (cap : ℚ) ≤ 9 * N / 10) :
    prob w (fun g => LargeComponent (unionGraph R (g • R)) N) = 0 := by
  apply prob_eq_zero
  rintro g hg ⟨c, hc⟩
  have hle : (c.supp.ncard : ℚ) ≤ cap := by exact_mod_cast hb.component_le hg c
  linarith

/-- Connectivity has probability zero once `cap < |V|`. -/
theorem connected_prob_zero [Fintype V] {R : Matching V} {w : Equiv.Perm V → ℚ}
    {cap : ℕ} (hb : BoundedLaw R w cap) (hcap : cap < Fintype.card V) :
    prob w (fun g => (unionGraph R (g • R)).Connected) = 0 := by
  apply prob_eq_zero
  intro g hg hconn
  obtain ⟨x⟩ := hconn.nonempty
  have hsupp : ((unionGraph R (g • R)).connectedComponentMk x).supp = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact hconn.preconnected y x
  have hle := hb.component_le hg ((unionGraph R (g • R)).connectedComponentMk x)
  rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

/-- Interface from a bounded law on blue matchings: lifting it to permutations with
`MatchingPermutationLaw.lift` preserves the bound. -/
theorem boundedLaw_lift [Fintype V] (R : Matching V) (wB : Matching V → ℚ) (cap : ℕ)
    (hB : ∀ B, wB B ≠ 0 → ∀ x, Nat.card {y // Reach R.val B.val x y} ≤ cap) :
    BoundedLaw R (MatchingPermutationLaw.lift (G := Equiv.Perm V) R wB) cap := by
  intro g hg
  apply hB
  intro h0
  apply hg
  simp [MatchingPermutationLaw.lift, h0]

end MatchingGraphComponents
