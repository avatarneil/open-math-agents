import MatchingOrbitConnection
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Necessity in the matching orbit connection criterion

Each red pair supplies one edge of a bipartite incidence graph on the
two sets of overlay components. Connectivity of the blue union forces
that incidence graph to be connected. Collapsing parallel edges leaves
at most `m` simple edges, so the spanning-tree bound gives at most
`m+1` component nodes.
-/

namespace MatchingOrbitNecessity

open MatchingConfigurationLaw MatchingGraphComponents MatchingConnectedIncidence
open MatchingIncidenceRelabel
open MatchingUniformImage (canonicalRed)
open scoped Classical

/-- The simple graph obtained by collapsing parallel incidence edges. -/
def incidenceGraph {E L R : Type} (l : E → L) (r : E → R) : SimpleGraph (L ⊕ R) where
  Adj u v := (∃ e, u = .inl (l e) ∧ v = .inr (r e)) ∨
    (∃ e, v = .inl (l e) ∧ u = .inr (r e))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro x (⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩) <;> cases hi⟩

private theorem incidence_adj {E L R : Type} (l : E → L) (r : E → R) (e : E) :
    (incidenceGraph l r).Adj (.inl (l e)) (.inr (r e)) :=
  Or.inl ⟨e, rfl, rfl⟩

/-- Edge-index connectivity and positive degrees imply incidence-vertex connectivity. -/
theorem incidence_connected {E L R : Type} [Nonempty E] {l : E → L} {r : E → R}
    (hl : Function.Surjective l) (hr : Function.Surjective r) (hc : Connected l r) :
    (incidenceGraph l r).Connected := by
  let G := incidenceGraph l r
  have leftRight (e : E) : G.Reachable (.inl (l e)) (.inr (r e)) :=
    (incidence_adj l r e).reachable
  have leftLeft (e f : E) : G.Reachable (.inl (l e)) (.inl (l f)) := by
    have h := hc e f
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail u v _ huv ih =>
      apply ih.trans
      rcases huv with h | h
      · rw [h]
      · have hp := leftRight u
        rw [h] at hp
        exact hp.trans (leftRight v).symm
  have point (x : L ⊕ R) : ∃ e : E, G.Reachable x (.inl (l e)) := by
    cases x with
    | inl v =>
      obtain ⟨e, rfl⟩ := hl v
      exact ⟨e, SimpleGraph.Reachable.refl _⟩
    | inr v =>
      obtain ⟨e, rfl⟩ := hr v
      exact ⟨e, (leftRight e).symm⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  let : Nonempty (L ⊕ R) := ⟨.inl (l e)⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := point x
  obtain ⟨b, hb⟩ := point y
  exact ha.trans ((leftLeft a b).trans hb.symm)

/-- The incidence graph has at most one simple edge per edge label. -/
theorem incidence_edge_card_le {E L R : Type} [Finite E] (l : E → L) (r : E → R) :
    Nat.card (incidenceGraph l r).edgeSet ≤ Nat.card E := by
  let G := incidenceGraph l r
  let f (e : E) : G.edgeSet :=
    ⟨s(.inl (l e), .inr (r e)), G.mem_edgeSet.mpr (incidence_adj l r e)⟩
  apply Nat.card_le_card_of_surjective f
  rintro ⟨p, hp⟩
  induction p using Sym2.ind with
  | h x y =>
    rcases (G.mem_edgeSet.mp hp) with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨e, rfl⟩
    · exact ⟨e, Subtype.ext Sym2.eq_swap⟩

private theorem block_eq_of_edge {m : ℕ} (B : Matching (V m)) {x y : V m}
    (h : B.val x = y) : block B x.1 = block B y.1 := by
  rw [block_eq_mk B x, block_eq_mk B y]
  exact SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable ((unionGraph_adj (canonicalRed m) B x y).2 (Or.inr h)))

theorem incidence_edges_connected_of_union {m : ℕ} (B C : Matching (V m))
    (h : (unionGraph B C).Connected) : Connected (block B) (block C) := by
  intro i j
  have hr := (reachable_union_iff B C (i, false) (j, false)).1
    (h.preconnected (i, false) (j, false))
  exact Relation.ReflTransGen.lift Prod.fst
    (r := fun x y => B.val x = y ∨ C.val x = y)
    (p := fun i j => block B i = block B j ∨ block C i = block C j)
    (fun _ _ he => he.imp (block_eq_of_edge B) (block_eq_of_edge C)) _ _ hr

/-- Connectivity of the blue union forces the incidence size bound. -/
theorem blocks_bound_of_connected {m : ℕ} (hm : 0 < m) (B C : Matching (V m))
    (h : (unionGraph B C).Connected) : Nat.card (Blocks B) + Nat.card (Blocks C) ≤ m + 1 := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc := incidence_connected (block_surjective B) (block_surjective C)
    (incidence_edges_connected_of_union B C h)
  have hv := hc.card_vert_le_card_edgeSet_add_one
  have he := incidence_edge_card_le (block B) (block C)
  rw [Nat.card_sum] at hv
  rw [Nat.card_fin] at he
  omega

/-- A red symmetry preserves the number of overlay components. -/
theorem blocks_card_smul {m : ℕ} (C : Matching (V m))
    (h : MulAction.stabilizer (Equiv.Perm (V m)) (canonicalRed m)) :
    Nat.card (Blocks C) = Nat.card (Blocks (h.val • C)) := by
  have hm := map_unionGraph h.val (canonicalRed m) C
  rw [h.property] at hm
  let e : unionGraph (canonicalRed m) C ≃g unionGraph (canonicalRed m) (h.val • C) := by
    rw [← hm]
    exact SimpleGraph.Iso.map h.val _
  exact Nat.card_congr e.connectedComponentEquiv

/-- A connected representative can exist only under the incidence size bound. -/
theorem blocks_bound_of_representative {m : ℕ} (hm : 0 < m) (B C : Matching (V m))
    (h : MulAction.stabilizer (Equiv.Perm (V m)) (canonicalRed m))
    (hc : (unionGraph B (h.val • C)).Connected) :
    Nat.card (Blocks B) + Nat.card (Blocks C) ≤ m + 1 := by
  rw [blocks_card_smul C h]
  exact blocks_bound_of_connected hm B _ hc

/-- The all-size orbit criterion, with the first blue representative fixed. -/
theorem one_representative_iff {m : ℕ} (hm : 0 < m) (B C : Matching (V m)) :
    (∃ h : MulAction.stabilizer (Equiv.Perm (V m)) (canonicalRed m),
      (unionGraph B (h.val • C)).Connected) ↔
      Nat.card (Blocks B) + Nat.card (Blocks C) ≤ m + 1 := by
  constructor
  · rintro ⟨h, hh⟩
    exact blocks_bound_of_representative hm B C h hh
  · exact MatchingOrbitConnection.one_representative hm B C

end MatchingOrbitNecessity
