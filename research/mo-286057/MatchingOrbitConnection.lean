import MatchingIncidenceRelabel
import MatchingSwitchDescent

/-! # Connecting two prescribed matching overlays by a red symmetry -/

namespace MatchingOrbitConnection

open MatchingConfigurationLaw MatchingGraphComponents MatchingConnectedIncidence
open MatchingIncidenceRelabel MatchingSwitchDescent
open MatchingUniformImage (canonicalRed)
open scoped BigOperators Classical

/-- If the two overlay partitions together have at most m+1 blocks, one can
choose representatives whose triple union with the canonical red is connected. -/
theorem triple_representatives {m : ℕ} (hm : 0 < m) (B C : Matching (V m))
    (hc : Nat.card (Blocks B) + Nat.card (Blocks C) ≤ m + 1) :
    ∃ p q : MulAction.stabilizer (Equiv.Perm (V m)) (canonicalRed m),
      (graph (canonicalRed m) ⊔ graph (p.val • B) ⊔ graph (q.val • C)).Connected := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let := Fintype.ofFinite (Blocks B)
  let := Fintype.ofFinite (Blocks C)
  obtain ⟨l,r,hl,hr,hconn⟩ := exists_incidence (m := m)
    (degree (block B)) (degree (block C)) Fintype.card_pos Fintype.card_pos
    (degree_pos B) (degree_pos C)
    (by simp only [degree_sum_card, Fintype.card_fin])
    (by simp only [degree_sum_card, Fintype.card_fin])
    (by simpa only [Nat.card_eq_fintype_card] using hc)
  obtain ⟨p,hp⟩ := align_fibers (block B) l hl
  obtain ⟨q,hq⟩ := align_fibers (block C) r hr
  let P := pairPerm p.symm
  let Q := pairPerm q.symm
  let G := graph (canonicalRed m) ⊔ graph (P • B) ⊔ graph (Q • C)
  refine ⟨⟨P, pairPerm_fix _⟩, ⟨Q, pairPerm_fix _⟩, ?_⟩
  change G.Connected
  have left_le : unionGraph (canonicalRed m) (P • B) ≤ G := le_sup_left
  have right_le : unionGraph (canonicalRed m) (Q • C) ≤ G :=
    sup_le (le_trans le_sup_left le_sup_left) le_sup_right
  have left {x y : V m} (h : l x.1 = l y.1) : G.Reachable x y :=
    SimpleGraph.Reachable.mono left_le
      (aligned_reach B p ((hp _).trans (h.trans (hp _).symm)))
  have right {x y : V m} (h : r x.1 = r y.1) : G.Reachable x y :=
    SimpleGraph.Reachable.mono right_le
      (aligned_reach C q ((hq _).trans (h.trans (hq _).symm)))
  have connectedPairs (i j : Fin m) : G.Reachable (i,false) (j,false) := by
    have h := hconn i j
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ step ih =>
      apply ih.trans
      rcases step with hl | hr
      · exact left hl
      · exact right hr
  refine ⟨fun x y => ?_⟩
  exact (left (x := x) (y := (x.1,false)) rfl).trans
    ((connectedPairs x.1 y.1).trans (left (x := (y.1,false)) (y := y) rfl))

/-- The first matching can be held fixed while the second is relabelled. -/
theorem one_representative {m : ℕ} (hm : 0 < m) (B C : Matching (V m))
    (hc : Nat.card (Blocks B) + Nat.card (Blocks C) ≤ m + 1) :
    ∃ h : MulAction.stabilizer (Equiv.Perm (V m)) (canonicalRed m),
      (unionGraph B (h.val • C)).Connected := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨p,q,htri⟩ := triple_representatives hm B C hc
  obtain ⟨h,hh⟩ := exists_stabilizer_connected (canonicalRed m) (p.val • B) (q.val • C) htri
  refine ⟨p⁻¹ * h * q, (connected_iff_reach _ _).mpr ?_⟩
  intro x y
  apply (reach_smul p.val B _ x y).mp
  change MatchingCyclePartition.Reach (p.val • B).val
    (p.val • ((p.val⁻¹ * h.val * q.val) • C)).val (p.val x) (p.val y)
  rw [← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul]
  exact (connected_iff_reach _ _).mp hh _ _

theorem one_representative_of_no_common {m : ℕ} (hm : 0 < m) (B C : Matching (V m))
    (hb : MatchingNoCommonEdge.NoCommonEdge B) (hc : MatchingNoCommonEdge.NoCommonEdge C) :
    ∃ h : MulAction.stabilizer (Equiv.Perm (V m)) (canonicalRed m),
      (unionGraph B (h.val • C)).Connected := by
  classical
  let := Fintype.ofFinite (Blocks B)
  let := Fintype.ofFinite (Blocks C)
  apply one_representative hm
  simp only [Nat.card_eq_fintype_card]
  have := blocks_bound B hb
  have := blocks_bound C hc
  omega

end MatchingOrbitConnection
