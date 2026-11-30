import MatchingComponentSwitch

/-!
# Global descent: a red-stabilizer relabelling of `C` connects `B ∪ C`

Let `R B C : Matching V` be perfect matchings on a nonempty finite type with
`R ∪ B ∪ C` connected.  Then some permutation `h` fixing `R` makes `B ∪ (h • C)`
connected (`exists_stabilizer_connected`).

* `TriReach R B C` is reachability in `R ∪ B ∪ C`; `reachable_triple_iff` identifies it
  with reachability in the simple graph `graph R ⊔ graph B ⊔ graph C`.
* `exists_crossing_red`: if `R ∪ B ∪ C` is connected but `B ∪ C` is not, some red edge
  `{a, R a}` joins two different components of `B ∪ C`.  Otherwise all three matchings
  preserve the component partition of `B ∪ C`.
* `triReach_red_switch`: switching `C` at the two ends of a red edge preserves the
  connectivity relation of `R ∪ C` (`MatchingComponentSwitch.reach_red_switch_iff`), and
  hence that of `R ∪ B ∪ C`.
* The switch at a crossing red edge removes exactly one component of `B ∪ C`
  (`MatchingComponentSwitch.card_components_switch_lt`), and the switch is the action of
  a transposition fixing `R`.  Strong induction on the number of components finishes.

No assumptions on any random law are made.
-/

namespace MatchingSwitchDescent

open MatchingConfigurationLaw MatchingCyclePartition MatchingGraphComponents
  MatchingComponentSwitch
open scoped Classical

variable {V : Type*}

/-- Reachability in the triple union `R ∪ B ∪ C`. -/
def TriReach (R B C : Matching V) : V → V → Prop :=
  Relation.ReflTransGen (fun x y => R.val x = y ∨ B.val x = y ∨ C.val x = y)

theorem reachable_triple_iff (R B C : Matching V) (x y : V) :
    (graph R ⊔ graph B ⊔ graph C).Reachable x y ↔ TriReach R B C x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have : (graph R ⊔ graph B ⊔ graph C).Adj =
      fun u v => R.val u = v ∨ B.val u = v ∨ C.val u = v := by
    funext u v
    simp only [SimpleGraph.sup_adj, graph_adj, or_assoc]
  rw [this]
  rfl

/-- Paths of `R ∪ C` are paths of `R ∪ B ∪ C`. -/
theorem triReach_of_reach_red (R B C : Matching V) {x y : V} (h : Reach R.val C.val x y) :
    TriReach R B C x y := by
  induction h with
  | refl => exact .refl
  | tail _ huv ih =>
      refine ih.tail ?_
      rcases huv with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)

/-- Paths of `B ∪ C` are paths of `R ∪ B ∪ C`. -/
theorem triReach_of_reach_blue (R B C : Matching V) {x y : V} (h : Reach B.val C.val x y) :
    TriReach R B C x y := by
  induction h with
  | refl => exact .refl
  | tail _ huv ih =>
      refine ih.tail ?_
      rcases huv with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)

/-- **Crossing red edge.**  If every red edge stays inside a component of `B ∪ C`, the
triple union has the same components as `B ∪ C`. -/
theorem reach_of_triReach (R B C : Matching V) (hR : ∀ a, Reach B.val C.val a (R.val a))
    {x y : V} (h : TriReach R B C x y) : Reach B.val C.val x y := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
      rcases huv with e | e | e
      · exact e ▸ ih.trans (hR u)
      · exact ih.tail (Or.inl e)
      · exact ih.tail (Or.inr e)

theorem exists_crossing_red (R B C : Matching V) (htri : ∀ x y, TriReach R B C x y)
    (hdis : ¬ ∀ x y, Reach B.val C.val x y) : ∃ a, ¬ Reach B.val C.val a (R.val a) := by
  by_contra hno
  refine hdis fun x y => reach_of_triReach R B C (fun a => ?_) (htri x y)
  by_contra ha
  exact hno ⟨a, ha⟩

/-- Switching `C` at the ends of a red edge preserves connectivity of `R ∪ B ∪ C`. -/
theorem triReach_red_switch (R B C : Matching V) {a b : V} (hab : R.val a = b) {x y : V}
    (h : TriReach R B C x y) : TriReach R B (switch C a b) x y := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
      rcases huv with e | e | e
      · exact ih.tail (Or.inl e)
      · exact ih.tail (Or.inr (Or.inl e))
      · have hold : Reach R.val C.val u v := .single (Or.inr e)
        rw [← reach_red_switch_iff R C hab] at hold
        exact ih.trans (triReach_of_reach_red R B _ hold)

/-- The switch at the ends of a red edge is the action of an element of the red
stabilizer. -/
theorem swap_mem_stabilizer (R : Matching V) {a b : V} (hab : R.val a = b) :
    Equiv.swap a b ∈ MulAction.stabilizer (Equiv.Perm V) R :=
  MulAction.mem_stabilizer_iff.2 (swap_smul_eq_of_partner R hab)

theorem connected_iff_reach [Nonempty V] (B C : Matching V) :
    (unionGraph B C).Connected ↔ ∀ x y, Reach B.val C.val x y := by
  rw [SimpleGraph.connected_iff]
  simp only [SimpleGraph.Preconnected, reachable_union_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- The descent, stated with reachability: by strong induction on the number of components
of `B ∪ C`. -/
theorem exists_stabilizer_reach [Finite V] [Nonempty V] (R B : Matching V) :
    ∀ (n : ℕ) (C : Matching V),
      Nat.card (unionGraph B C).ConnectedComponent = n →
      (∀ x y, TriReach R B C x y) →
      ∃ h ∈ MulAction.stabilizer (Equiv.Perm V) R, ∀ x y, Reach B.val (h • C).val x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro C hn htri
      by_cases hcon : ∀ x y, Reach B.val C.val x y
      · exact ⟨1, Subgroup.one_mem _, by simpa using hcon⟩
      · obtain ⟨a, ha⟩ := exists_crossing_red R B C htri hcon
        have hlt := card_components_switch_lt (B := B) (C := C) ha
        rw [hn] at hlt
        have htri' : ∀ x y, TriReach R B (switch C a (R.val a)) x y :=
          fun x y => triReach_red_switch R B C rfl (htri x y)
        obtain ⟨h, hmem, hreach⟩ := ih _ hlt (switch C a (R.val a)) rfl htri'
        refine ⟨h * Equiv.swap a (R.val a),
          Subgroup.mul_mem _ hmem (swap_mem_stabilizer R rfl), ?_⟩
        rw [mul_smul]
        exact hreach

/-- **Global descent for (b).**  If `R ∪ B ∪ C` is connected, some permutation fixing the
red matching `R` relabels `C` so that `B ∪ (h • C)` is connected. -/
theorem exists_stabilizer_connected [Finite V] [Nonempty V] (R B C : Matching V)
    (hconn : (graph R ⊔ graph B ⊔ graph C).Connected) :
    ∃ h : MulAction.stabilizer (Equiv.Perm V) R,
      (unionGraph B ((h : Equiv.Perm V) • C)).Connected := by
  have htri : ∀ x y, TriReach R B C x y := fun x y =>
    (reachable_triple_iff R B C x y).1 (hconn.preconnected x y)
  obtain ⟨h, hmem, hreach⟩ := exists_stabilizer_reach R B _ C rfl htri
  exact ⟨⟨h, hmem⟩, (connected_iff_reach B _).2 hreach⟩

end MatchingSwitchDescent
