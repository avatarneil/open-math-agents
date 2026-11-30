import MatchingGraphComponents
import MatchingCycleClassification
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Merging two components of `B ∪ C` by a blue 2-switch

Let `B C : Matching V` be perfect matchings and let `a b` lie in different components of
`B ∪ C`.  The relabelled matching `switch C a b = Equiv.swap a b • C` has the edges
`{a, C b}` and `{b, C a}` in place of `{a, C a}` and `{b, C b}`, and agrees with `C`
elsewhere (`switch_apply_left`, `switch_apply_right`, `switch_apply_partner_left`,
`switch_apply_partner_right`, `switch_apply_of_ne`).

* `DelReach B C a` is reachability in `B ∪ C` with the single `C`-edge `{a, C a}`
  deleted.  `reach_cover` (no finiteness) says every vertex of the component of `a` is
  reachable from `a` or from `C a` without that edge; `delReach_partner` (finite `V`)
  says the deleted edge's ends `C a` and `a` stay connected.  The proof follows the
  two-step orbit of `B ∘ C`, so it includes components of size 2 (where `B a = C a`).
  Together they give `delReach_of_reach`: deleting one blue edge does not disconnect its
  component.
* `reach_switch_iff`: in `B ∪ switch C a b`, `x` reaches `y` iff they were connected
  before, or both lie in the union of the two components through `a` and `b`.  So the two
  components merge and every other component is unchanged (`reach_switch_iff_of_not_mem`,
  `reach_switch_iff_of_mem`).
* `card_components_switch`: for finite `V`, the union graph has exactly one fewer
  connected component after the switch (`card_components_switch_lt`: strictly fewer).
* Red symmetry: if `R a = b`, then `swap a b • R = R` (`swap_smul_eq_of_partner`), and
  `R ∪ switch C a b` has the same connectivity relation as `R ∪ C`
  (`reach_red_switch_iff`, `components_red_switch_iff`).

No assumptions on any random law are made.
-/

namespace MatchingComponentSwitch

open MatchingConfigurationLaw MatchingCyclePartition MatchingGraphComponents
open scoped Classical

variable {V : Type*}

private theorem smul_val' (g : Equiv.Perm V) (M : Matching V) (v : V) :
    (g • M).val v = g (M.val (g.symm v)) := rfl

/-! ### Reachability basics for two matchings -/

private theorem rtg_symm {r : V → V → Prop} (hr : ∀ x y, r x y → r y x) {x y : V}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ huv ih => exact Relation.ReflTransGen.head (hr _ _ huv) ih

theorem reach_symm (B C : Matching V) {x y : V} (h : Reach B.val C.val x y) :
    Reach B.val C.val y x := by
  refine rtg_symm (fun u v huv => ?_) h
  rcases huv with e | e
  · exact Or.inl (by rw [← e, B.property.1 u])
  · exact Or.inr (by rw [← e, C.property.1 u])

theorem reach_first (B C : Matching V) (x : V) : Reach B.val C.val x (B.val x) :=
  .single (Or.inl rfl)

theorem reach_second (B C : Matching V) (x : V) : Reach B.val C.val x (C.val x) :=
  .single (Or.inr rfl)

/-! ### Deleting the blue edge `{a, C a}` -/

/-- One step of `B ∪ C` that does not use the `C`-edge `{a, C a}`. -/
def DelStep (B C : Matching V) (a : V) (x y : V) : Prop :=
  B.val x = y ∨ (C.val x = y ∧ x ≠ a ∧ x ≠ C.val a)

/-- Reachability in `B ∪ C` with the `C`-edge `{a, C a}` deleted. -/
def DelReach (B C : Matching V) (a : V) : V → V → Prop :=
  Relation.ReflTransGen (DelStep B C a)

theorem delStep_symm (B C : Matching V) (a : V) {x y : V} (h : DelStep B C a x y) :
    DelStep B C a y x := by
  rcases h with e | ⟨e, h1, h2⟩
  · exact Or.inl (by rw [← e, B.property.1 x])
  · refine Or.inr ⟨by rw [← e, C.property.1 x], ?_, ?_⟩
    · intro hy
      apply h2
      rw [← C.property.1 x, e, hy]
    · intro hy
      apply h1
      rw [← C.property.1 x, e, hy, C.property.1 a]

theorem delReach_symm (B C : Matching V) (a : V) {x y : V} (h : DelReach B C a x y) :
    DelReach B C a y x :=
  rtg_symm (fun _ _ huv => delStep_symm B C a huv) h

theorem DelReach.reach {B C : Matching V} {a x y : V} (h : DelReach B C a x y) :
    Reach B.val C.val x y := by
  induction h with
  | refl => exact .refl
  | tail _ huv ih =>
      rcases huv with e | ⟨e, -, -⟩
      · exact ih.tail (Or.inl e)
      · exact ih.tail (Or.inr e)

/-- Every vertex of the component of `a` is reachable from one end of the deleted edge
`{a, C a}` without using it.  No finiteness is needed. -/
theorem reach_cover (B C : Matching V) (a : V) {y : V} (h : Reach B.val C.val a y) :
    DelReach B C a a y ∨ DelReach B C a (C.val a) y := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail u v _ huv ih =>
      rcases huv with e | e
      · rcases ih with ih | ih
        · exact Or.inl (ih.tail (Or.inl e))
        · exact Or.inr (ih.tail (Or.inl e))
      · by_cases hua : u = a
        · subst hua
          rw [← e]
          exact Or.inr .refl
        · by_cases hub : u = C.val a
          · subst hub
            rw [← e, C.property.1 a]
            exact Or.inl .refl
          · rcases ih with ih | ih
            · exact Or.inl (ih.tail (Or.inr ⟨e, hua, hub⟩))
            · exact Or.inr (ih.tail (Or.inr ⟨e, hua, hub⟩))

/-- The checked path lemma: after deleting the blue edge `{a, C a}`, its two ends are
still connected.  The path runs `C a, B (C a), C (B (C a)), …` along the orbit of
`B ∘ C` through `a`; it never meets `C a` again because `a` and `C a` lie in different
orbits.  This covers the 2-vertex case `B a = C a`. -/
theorem delReach_partner [Finite V] (B C : Matching V) (a : V) :
    DelReach B C a (C.val a) a := by
  let r : Equiv.Perm V := MatchingCycleClassification.asPerm C.val C.property.1
  let b : Equiv.Perm V := MatchingCycleClassification.asPerm B.val B.property.1
  let q : Equiv.Perm V := b * r
  have hq (x : V) : q x = B.val (C.val x) := rfl
  have hbase : DelReach B C a (C.val a) (q a) := .single (Or.inl (hq a).symm)
  have hnot : ¬ q.SameCycle a (C.val a) :=
    MatchingCycleClassification.not_sameCycle_red (r := r) (b := b) C.property.1
      B.property.1 C.property.2 B.property.2 a
  have key (k : ℕ) : DelReach B C a (C.val a) ((q ^ (k + 1)) a) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
        have hpow : (q ^ (k + 1 + 1)) a = q ((q ^ (k + 1)) a) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases hk : (q ^ (k + 1)) a = a
        · rw [hpow, hk]
          exact hbase
        · have hk2 : (q ^ (k + 1)) a ≠ C.val a := by
            intro he
            exact hnot ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩
          rw [hpow, hq]
          exact (ih.tail (Or.inr ⟨rfl, hk, hk2⟩)).tail (Or.inl rfl)
  have hfin : IsOfFinOrder q := isOfFinOrder_of_finite q
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hfin.orderOf_pos.ne'
  have h1 : (q ^ (n + 1)) a = a := by
    have hn' : orderOf q = n + 1 := hn
    rw [← hn', pow_orderOf_eq_one]
    rfl
  simpa [h1] using key n

/-- Deleting one blue edge `{a, C a}` does not disconnect the component of `a`. -/
theorem delReach_of_reach [Finite V] (B C : Matching V) (a : V) {y : V}
    (h : Reach B.val C.val a y) : DelReach B C a a y := by
  rcases reach_cover B C a h with h | h
  · exact h
  · exact (delReach_symm B C a (delReach_partner B C a)).trans h

/-! ### The switch -/

/-- The blue 2-switch at `a, b`: relabel `C` by the transposition of `a` and `b`. -/
noncomputable def switch (C : Matching V) (a b : V) : Matching V := Equiv.swap a b • C

theorem switch_comm (C : Matching V) (a b : V) : switch C a b = switch C b a := by
  unfold switch
  rw [Equiv.swap_comm]

section Switch

variable (B C : Matching V) {a b : V}

/-- The union of the two components through `a` and `b`. -/
def InM (a b x : V) : Prop := Reach B.val C.val a x ∨ Reach B.val C.val b x

variable {B C}

theorem ne_of_not_reach (hab : ¬ Reach B.val C.val a b) : a ≠ b := by
  rintro rfl
  exact hab .refl

theorem partner_ne_right (hab : ¬ Reach B.val C.val a b) : C.val a ≠ b := by
  intro h
  exact hab (h ▸ reach_second B C a)

theorem partner_ne_left (hab : ¬ Reach B.val C.val a b) : C.val b ≠ a := by
  intro h
  apply hab
  have : C.val a = b := by rw [← h, C.property.1 b]
  exact this ▸ reach_second B C a

theorem switch_apply_of_ne (x : V) (hxa : x ≠ a) (hxb : x ≠ b) (hxa' : x ≠ C.val a)
    (hxb' : x ≠ C.val b) : (switch C a b).val x = C.val x := by
  unfold switch
  rw [smul_val', Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    apply hxa'
    rw [← h, C.property.1 x]
  · intro h
    apply hxb'
    rw [← h, C.property.1 x]

theorem switch_apply_left (hab : ¬ Reach B.val C.val a b) :
    (switch C a b).val a = C.val b := by
  unfold switch
  rw [smul_val', Equiv.symm_swap, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (partner_ne_left hab) (C.property.2 b)

theorem switch_apply_right (hab : ¬ Reach B.val C.val a b) :
    (switch C a b).val b = C.val a := by
  unfold switch
  rw [smul_val', Equiv.symm_swap, Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (C.property.2 a) (partner_ne_right hab)

theorem switch_apply_partner_left (hab : ¬ Reach B.val C.val a b) :
    (switch C a b).val (C.val a) = b := by
  unfold switch
  rw [smul_val', Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (C.property.2 a) (partner_ne_right hab), C.property.1 a,
    Equiv.swap_apply_left]

theorem switch_apply_partner_right (hab : ¬ Reach B.val C.val a b) :
    (switch C a b).val (C.val b) = a := by
  unfold switch
  rw [smul_val', Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (partner_ne_left hab) (C.property.2 b), C.property.1 b,
    Equiv.swap_apply_right]

/-- The four switched vertices. -/
private def Special (C : Matching V) (a b x : V) : Prop :=
  x = a ∨ x = b ∨ x = C.val a ∨ x = C.val b

private theorem inM_of_special {x : V} (hx : Special C a b x) : InM B C a b x := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl .refl
  · exact Or.inr .refl
  · exact Or.inl (reach_second B C _)
  · exact Or.inr (reach_second B C _)

private theorem special_switch (hab : ¬ Reach B.val C.val a b) {x : V}
    (hx : Special C a b x) : Special C a b ((switch C a b).val x) := by
  rcases hx with rfl | rfl | rfl | rfl
  · rw [switch_apply_left hab]; exact Or.inr (Or.inr (Or.inr rfl))
  · rw [switch_apply_right hab]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [switch_apply_partner_left hab]; exact Or.inr (Or.inl rfl)
  · rw [switch_apply_partner_right hab]; exact Or.inl rfl

private theorem inM_step {x y : V} (hx : InM B C a b x) (h : Reach B.val C.val x y) :
    InM B C a b y := by
  rcases hx with hx | hx
  · exact Or.inl (hx.trans h)
  · exact Or.inr (hx.trans h)

private theorem inM_back {x y : V} (hy : InM B C a b y) (h : Reach B.val C.val x y) :
    InM B C a b x :=
  inM_step hy (reach_symm B C h)

/-- Every new path is an old path, or stays in the merged set. -/
theorem reach_of_reach_switch (hab : ¬ Reach B.val C.val a b) {x y : V}
    (h : Reach B.val (switch C a b).val x y) :
    Reach B.val C.val x y ∨ (InM B C a b x ∧ InM B C a b y) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail u v _ huv ih =>
      by_cases hs : Special C a b u
      · have hu := inM_of_special (B := B) hs
        have hx : InM B C a b x := by
          rcases ih with ih | ih
          · exact inM_back hu ih
          · exact ih.1
        refine Or.inr ⟨hx, ?_⟩
        rcases huv with e | e
        · exact e ▸ inM_step hu (reach_first B C u)
        · exact e ▸ inM_of_special (special_switch hab hs)
      · have hold : B.val u = v ∨ C.val u = v := by
          rcases huv with e | e
          · exact Or.inl e
          · refine Or.inr ?_
            simp only [Special, not_or] at hs
            rw [← switch_apply_of_ne u hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
            exact e
        rcases ih with ih | ih
        · exact Or.inl (ih.tail hold)
        · exact Or.inr ⟨ih.1, inM_step ih.2 (.single hold)⟩

/-- Old paths starting outside the merged set are new paths. -/
theorem reach_switch_of_not_inM {x y : V} (hx : ¬ InM B C a b x)
    (h : Reach B.val C.val x y) : Reach B.val (switch C a b).val x y := by
  induction h with
  | refl => exact .refl
  | @tail u v hxu huv ih =>
      have hs : ¬ Special C a b u := fun hs => hx (inM_back (inM_of_special hs) hxu)
      refine ih.tail ?_
      rcases huv with e | e
      · exact Or.inl e
      · refine Or.inr ?_
        simp only [Special, not_or] at hs
        rw [switch_apply_of_ne u hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
        exact e

/-- Paths in the component of `a` avoiding the deleted edge `{a, C a}` survive the
switch. -/
theorem reach_switch_of_delReach (hab : ¬ Reach B.val C.val a b) {z y : V}
    (hz : Reach B.val C.val a z) (h : DelReach B C a z y) :
    Reach B.val (switch C a b).val z y := by
  induction h with
  | refl => exact .refl
  | @tail u v hzu huv ih =>
      have hu : Reach B.val C.val a u := hz.trans (DelReach.reach hzu)
      refine ih.tail ?_
      rcases huv with e | ⟨e, h1, h2⟩
      · exact Or.inl e
      · refine Or.inr ?_
        have h3 : u ≠ b := by rintro rfl; exact hab hu
        have h4 : u ≠ C.val b := by
          rintro rfl
          have h5 : Reach B.val C.val a (C.val (C.val b)) := hu.tail (Or.inr rfl)
          rw [C.property.1 b] at h5
          exact hab h5
        rw [switch_apply_of_ne u h1 h3 h2 h4]
        exact e

theorem reach_switch_symm {x y : V} (h : Reach B.val (switch C a b).val x y) :
    Reach B.val (switch C a b).val y x :=
  reach_symm B (switch C a b) h

/-- After the switch, `a` reaches every vertex of the two old components. -/
theorem reach_switch_of_inM [Finite V] (hab : ¬ Reach B.val C.val a b) {y : V}
    (hy : InM B C a b y) : Reach B.val (switch C a b).val a y := by
  have hba : ¬ Reach B.val C.val b a := fun h => hab (reach_symm B C h)
  have hb (z : V) (hz : Reach B.val C.val b z) : Reach B.val (switch C a b).val b z := by
    rw [switch_comm]
    exact reach_switch_of_delReach hba .refl (delReach_of_reach B C b hz)
  rcases hy with hy | hy
  · exact reach_switch_of_delReach hab .refl (delReach_of_reach B C a hy)
  · have hab' : Reach B.val (switch C a b).val a b := by
      have h1 : Reach B.val (switch C a b).val a (C.val b) :=
        .single (Or.inr (switch_apply_left hab))
      have h2 : Reach B.val (switch C a b).val (C.val b) b := by
        rw [switch_comm]
        exact reach_switch_of_delReach hba (reach_second B C b) (delReach_partner B C b)
      exact h1.trans h2
    exact hab'.trans (hb y hy)

/-- **Component switch.**  After the 2-switch at vertices `a, b` in different components,
two vertices are connected iff they were connected before or both lie in the union of the
components through `a` and `b`. -/
theorem reach_switch_iff [Finite V] (hab : ¬ Reach B.val C.val a b) (x y : V) :
    Reach B.val (switch C a b).val x y ↔
      Reach B.val C.val x y ∨ (InM B C a b x ∧ InM B C a b y) := by
  refine ⟨reach_of_reach_switch hab, ?_⟩
  rintro (h | ⟨hx, hy⟩)
  · by_cases hx : InM B C a b x
    · exact (reach_switch_symm (reach_switch_of_inM hab hx)).trans
        (reach_switch_of_inM hab (inM_step hx h))
    · exact reach_switch_of_not_inM hx h
  · exact (reach_switch_symm (reach_switch_of_inM hab hx)).trans (reach_switch_of_inM hab hy)

/-- Components away from `a` and `b` are unchanged. -/
theorem reach_switch_iff_of_not_mem [Finite V] (hab : ¬ Reach B.val C.val a b) {x : V}
    (hx : ¬ InM B C a b x) (y : V) :
    Reach B.val (switch C a b).val x y ↔ Reach B.val C.val x y := by
  rw [reach_switch_iff hab]
  exact ⟨fun h => h.resolve_right (fun h' => hx h'.1), Or.inl⟩

/-- The new component of a vertex of either old component is the union of both. -/
theorem reach_switch_iff_of_mem [Finite V] (hab : ¬ Reach B.val C.val a b) {x : V}
    (hx : InM B C a b x) (y : V) :
    Reach B.val (switch C a b).val x y ↔ InM B C a b y := by
  rw [reach_switch_iff hab]
  exact ⟨fun h => h.elim (inM_step hx) And.right, fun h => Or.inr ⟨hx, h⟩⟩

/-! ### Counting components of the union graph -/

theorem card_components_switch [Finite V] (hab : ¬ Reach B.val C.val a b) :
    Nat.card (unionGraph B (switch C a b)).ConnectedComponent + 1 =
      Nat.card (unionGraph B C).ConnectedComponent := by
  set G := unionGraph B C
  set G' := unionGraph B (switch C a b)
  have hG (x y : V) : G.connectedComponentMk x = G.connectedComponentMk y ↔
      Reach B.val C.val x y := by
    rw [SimpleGraph.ConnectedComponent.eq, reachable_union_iff]
  have hG' (x y : V) : G'.connectedComponentMk x = G'.connectedComponentMk y ↔
      Reach B.val (switch C a b).val x y := by
    rw [SimpleGraph.ConnectedComponent.eq, reachable_union_iff]
  let φ : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun v => G'.connectedComponentMk v) (by
      intro v w p _
      rw [hG', reach_switch_iff hab]
      exact Or.inl ((reachable_union_iff B C v w).1 ⟨p⟩))
  have hφ (v : V) : φ (G.connectedComponentMk v) = G'.connectedComponentMk v := rfl
  let cb := G.connectedComponentMk b
  have hab_ne : G.connectedComponentMk a ≠ cb := fun h => hab ((hG a b).1 h)
  let ψ : {c : G.ConnectedComponent // c ≠ cb} → G'.ConnectedComponent := fun c => φ c.1
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ he
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | h x₁ => ?_
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | h x₂ => ?_
      apply Subtype.ext
      change G'.connectedComponentMk x₁ = G'.connectedComponentMk x₂ at he
      rw [hG', reach_switch_iff hab] at he
      rw [hG]
      rcases he with he | ⟨hx₁, hx₂⟩
      · exact he
      · have hnb (x : V) (hxb : G.connectedComponentMk x ≠ cb) (hx : InM B C a b x) :
            Reach B.val C.val a x := by
          rcases hx with hx | hx
          · exact hx
          · exact absurd ((hG x b).2 (reach_symm B C hx)) hxb
        exact (reach_symm B C (hnb x₁ h₁ hx₁)).trans (hnb x₂ h₂ hx₂)
    · intro c'
      induction c' using SimpleGraph.ConnectedComponent.ind with | h y => ?_
      by_cases hy : Reach B.val C.val b y
      · refine ⟨⟨G.connectedComponentMk a, hab_ne⟩, ?_⟩
        change G'.connectedComponentMk a = G'.connectedComponentMk y
        rw [hG']
        exact reach_switch_of_inM hab (Or.inr hy)
      · refine ⟨⟨G.connectedComponentMk y, fun h => hy (reach_symm B C ((hG y b).1 h))⟩, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ψ hbij)
  have : Finite G.ConnectedComponent := Quot.finite _
  rw [← hcard]
  have hsub : Nat.card {c : G.ConnectedComponent // c ≠ cb} =
      Nat.card G.ConnectedComponent - 1 := by
    let := Fintype.ofFinite G.ConnectedComponent
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have hpos : 0 < Nat.card G.ConnectedComponent :=
    Nat.card_pos_iff.2 ⟨⟨cb⟩, inferInstance⟩
  omega

theorem card_components_switch_lt [Finite V] (hab : ¬ Reach B.val C.val a b) :
    Nat.card (unionGraph B (switch C a b)).ConnectedComponent <
      Nat.card (unionGraph B C).ConnectedComponent := by
  have := card_components_switch hab
  omega

end Switch

/-! ### Red symmetry -/

/-- A transposition of the two ends of a red edge fixes the red matching. -/
theorem swap_smul_eq_of_partner (R : Matching V) {a b : V} (h : R.val a = b) :
    Equiv.swap a b • R = R := by
  have hb : R.val b = a := by rw [← h, R.property.1 a]
  apply Subtype.ext
  funext v
  change Equiv.swap a b (R.val ((Equiv.swap a b).symm v)) = R.val v
  rw [Equiv.symm_swap]
  by_cases hva : v = a
  · subst hva
    rw [Equiv.swap_apply_left, hb, Equiv.swap_apply_left, h]
  · by_cases hvb : v = b
    · subst hvb
      rw [Equiv.swap_apply_right, h, Equiv.swap_apply_right, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro he
        apply hvb
        rw [← h, ← he, R.property.1 v]
      · intro he
        apply hva
        rw [← hb, ← he, R.property.1 v]

/-- If `a, b` are the ends of a red edge, the switch keeps the connectivity relation of
`R ∪ C`: every component of `R ∪ C` is a component of `R ∪ switch C a b`. -/
theorem reach_red_switch_iff (R C : Matching V) {a b : V} (h : R.val a = b) (x y : V) :
    Reach R.val (switch C a b).val x y ↔ Reach R.val C.val x y := by
  have hR := swap_smul_eq_of_partner R h
  have hmove (z : V) : Reach R.val C.val z (Equiv.swap a b z) := by
    by_cases hza : z = a
    · subst hza
      rw [Equiv.swap_apply_left, ← h]
      exact .single (Or.inl rfl)
    · by_cases hzb : z = b
      · subst hzb
        rw [Equiv.swap_apply_right]
        have hb : R.val z = a := by rw [← h, R.property.1 a]
        rw [← hb]
        exact .single (Or.inl rfl)
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact .refl
  have ht := reach_smul (Equiv.swap a b) R C (Equiv.swap a b x) (Equiv.swap a b y)
  rw [hR, Equiv.swap_apply_self, Equiv.swap_apply_self] at ht
  change Reach R.val (switch C a b).val x y ↔ _ at ht
  rw [ht]
  constructor
  · intro hr
    have hsym (u v : V) (huv : Reach R.val C.val u v) : Reach R.val C.val v u :=
      reach_symm R C huv
    exact ((hmove x).trans hr).trans (hsym _ _ (hmove y))
  · intro hr
    exact ((reach_symm R C (hmove x)).trans hr).trans (hmove y)

/-- The partition into components of `R ∪ C` is preserved, stated for the union graphs. -/
theorem components_red_switch_iff (R C : Matching V) {a b : V} (h : R.val a = b) (x y : V) :
    (unionGraph R (switch C a b)).connectedComponentMk x =
        (unionGraph R (switch C a b)).connectedComponentMk y ↔
      (unionGraph R C).connectedComponentMk x = (unionGraph R C).connectedComponentMk y := by
  rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq,
    reachable_union_iff, reachable_union_iff]
  exact reach_red_switch_iff R C h x y

end MatchingComponentSwitch
