import MatchingConnectedIncidence
import MatchingGraphComponents
import MatchingNoCommonEdge

/-! # Aligning the red pairs in two matching overlays

Fiber cardinalities permit independent relabellings of the red pairs.
The incidence graph can therefore be realized over any two matching
overlays with the given component sizes.
-/

namespace MatchingIncidenceRelabel

open MatchingConfigurationLaw MatchingGraphComponents MatchingConnectedIncidence
open MatchingUniformImage (canonicalRed)
open scoped BigOperators Classical

abbrev V (m : ℕ) := Fin m × Bool
abbrev Blocks {m : ℕ} (B : Matching (V m)) := (unionGraph (canonicalRed m) B).ConnectedComponent

def block {m : ℕ} (B : Matching (V m)) (i : Fin m) : Blocks B :=
  (unionGraph (canonicalRed m) B).connectedComponentMk (i,false)

theorem block_eq_mk {m : ℕ} (B : Matching (V m)) (x : V m) :
    block B x.1 = (unionGraph (canonicalRed m) B).connectedComponentMk x := by
  rcases x with ⟨i, c⟩
  cases c
  · rfl
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    exact Or.inl rfl

theorem block_surjective {m : ℕ} (B : Matching (V m)) : Function.Surjective (block B) := by
  intro u
  induction u using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨v.1, block_eq_mk B v⟩

theorem degree_pos {m : ℕ} (B : Matching (V m)) (u : Blocks B) : 0 < degree (block B) u := by
  obtain ⟨i, hi⟩ := block_surjective B u
  let : Nonempty {i // block B i = u} := ⟨⟨i,hi⟩⟩
  exact Nat.card_pos

theorem degree_two {m : ℕ} (B : Matching (V m)) (h : MatchingNoCommonEdge.NoCommonEdge B)
    (u : Blocks B) : 2 ≤ degree (block B) u := by
  obtain ⟨i,rfl⟩ := block_surjective B u
  let x : V m := (i,false)
  let j := (B.val x).1
  have hji : j ≠ i := by
    intro hj
    rcases e : (B.val x).2 with _ | _
    · exact (B.property.2 x) (Prod.ext hj e)
    · exact (h x) (Prod.ext hj e)
  have hblock : block B j = block B i := by
    rw [block_eq_mk B (B.val x)]
    apply SimpleGraph.ConnectedComponent.sound
    exact SimpleGraph.Adj.reachable (Or.inr (B.property.1 x) :
      (unionGraph (canonicalRed m) B).Adj (B.val x) x)
  let a : {z // block B z = block B i} := ⟨i,rfl⟩
  let b : {z // block B z = block B i} := ⟨j,hblock⟩
  have hne : a ≠ b := fun he => hji (congrArg Subtype.val he).symm
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne a b hne)
  rw [degree, Nat.card_eq_fintype_card]
  omega

theorem degree_sum_card {E A : Type} [Fintype E] [Fintype A] (f : E → A) :
    (∑ a, degree f a) = Fintype.card E := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp [degree, Nat.card_eq_fintype_card]

theorem blocks_bound {m : ℕ} (B : Matching (V m)) (h : MatchingNoCommonEdge.NoCommonEdge B)
    [Fintype (Blocks B)] : 2 * Fintype.card (Blocks B) ≤ m := by
  calc
    2 * Fintype.card (Blocks B) = ∑ _ : Blocks B, 2 := by simp [mul_comm]
    _ ≤ ∑ u, degree (block B) u := Finset.sum_le_sum fun u _ => degree_two B h u
    _ = m := by simp only [degree_sum_card, Fintype.card_fin]

/-- Equal fiber counts give a bijection preserving the map to the base. -/
theorem align_fibers {E A : Type} [Fintype E] (f l : E → A)
    (h : ∀ a, degree l a = degree f a) : ∃ p : Equiv.Perm E, ∀ e, f (p e) = l e := by
  classical
  let e (a : A) : {x // l x = a} ≃ {x // f x = a} :=
    Fintype.equivOfCardEq (by simpa only [degree, Nat.card_eq_fintype_card] using h a)
  let p := (Equiv.sigmaFiberEquiv l).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨p, fun x => (e (l x) ⟨x, rfl⟩).property⟩

def pairPerm {m : ℕ} (p : Equiv.Perm (Fin m)) : Equiv.Perm (V m) :=
  p.prodCongr (Equiv.refl _)

theorem pairPerm_fix {m : ℕ} (p : Equiv.Perm (Fin m)) :
    pairPerm p • canonicalRed m = canonicalRed m := by
  apply Subtype.ext
  funext x
  exact Prod.ext (p.apply_symm_apply x.1) rfl

/-- Equal component labels are paths after pulling the matching back along a
permutation of the red pairs. -/
theorem aligned_reach {m : ℕ} (B : Matching (V m)) (p : Equiv.Perm (Fin m))
    {x y : V m} (h : block B (p x.1) = block B (p y.1)) :
    (unionGraph (canonicalRed m) (pairPerm p.symm • B)).Reachable x y := by
  let q := pairPerm p
  have he : (unionGraph (canonicalRed m) B).connectedComponentMk (q x) =
      (unionGraph (canonicalRed m) B).connectedComponentMk (q y) :=
    (block_eq_mk B (q x)).symm.trans (h.trans (block_eq_mk B (q y)))
  have hold := (reachable_union_iff _ _ _ _).mp (SimpleGraph.ConnectedComponent.exact he)
  have hnew := (reach_smul (pairPerm p.symm) (canonicalRed m) B (q x) (q y)).mpr hold
  rw [pairPerm_fix] at hnew
  apply (reachable_union_iff _ _ _ _).mpr
  convert hnew using 1 <;> exact (q.symm_apply_apply _).symm

end MatchingIncidenceRelabel
