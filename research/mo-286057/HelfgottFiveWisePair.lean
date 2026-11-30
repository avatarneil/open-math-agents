import HelfgottFiveTupleLaw
import HelfgottHermitianInvariants
import MatchingGraphComponents
import MatchingCycleClassification

/-! The positive-weight matching images of the exact five-tuple law have
no pairwise union component larger than three quarters of the vertices. -/

namespace HelfgottFiveWisePair

open HelfgottFiveTupleLaw MatchingConfigurationLaw MatchingCyclePartition
open MatchingGraphComponents
open scoped BigOperators Classical

local notation "F" => ZMod 2

private theorem image_support {r : ℕ} (B : Matching (Vertices r))
    (h : 0 < mixture (seed r) B) :
    (∃ v, translation v = B) ∨ (∃ e : Vertices r ≃ᵃ[F] Vertices r, e.toEquiv • seed r = B) := by
  by_contra hn
  push Not at hn
  unfold mixture at h
  have h₁ : (∑ v : {v : Vertices r // v ≠ 0}, if translation v = B then (1 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero fun v _ => if_neg (hn.1 v)
  rw [h₁, mul_zero, zero_div, zero_add] at h
  have h₂ := hn.2
  conv at h =>
    enter [2, 1, 2]
    tactic => exact Finset.sum_eq_zero (fun e _ => if_neg (h₂ e))
  simp at h

private def coordinates (r : ℕ) : Vertices r ≃ₗ[F] HelfgottHermitian.V r where
  toFun p := HelfgottHermitian.vertex p.1 fun (i,j) => if j = 0 then p.2.1 i else p.2.2 i
  invFun f := (f none, fun i => f (some (i,0)), fun i => f (some (i,1)))
  left_inv p := by simp [HelfgottHermitian.vertex]
  right_inv f := by
    funext j
    rcases j with _ | ⟨i,j⟩
    · rfl
    · fin_cases j <;> simp [HelfgottHermitian.vertex]
  map_add' p q := by
    funext j
    rcases j with _ | ⟨i,j⟩
    · rfl
    · fin_cases j <;> rfl
  map_smul' c p := by
    funext j
    rcases j with _ | ⟨i,j⟩
    · rfl
    · fin_cases j <;> rfl

private def transport {r : ℕ} (e : Vertices r ≃ᵃ[F] Vertices r) :
    HelfgottHermitian.V r ≃ᵃ[F] HelfgottHermitian.V r :=
  ((coordinates r).toAffineEquiv.symm.trans e).trans (coordinates r).toAffineEquiv

private theorem lower_edge {r : ℕ} (e : Vertices r ≃ᵃ[F] Vertices r) (p : Layer r) :
    HelfgottHermitian.twoEdges (transport e) (transport e)
      (coordinates r (e (0,p))) (coordinates r (e (seed r |>.val (0,p)))) := by
  refine Or.inl ⟨fun (i,j) => if j = 0 then p.1 i else p.2 i, rfl, ?_⟩
  rw [seed_lower]
  have h : coordinates r (1, rotation r p) =
      HelfgottHermitian.vertex 1 (HelfgottHermitian.rot
        fun (i,j) => if j = 0 then p.1 i else p.2 i) := by
    funext j
    rcases j with _ | ⟨i,j⟩
    · rfl
    · fin_cases j <;> rfl
  change coordinates r (e (1, rotation r p)) =
    coordinates r (e ((coordinates r).symm _))
  rw [← h, LinearEquiv.symm_apply_apply]

private theorem seed_pair {r : ℕ} (hr : 2 ≤ r) (e f : Vertices r ≃ᵃ[F] Vertices r)
    (u : Vertices r) :
    4 * Nat.card {w // Reach (e.toEquiv • seed r).val (f.toEquiv • seed r).val u w}
      ≤ 3 * Nat.card (Vertices r) := by
  have edge (g : Vertices r ≃ᵃ[F] Vertices r) (v : Vertices r) :
      Relation.EqvGen (HelfgottHermitian.twoEdges (transport g) (transport g))
        (coordinates r v) (coordinates r ((g.toEquiv • seed r).val v)) := by
    obtain ⟨⟨b,p⟩, rfl⟩ := g.surjective v
    change Relation.EqvGen _ (coordinates r (g (b,p)))
      (coordinates r (g ((seed r).val (g.symm (g (b,p))))))
    rw [AffineEquiv.symm_apply_apply]
    have hb : b = 0 ∨ b = 1 := by decide +revert
    rcases hb with rfl | rfl
    · exact .rel _ _ (lower_edge g p)
    · obtain ⟨q,rfl⟩ := (rotation r).surjective p
      rw [seed_upper, Equiv.symm_apply_apply]
      exact .symm _ _ (.rel _ _ (by simpa only [seed_lower] using lower_edge g q))
  have lift {g : Vertices r ≃ᵃ[F] Vertices r} {v w : HelfgottHermitian.V r}
      (h : Relation.EqvGen (HelfgottHermitian.twoEdges (transport g) (transport g)) v w)
      (inc : ∀ a b, HelfgottHermitian.twoEdges (transport g) (transport g) a b →
        HelfgottHermitian.twoEdges (transport e) (transport f) a b) :
      Relation.EqvGen (HelfgottHermitian.twoEdges (transport e) (transport f)) v w := by
    induction h with
    | rel a b h => exact .rel a b (inc a b h)
    | refl a => exact .refl a
    | symm a b _ ih => exact .symm a b ih
    | trans a b c _ _ ih₁ ih₂ => exact .trans a b c ih₁ ih₂
  have reach {w : Vertices r}
      (h : Reach (e.toEquiv • seed r).val (f.toEquiv • seed r).val u w) :
      Relation.EqvGen (HelfgottHermitian.twoEdges (transport e) (transport f))
        (coordinates r u) (coordinates r w) := by
    induction h with
    | refl => exact .refl _
    | @tail v w _ hvw ih =>
      refine .trans _ _ _ ih ?_
      rcases hvw with h | h
      · rw [← h]
        exact lift (edge e v) (fun _ _ h => Or.inl (h.elim id id))
      · rw [← h]
        exact lift (edge f v) (fun _ _ h => Or.inr (h.elim id id))
  have hc := Nat.card_le_card_of_injective
    (fun w : {w // Reach (e.toEquiv • seed r).val (f.toEquiv • seed r).val u w} =>
      ⟨coordinates r w.val, reach w.property⟩)
    (fun _ _ h => Subtype.ext ((coordinates r).injective (congrArg Subtype.val h)))
  have hh := HelfgottHermitian.component_bound hr (transport e) (transport f) (coordinates r u)
  rw [← Nat.card_congr (coordinates r).toEquiv] at hh
  exact (Nat.mul_le_mul_left 4 hc).trans hh

private theorem period_bound {α : Type*} [Fintype α] (A B : Matching α) (n : ℕ)
    (hn : 0 < n)
    (fix : ∀ u, ((MatchingCycleClassification.asPerm B.val B.property.1 *
                  MatchingCycleClassification.asPerm A.val A.property.1) ^ n) u = u)
    (u : α) : Nat.card {w // Reach A.val B.val u w} ≤ 2 * n := by
  let a := MatchingCycleClassification.asPerm A.val A.property.1
  let b := MatchingCycleClassification.asPerm B.val B.property.1
  have hc := MatchingCycleClassification.card_component (r := a) (b := b)
    A.property.1 B.property.1 A.property.2 B.property.2 u
  change Nat.card {w // Reach A.val B.val u w} = _ at hc
  rw [hc]
  suffices MatchingCycleClassification.halfLength a b u ≤ n by omega
  by_contra! h
  let E := MatchingCycleClassification.componentEquiv (r := a) (b := b)
    A.property.1 B.property.1 A.property.2 B.property.2 u
  have he : E (⟨n,h⟩,false) = E (⟨0,by omega⟩,false) := by
    apply Subtype.ext
    change ((b * a) ^ n) u = ((b * a) ^ (0 : ℕ)) u
    simpa using fix u
  exact (Nat.ne_of_gt hn) (congrArg (fun z => z.1.val) (E.injective he))

private theorem translation_pair {r : ℕ} (v w : {v : Vertices r // v ≠ 0}) (u : Vertices r) :
    Nat.card {z // Reach (translation v).val (translation w).val u z} ≤ 4 := by
  apply period_bound (translation v) (translation w) 2 (by decide)
  intro z
  change z + v.val + w.val + v.val + w.val = z
  have cancel (a : Vertices r) : a + a = 0 := by
    rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
  calc
    z + v.val + w.val + v.val + w.val = z + (v.val + v.val) + (w.val + w.val) := by abel
    _ = z := by rw [cancel, cancel, add_zero, add_zero]

private abbrev Bits := F × (F × F)

private def projectBit {r : ℕ} (i : Fin r) (v : Vertices r) : Bits :=
  (v.1, v.2.1 i, v.2.2 i)

private def bitStep (a x : Bits) : Bits :=
  (if x.1 = 0 then (1, x.2.2, x.2.1 + x.2.2) else (0, x.2.1 + x.2.2, x.2.1)) + a

private theorem bitStep_period (a x : Bits) :
    (bitStep a)^[if a.1 = 0 then 4 else 3] x = x := by
  decide +revert

private theorem seed_translation {r : ℕ} (hr : 0 < r) (v : {v : Vertices r // v ≠ 0}) (u : Vertices r) :
    Nat.card {z // Reach (seed r).val (translation v).val u z} ≤ 8 := by
  let n := if v.val.1 = 0 then 4 else 3
  have hn : 0 < n ∧ n ≤ 4 := by dsimp [n]; split <;> decide
  refine (period_bound (seed r) (translation v) n hn.1 ?_ u).trans (by omega)
  let p := MatchingCycleClassification.asPerm (translation v).val (translation v).property.1 *
    MatchingCycleClassification.asPerm (seed r).val (seed r).property.1
  intro x
  have layer (i : Fin r) : Function.Semiconj (projectBit i) p (bitStep (projectBit i v.val)) := by
    rintro ⟨b,s⟩
    change projectBit i ((seed r).val (b,s) + v.val) = _
    have hb : b = 0 ∨ b = 1 := by decide +revert
    rcases hb with rfl | rfl
    · rw [seed_lower]
      simp [bitStep, projectBit, HelfgottFiveTupleLaw.rotation]
    · rw [seed_upper]
      simp [bitStep, projectBit, HelfgottFiveTupleLaw.rotation]
  have hb (i : Fin r) : projectBit i ((p ^ n) x) = projectBit i x := by
    rw [Equiv.Perm.coe_pow]
    exact ((layer i).iterate_right n x).trans (bitStep_period _ _)
  change (p ^ n) x = x
  apply Prod.ext
  · exact congrArg (fun z : Bits => z.1) (hb ⟨0,hr⟩)
  · apply Prod.ext <;> funext i
    · exact congrArg (fun z : Bits => z.2.1) (hb i)
    · exact congrArg (fun z : Bits => z.2.2) (hb i)

private theorem relabel_translation {r : ℕ} (e : Vertices r ≃ᵃ[F] Vertices r)
    (v : {v : Vertices r // v ≠ 0}) :
    e.toEquiv • translation v =
      translation ⟨e.linear v.val, fun h => v.property (e.linear.map_eq_zero_iff.mp h)⟩ := by
  apply Subtype.ext
  funext x
  change e (e.symm x + v.val) = x + e.linear v.val
  rw [add_comm (e.symm x), show v.val + e.symm x = v.val +ᵥ e.symm x from rfl,
    e.map_vadd]
  change e.linear v.val + e (e.symm x) = _
  rw [AffineEquiv.apply_symm_apply, add_comm]

private theorem mixed_pair {r : ℕ} (hr : 0 < r) (e : Vertices r ≃ᵃ[F] Vertices r)
    (v : {v : Vertices r // v ≠ 0}) (u : Vertices r) :
    Nat.card {z // Reach (e.toEquiv • seed r).val (translation v).val u z} ≤ 8 := by
  have h := reach_bound_smul e.toEquiv (seed r) (e.symm.toEquiv • translation v) 8
    (by rw [relabel_translation]; exact seed_translation hr _) u
  have he : e.toEquiv * e.symm.toEquiv = 1 := by
    apply Equiv.ext
    exact e.apply_symm_apply
  rwa [← mul_smul, he, one_smul] at h

private theorem reach_swap {α : Type*} (A B : Matching α) (u : α) :
    Nat.card {z // Reach A.val B.val u z} = Nat.card {z // Reach B.val A.val u z} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  constructor <;> intro h <;>
    exact Relation.ReflTransGen.lift id (fun _ _ h => h.symm) _ _ h

/-- Both matchings are drawn from the image law of `law R`. Every component
of their union has at most three quarters of the vertices. -/
theorem positive_image_component_bound {r : ℕ} (hr : 2 ≤ r) (R A B : Matching (Vertices r))
    (hA : 0 < ∑ g : Equiv.Perm (Vertices r), if g • R = A then law R g else 0)
    (hB : 0 < ∑ g : Equiv.Perm (Vertices r), if g • R = B then law R g else 0)
    (C : (unionGraph A B).ConnectedComponent) :
    4 * C.supp.ncard ≤ 3 * Fintype.card (Vertices r) := by
  rw [law_matching_image] at hA hB
  have hN : 32 ≤ Fintype.card (Vertices r) := by
    rw [vertices_card]
    have : 4^2 ≤ 4^r := Nat.pow_le_pow_right (by decide) hr
    omega
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    rw [supp_eq, ← Nat.card_coe_set_eq]
    change 4 * Nat.card {z // Reach A.val B.val u z} ≤ 3 * Fintype.card (Vertices r)
    rcases image_support A hA with ⟨v,rfl⟩ | ⟨e,rfl⟩ <;>
      rcases image_support B hB with ⟨w,rfl⟩ | ⟨f,rfl⟩
    · have := translation_pair v w u
      omega
    · rw [reach_swap]
      have := mixed_pair (by omega) f v u
      omega
    · have := mixed_pair (by omega) e w u
      omega
    · simpa only [Nat.card_eq_fintype_card (α := Vertices r)] using seed_pair hr e f u

/-- One rational law is normalized, is exactly uniform on ordered tuples up to
length five, and has the claimed pairwise bound on its matching images. -/
theorem exact_five_tuple_pair_cap {r : ℕ} (hr : 2 ≤ r) (R : Matching (Vertices r)) :
    (∀ g, 0 ≤ law R g) ∧
    (∑ g, law R g) = 1 ∧
    (∀ t ≤ 5, ∀ x y : Fin t ↪ Vertices r,
      (∑ g : Equiv.Perm (Vertices r), if ∀ i, g (x i) = y i then law R g else 0) =
        1 / ((Fintype.card (Vertices r)).descFactorial t : ℚ)) ∧
    (∀ A B : Matching (Vertices r),
      (0 < ∑ g : Equiv.Perm (Vertices r), if g • R = A then law R g else 0) →
      (0 < ∑ g : Equiv.Perm (Vertices r), if g • R = B then law R g else 0) →
      ∀ C : (unionGraph A B).ConnectedComponent,
        4 * C.supp.ncard ≤ 3 * Fintype.card (Vertices r)) := by
  refine ⟨law_nonneg hr R, law_total hr R, ?_, positive_image_component_bound hr R⟩
  intro t ht x y
  rw [vertices_card]
  exact law_ordered_tuple hr ht R x y

#print axioms exact_five_tuple_pair_cap

end HelfgottFiveWisePair
