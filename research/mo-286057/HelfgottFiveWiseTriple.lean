import HelfgottFiveTupleLaw
import HelfgottTripleReach
import MatchingGraphComponents
import Mathlib.FieldTheory.Finite.GaloisField

/-! Three affine seed images form a connected union and occur with positive
weight under the exact five-tuple law, for every reference matching. -/

namespace HelfgottFiveWiseTriple

open HelfgottFiveTupleLaw MatchingConfigurationLaw MatchingGraphComponents
open scoped BigOperators Classical CharTwo

local notation "F" => ZMod 2
local notation "V" => Vertices
local notation "GF" => GaloisField 2
local notation "rot" => HelfgottTripleReach.rot
local notation "shear" => HelfgottTripleReach.shear

private noncomputable def coordinates {r : ℕ} (hr : r ≠ 0) :
    V r ≃ₗ[F] HelfgottTripleReach.Vertex (GF r) := by
  have h : Module.finrank F (Fin r → F) = Module.finrank F (GF r) := by
    rw [Module.finrank_pi, Fintype.card_fin, GaloisField.finrank 2 hr]
  let e := LinearEquiv.ofFinrankEq (Fin r → F) (GF r) h
  exact (LinearEquiv.refl F F).prodCongr (e.prodCongr e)

private theorem coordinates_rotation {r : ℕ} (hr : r ≠ 0) (x : Layer r) :
    coordinates hr (1, rotation r x) = (1, rot (coordinates hr (0, x)).2) := by
  simp [coordinates, HelfgottFiveTupleLaw.rotation, HelfgottTripleReach.rot]

/-- Apply the same shear in both layers. -/
private def fieldShear {L : Type*} [Field L] [CharP L 2] [Algebra F L] (a : L) :
    HelfgottTripleReach.Vertex L ≃ₗ[F] HelfgottTripleReach.Vertex L where
  toFun x := (x.1, shear a x.2)
  invFun x := (x.1, shear a x.2)
  left_inv x := by
    change (x.1, (x.2.1 + a * x.2.2 + a * x.2.2, x.2.2)) = x
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv x := by
    change (x.1, (x.2.1 + a * x.2.2 + a * x.2.2, x.2.2)) = x
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  map_add' x y := by
    ext <;> simp [HelfgottTripleReach.shear, mul_add]
    all_goals abel
  map_smul' c x := by
    ext <;> simp [HelfgottTripleReach.shear, smul_add]

/-- Add `rot (1, 0) = (0, 1)` in the upper layer using the layer bit. -/
private def layerShear {L : Type*} [Field L] [CharP L 2] [Algebra F L] :
    HelfgottTripleReach.Vertex L ≃ₗ[F] HelfgottTripleReach.Vertex L where
  toFun x := (x.1, x.2.1, x.2.2 + x.1 • (1 : L))
  invFun x := (x.1, x.2.1, x.2.2 + x.1 • (1 : L))
  left_inv x := by
    change (x.1, x.2.1, x.2.2 + x.1 • (1 : L) + x.1 • (1 : L)) = x
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv x := by
    change (x.1, x.2.1, x.2.2 + x.1 • (1 : L) + x.1 • (1 : L)) = x
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  map_add' x y := by
    ext <;> simp [add_smul]
    all_goals abel
  map_smul' c x := by
    ext <;> simp [smul_add, mul_smul]

private noncomputable def pullback {r : ℕ} (c : V r ≃ₗ[F] HelfgottTripleReach.Vertex (GF r))
    (g : HelfgottTripleReach.Vertex (GF r) ≃ₗ[F] HelfgottTripleReach.Vertex (GF r)) :
    V r ≃ᵃ[F] V r :=
  ((c.trans g).trans c.symm).toAffineEquiv

private theorem relabel_edge {r : ℕ} (g : V r ≃ᵃ[F] V r) (x : Layer r) :
    (graph (g.toEquiv • seed r)).Adj (g (0, x)) (g (1, rotation r x)) := by
  change g ((seed r).val (g.symm (g (0, x)))) = _
  rw [AffineEquiv.symm_apply_apply, seed_lower]

private theorem positive_transporter {r : ℕ} (hr : 2 ≤ r) (R : Matching (V r))
    (e : V r ≃ᵃ[F] V r) :
    ∃ g : Equiv.Perm (V r), 0 < law R g ∧ g • R = e.toEquiv • seed r := by
  have hN : 5 ≤ Fintype.card (V r) := by
    rw [vertices_card]
    have : 4 ^ 2 ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  classical
  have h : 0 < mixture (seed r) (e.toEquiv • seed r) := by
    unfold mixture
    have hD : 1 < (Fintype.card (V r) : ℚ) - 3 := by
      have hQ : (5 : ℚ) ≤ Fintype.card (V r) := by exact_mod_cast hN
      linarith
    have ht : 0 < 1 - 1 / ((Fintype.card (V r) : ℚ) - 3) :=
      sub_pos.mpr ((div_lt_one (by linarith)).mpr hD)
    apply add_pos_of_nonneg_of_pos
    · apply div_nonneg
      · apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
      · positivity
    · apply div_pos (mul_pos ht _) (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩)
      apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
      exact ⟨e, Finset.mem_univ _, by
        change 0 < (if e.toEquiv • seed r = e.toEquiv • seed r then (1 : ℚ) else 0)
        simp⟩
  rw [← law_matching_image R] at h
  by_contra! hn
  apply (not_le_of_gt h)
  apply Finset.sum_nonpos
  intro g _
  split
  · rename_i hg
    exact le_of_not_gt (fun hw => hn g hw hg)
  · exact le_rfl

/-- Three permutations of strictly positive weight under the actual law
have matching images whose union is connected. -/
theorem exists_connected_triple {r : ℕ} (hr : 2 ≤ r) (R : Matching (V r)) :
    ∃ g₀ g₁ g₂ : Equiv.Perm (V r),
      0 < law R g₀ ∧ 0 < law R g₁ ∧ 0 < law R g₂ ∧
      (graph (g₀ • R) ⊔ graph (g₁ • R) ⊔ graph (g₂ • R)).Connected := by
  let c := coordinates (r := r) (by omega)
  obtain ⟨a, ha⟩ := HelfgottTripleReach.exists_connected (K := GF r)
  let e₀ := AffineEquiv.refl F (V r)
  let e₁ := pullback c (fieldShear a)
  let e₂ := pullback c layerShear
  obtain ⟨g₀, h₀, hg₀⟩ := positive_transporter hr R e₀
  obtain ⟨g₁, h₁, hg₁⟩ := positive_transporter hr R e₁
  obtain ⟨g₂, h₂, hg₂⟩ := positive_transporter hr R e₂
  refine ⟨g₀, g₁, g₂, h₀, h₁, h₂, ?_⟩
  rw [hg₀, hg₁, hg₂]
  let G := graph (e₀.toEquiv • seed r) ⊔ graph (e₁.toEquiv • seed r) ⊔
    graph (e₂.toEquiv • seed r)
  have lower (x : HelfgottTripleReach.Layer (GF r)) : c (0, (c.symm (0, x)).2) = (0, x) := by
    convert c.apply_symm_apply (0, x) using 1
    congr 1
  have upper (x : HelfgottTripleReach.Layer (GF r)) :
      c (1, rotation r (c.symm (0, x)).2) = (1, rot x) := by
    rw [coordinates_rotation (show r ≠ 0 by omega)]
    change (1, rot (c (0, (c.symm (0, x)).2)).2) = _
    rw [lower]
  have edge {u v} (h : HelfgottTripleReach.Edge a u v) : G.Adj (c.symm u) (c.symm v) := by
    rcases h with ⟨x, rfl, rfl | rfl | rfl⟩
    · apply Or.inl ∘ Or.inl
      have h := relabel_edge e₀ (c.symm (0, x)).2
      change (graph (e₀.toEquiv • seed r)).Adj (0, (c.symm (0, x)).2)
        (1, rotation r (c.symm (0, x)).2) at h
      simpa only [← c.symm_apply_eq.mpr (lower x).symm, ← c.symm_apply_eq.mpr (upper x).symm] using h
    · apply Or.inl ∘ Or.inr
      have h := relabel_edge e₁ (c.symm (0, shear a x)).2
      change (graph (e₁.toEquiv • seed r)).Adj
        (c.symm (fieldShear a (c (0, (c.symm (0, shear a x)).2))))
        (c.symm (fieldShear a (c (1, rotation r (c.symm (0, shear a x)).2)))) at h
      rw [lower, upper] at h
      have hs : fieldShear a (0, shear a x) = (0, x) :=
        (fieldShear a).left_inv (0, x)
      rw [hs] at h
      exact h
    · apply Or.inr
      have h := relabel_edge e₂ (c.symm (0, x)).2
      change (graph (e₂.toEquiv • seed r)).Adj
        (c.symm (layerShear (c (0, (c.symm (0, x)).2))))
        (c.symm (layerShear (c (1, rotation r (c.symm (0, x)).2)))) at h
      rw [lower, upper] at h
      simpa [layerShear, HelfgottTripleReach.rot, HelfgottTripleReach.unitStep, add_right_comm] using h
  have lift {u v} (h : HelfgottTripleReach.Reach a u v) :
      G.Reachable (c.symm u) (c.symm v) := by
    induction h with
    | rel _ _ h => exact (edge h).reachable
    | refl _ => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨0, fun v => ?_⟩
  simpa only [LinearEquiv.symm_apply_apply] using lift (ha (c 0) (c v))

#print axioms exists_connected_triple

end HelfgottFiveWiseTriple
