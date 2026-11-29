import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IsSepClosed

/-! The conjugation maps on the scalar extension of a scheme to the separable closure. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

namespace TateGeometricBaseChange

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

noncomputable abbrev baseMap := Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k)))

/-- The map of the scalar-extended scheme induced contravariantly by a Galois automorphism. -/
noncomputable def conjugate (g : SeparableClosure k ≃ₐ[k] SeparableClosure k) :
    pullback f (baseMap (k := k)) ⟶ pullback f (baseMap (k := k)) :=
  by
    have hr : CommRingCat.ofHom (algebraMap k (SeparableClosure k)) ≫ CommRingCat.ofHom g.toRingHom =
        CommRingCat.ofHom (algebraMap k (SeparableClosure k)) := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a => g.commutes a
    have hs : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ baseMap = baseMap (k := k) := by
      rw [baseMap, ← Spec.map_comp, hr]
    exact pullback.lift (pullback.fst f baseMap)
      (pullback.snd f baseMap ≫ Spec.map (CommRingCat.ofHom g.toRingHom))
      (by rw [Category.assoc, hs, pullback.condition])

lemma conjugate_one : conjugate f 1 = 𝟙 _ := by
  have h : Spec.map (CommRingCat.ofHom (1 : SeparableClosure k ≃ₐ[k] SeparableClosure k).toRingHom) = 𝟙 _ :=
    Spec.map_id _
  apply pullback.hom_ext
  · simp only [conjugate, pullback.lift_fst, Category.id_comp]
  · simp only [conjugate, pullback.lift_snd, h, Category.id_comp, Category.comp_id]

theorem conjugate_mul (g h : SeparableClosure k ≃ₐ[k] SeparableClosure k) :
    conjugate f (g*h) = conjugate f g ≫ conjugate f h := by
  apply pullback.hom_ext
  · simp only [conjugate, Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, conjugate, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Spec.map_comp]
    rfl

end TateGeometricBaseChange
