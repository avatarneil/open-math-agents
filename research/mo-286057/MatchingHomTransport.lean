import MatchingPatternCounts

/-! # Transporting pattern counts along a color-preserving equivalence -/

namespace MatchingHomTransport

open MatchingPatternCounts
open scoped Classical

variable {C V W : Type*} [Fintype V] [Fintype W]

theorem homCount_congr (G : C → V → V → Prop) (H : C → W → W → Prop) (e : V ≃ W)
    (h : ∀ c v u, G c v u ↔ H c (e v) (e u)) {n : ℕ} (P : Pattern C n) :
    homCount G P = homCount H P := by
  classical
  let E : {f : Fin n → V // IsHom G P f} ≃ {f : Fin n → W // IsHom H P f} := {
    toFun := fun f => ⟨fun i => e (f.val i), fun q hq => (h _ _ _).mp (f.property q hq)⟩
    invFun := fun f => ⟨fun i => e.symm (f.val i), fun q hq =>
      (h _ _ _).mpr (by simpa using f.property q hq)⟩
    left_inv := fun f => Subtype.ext (funext fun i => e.symm_apply_apply (f.val i))
    right_inv := fun f => Subtype.ext (funext fun i => e.apply_symm_apply (f.val i))
  }
  simpa only [homCount, Fintype.card_subtype] using Fintype.card_congr E

end MatchingHomTransport
