import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RepresentationTheory.Invariants

/-! The scalar model of the positive Tate twists for representations of the
Galois group of a separable closure. -/

namespace TateGaloisTwist

variable (k : Type*) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The cyclotomic character valued in the units of the ℓ-adic field. -/
noncomputable def character :
    (SeparableClosure k ≃ₐ[k] SeparableClosure k) →* ℚ_[ℓ]ˣ :=
  (Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom).comp
    ((cyclotomicCharacter (L := SeparableClosure k) ℓ).comp
      { toFun := fun g => g.toRingEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl })

/-- The underlying scalar action on roots of ℓ-power order is the one from Mathlib. -/
theorem character_spec {j : ℕ} (g : SeparableClosure k ≃ₐ[k] SeparableClosure k)
    (t : SeparableClosure k) (ht : t ^ ℓ ^ j = 1) :
    g t = t ^ (((cyclotomicCharacter (L := SeparableClosure k) ℓ g.toRingEquiv).val).toZModPow j).val := by
  exact cyclotomicCharacter.spec ℓ g.toRingEquiv t ht

variable {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
variable (ρ : Representation ℚ_[ℓ] (SeparableClosure k ≃ₐ[k] SeparableClosure k) V)

/-- Tensoring with the ith cyclotomic power, written on the original vector space. -/
noncomputable def twist (i : ℕ) :
    Representation ℚ_[ℓ] (SeparableClosure k ≃ₐ[k] SeparableClosure k) V where
  toFun g := (((character k ℓ g : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) ^ i) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [Module.End.mul_apply, mul_pow, smul_smul, mul_comm]

omit [NeZero (ℓ : k)] in
theorem mem_invariants_iff (i : ℕ) (v : V) :
    v ∈ (twist k ℓ ρ i).invariants ↔ ∀ g,
      ρ g v = (((↑(character k ℓ g) : ℚ_[ℓ]) ^ i)⁻¹) • v := by
  change (∀ g, ((↑(character k ℓ g) : ℚ_[ℓ]) ^ i) • ρ g v = v) ↔ _
  constructor
  · intro hv g
    calc
      ρ g v = ((↑(character k ℓ g) : ℚ_[ℓ]) ^ i)⁻¹ •
          (((↑(character k ℓ g) : ℚ_[ℓ]) ^ i) • ρ g v) :=
        (inv_smul_smul₀ (pow_ne_zero i (Units.ne_zero _)) _).symm
      _ = _ := congrArg _ (hv g)
  · intro hv g
    rw [hv, smul_inv_smul₀ (pow_ne_zero i (Units.ne_zero _))]

end TateGaloisTwist
