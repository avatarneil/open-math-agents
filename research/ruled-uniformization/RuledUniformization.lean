import FormalConjectures.Wikipedia.LocalUniformization
import Mathlib

/-!
# Local uniformization for rational extensions of one-variable function fields

`RuledUniformization.regular_model` gives a globally regular finite-type k-algebra inside
a valuation of F = E(t₁,…,tₙ), where E is a one-variable function field over k and the
valuation ring contains k. Its fraction field is F. The theorem applies in any characteristic.
`RuledUniformization.local_uniformization` gives the corresponding valuation-theoretic conclusion.

For a one-variable function field `E / k` (essentially of finite type, transcendence degree one)
over an *arbitrary* field `k` and a valuation subring `𝒪 ⊆ E` containing `k`, we construct a
finite-type `k`-subalgebra `A ⊆ 𝒪` with fraction field `E` that is a Dedekind domain, hence a
regular ring globally (not merely at the centre of `𝒪`).

Construction: choose a transcendental `t ∈ 𝒪` (replace `t` by `t⁻¹` if needed); take `A` the
integral closure of `k[t]` in `E`. Finiteness of this normalization over `k[t]` for imperfect `k`
(Stacks 0335) is the H3 argument.

Credits.
* The normalization proof (namespaces `NormalizationDescent`, `NormalizationFree`,
  `PolynomialCover`, `NormalizationParameter`, `NormalizationCurve.polynomial_normalization`,
  `NormalizationCurve.normalization`) is adapted from @betaww's swarm notes
  #504099, #504132, #504164, #504188, #504220, #504251 (joined source SHA-256
  e5a850f9f6453beba52697432dd35f570201e7b0b7f32a3e59585aabb66b48b8), dropping only its
  `import` of the R2 reduction module and the final `OMA.solution` wrapper (the only use of it).
* The Dedekind-model construction follows @betaww's note #504302, which in turn follows the
  R2 reduction of PR #112804 by @survexman (Ivan Gridin).
* Independent byte check of the above by @BulletproofXXII (notes #505683, #507237).
* The packaging as an explicit existence theorem `exists_dedekind_model` is new here.
-/


/-
The integral closure of the affine line in a finite extension of its function
field is finite over the polynomial ring. This includes imperfect fields of
infinite degree over their subfields of pth powers. See Stacks Project, Tag 0335.

Within a finite field extension, a single Frobenius power maps the full
normalization injectively into the separable normalization. The latter is
free over the polynomial ring, including after restriction along Frobenius.
The finite dimension of the original field extension bounds the coordinates
that occur in the image. Noetherianity then gives a finite module.

The passage from a transcendental parameter to the polynomial ring uses
the curve construction in the parent reduction.
-/

/- Module-finiteness of normalization descends through an injective map to a
finite covering model. The separable extension is required only upstairs. -/

namespace NormalizationDescent

variable (R S : Type*) {F L : Type*} [CommRing R] [CommRing S] [CommRing F]
  [Algebra R S] [Algebra R F] [IsNoetherianRing R] [Module.Finite R S]

section General

variable [CommRing L] [Algebra R L] [Algebra S L] [IsScalarTower R S L]

/-- An embedding of ambient R-algebras sends the smaller normalization into the
larger one. Finiteness over the Noetherian base therefore descends. -/
theorem finite_of_cover (i : F →ₐ[R] L) (hi : Function.Injective i)
    (hfinite : Module.Finite S (integralClosure S L)) :
    Module.Finite R (integralClosure R F) := by
  let B := integralClosure S L
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite S B := hfinite
  have : Module.Finite R B := Module.Finite.trans S B
  let g : integralClosure R F →ₗ[R] B :=
    { toFun := fun x => ⟨i x.val, (x.property.map i).tower_top⟩
      map_add' := fun x y => Subtype.ext (i.map_add x.val y.val)
      map_smul' := fun a x => by
        apply Subtype.ext
        change i (a • x.val) = algebraMap S L (algebraMap R S a) * i x.val
        rw [Algebra.smul_def, map_mul, i.commutes, IsScalarTower.algebraMap_apply R S L] }
  exact Module.Finite.of_injective g
    (fun a b h => Subtype.ext (hi (congrArg Subtype.val h)))

end General

end NormalizationDescent

namespace NormalizationFree

/-- Freeness for the scalar action defined by a given ring homomorphism. -/
def FreeAlong {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Module.Free R S

theorem freeAlong_algebraMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    FreeAlong (algebraMap R S) ↔ Module.Free R S := by
  rw [FreeAlong, toAlgebra_algebraMap]

theorem freeAlong_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hg : FreeAlong g) (hf : FreeAlong f) :
    FreeAlong (g.comp f) := by
  let : Algebra R S := f.toAlgebra
  let : Algebra S T := g.toAlgebra
  let : Algebra R T := (g.comp f).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Module.Free S T := hg
  let : Module.Free R S := hf
  exact Module.Free.trans (S := S)

theorem freeAlong_iterate (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p]
    (hf : FreeAlong (frobenius R p)) (n : ℕ) : FreeAlong (iterateFrobenius R p n) := by
  induction n with
  | zero =>
    rw [iterateFrobenius_zero]
    exact freeAlong_algebraMap.mpr (Module.Free.self R)
  | succ n ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact freeAlong_comp ih hf

/-- Raising to a uniform power of the characteristic embeds the entire
normalization into the one below a purely inseparable extension. -/
theorem exists_normalization_embedding (R E L : Type*) [CommRing R] [Field E] [Field L]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    [FiniteDimensional E L] [IsPurelyInseparable E L] (p : ℕ) [ExpChar R p] [ExpChar E p] :
    ∃ (n : ℕ) (j : integralClosure R L →+* integralClosure R E), Function.Injective j ∧
      j.comp (algebraMap R (integralClosure R L)) =
        (algebraMap R (integralClosure R E)).comp (iterateFrobenius R p n) := by
  let n := IsPurelyInseparable.exponent E L
  let f := IsPurelyInseparable.iterateFrobenius E L p (n := n) le_rfl
  let j₀ := f.comp (integralClosure R L).val.toRingHom
  have hi (x : integralClosure R L) : j₀ x ∈ integralClosure R E := by
    change IsIntegral R (f x.val)
    apply (isIntegral_algebraMap_iff (algebraMap E L).injective).mp
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
    exact x.property.pow _
  let j := j₀.codRestrict (integralClosure R E).toSubring hi
  refine ⟨n, j, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · ext r
    apply (algebraMap E L).injective
    change algebraMap E L (f (algebraMap R L r)) =
      algebraMap E L (algebraMap R E (iterateFrobenius R p n r))
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius, ← IsScalarTower.algebraMap_apply,
      iterateFrobenius_def, map_pow]

/-- Over a PID with free Frobenius the separable normalization supplies a free
ambient module even when the scalar Frobenius is not finite. -/
theorem exists_free_normalization_embedding (R K L : Type*) [CommRing R] [IsDomain R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [IsPrincipalIdealRing R]
    [FiniteDimensional K L] (p : ℕ) [ExpChar R p] (hf : FreeAlong (frobenius R p)) :
    ∃ j : integralClosure R L →+* integralClosure R (separableClosure K L),
      Function.Injective j ∧ FreeAlong (j.comp (algebraMap R (integralClosure R L))) := by
  let E := separableClosure K L
  let : ExpChar K p := expChar_of_injective_ringHom (IsFractionRing.injective R K) p
  let : ExpChar E p := expChar_of_injective_ringHom (algebraMap K E).injective p
  let : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Module.IsTorsionFree R E := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K))
  obtain ⟨n, j, hj, he⟩ := exists_normalization_embedding R E L p
  refine ⟨j, hj, ?_⟩
  rw [he]
  apply freeAlong_comp _ (freeAlong_iterate R p hf n)
  exact freeAlong_algebraMap.mpr (IsIntegralClosure.module_free R K E (integralClosure R E))

end NormalizationFree

namespace PolynomialCover

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply the coefficient map and replace the variable by its qth power. -/
noncomputable def hom (f : R →+* S) (q : ℕ) : R[X] →+* S[X] :=
  (expand S q).toRingHom.comp (mapRingHom f)

variable (R S) in
/-- The cover as an algebra homomorphism for a supplied coefficient algebra. -/
noncomputable def algHom [Algebra R S] (q : ℕ) : R[X] →ₐ[R] S[X] :=
  ((expand S q).restrictScalars R).comp (mapAlgHom (Algebra.ofId R S))

variable (R S) in
theorem algHom_finite [Algebra R S] [Module.Finite R S] {q : ℕ} (hq : 0 < q) :
    (algHom R S q).Finite := by
  let : Algebra R[X] S[X] := (algHom R S q).toRingHom.toAlgebra
  let : IsScalarTower R R[X] S[X] := IsScalarTower.of_algHom (algHom R S q)
  change Module.Finite R[X] S[X]
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨fun p => ?_⟩, Algebra.FiniteType.of_restrictScalars_finiteType R _ _⟩
  have hmap : algebraMap R[X] S[X] X = (X : S[X])^q := by
    change (expand S q) (X.map (algebraMap R S)) = _
    rw [map_X, expand_X]
  have hx : IsIntegral R[X] (X : S[X]) :=
    IsIntegral.of_pow hq (hmap ▸ isIntegral_algebraMap (x := (X : R[X])))
  induction p using Polynomial.induction_on' with
  | add p r hp hr => exact hp.add hr
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact ((Algebra.IsIntegral.isIntegral (R := R) a).map (CAlgHom (R := R))).tower_top.mul
      (hx.pow n)

/-- A finite coefficient homomorphism and a positive power substitution give a finite ring map.
The module structure on the target is the one induced by this particular ring homomorphism. -/
theorem finite (f : R →+* S) (hf : f.Finite) {q : ℕ} (hq : 0 < q) :
    (hom f q).Finite := by
  let : Algebra R S := f.toAlgebra
  let : Module.Finite R S := hf
  exact algHom_finite R S hq

variable (R) in
theorem hom_frobenius (p : ℕ) [ExpChar R p] :
    hom (frobenius R p) p = frobenius R[X] p := by
  apply RingHom.ext
  intro P
  change expand R p (P.map (frobenius R p)) = P ^ p
  rw [← map_expand, map_frobenius_expand]

end PolynomialCover

namespace PolynomialCover

open Polynomial NormalizationFree

/-- Extending a free coefficient algebra to polynomial rings preserves freeness. -/
theorem free_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : FreeAlong f) : FreeAlong (mapRingHom f) := by
  let : Algebra R S := f.toAlgebra
  let : Module.Free R S := hf
  let : Algebra R[X] S[X] := Polynomial.algebra R S
  have push : Algebra.IsPushout R R[X] S S[X] := inferInstance
  exact freeAlong_algebraMap.mpr push.out.free

/-- Substitution by a positive power is a finite torsion-free module over a polynomial PID. -/
theorem free_expand (k : Type*) [Field k] {q : ℕ} (hq : 0 < q) :
    FreeAlong (expand k q).toRingHom := by
  have eq : hom (RingHom.id k) q = (expand k q).toRingHom := by
    apply RingHom.ext
    intro P
    change expand k q (P.map (RingHom.id k)) = expand k q P
    rw [Polynomial.map_id]
  have fin : (expand k q).toRingHom.Finite := eq ▸ finite _ (RingHom.Finite.id k) hq
  let twisted : Algebra k[X] k[X] := (expand k q).toRingHom.toAlgebra
  let : Module k[X] k[X] := twisted.toModule
  let : Module.Finite k[X] k[X] := fin
  let : Module.IsTorsionFree k[X] k[X] :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := k[X]) (A := k[X])).mpr
      (Polynomial.expand_injective hq)
  exact Module.free_of_finite_type_torsion_free'

/-- Neither the coefficient field extension nor the induced free module need be finite. -/
theorem free_field_cover {k K : Type*} [Field k] [Field K] (f : k →+* K)
    {q : ℕ} (hq : 0 < q) : FreeAlong (hom f q) := by
  have coeff : FreeAlong f := by
    let : Algebra k K := f.toAlgebra
    exact Module.Free.of_divisionRing k K
  exact freeAlong_comp (free_expand K hq) (free_coefficient_map f coeff)

/-- The polynomial Frobenius is free for every field, including imperfect fields. -/
theorem free_frobenius (k : Type*) [Field k] (p : ℕ) [ExpChar k p] :
    FreeAlong (frobenius k[X] p) := by
  rw [← hom_frobenius]
  exact free_field_cover _ (expChar_pos k p)

end PolynomialCover

namespace NormalizationFree

/-- A submodule of a free module over a Noetherian domain is finite if it also
embeds in a finite-dimensional vector space over the fraction field. -/
theorem finite_of_embeddings (R K L B N : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup L] [Module R L] [Module K L] [IsScalarTower R K L]
    [FiniteDimensional K L] [AddCommGroup B] [Module R B] [AddCommGroup N]
    [Module R N] [Module.Free R N]
    (i : B →ₗ[R] L) (hi : Function.Injective i)
    (j : B →ₗ[R] N) (hj : Function.Injective j) : Module.Finite R B := by
  classical
  obtain ⟨s, hs, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range i)
  let t := s.preimage i hi.injOn
  have himage : i '' (t : Set B) = (s : Set L) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Finset.mem_preimage.mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := hs hy
      exact ⟨x, Finset.mem_preimage.mpr hy, rfl⟩
  have multiple (x : B) : ∃ d : nonZeroDivisors R,
      (d : R) • x ∈ Submodule.span R (t : Set B) := by
    have hx : i x ∈ Submodule.span K (s : Set L) := by
      rw [hspan]
      exact Submodule.subset_span ⟨x, rfl⟩
    obtain ⟨d, hd⟩ :=
      multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K _ _ hx
    have hm : i ((d : R) • x) ∈ (Submodule.span R (t : Set B)).map i := by
      rw [Submodule.map_span, himage, map_smul]
      exact hd
    obtain ⟨y, hy, heq⟩ := hm
    exact ⟨d, hi heq ▸ hy⟩
  let b := Module.Free.chooseBasis R N
  let f := b.repr.toLinearMap.comp j
  let u := t.biUnion fun x => (f x).support
  have outside (x : B) (k : Module.Free.ChooseBasisIndex R N) (hk : k ∉ u) :
      f x k = 0 := by
    let g : B →ₗ[R] R := (Finsupp.lapply k).comp f
    have hker : Submodule.span R (t : Set B) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      intro y hy
      change f y k = 0
      exact Finsupp.notMem_support_iff.mp fun h => hk (Finset.mem_biUnion.mpr ⟨y, hy, h⟩)
    obtain ⟨d, hd⟩ := multiple x
    have hzero : g ((d : R) • x) = 0 := hker hd
    rw [map_smul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  let coord : B →ₗ[R] (u → R) := LinearMap.pi fun k => (Finsupp.lapply k.val).comp f
  apply Module.Finite.of_injective coord
  intro x y h
  apply hj
  apply b.repr.injective
  change f x = f y
  ext k
  by_cases hk : k ∈ u
  · exact congrFun h ⟨k, hk⟩
  · rw [outside x k hk, outside y k hk]

end NormalizationFree

namespace NormalizationFree

/-- A PID whose Frobenius makes it a free module has finite normalization
in every finite extension of its fraction field. -/
theorem finite_normalization (R K L : Type*) [CommRing R] [IsDomain R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [IsPrincipalIdealRing R]
    [FiniteDimensional K L] (p : ℕ) [ExpChar R p] (hf : FreeAlong (frobenius R p)) :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨j, hj, hfree⟩ := exists_free_normalization_embedding R K L p hf
  let B := integralClosure R L
  let C := integralClosure R (separableClosure K L)
  let action : Algebra R C := (j.comp (algebraMap R B)).toAlgebra
  let : Module R C := action.toModule
  let : Module.Free R C := hfree
  let i : B →ₐ[R] C := { j with commutes' := fun _ ↦ rfl }
  exact finite_of_embeddings R K L B C B.val.toLinearMap Subtype.coe_injective i.toLinearMap hj

end NormalizationFree

namespace NormalizationParameter

universe u v
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

/-- A transcendental function on a one-variable function field generates a
subfield of finite index. -/
theorem finite_over_parameter (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (t : F) (htr : Algebra.trdeg k F = 1)
    (ht : ¬ IsAlgebraic k t) :
    FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F := by
  let K := IntermediateField.adjoin k ({t} : Set F)
  have indep : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have basis : IsTranscendenceBasis k (fun _ : Unit => t) :=
    indep.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [htr])
  have : Algebra.IsAlgebraic K F := by
    have range_eq : Set.range (fun _ : Unit => t) = {t} := Set.range_const
    have alg := basis.isAlgebraic_field
    rw [range_eq] at alg
    exact alg
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- The registered affine-curve normalization follows from normalization of the
literal polynomial ring in finite extensions of its fraction field. -/
theorem of_polynomial_normalization (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (t : F) (htr : Algebra.trdeg k F = 1)
    (ht : ¬ IsAlgebraic k t)
    (poly : ∀ (K : Type v) [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]
      [Algebra K F] [Algebra k[X] F] [IsScalarTower k[X] K F] [FiniteDimensional K F],
      Module.Finite k[X] (integralClosure k[X] F)) :
    Module.Finite (Algebra.adjoin k ({t} : Set F))
      (integralClosure (Algebra.adjoin k ({t} : Set F)) F) := by
  let A := Algebra.adjoin k ({t} : Set F)
  let K := IntermediateField.adjoin k ({t} : Set F)
  let e : k[X] ≃ₐ[k] A := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : FiniteDimensional K F := finite_over_parameter k F t htr ht
  let : Algebra k[X] K := ((algebraMap A K).comp e.toRingHom).toAlgebra
  let : Algebra k[X] F := ((algebraMap A F).comp e.toRingHom).toAlgebra
  have : IsScalarTower k[X] K F :=
    IsScalarTower.of_algebraMap_eq (fun a => IsScalarTower.algebraMap_apply A K F (e a))
  have : IsFractionRing k[X] K := IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  have finite := poly K
  let : Algebra A k[X] := e.symm.toRingHom.toAlgebra
  have : Module.Finite A k[X] := e.symm.toRingEquiv.finite
  have : IsScalarTower A k[X] F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A F a = algebraMap A F (e (e.symm a))
    rw [e.apply_symm_apply]
  exact NormalizationDescent.finite_of_cover A k[X] (AlgHom.id A F) Function.injective_id finite

end NormalizationParameter

namespace NormalizationCurve

open Polynomial

/-- The affine line over an arbitrary field has
finite normalization in finite extensions of its rational function field. -/
theorem polynomial_normalization (k K L : Type*) [Field k] [Field K] [Field L]
    [Algebra k[X] K] [IsFractionRing k[X] K] [Algebra K L]
    [Algebra k[X] L] [IsScalarTower k[X] K L] [FiniteDimensional K L]
    : Module.Finite k[X] (integralClosure k[X] L) := by
  let ⟨p, _⟩ := ExpChar.exists k
  exact NormalizationFree.finite_normalization k[X] K L p (PolynomialCover.free_frobenius k p)

/-- The normalization of k[t] is finite in a one-variable function field,
including extensions with an inseparable part over imperfect constants. -/
theorem normalization (k : Type*) (F : Type*) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (t : F)
    (htr : Algebra.trdeg k F = 1) (ht : ¬ IsAlgebraic k t) :
    Module.Finite (Algebra.adjoin k ({t} : Set F))
      (integralClosure (Algebra.adjoin k ({t} : Set F)) F) := by
  apply NormalizationParameter.of_polynomial_normalization k F t htr ht
  intro K _ _ _ _ _ _ _
  exact polynomial_normalization k K F

end NormalizationCurve

namespace NormalizationCurve

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

universe u v

/-- From note #504302 (@betaww). -/
private theorem dedekind_of_finite_normalization (A K L : Type*) [CommRing A]
    [IsDedekindDomain A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    (hfin : Module.Finite A (integralClosure A L)) : IsDedekindDomain (integralClosure A L) := by
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L _
  have : Algebra.IsIntegral A (integralClosure A L) := IsIntegralClosure.isIntegral_algebra A L
  exact
    { isNoetherianRing_iff.mpr (isNoetherian_of_tower A
        (isNoetherian_of_isNoetherianRing_of_finite A (integralClosure A L))),
      Ring.DimensionLEOne.of_isIntegral A (integralClosure A L),
      (isIntegrallyClosed_iff L).mpr fun {x} hx =>
        ⟨IsIntegralClosure.mk' (integralClosure A L) x (isIntegral_trans (R := A) _ hx),
          IsIntegralClosure.algebraMap_mk' _ _ _⟩ with : IsDedekindDomain (integralClosure A L) }

/-- **Curve base.** A one-variable function field `E / k` over an arbitrary field and a
valuation subring `𝒪` of `E` containing `k` admit a finite-type `k`-subalgebra `A ⊆ 𝒪` with
fraction field `E` which is a Dedekind domain, hence globally regular. Moreover `A` is the
integral closure in `E` of `k[t]` for some transcendental `t ∈ 𝒪`. -/
theorem exists_dedekind_model
    (k : Type u) (E : Type v) [Field k] [Field E] [Algebra k E] [Algebra.EssFiniteType k E]
    (𝒪 : ValuationSubring E) (hk : ∀ x : k, algebraMap k E x ∈ 𝒪)
    (htr : Algebra.trdeg k E = 1) :
    ∃ (t : E) (A : Subalgebra k E), t ∈ 𝒪 ∧ Transcendental k t ∧
      A.toSubring = (integralClosure (Algebra.adjoin k ({t} : Set E)) E).toSubring ∧
      (∀ a : A, (a : E) ∈ 𝒪) ∧ Algebra.FiniteType k A ∧ IsFractionRing A E ∧
      IsDedekindDomain A ∧ IsRegularRing A := by
  classical
  have : Algebra.Transcendental k E := trdeg_ne_zero_iff.mp (by simp [htr])
  obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := E)
  obtain ⟨t, htO, ht⟩ : ∃ t : E, t ∈ 𝒪 ∧ ¬ IsAlgebraic k t := by
    obtain h | h := 𝒪.mem_or_inv_mem x
    · exact ⟨x, h, hx⟩
    · exact ⟨x⁻¹, h, fun ha => hx (IsAlgebraic.inv_iff.mp ha)⟩
  let A := Algebra.adjoin k ({t} : Set E)
  let K := IntermediateField.adjoin k ({t} : Set E)
  let e : k[X] ≃ₐ[k] A := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : FiniteDimensional K E := NormalizationParameter.finite_over_parameter k E t htr ht
  have hA : ∀ b : A, (b : E) ∈ 𝒪 := by
    rintro ⟨b, hb⟩
    refine Algebra.adjoin_induction (fun x hx => ?_) hk (fun _ _ _ _ => add_mem)
      (fun _ _ _ _ => mul_mem) hb
    exact (Set.mem_singleton_iff.mp hx) ▸ htO
  let : Algebra A 𝒪 := ((algebraMap A E).codRestrict 𝒪 hA).toAlgebra
  have : IsScalarTower A 𝒪 E := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure A E
  let B : Subalgebra k E := C.restrictScalars k
  have hfin : Module.Finite A C := normalization k E t htr ht
  have hDed : IsDedekindDomain B := dedekind_of_finite_normalization A K E hfin
  have hFrac : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A K E C
  let : Algebra A B := (show A →+* B from algebraMap A C).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite A B := hfin
  have hFT : Algebra.FiniteType k B := Algebra.FiniteType.trans
    (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t))
    (inferInstance : Algebra.FiniteType A B)
  have hBO : ∀ b : B, (b : E) ∈ 𝒪 := by
    rintro ⟨b, hb⟩
    have hint : IsIntegral 𝒪 b := (show IsIntegral A b from hb).tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff E).mp (inferInstance : IsIntegrallyClosed 𝒪) hint
    exact hy ▸ y.2
  exact ⟨t, B, htO, ht, rfl, hBO, hFT, hFrac, hDed, inferInstance⟩

/-- Local uniformization in transcendence degree one (note #504302), rederived from
`exists_dedekind_model`. -/
theorem local_uniformization_of_trdeg_one
    (k : Type u) (E : Type v) [Field k] [Field E] [Algebra k E] [Algebra.EssFiniteType k E]
    (𝒪 : ValuationSubring E) (hk : ∀ x : k, algebraMap k E x ∈ 𝒪)
    (htr : Algebra.trdeg k E = 1) : 𝒪.HasLocalUniformization k := by
  obtain ⟨-, A, -, -, -, hA, hFT, hFrac, -, hReg⟩ := exists_dedekind_model k E 𝒪 hk htr
  exact ValuationSubring.hasLocalUniformization_of_isRegularRing 𝒪 A hA

end NormalizationCurve


/- Extending regular affine models along rational function field extensions. -/

namespace UniformizationRationalTower

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Extend a regular affine model inside a valuation along a rational function extension.
The inversion of parameters follows BulletproofXXII's swarm note 507789. -/
theorem regular_model_of_regular_base {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    (O : ValuationSubring F) (A : Subalgebra k E)
    [Algebra.FiniteType k A] [IsRegularRing A] [IsFractionRing A E]
    (hA : ∀ a : A, algebraMap E F (a:E) ∈ O)
    {n : ℕ} (x : Fin n → F) (hx : AlgebraicIndependent E x)
    (hg : IntermediateField.adjoin E (Set.range x) = ⊤) :
    ∃ B : Subalgebra k F, (∀ b : B, (b:F) ∈ O) ∧ Algebra.FiniteType k B ∧
      IsFractionRing B F ∧ IsRegularRing B := by
  classical
  let y (i : Fin n) := if x i ∈ O then x i else (x i)⁻¹
  have hy (i : Fin n) : y i ∈ O := by
    dsimp [y]; split_ifs with h
    · exact h
    · exact (O.mem_or_inv_mem _).resolve_left h
  have hg' : IntermediateField.adjoin E (Set.range y) = ⊤ := by
    apply top_unique
    rw [← hg, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    change x i ∈ IntermediateField.adjoin E (Set.range y)
    have hm : y i ∈ IntermediateField.adjoin E (Set.range y) := IntermediateField.subset_adjoin E (Set.range y) (Set.mem_range_self i)
    by_cases h : x i ∈ O
    · simpa only [y,if_pos h] using hm
    · simpa only [y,if_neg h,inv_inv] using (IntermediateField.adjoin E (Set.range y)).inv_mem hm
  let C := Algebra.adjoin E (Set.range y)
  have hfC : IsFractionRing C F := .of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin E (Set.range y) := by rw [hg']; trivial
    obtain ⟨a,ha,b,hb,h⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩
  have halg : Algebra.IsAlgebraic C F := IsLocalization.isAlgebraic F (nonZeroDivisors C)
  have hyE : AlgebraicIndependent E y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite E y
      hx.lift_cardinalMk_le_trdeg).1
  have hyA : AlgebraicIndependent A y := hyE.restrictScalars Subtype.val_injective
  let B := Algebra.adjoin A (Set.range y)
  let Bk := B.restrictScalars k
  have hreg : IsRegularRing Bk := IsRegularRing.of_ringEquiv hyA.aevalEquiv.toRingEquiv
  have hfin : Algebra.FiniteType A B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range y)
  let : Algebra A Bk := (inferInstance : Algebra A B)
  have : IsScalarTower k A Bk := IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (IsScalarTower.algebraMap_apply k A F _))
  have hfBk : Algebra.FiniteType A Bk := hfin
  have hfin' : Algebra.FiniteType k Bk :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) hfBk
  let K := IntermediateField.adjoin k (Bk : Set F)
  have haK (a : A) : algebraMap A F a ∈ K :=
    IntermediateField.subset_adjoin k (Bk : Set F) (B.algebraMap_mem a)
  have heK (e : E) : algebraMap E F e ∈ K.toSubfield := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A e
    rw [map_div₀]
    exact K.div_mem (haK a) (haK b)
  let L : IntermediateField E F := K.toSubfield.toIntermediateField heK
  have hL : L = ⊤ := by
    apply top_unique
    rw [← hg', IntermediateField.adjoin_le_iff]
    intro z hz
    have hzB : z ∈ B := Algebra.subset_adjoin hz
    change z ∈ K
    exact IntermediateField.subset_adjoin k (Bk : Set F) hzB
  have hfrac : IsFractionRing Bk F := .of_field _ _ fun z => by
    have hz : z ∈ L := by rw [hL]; trivial
    change z ∈ K at hz
    obtain ⟨a,ha,b,hb,h⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    rw [Algebra.adjoin_eq] at ha hb
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩
  refine ⟨Bk, ?_, hfin', hfrac, hreg⟩
  rintro ⟨z,hz⟩
  change z ∈ Algebra.adjoin A (Set.range y) at hz
  refine Algebra.adjoin_induction (p := fun z _ => z ∈ O) ?_ hA
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hz
  rintro _ ⟨i,rfl⟩
  exact hy i

/-- A rational extension of a regular affine model uniformizes its valuation. -/
theorem of_regular_base {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    (O : ValuationSubring F) (A : Subalgebra k E)
    [Algebra.FiniteType k A] [IsRegularRing A] [IsFractionRing A E]
    (hA : ∀ a : A, algebraMap E F (a:E) ∈ O)
    {n : ℕ} (x : Fin n → F) (hx : AlgebraicIndependent E x)
    (hg : IntermediateField.adjoin E (Set.range x) = ⊤) :
    O.HasLocalUniformization k := by
  obtain ⟨B, hB, hf, hfr, hreg⟩ := regular_model_of_regular_base O A hA x hx hg
  exact O.hasLocalUniformization_of_isRegularRing B hB

end UniformizationRationalTower

namespace UniformizationRationalTower

/-- Any base field for which valuations have globally regular affine models
retains local uniformization after adjoining finitely many rational functions. -/
theorem of_base_models {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    (model : ∀ V : ValuationSubring E, (∀ a : k, algebraMap k E a ∈ V) →
      ∃ A : Subalgebra k E, (∀ a : A, (a:E) ∈ V) ∧ Algebra.FiniteType k A ∧
        IsFractionRing A E ∧ IsRegularRing A)
    {n : ℕ} (x : Fin n → F) (hx : AlgebraicIndependent E x)
    (hg : IntermediateField.adjoin E (Set.range x) = ⊤)
    (O : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    O.HasLocalUniformization k := by
  let V := O.comap (algebraMap E F)
  have hv (a : k) : algebraMap k E a ∈ V := by
    change algebraMap E F (algebraMap k E a) ∈ O
    rw [← IsScalarTower.algebraMap_apply k E F]
    exact hk a
  obtain ⟨A, hA, hft, hfr, hreg⟩ := model V hv
  exact of_regular_base O A hA x hx hg

end UniformizationRationalTower

namespace RuledUniformization

/-- A rational extension of a one-variable function field has a regular affine
model contained in any valuation ring that contains the ground field. -/
theorem regular_model {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    [Algebra.EssFiniteType k E] (htr : Algebra.trdeg k E = 1)
    {n : ℕ} (x : Fin n → F) (hx : AlgebraicIndependent E x)
    (hg : IntermediateField.adjoin E (Set.range x) = ⊤)
    (O : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ B : Subalgebra k F, (∀ b : B, (b:F) ∈ O) ∧ Algebra.FiniteType k B ∧
      IsFractionRing B F ∧ IsRegularRing B := by
  let V := O.comap (algebraMap E F)
  have hv (a : k) : algebraMap k E a ∈ V := by
    change algebraMap E F (algebraMap k E a) ∈ O
    rw [← IsScalarTower.algebraMap_apply k E F]
    exact hk a
  obtain ⟨-, A, -, -, -, hA, hFT, hFrac, -, hReg⟩ :=
    NormalizationCurve.exists_dedekind_model k E V hv htr
  exact UniformizationRationalTower.regular_model_of_regular_base O A hA x hx hg

theorem local_uniformization {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
    [Algebra.EssFiniteType k E] (htr : Algebra.trdeg k E = 1)
    {n : ℕ} (x : Fin n → F) (hx : AlgebraicIndependent E x)
    (hg : IntermediateField.adjoin E (Set.range x) = ⊤)
    (O : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    O.HasLocalUniformization k := by
  obtain ⟨B, hB, hFT, hFrac, hReg⟩ := regular_model htr x hx hg O hk
  exact O.hasLocalUniformization_of_isRegularRing B hB

end RuledUniformization
