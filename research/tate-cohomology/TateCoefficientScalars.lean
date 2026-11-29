import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Scalar multiplication on integral pro-étale cohomology via its coefficient sheaf. -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace TateCoefficientScalars

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Multiplication of every section of the integral coefficient sheaf by the same ℓ-adic integer. -/
noncomputable def coeffMap (a : ℤ_[ℓ]) : X.ellAdicSheaf ℓ ⟶ X.ellAdicSheaf ℓ :=
  ⟨{ app := fun _ => AddCommGrpCat.ofHom
        { toFun := fun f => (ContinuousMap.const _ a) * f
          map_zero' := mul_zero _
          map_add' := mul_add _ }
     naturality := by intros; rfl }⟩

lemma coeffMap_one : coeffMap X ℓ 1 = 𝟙 _ := by
  ext U f
  apply ContinuousMap.ext
  intro z
  change (1 : ℤ_[ℓ]) * _ = _
  exact one_mul _

lemma coeffMap_mul (a b : ℤ_[ℓ]) :
    coeffMap X ℓ (a*b) = coeffMap X ℓ b ≫ coeffMap X ℓ a := by
  ext U f
  apply ContinuousMap.ext
  intro z
  exact mul_assoc a b _

lemma coeffMap_zero : coeffMap X ℓ 0 = 0 := by
  ext U f
  apply ContinuousMap.ext
  intro z
  exact zero_mul _

lemma coeffMap_add (a b : ℤ_[ℓ]) :
    coeffMap X ℓ (a+b) = coeffMap X ℓ a + coeffMap X ℓ b := by
  ext U f
  apply ContinuousMap.ext
  intro z
  exact add_mul a b _

noncomputable def integralAction (n : ℕ) (a : ℤ_[ℓ]) :
    X.EllAdicCohomology ℓ n →+ X.EllAdicCohomology ℓ n :=
  Sheaf.H.map ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u+1}).map (coeffMap X ℓ a)) n

lemma action_add (n : ℕ) (a b : ℤ_[ℓ]) (x : X.EllAdicCohomology ℓ n) :
    integralAction X ℓ n (a+b) x = integralAction X ℓ n a x + integralAction X ℓ n b x := by
  let F := sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}
  have e : F.map (coeffMap X ℓ a + coeffMap X ℓ b) = F.map (coeffMap X ℓ a) + F.map (coeffMap X ℓ b) := by
    ext
    rfl
  change Sheaf.H.map (F.map (coeffMap X ℓ (a+b))) n x = _
  rw [coeffMap_add, e]
  exact Sheaf.H.map_add_apply _ _ x

@[instance_reducible] noncomputable def integralModule (n : ℕ) : Module ℤ_[ℓ] (X.EllAdicCohomology ℓ n) where
  smul a x := integralAction X ℓ n a x
  one_smul x := by
    change integralAction X ℓ n 1 x = x
    simp only [integralAction, coeffMap_one]
    exact Sheaf.H.map_id_apply (F := _) (n := n) x
  mul_smul a b x := by
    change integralAction X ℓ n (a*b) x = integralAction X ℓ n a (integralAction X ℓ n b x)
    simp only [integralAction, coeffMap_mul, Functor.map_comp]
    exact Sheaf.H.map_comp_apply _ _ x
  smul_zero a := map_zero _
  smul_add a := map_add _
  add_smul a b x := action_add X ℓ n a b x
  zero_smul x := by
    change integralAction X ℓ n 0 x = 0
    have h := action_add X ℓ n 0 0 x
    rw [zero_add] at h
    exact add_left_cancel (a := integralAction X ℓ n 0 x) (h.symm.trans (add_zero _).symm)

/-- Extension of scalars from integral to rational ℓ-adic coefficients. -/
def RationalCohomology (n : ℕ) : Type (u+1) :=
  letI := integralModule X ℓ n
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] X.EllAdicCohomology ℓ n

noncomputable instance rationalAddCommGroup (n : ℕ) : AddCommGroup (RationalCohomology X ℓ n) := by
  unfold RationalCohomology
  infer_instance

noncomputable instance rationalModule (n : ℕ) : Module ℚ_[ℓ] (RationalCohomology X ℓ n) := by
  unfold RationalCohomology
  infer_instance

end TateCoefficientScalars
