import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two independent images: quantitative positive giant from a seed

Helfgott MO286057(b).  Two independent permutation laws `μ₁, μ₂` on `Fin N`, each with
two-sided relative ordered 1- and 2-tuple error `ε` (`TupleLaw`).  The relative permutation
`π₂⁻¹π₁` sends `v ↦ y` exactly when `π₁ v = π₂ y` (`ind`); the dot product of the short tuple
marginals gives relative error `δ = ε²` (`coin1_le`, `coin2_le`).

Seed `S` = component of `g₀` in `G` (`m = |S|`); blocks = chosen components `c ∈ I` of `H`,
sizes `s_c`, total `W N`.  With `X_c = #{v ∈ S : π₁ v ∈ π₂ B_c}`, `X = Σ X_c`,
`Y = Σ X_c²/s_c`, `U = Σ s_c 1[X_c > 0]`:
* pointwise `X² ≤ U Y` (`sq_le_occ_mul`), hence `(E X)² ≤ E U · E Y` (`moment_cs`);
* `E X ≥ m (1 - (1+δ)(1-W))` (`first_moment`);
* `E Y ≤ (1+δ)(q m/N + m² W/N)` (`second_moment`, `Yt_moment`);
* `W ≥ 0.93`, `m s_c ≥ 40 N`, `ε ≤ 1/16` give `E U ≥ 0.903 N` (`expected_cover`, `num_core`);
* `U` is covered by the component of `π₁ g₀` in `π₁ G ∪ π₂ H` (`Ut_le_giant`).

Main result `two_image_giant`: for arbitrary `N`, `E[giant] ≥ 0.903 N`,
`P(giant > 0.9 N) ≥ 3/100`, and some `(π₁, π₂)` in the support has a component of
more than `0.9 N` vertices in the genuine union.  Components of `H` outside `I`
(e.g. linearly many of size two) are unrestricted.
-/

namespace HelfgottTwoImageSeed

open Finset
open scoped BigOperators

/-! ## Cauchy–Schwarz occupancy -/

theorem sq_le_occ_mul {ι : Type*} (I : Finset ι) (s x : ι → ℝ) (hs : ∀ i ∈ I, 0 < s i)
    (hx : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, x i) ^ 2 ≤
      (∑ i ∈ I, s i * (if 0 < x i then 1 else 0)) * ∑ i ∈ I, x i ^ 2 / s i := by
  have key : ∀ i ∈ I, x i =
      Real.sqrt (s i * (if 0 < x i then 1 else 0)) * (x i / Real.sqrt (s i)) := by
    intro i hi
    have hsi := hs i hi
    by_cases h : 0 < x i
    · simp only [h, if_true, mul_one]
      have : Real.sqrt (s i) ≠ 0 := (Real.sqrt_pos.2 hsi).ne'
      field_simp
    · have : x i = 0 := le_antisymm (not_lt.1 h) (hx i hi)
      simp [this]
  calc (∑ i ∈ I, x i) ^ 2
      = (∑ i ∈ I, Real.sqrt (s i * (if 0 < x i then 1 else 0)) * (x i / Real.sqrt (s i))) ^ 2 := by
        rw [Finset.sum_congr rfl key]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1
        · apply Finset.sum_congr rfl; intro i hi
          rw [Real.sq_sqrt (mul_nonneg (hs i hi).le (by split_ifs <;> norm_num))]
        · apply Finset.sum_congr rfl; intro i hi
          rw [div_pow, Real.sq_sqrt (hs i hi).le]

theorem weighted_cs {Ω : Type*} [Fintype Ω] (p X U Y : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hX : ∀ ω, 0 ≤ X ω) (hU : ∀ ω, 0 ≤ U ω) (hY : ∀ ω, 0 ≤ Y ω)
    (h : ∀ ω, X ω ^ 2 ≤ U ω * Y ω) :
    (∑ ω, p ω * X ω) ^ 2 ≤ (∑ ω, p ω * U ω) * ∑ ω, p ω * Y ω := by
  have hpt : ∀ ω, p ω * X ω ≤ Real.sqrt (p ω * U ω) * Real.sqrt (p ω * Y ω) := by
    intro ω
    rw [← Real.sqrt_mul (mul_nonneg (hp ω) (hU ω))]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    calc (p ω * X ω) ^ 2 = p ω ^ 2 * X ω ^ 2 := by ring
      _ ≤ p ω ^ 2 * (U ω * Y ω) := mul_le_mul_of_nonneg_left (h ω) (sq_nonneg _)
      _ = _ := by ring
  have h1 : ∑ ω, p ω * X ω ≤ ∑ ω, Real.sqrt (p ω * U ω) * Real.sqrt (p ω * Y ω) :=
    Finset.sum_le_sum fun ω _ => hpt ω
  have h0 : 0 ≤ ∑ ω, p ω * X ω := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (hX ω)
  calc (∑ ω, p ω * X ω) ^ 2
      ≤ (∑ ω, Real.sqrt (p ω * U ω) * Real.sqrt (p ω * Y ω)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1
        · exact Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hp ω) (hU ω))
        · exact Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hp ω) (hY ω))

/-! ## Dot products of two nearly uniform marginals -/

theorem dot_le {T : Type*} (A : Finset T) (a b : T → ℝ) (ε : ℝ)
    (ha : ∑ t ∈ A, a t = 1) (hb : ∑ t ∈ A, b t = 1)
    (ha' : ∀ t ∈ A, |a t - 1 / A.card| ≤ ε / A.card)
    (hb' : ∀ t ∈ A, |b t - 1 / A.card| ≤ ε / A.card) :
    ∑ t ∈ A, a t * b t ≤ (1 + ε ^ 2) / A.card := by
  have hne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at ha
  set K : ℝ := ((A.card : ℕ) : ℝ) with hKdef
  have hK : (0 : ℝ) < K := by rw [hKdef]; exact_mod_cast hne.card_pos
  obtain ⟨t0, ht0⟩ := hne
  have hεK : 0 ≤ ε / K := le_trans (abs_nonneg _) (ha' t0 ht0)
  have hexp : ∑ t ∈ A, a t * b t = 1 / K + ∑ t ∈ A, (a t - 1 / K) * (b t - 1 / K) := by
    have e : ∀ t, (a t - 1 / K) * (b t - 1 / K) = a t * b t - a t / K - b t / K + 1 / K ^ 2 :=
      fun t => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ha, hb,
      Finset.sum_const, nsmul_eq_mul, ← hKdef]
    field_simp
    ring
  have hterm : ∀ t ∈ A, (a t - 1 / K) * (b t - 1 / K) ≤ (ε / K) * (ε / K) := by
    intro t ht
    calc (a t - 1 / K) * (b t - 1 / K) ≤ |(a t - 1 / K) * (b t - 1 / K)| := le_abs_self _
      _ = |a t - 1 / K| * |b t - 1 / K| := abs_mul _ _
      _ ≤ (ε / K) * (ε / K) := mul_le_mul (ha' t ht) (hb' t ht) (abs_nonneg _) hεK
  rw [hexp]
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, ← hKdef] at this
  have e2 : K * (ε / K * (ε / K)) = ε ^ 2 / K := by field_simp
  rw [e2] at this
  have e3 : (1 + ε ^ 2) / K = 1 / K + ε ^ 2 / K := by ring
  linarith

/-! ## Permutation laws with relative ordered 1,2-tuple error -/

abbrev Pm (N : ℕ) := Equiv.Perm (Fin N)

variable {N : ℕ}

/-- `P(π x = z)`. -/
def marg1 (μ : Pm N → ℝ) (x z : Fin N) : ℝ := ∑ π, μ π * (if π x = z then 1 else 0)

/-- `P(π x₁ = z₁, π x₂ = z₂)`. -/
def marg2 (μ : Pm N → ℝ) (x₁ x₂ z₁ z₂ : Fin N) : ℝ :=
  ∑ π, μ π * (if π x₁ = z₁ ∧ π x₂ = z₂ then 1 else 0)

/-- A probability law on permutations whose ordered 1- and 2-tuple marginals are within
relative error `ε` of uniform (two-sided). -/
structure TupleLaw (μ : Pm N → ℝ) (ε : ℝ) : Prop where
  nonneg : ∀ π, 0 ≤ μ π
  total : ∑ π, μ π = 1
  one : ∀ x z, |marg1 μ x z - 1 / (N : ℝ)| ≤ ε / N
  two : ∀ x₁ x₂ z₁ z₂, x₁ ≠ x₂ → z₁ ≠ z₂ →
    |marg2 μ x₁ x₂ z₁ z₂ - 1 / ((N : ℝ) * ((N : ℝ) - 1))| ≤ ε / ((N : ℝ) * ((N : ℝ) - 1))

theorem marg1_total (μ : Pm N → ℝ) (hμ : ∑ π, μ π = 1) (x : Fin N) :
    ∑ z, marg1 μ x z = 1 := by
  unfold marg1
  rw [Finset.sum_comm]
  simp [hμ]

theorem pair_cond (π : Pm N) (x₁ x₂ : Fin N) (t : Fin N × Fin N) :
    (π x₁ = t.1 ∧ π x₂ = t.2) ↔ (π x₁, π x₂) = t := by
  constructor
  · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]
  · rintro rfl; simp

theorem marg2_total (μ : Pm N → ℝ) (hμ : ∑ π, μ π = 1) (x₁ x₂ : Fin N) (hx : x₁ ≠ x₂) :
    ∑ t ∈ (Finset.univ : Finset (Fin N)).offDiag, marg2 μ x₁ x₂ t.1 t.2 = 1 := by
  unfold marg2
  rw [Finset.sum_comm]
  simp_rw [pair_cond, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, hx, not_false_eq_true, if_true, mul_one, hμ]

theorem card_univ_fin : ((Finset.univ : Finset (Fin N)).card : ℝ) = N := by simp

theorem card_offDiag_fin : (((Finset.univ : Finset (Fin N)).offDiag.card : ℕ) : ℝ) =
    (N : ℝ) * ((N : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · rw [Nat.cast_sub (Nat.le_mul_of_pos_left N h)]; push_cast; ring

/-! ## The product law of two independent images -/

/-- Expectation under `μ₁ ⊗ μ₂`. -/
def E (μ₁ μ₂ : Pm N → ℝ) (f : Pm N × Pm N → ℝ) : ℝ := ∑ ω, μ₁ ω.1 * μ₂ ω.2 * f ω

section E
variable (μ₁ μ₂ : Pm N → ℝ)

theorem E_add (f g) : E μ₁ μ₂ (fun ω => f ω + g ω) = E μ₁ μ₂ f + E μ₁ μ₂ g := by
  simp [E, mul_add, Finset.sum_add_distrib]

theorem E_sum {ι : Type*} (A : Finset ι) (F : ι → Pm N × Pm N → ℝ) :
    E μ₁ μ₂ (fun ω => ∑ i ∈ A, F i ω) = ∑ i ∈ A, E μ₁ μ₂ (F i) := by
  simp only [E, Finset.mul_sum]; rw [Finset.sum_comm]

theorem E_smul (c : ℝ) (f) : E μ₁ μ₂ (fun ω => c * f ω) = c * E μ₁ μ₂ f := by
  simp only [E, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_mono (h₁ : ∀ π, 0 ≤ μ₁ π) (h₂ : ∀ π, 0 ≤ μ₂ π) (f g) (hfg : ∀ ω, f ω ≤ g ω) :
    E μ₁ μ₂ f ≤ E μ₁ μ₂ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (mul_nonneg (h₁ _) (h₂ _))

theorem E_congr (f g) (hfg : ∀ ω, f ω = g ω) : E μ₁ μ₂ f = E μ₁ μ₂ g := by
  simp [E, hfg]

theorem E_prod (f g : Pm N → ℝ) :
    E μ₁ μ₂ (fun ω => f ω.1 * g ω.2) = (∑ π, μ₁ π * f π) * ∑ π, μ₂ π * g π := by
  rw [E, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem E_const (h₁ : ∑ π, μ₁ π = 1) (h₂ : ∑ π, μ₂ π = 1) (c : ℝ) :
    E μ₁ μ₂ (fun _ => c) = c := by
  have := E_prod μ₁ μ₂ (fun _ => c) (fun _ => 1)
  simp only [mul_one] at this
  rw [this, ← Finset.sum_mul, h₁, h₂]; ring

end E

/-- The coincidence `π₁ v = π₂ y`, i.e. `(π₂⁻¹ π₁) v = y`. -/
def ind (ω : Pm N × Pm N) (v y : Fin N) : ℝ := if ω.1 v = ω.2 y then 1 else 0

theorem coin1_eq (μ₁ μ₂ : Pm N → ℝ) (v y : Fin N) :
    E μ₁ μ₂ (fun ω => ind ω v y) = ∑ z, marg1 μ₁ v z * marg1 μ₂ y z := by
  have hpt : ∀ ω : Pm N × Pm N, ind ω v y =
      ∑ z, (if ω.1 v = z then (1:ℝ) else 0) * (if ω.2 y = z then 1 else 0) := by
    intro ω; simp [ind]
  rw [E_congr _ _ _ _ hpt, E_sum]
  exact Finset.sum_congr rfl fun z _ =>
    E_prod μ₁ μ₂ (fun π => if π v = z then 1 else 0) (fun π => if π y = z then 1 else 0)

theorem coin1_le {ε : ℝ} {μ₁ μ₂ : Pm N → ℝ} (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε)
    (v y : Fin N) : E μ₁ μ₂ (fun ω => ind ω v y) ≤ (1 + ε ^ 2) / N := by
  rw [coin1_eq]
  have := dot_le (Finset.univ : Finset (Fin N)) (marg1 μ₁ v) (marg1 μ₂ y) ε
    (marg1_total μ₁ h₁.total v) (marg1_total μ₂ h₂.total y)
    (fun z _ => by rw [card_univ_fin]; exact h₁.one v z)
    (fun z _ => by rw [card_univ_fin]; exact h₂.one y z)
  rwa [card_univ_fin] at this

theorem coin2_eq (μ₁ μ₂ : Pm N → ℝ) (v w y₁ y₂ : Fin N) (hvw : v ≠ w) :
    E μ₁ μ₂ (fun ω => ind ω v y₁ * ind ω w y₂) =
      ∑ t ∈ (Finset.univ : Finset (Fin N)).offDiag, marg2 μ₁ v w t.1 t.2 * marg2 μ₂ y₁ y₂ t.1 t.2 := by
  have hpt : ∀ ω : Pm N × Pm N, ind ω v y₁ * ind ω w y₂ =
      ∑ t ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (if ω.1 v = t.1 ∧ ω.1 w = t.2 then (1:ℝ) else 0) *
          (if ω.2 y₁ = t.1 ∧ ω.2 y₂ = t.2 then 1 else 0) := by
    intro ω
    simp_rw [pair_cond, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    have hm : (ω.1 v, ω.1 w) ∈ (Finset.univ : Finset (Fin N)).offDiag := by
      simp [hvw]
    rw [if_pos hm]
    simp only [ind, Prod.ext_iff]
    by_cases a : ω.1 v = ω.2 y₁ <;> by_cases b : ω.1 w = ω.2 y₂ <;> simp [a, b, eq_comm]
  rw [E_congr _ _ _ _ hpt, E_sum]
  exact Finset.sum_congr rfl fun t _ =>
    E_prod μ₁ μ₂ (fun π => if π v = t.1 ∧ π w = t.2 then 1 else 0)
      (fun π => if π y₁ = t.1 ∧ π y₂ = t.2 then 1 else 0)

theorem coin2_le {ε : ℝ} {μ₁ μ₂ : Pm N → ℝ} (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε)
    (v w y₁ y₂ : Fin N) (hvw : v ≠ w) (hy : y₁ ≠ y₂) :
    E μ₁ μ₂ (fun ω => ind ω v y₁ * ind ω w y₂) ≤ (1 + ε ^ 2) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [coin2_eq _ _ _ _ _ _ hvw]
  have := dot_le (Finset.univ : Finset (Fin N)).offDiag (fun t => marg2 μ₁ v w t.1 t.2)
    (fun t => marg2 μ₂ y₁ y₂ t.1 t.2) ε
    (marg2_total μ₁ h₁.total v w hvw) (marg2_total μ₂ h₂.total y₁ y₂ hy)
    (fun t ht => by
      rw [card_offDiag_fin]; exact h₁.two v w t.1 t.2 hvw (Finset.mem_offDiag.1 ht).2.2)
    (fun t ht => by
      rw [card_offDiag_fin]; exact h₂.two y₁ y₂ t.1 t.2 hy (Finset.mem_offDiag.1 ht).2.2)
  rwa [card_offDiag_fin] at this

/-! ## Moments of the seed occupancy -/

/-- `X_B = #{v ∈ S : (π₂⁻¹π₁) v ∈ B}`. -/
def Xb (S B : Finset (Fin N)) (ω : Pm N × Pm N) : ℝ := ∑ v ∈ S, ∑ y ∈ B, ind ω v y

theorem ind_nonneg (ω : Pm N × Pm N) (v y : Fin N) : 0 ≤ ind ω v y := by
  unfold ind; split_ifs <;> norm_num

theorem Xb_nonneg (S B : Finset (Fin N)) (ω : Pm N × Pm N) : 0 ≤ Xb S B ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonneg _ _ _

theorem sum_ind_univ (ω : Pm N × Pm N) (v : Fin N) : ∑ y, ind ω v y = 1 := by
  have : ∀ y, ind ω v y = if ω.2.symm (ω.1 v) = y then 1 else 0 := by
    intro y; unfold ind
    congr 1
    apply propext
    rw [Equiv.symm_apply_eq, eq_comm]
  simp_rw [this, Finset.sum_ite_eq]; simp

theorem sum_ite_eq_aux {α : Type*} [DecidableEq α] (B : Finset α) (x : α) (hx : x ∈ B) (a b : ℝ) :
    ∑ y ∈ B, (if x = y then a else b) = a + ((B.card : ℝ) - 1) * b := by
  have : ∀ y, (if x = y then a else b) = b + (if x = y then a - b else 0) := by
    intro y; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx, Finset.sum_const,
    nsmul_eq_mul]
  ring

variable {ε : ℝ} {μ₁ μ₂ : Pm N → ℝ}

theorem first_moment (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (S : Finset (Fin N))
    {ι : Type*} (I : Finset ι) (B : ι → Finset (Fin N)) (hdisj : (I : Set ι).PairwiseDisjoint B) :
    (S.card : ℝ) * (1 - (1 + ε ^ 2) * ((N : ℝ) - ∑ i ∈ I, ((B i).card : ℝ)) / N) ≤
      E μ₁ μ₂ (fun ω => ∑ i ∈ I, Xb S (B i) ω) := by
  classical
  set BU := I.biUnion B
  have hpt : ∀ ω, ∑ i ∈ I, Xb S (B i) ω = ∑ v ∈ S, ∑ y ∈ BU, ind ω v y := by
    intro ω; unfold Xb; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => (Finset.sum_biUnion hdisj).symm
  rw [E_congr _ _ _ _ hpt, E_sum]
  have hT : (BU.card : ℝ) = ∑ i ∈ I, ((B i).card : ℝ) := by
    rw [Finset.card_biUnion hdisj]; push_cast; rfl
  rw [← hT]
  have hv : ∀ v ∈ S, 1 - (1 + ε ^ 2) * ((N : ℝ) - BU.card) / N ≤
      E μ₁ μ₂ (fun ω => ∑ y ∈ BU, ind ω v y) := by
    intro v _
    rw [E_sum]
    have htot : ∑ y ∈ BU, E μ₁ μ₂ (fun ω => ind ω v y) +
        ∑ y ∈ BUᶜ, E μ₁ μ₂ (fun ω => ind ω v y) = 1 := by
      rw [Finset.sum_add_sum_compl, ← E_sum, E_congr _ _ _ (fun _ => 1) (fun ω => sum_ind_univ ω v),
        E_const _ _ h₁.total h₂.total]
    have hc : ∑ y ∈ BUᶜ, E μ₁ μ₂ (fun ω => ind ω v y) ≤ (BUᶜ.card : ℝ) * ((1 + ε ^ 2) / N) := by
      have := Finset.sum_le_sum fun y (_ : y ∈ BUᶜ) => coin1_le h₁ h₂ v y
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hcard : (BUᶜ.card : ℝ) = (N : ℝ) - BU.card := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by
        simpa using Finset.card_le_univ BU)]
    rw [hcard] at hc
    have : (1 + ε ^ 2) * ((N : ℝ) - BU.card) / N = ((N : ℝ) - BU.card) * ((1 + ε ^ 2) / N) := by
      ring
    linarith
  calc (S.card : ℝ) * (1 - (1 + ε ^ 2) * ((N : ℝ) - BU.card) / N)
      = ∑ _v ∈ S, (1 - (1 + ε ^ 2) * ((N : ℝ) - BU.card) / N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hv

theorem E_zero (f : Pm N × Pm N → ℝ) (hf : ∀ ω, f ω = 0) : E μ₁ μ₂ f = 0 := by
  simp [E, hf]

theorem term_le (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (v w y₁ y₂ : Fin N) :
    E μ₁ μ₂ (fun ω => ind ω v y₁ * ind ω w y₂) ≤
      if v = w then (if y₁ = y₂ then (1 + ε ^ 2) / N else 0)
      else (if y₁ = y₂ then 0 else (1 + ε ^ 2) / ((N : ℝ) * ((N : ℝ) - 1))) := by
  by_cases hvw : v = w <;> by_cases hy : y₁ = y₂
  · subst hvw; subst hy; simp only [if_true]
    have : ∀ ω : Pm N × Pm N, ind ω v y₁ * ind ω v y₁ = ind ω v y₁ := by
      intro ω; unfold ind; split_ifs <;> norm_num
    rw [E_congr _ _ _ _ this]; exact coin1_le h₁ h₂ v y₁
  · subst hvw; simp only [if_true, hy, if_false]
    refine le_of_eq (E_zero _ fun ω => ?_)
    unfold ind; split_ifs with a b <;> try simp
    exact hy (ω.2.injective (a.symm.trans b))
  · subst hy; simp only [hvw, if_false, if_true]
    refine le_of_eq (E_zero _ fun ω => ?_)
    unfold ind; split_ifs with a b <;> try simp
    exact hvw (ω.1.injective (a.trans b.symm))
  · simp only [hvw, hy, if_false]; exact coin2_le h₁ h₂ v w y₁ y₂ hvw hy

theorem Xb_sq (S B : Finset (Fin N)) (ω : Pm N × Pm N) :
    Xb S B ω ^ 2 = ∑ v ∈ S, ∑ w ∈ S, ∑ y₁ ∈ B, ∑ y₂ ∈ B, ind ω v y₁ * ind ω w y₂ := by
  unfold Xb; rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_mul_sum _ _ _ _

theorem frac_le (s n : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hnn : 0 ≤ n * (n - 1)) :
    s * (s - 1) / (n * (n - 1)) ≤ s ^ 2 / n ^ 2 := by
  rcases hnn.eq_or_lt with h | h
  · rw [← h, div_zero]; positivity
  · have hn : 0 < n := by nlinarith
    rw [div_le_div_iff₀ h (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hs0 hn.le) (sub_nonneg.2 hs)]

theorem second_moment (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (S B : Finset (Fin N)) :
    E μ₁ μ₂ (fun ω => Xb S B ω ^ 2) ≤
      (1 + ε ^ 2) * ((S.card : ℝ) * B.card / N + (S.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  set c := (1 + ε ^ 2) / (N : ℝ)
  set c' := (1 + ε ^ 2) / ((N : ℝ) * ((N : ℝ) - 1))
  rw [E_congr _ _ _ _ (Xb_sq S B)]
  simp only [E_sum]
  have step : ∑ v ∈ S, ∑ w ∈ S, ∑ y₁ ∈ B, ∑ y₂ ∈ B,
      E μ₁ μ₂ (fun ω => ind ω v y₁ * ind ω w y₂) ≤
      ∑ v ∈ S, ∑ w ∈ S, ∑ y₁ ∈ B, ∑ y₂ ∈ B,
      (if v = w then (if y₁ = y₂ then c else 0) else (if y₁ = y₂ then 0 else c')) :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun y₁ _ =>
      Finset.sum_le_sum fun y₂ _ => term_le h₁ h₂ v w y₁ y₂
  have inner : ∀ v w : Fin N, ∑ y₁ ∈ B, ∑ y₂ ∈ B,
      (if v = w then (if y₁ = y₂ then c else 0) else (if y₁ = y₂ then 0 else c')) =
      if v = w then (B.card : ℝ) * c else (B.card : ℝ) * (((B.card : ℝ) - 1) * c') := by
    intro v w
    by_cases hvw : v = w
    · simp only [hvw, if_true]
      rw [Finset.sum_congr rfl fun y₁ hy₁ => sum_ite_eq_aux B y₁ hy₁ c 0, Finset.sum_const,
        nsmul_eq_mul]; ring
    · simp only [hvw, if_false]
      rw [Finset.sum_congr rfl fun y₁ hy₁ => sum_ite_eq_aux B y₁ hy₁ 0 c', Finset.sum_const,
        nsmul_eq_mul]; ring
  simp_rw [inner] at step
  have outer : ∀ v ∈ S, ∑ w ∈ S, (if v = w then (B.card : ℝ) * c
      else (B.card : ℝ) * (((B.card : ℝ) - 1) * c')) =
      (B.card : ℝ) * c + ((S.card : ℝ) - 1) * ((B.card : ℝ) * (((B.card : ℝ) - 1) * c')) :=
    fun v hv => sum_ite_eq_aux S v hv _ _
  rw [Finset.sum_congr rfl outer, Finset.sum_const, nsmul_eq_mul] at step
  refine le_trans step ?_
  -- arithmetic
  set m : ℝ := ((S.card : ℕ) : ℝ)
  set s : ℝ := ((B.card : ℕ) : ℝ)
  have hm0 : 0 ≤ m := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hmm : 0 ≤ m * (m - 1) := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · simp [m, h]
    · have : (1 : ℝ) ≤ m := by simp only [m]; exact_mod_cast h
      nlinarith
  have hss : 0 ≤ s * (s - 1) := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · simp [s, h]
    · have : (1 : ℝ) ≤ s := by simp only [s]; exact_mod_cast h
      nlinarith
  have hNN : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  have hsN : s ≤ N := by
    simp only [s]; exact_mod_cast (by simpa using Finset.card_le_univ B)
  have hδ : 0 ≤ 1 + ε ^ 2 := by positivity
  have hfr := frac_le s N hs0 hsN hNN
  have hmm2 : m * (m - 1) ≤ m ^ 2 := by nlinarith
  have hF0 : 0 ≤ s * (s - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := div_nonneg hss hNN
  have key : m * (m - 1) * ((1 + ε ^ 2) * (s * (s - 1) / ((N : ℝ) * ((N : ℝ) - 1)))) ≤
      m ^ 2 * ((1 + ε ^ 2) * (s ^ 2 / (N : ℝ) ^ 2)) :=
    mul_le_mul hmm2 (mul_le_mul_of_nonneg_left hfr hδ) (mul_nonneg hδ hF0) (sq_nonneg _)
  have e1 : m * (s * c + (m - 1) * (s * ((s - 1) * c'))) =
      (1 + ε ^ 2) * (m * s / N) +
        m * (m - 1) * ((1 + ε ^ 2) * (s * (s - 1) / ((N : ℝ) * ((N : ℝ) - 1)))) := by
    simp only [c, c']; ring
  have e2 : (1 + ε ^ 2) * (m * s / N + m ^ 2 * s ^ 2 / (N : ℝ) ^ 2) =
      (1 + ε ^ 2) * (m * s / N) + m ^ 2 * ((1 + ε ^ 2) * (s ^ 2 / (N : ℝ) ^ 2)) := by ring
  rw [e1, e2]; linarith

/-! ## Assembly: expected occupied mass -/

theorem num_core (d W : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1/256) (hW0 : 93/100 ≤ W) (hW1 : W ≤ 1) :
    (903/1000) * (1 + d) * (41/40 * W) ≤ (1 - (1 + d) * (1 - W)) ^ 2 := by
  nlinarith [mul_nonneg hd0 (sub_nonneg.2 hW0), mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hW0),
    mul_nonneg (sub_nonneg.2 hW1) (sub_nonneg.2 hW0), mul_nonneg hd0 (sub_nonneg.2 hW1),
    mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hW1), mul_nonneg (mul_nonneg hd0 hd0) (sub_nonneg.2 hW0)]

section Assembly
variable (S : Finset (Fin N)) {ι : Type*} (I : Finset ι) (B : ι → Finset (Fin N))

/-- `X = Σ X_i`. -/
def Xt (ω : Pm N × Pm N) : ℝ := ∑ i ∈ I, Xb S (B i) ω
/-- `Y = Σ X_i² / s_i`. -/
noncomputable def Yt (ω : Pm N × Pm N) : ℝ := ∑ i ∈ I, Xb S (B i) ω ^ 2 / (B i).card
/-- `U = Σ s_i 1[X_i > 0]`. -/
noncomputable def Ut (ω : Pm N × Pm N) : ℝ := ∑ i ∈ I, ((B i).card : ℝ) * (if 0 < Xb S (B i) ω then 1 else 0)

theorem Ut_nonneg (ω) : 0 ≤ Ut S I B ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)

theorem Yt_moment (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (hpos : ∀ i ∈ I, 0 < (B i).card) :
    E μ₁ μ₂ (Yt S I B) ≤ (1 + ε ^ 2) * ((I.card : ℝ) * S.card / N +
      (S.card : ℝ) ^ 2 * (∑ i ∈ I, ((B i).card : ℝ)) / (N : ℝ) ^ 2) := by
  unfold Yt
  rw [E_sum]
  have hi : ∀ i ∈ I, E μ₁ μ₂ (fun ω => Xb S (B i) ω ^ 2 / (B i).card) ≤
      (1 + ε ^ 2) * ((S.card : ℝ) / N + (S.card : ℝ) ^ 2 * (B i).card / (N : ℝ) ^ 2) := by
    intro i hiI
    have hs : (0 : ℝ) < (B i).card := by exact_mod_cast hpos i hiI
    rw [E_congr _ _ _ (fun ω => ((B i).card : ℝ)⁻¹ * Xb S (B i) ω ^ 2)
      (fun ω => by rw [div_eq_inv_mul]), E_smul]
    have := second_moment h₁ h₂ S (B i)
    calc ((B i).card : ℝ)⁻¹ * E μ₁ μ₂ (fun ω => Xb S (B i) ω ^ 2)
        ≤ ((B i).card : ℝ)⁻¹ * ((1 + ε ^ 2) * ((S.card : ℝ) * (B i).card / N +
            (S.card : ℝ) ^ 2 * ((B i).card : ℝ) ^ 2 / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  refine le_trans (Finset.sum_le_sum hi) (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

theorem moment_cs (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (hpos : ∀ i ∈ I, 0 < (B i).card) :
    E μ₁ μ₂ (Xt S I B) ^ 2 ≤ E μ₁ μ₂ (Ut S I B) * E μ₁ μ₂ (Yt S I B) := by
  have hpt : ∀ ω, Xt S I B ω ^ 2 ≤ Ut S I B ω * Yt S I B ω := fun ω =>
    sq_le_occ_mul I (fun i => ((B i).card : ℝ)) (fun i => Xb S (B i) ω)
      (fun i hi => by exact_mod_cast hpos i hi) (fun i _ => Xb_nonneg _ _ _)
  have h := weighted_cs (fun ω => μ₁ ω.1 * μ₂ ω.2) (Xt S I B) (Ut S I B) (Yt S I B)
      (fun ω => mul_nonneg (h₁.nonneg _) (h₂.nonneg _))
      (fun ω => Finset.sum_nonneg fun _ _ => Xb_nonneg _ _ _) (Ut_nonneg S I B)
      (fun ω => Finset.sum_nonneg fun _ _ => by positivity) hpt
  simpa only [E] using h

theorem expected_cover (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16)
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hpos : ∀ i ∈ I, 0 < (B i).card)
    (hW : 93 * N ≤ 100 * ∑ i ∈ I, (B i).card)
    (hsz : ∀ i ∈ I, 40 * N ≤ S.card * (B i).card) :
    (903 / 1000 : ℝ) * N ≤ E μ₁ μ₂ (Ut S I B) := by
  classical
  have hUv0 : 0 ≤ E μ₁ μ₂ (Ut S I B) := by
    have := E_mono μ₁ μ₂ h₁.nonneg h₂.nonneg (fun _ => 0) (Ut S I B) (Ut_nonneg S I B)
    rwa [E_const _ _ h₁.total h₂.total] at this
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN, hUv0]
  set n : ℝ := (N : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hN
  set m : ℝ := ((S.card : ℕ) : ℝ)
  set T : ℝ := ∑ i ∈ I, ((B i).card : ℝ) with hT_def
  set q : ℝ := ((I.card : ℕ) : ℝ)
  set d : ℝ := ε ^ 2
  have hd0 : 0 ≤ d := sq_nonneg ε
  have hd : d ≤ 1 / 256 := by simp only [d]; nlinarith
  have hTn : T ≤ n := by
    have h1 := Finset.card_le_univ (I.biUnion B)
    rw [Finset.card_biUnion hdisj, Fintype.card_fin] at h1
    simp only [T, n]; exact_mod_cast h1
  have hW' : 93 / 100 * n ≤ T := by
    have : ((93 * N : ℕ) : ℝ) ≤ ((100 * ∑ i ∈ I, (B i).card : ℕ) : ℝ) := by exact_mod_cast hW
    push_cast at this; simp only [T, n]; linarith
  have h40 : 40 * n * q ≤ m * T := by
    have := Finset.sum_le_sum fun i hi => (show ((40 * N : ℕ) : ℝ) ≤ ((S.card * (B i).card : ℕ) : ℝ)
      by exact_mod_cast hsz i hi)
    push_cast at this
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
    simp only [q, m, T, n]; linarith
  have hTpos : 0 < T := by nlinarith
  have hm : 0 < m := by
    have hIne : I.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [T, h] at hTpos
    obtain ⟨i, hi⟩ := hIne
    have := hsz i hi
    have : 0 < S.card * (B i).card := lt_of_lt_of_le (by omega) this
    simp only [m]; exact_mod_cast Nat.pos_of_mul_pos_right this
  -- the three moment facts
  set W : ℝ := T / n with hW_def
  have hTW : T = W * n := by simp only [W]; field_simp
  set a : ℝ := 1 - (1 + d) * (1 - W)
  have hW0 : 93 / 100 ≤ W := by rw [le_div_iff₀ hn]; linarith
  have hW1 : W ≤ 1 := by rw [div_le_one hn]; exact hTn
  have ha0 : 0 ≤ a := by
    have : (1 + d) * (1 - W) ≤ (257 / 256) * (7 / 100) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    simp only [a]; linarith
  have hA : m * a ≤ E μ₁ μ₂ (Xt S I B) := by
    have := first_moment h₁ h₂ S I B hdisj
    have e : 1 - (1 + ε ^ 2) * ((N : ℝ) - ∑ i ∈ I, ((B i).card : ℝ)) / N = a := by
      simp only [a, d, W]; rw [← hT_def, ← hn_def]; field_simp
    rw [e] at this; exact this
  have hBv := Yt_moment S I B h₁ h₂ hpos
  rw [← hT_def, ← hn_def] at hBv
  have hcs := moment_cs S I B h₁ h₂ hpos
  set A := E μ₁ μ₂ (Xt S I B)
  set Uv := E μ₁ μ₂ (Ut S I B)
  set Bv := E μ₁ μ₂ (Yt S I B)
  have hBv2 : Bv ≤ (1 + d) * (q * m / n + m ^ 2 * T / n ^ 2) := hBv
  have ha_def : a = 1 - (1 + d) * (1 - W) := rfl
  clear_value A Uv Bv a W d q T m n
  have hq : q ≤ m * W / 40 := by
    rw [hTW] at h40
    have : 40 * q * n ≤ m * W * n := by linarith
    have := le_of_mul_le_mul_right this hn
    linarith
  have hBv' : Bv ≤ (1 + d) * (41 / 40) * m ^ 2 * W / n := by
    refine le_trans hBv2 ?_
    rw [hTW]
    have e : (1 + d) * (q * m / n + m ^ 2 * (W * n) / n ^ 2) = (1 + d) * (q * m + m ^ 2 * W) / n := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hn]
    have : q * m ≤ m * W / 40 * m := mul_le_mul_of_nonneg_right hq hm.le
    nlinarith
  have hsq : (m * a) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hm.le ha0) hA 2
  have hchain : (m * a) ^ 2 ≤ Uv * ((1 + d) * (41 / 40) * m ^ 2 * W / n) :=
    le_trans hsq (le_trans hcs (mul_le_mul_of_nonneg_left hBv' hUv0))
  have hK : 0 < (1 + d) * (41 / 40 * W) := by positivity
  have hnum := num_core d W hd0 hd hW0 hW1
  rw [← ha_def] at hnum
  -- n a² ≤ Uv K
  have h2 : n * a ^ 2 ≤ Uv * ((1 + d) * (41 / 40 * W)) := by
    have e : Uv * ((1 + d) * (41 / 40) * m ^ 2 * W / n) = m ^ 2 * (Uv * ((1 + d) * (41 / 40 * W)) / n) := by
      field_simp
    rw [e, show (m * a) ^ 2 = m ^ 2 * a ^ 2 by ring] at hchain
    have := le_of_mul_le_mul_left hchain (by positivity)
    rw [le_div_iff₀ hn] at this; linarith
  have h3 : (903 / 1000 * n) * ((1 + d) * (41 / 40 * W)) ≤ Uv * ((1 + d) * (41 / 40 * W)) := by
    have : n * ((903 / 1000) * (1 + d) * (41 / 40 * W)) ≤ n * a ^ 2 :=
      mul_le_mul_of_nonneg_left hnum hn.le
    nlinarith
  exact le_of_mul_le_mul_right h3 hK

end Assembly

/-! ## Genuine graph unions -/

section Graph
open Classical

variable (G H : SimpleGraph (Fin N)) (g₀ : Fin N)

/-- The seed: the vertex set of the component of `g₀` in `G`. -/
noncomputable def seed : Finset (Fin N) := Finset.univ.filter (G.Reachable g₀)

/-- The block of an `H`-component. -/
noncomputable def blk (c : H.ConnectedComponent) : Finset (Fin N) :=
  Finset.univ.filter (fun y => H.connectedComponentMk y = c)

/-- The union of the two images `π₁ G ∪ π₂ H`. -/
def union2 (π₁ π₂ : Pm N) : SimpleGraph (Fin N) :=
  G.map π₁.toEmbedding ⊔ H.map π₂.toEmbedding

/-- Vertex count of the component of `π₁ g₀` in the union. -/
noncomputable def giant (π₁ π₂ : Pm N) : ℕ :=
  (Finset.univ.filter ((union2 G H π₁ π₂).Reachable (π₁ g₀))).card

theorem blk_disj (I : Finset H.ConnectedComponent) : (I : Set _).PairwiseDisjoint (blk H) := by
  intro c _ c' _ hne
  exact Finset.disjoint_filter.2 fun y _ h1 h2 => hne (h1.symm.trans h2)

theorem blk_pos (c : H.ConnectedComponent) : 0 < (blk H c).card := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ y => exact Finset.card_pos.2 ⟨y, by simp [blk]⟩

theorem hit_reach (π₁ π₂ : Pm N) (c : H.ConnectedComponent)
    (hX : 0 < Xb (seed G g₀) (blk H c) (π₁, π₂)) (y : Fin N) (hy : y ∈ blk H c) :
    (union2 G H π₁ π₂).Reachable (π₁ g₀) (π₂ y) := by
  have hne : Xb (seed G g₀) (blk H c) (π₁, π₂) ≠ 0 := hX.ne'
  obtain ⟨v, hv, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y', hy', hy''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
  have hcoin : π₁ v = π₂ y' := by
    by_contra h; exact hy'' (by simp [ind, h])
  have hGv : G.Reachable g₀ v := by simpa [seed] using hv
  have hHy : H.Reachable y' y := by
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    exact SimpleGraph.ConnectedComponent.eq.1 (hy'.trans hy.symm)
  have r1 : (G.map π₁.toEmbedding).Reachable (π₁ g₀) (π₁ v) :=
    hGv.map (SimpleGraph.Embedding.map π₁.toEmbedding G).toHom
  have r2 : (H.map π₂.toEmbedding).Reachable (π₂ y') (π₂ y) :=
    hHy.map (SimpleGraph.Embedding.map π₂.toEmbedding H).toHom
  have r1' := r1.mono (le_sup_left : G.map π₁.toEmbedding ≤ union2 G H π₁ π₂)
  have r2' := r2.mono (le_sup_right : H.map π₂.toEmbedding ≤ union2 G H π₁ π₂)
  rw [hcoin] at r1'
  exact r1'.trans r2'

/-- `U` is covered by one component of the genuine union. -/
theorem Ut_le_giant (I : Finset H.ConnectedComponent) (π₁ π₂ : Pm N) :
    Ut (seed G g₀) I (blk H) (π₁, π₂) ≤ giant G H g₀ π₁ π₂ := by
  set J := I.filter (fun c => 0 < Xb (seed G g₀) (blk H c) (π₁, π₂))
  have e1 : Ut (seed G g₀) I (blk H) (π₁, π₂) = ((J.biUnion (blk H)).card : ℝ) := by
    rw [Finset.card_biUnion ((blk_disj H I).subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    simp only [Ut, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    push_cast; rfl
  rw [e1]
  have hsub : J.biUnion (blk H) ⊆
      Finset.univ.filter (fun y => (union2 G H π₁ π₂).Reachable (π₁ g₀) (π₂ y)) := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.1 hy
    simp only [J, Finset.mem_filter] at hc
    simpa using hit_reach G H g₀ π₁ π₂ c hc.2 y hyc
  have hcard : (Finset.univ.filter (fun y => (union2 G H π₁ π₂).Reachable (π₁ g₀) (π₂ y))).card =
      giant G H g₀ π₁ π₂ := by
    unfold giant
    refine Finset.card_nbij' π₂ π₂.symm ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all
  exact_mod_cast (Finset.card_le_card hsub).trans hcard.le

variable {G H g₀}

/-- **Two independent images have a giant component.**  Two independent permutation laws
with relative ordered 1,2-tuple error `ε ≤ 1/16`; seed = component of `g₀` in `G`, of size `m`;
chosen components of `H` of total size `≥ 0.93 N`, each with `m s_i ≥ 40 N`.  Then the
expected size of the component of `π₁ g₀` in `π₁ G ∪ π₂ H` is at least `0.903 N`, it exceeds
`0.9 N` with probability at least `3/100`, and in particular for some pair in the support. -/
theorem two_image_giant (h₁ : TupleLaw μ₁ ε) (h₂ : TupleLaw μ₂ ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16)
    (I : Finset H.ConnectedComponent)
    (hW : 93 * N ≤ 100 * ∑ c ∈ I, (blk H c).card)
    (hsz : ∀ c ∈ I, 40 * N ≤ (seed G g₀).card * (blk H c).card) :
    (903 / 1000 : ℝ) * N ≤ E μ₁ μ₂ (fun ω => (giant G H g₀ ω.1 ω.2 : ℝ)) ∧
    (3 / 100 : ℝ) ≤ E μ₁ μ₂ (fun ω => if (9 / 10 : ℝ) * N < giant G H g₀ ω.1 ω.2 then 1 else 0) ∧
    ∃ π₁ π₂, 0 < μ₁ π₁ ∧ 0 < μ₂ π₂ ∧ (9 / 10 : ℝ) * N < giant G H g₀ π₁ π₂ := by
  have hU := expected_cover (seed G g₀) I (blk H) h₁ h₂ hε0 hε (blk_disj H I)
    (fun c _ => blk_pos H c) hW hsz
  have hEg : (903 / 1000 : ℝ) * N ≤ E μ₁ μ₂ (fun ω => (giant G H g₀ ω.1 ω.2 : ℝ)) :=
    hU.trans (E_mono μ₁ μ₂ h₁.nonneg h₂.nonneg _ _ fun ω => Ut_le_giant G H g₀ I ω.1 ω.2)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos g₀
  set P := E μ₁ μ₂ (fun ω => if (9 / 10 : ℝ) * N < giant G H g₀ ω.1 ω.2 then 1 else 0)
  have hgN : ∀ π₁ π₂ : Pm N, (giant G H g₀ π₁ π₂ : ℝ) ≤ N := fun π₁ π₂ => by
    have := Finset.card_le_univ (Finset.univ.filter ((union2 G H π₁ π₂).Reachable (π₁ g₀)))
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have hpt : ∀ ω : Pm N × Pm N, (giant G H g₀ ω.1 ω.2 : ℝ) ≤
      (9 / 10 : ℝ) * N + (1 / 10 * N) *
        (if (9 / 10 : ℝ) * N < giant G H g₀ ω.1 ω.2 then 1 else 0) := by
    intro ω
    split_ifs with h
    · have := hgN ω.1 ω.2; linarith
    · linarith [not_lt.1 h]
  have hP : (3 / 100 : ℝ) ≤ P := by
    have h1 := E_mono μ₁ μ₂ h₁.nonneg h₂.nonneg _ _ hpt
    rw [E_add, E_const _ _ h₁.total h₂.total] at h1
    have hs := E_smul μ₁ μ₂ (1 / 10 * (N : ℝ))
      (fun ω => if (9 / 10 : ℝ) * N < giant G H g₀ ω.1 ω.2 then (1 : ℝ) else 0)
    rw [hs] at h1
    have : (3 / 1000 : ℝ) * N ≤ 1 / 10 * N * P := by linarith
    nlinarith
  refine ⟨hEg, hP, ?_⟩
  have hne : P ≠ 0 := by linarith
  obtain ⟨ω, _, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcond : (9 / 10 : ℝ) * N < giant G H g₀ ω.1 ω.2 := by
    by_contra h; exact hω (by simp [h])
  have hprod : μ₁ ω.1 * μ₂ ω.2 ≠ 0 := by
    intro h; exact hω (by simp [h])
  refine ⟨ω.1, ω.2, lt_of_le_of_ne (h₁.nonneg _) (fun h => hprod (by rw [← h]; ring)),
    lt_of_le_of_ne (h₂.nonneg _) (fun h => hprod (by rw [← h]; ring)), hcond⟩

end Graph

end HelfgottTwoImageSeed

