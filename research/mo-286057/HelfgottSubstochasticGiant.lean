import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Finite collision and giant-component bounds for supported matrix products. -/

namespace HelfgottSubstochasticGiant

open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {V Ω ι : Type*} [Fintype V]

def Supported (G : SimpleGraph V) (Q : Matrix V V ℝ) : Prop :=
  ∀ x y, ¬ G.Reachable x y → Q x y = 0

def mass (Q : Matrix V V ℝ) : ℝ := ∑ xy : V × V, Q xy.1 xy.2

def energy (Q : Matrix V V ℝ) : ℝ := ∑ xy : V × V, Q xy.1 xy.2 ^ 2

def connectedPairs (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun xy => G.Reachable xy.1 xy.2

def collision (G : SimpleGraph V) : ℝ := (connectedPairs G).card

local instance (G : SimpleGraph V) : Fintype G.ConnectedComponent := Fintype.ofFinite _

def componentSize (G : SimpleGraph V) (c : G.ConnectedComponent) : ℝ :=
  Fintype.card c.supp

private def vertexComponentEquiv (G : SimpleGraph V) :
    V ≃ (Σ c : G.ConnectedComponent, c.supp) where
  toFun x := ⟨G.connectedComponentMk x, ⟨x, rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c, x, hx⟩
    have h := (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
    subst c
    rfl

theorem sum_componentSize (G : SimpleGraph V) :
    ∑ c, componentSize G c = (Fintype.card V : ℝ) := by
  have h := Fintype.card_congr (vertexComponentEquiv G)
  rw [Fintype.card_sigma] at h
  unfold componentSize
  exact_mod_cast h.symm

private def pairComponentEquiv (G : SimpleGraph V) :
    ↥(connectedPairs G) ≃ (Σ c : G.ConnectedComponent, c.supp × c.supp) where
  toFun p := ⟨G.connectedComponentMk p.val.1, ⟨p.val.1, rfl⟩, ⟨p.val.2, by
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    apply SimpleGraph.ConnectedComponent.eq.mpr
    exact (Finset.mem_filter.mp p.property).2.symm⟩⟩
  invFun p := ⟨(p.2.1.val, p.2.2.val), Finset.mem_filter.mpr ⟨mem_univ _, by
    apply SimpleGraph.ConnectedComponent.eq.mp
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp p.2.1.property).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp p.2.2.property).symm⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have h := (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
    subst c
    rfl

theorem collision_eq_sum_componentSize_sq (G : SimpleGraph V) :
    collision G = ∑ c, componentSize G c ^ 2 := by
  have h := Fintype.card_congr (pairComponentEquiv G)
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod, ← pow_two] at h
  unfold collision componentSize
  exact_mod_cast h

theorem collision_le (G : SimpleGraph V) :
    collision G ≤ (Fintype.card V : ℝ) ^ 2 := by
  rw [collision_eq_sum_componentSize_sq, ← sum_componentSize G]
  exact sum_sq_le_sq_sum_of_nonneg (by intro c _; unfold componentSize; positivity)

/-- The sharp universal coefficient, attained by a partition of proportions 9:1. -/
theorem collision_le_of_no_giant (G : SimpleGraph V)
    (h : ∀ c, componentSize G c ≤ (9 / 10 : ℝ) * Fintype.card V) :
    collision G ≤ (41 / 50 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  let N : ℝ := Fintype.card V
  have hN : 0 ≤ N := by positivity
  have hsum : ∑ c, componentSize G c = N := sum_componentSize G
  have hn (c : G.ConnectedComponent) : 0 ≤ componentSize G c := by
    unfold componentSize
    positivity
  rw [collision_eq_sum_componentSize_sq]
  change ∑ c, componentSize G c ^ 2 ≤ (41 / 50 : ℝ) * N ^ 2
  by_cases small : ∀ c, componentSize G c ≤ (41 / 50 : ℝ) * N
  · calc
      _ ≤ ∑ c, ((41 / 50 : ℝ) * N) * componentSize G c :=
        sum_le_sum fun c _ => by
          simpa [sq] using mul_le_mul_of_nonneg_right (small c) (hn c)
      _ = _ := by rw [← mul_sum, hsum]; ring
  · push Not at small
    obtain ⟨c, hc⟩ := small
    have hc' : (1 / 10 : ℝ) * N ≤ componentSize G c := by linarith
    have rem : ∑ d ∈ univ.erase c, componentSize G d = N - componentSize G c := by
      have split := sum_erase_add univ (componentSize G) (mem_univ c)
      rw [hsum] at split
      linarith
    have hrest := sum_sq_le_sq_sum_of_nonneg
      (s := univ.erase c) (f := componentSize G) (fun d _ => hn d)
    rw [rem] at hrest
    rw [← sum_erase_add univ (fun d => componentSize G d ^ 2) (mem_univ c)]
    have hprod := mul_nonneg (sub_nonneg.mpr (h c)) (sub_nonneg.mpr hc')
    change 0 ≤ ((9 / 10 : ℝ) * N - componentSize G c) *
      (componentSize G c - (1 / 10 : ℝ) * N) at hprod
    nlinarith only [hrest, hprod]

/-- A nine-vertex clique and an isolated vertex attain the bound. -/
theorem collision_bound_attained :
    ∃ G : SimpleGraph (Fin 9 ⊕ Fin 1),
      (∀ c, componentSize G c ≤ (9 / 10 : ℝ) * Fintype.card (Fin 9 ⊕ Fin 1)) ∧
      collision G = (41 / 50 : ℝ) * (Fintype.card (Fin 9 ⊕ Fin 1) : ℝ) ^ 2 := by
  let L : SimpleGraph (Fin 9) := ⊤
  let R : SimpleGraph (Fin 1) := ⊤
  let G := L.sum R
  let cL := G.connectedComponentMk (Sum.inl 0)
  let cR := G.connectedComponentMk (Sum.inr 0)
  have leftEq (x : Fin 9) : G.connectedComponentMk (Sum.inl x) = cL :=
    SimpleGraph.ConnectedComponent.sound
      ((show L.Reachable x 0 from SimpleGraph.reachable_top).map
        (SimpleGraph.Embedding.sumInl (G := L) (H := R)).toHom)
  have rightEq (y : Fin 1) : G.connectedComponentMk (Sum.inr y) = cR :=
    SimpleGraph.ConnectedComponent.sound
      ((show R.Reachable y 0 from SimpleGraph.reachable_top).map
        (SimpleGraph.Embedding.sumInr (G := L) (H := R)).toHom)
  have distinct : cL ≠ cR := fun h =>
    SimpleGraph.not_reachable_sum_inl_inr 0 0 (SimpleGraph.ConnectedComponent.exact h)
  have casesC (c : G.ConnectedComponent) : c = cL ∨ c = cR := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      cases v with
      | inl x => exact Or.inl (leftEq x)
      | inr y => exact Or.inr (rightEq y)
  let eL : Fin 9 ≃ cL.supp := Equiv.ofBijective
    (fun x => ⟨Sum.inl x, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (leftEq x)⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨x | y, h⟩
      · exact ⟨x, rfl⟩
      · exact (distinct (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h).symm.trans
          (rightEq y))).elim⟩
  let eR : Fin 1 ≃ cR.supp := Equiv.ofBijective
    (fun y => ⟨Sum.inr y, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (rightEq y)⟩)
    ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h), by
      rintro ⟨x | y, h⟩
      · exact (distinct ((leftEq x).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h))).elim
      · exact ⟨y, rfl⟩⟩
  have sizeL : componentSize G cL = 9 := by
    have h := (Fintype.card_congr eL).symm
    simpa [componentSize] using congrArg (fun n : ℕ => (n : ℝ)) h
  have sizeR : componentSize G cR = 1 := by
    have h := (Fintype.card_congr eR).symm
    simpa [componentSize] using congrArg (fun n : ℕ => (n : ℝ)) h
  refine ⟨G, ?_, ?_⟩
  · intro c
    rcases casesC c with rfl | rfl <;> norm_num [sizeL, sizeR, Fintype.card_sum]
  · have all : (univ : Finset G.ConnectedComponent) = {cL, cR} := by
      ext c
      simpa using casesC c
    rw [collision_eq_sum_componentSize_sq, all, sum_insert (by simpa using distinct), sum_singleton]
    norm_num [sizeL, sizeR, Fintype.card_sum]

theorem mass_sq_le (G : SimpleGraph V) (Q : Matrix V V ℝ) (hQ : Supported G Q) :
    mass Q ^ 2 ≤ collision G * energy Q := by
  have hm : ∑ p ∈ connectedPairs G, Q p.1 p.2 = mass Q := by
    unfold connectedPairs mass
    rw [sum_filter]
    exact sum_congr rfl fun p _ => by
      split_ifs with h
      · rfl
      · exact (hQ _ _ h).symm
  rw [← hm]
  apply (sq_sum_le_card_mul_sum_sq (s := connectedPairs G) (f := fun p => Q p.1 p.2)).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

omit [Fintype V] in
theorem supported_mono {G H : SimpleGraph V} (h : G ≤ H) {Q : Matrix V V ℝ}
    (hQ : Supported G Q) : Supported H Q :=
  fun x y hxy => hQ x y (fun hp => hxy (hp.mono h))

theorem supported_mul {G : SimpleGraph V} {Q R : Matrix V V ℝ}
    (hQ : Supported G Q) (hR : Supported G R) : Supported G (Q * R) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro z _
  by_cases hxz : G.Reachable x z
  · rw [hR z y (fun hzy => hxy (hxz.trans hzy)), mul_zero]
  · rw [hQ x z hxz, zero_mul]

/-- Each layer may be supported on its own graph. The graphs in the union may be arbitrary. -/
theorem supported_list_prod_iSup (G : ι → SimpleGraph V) (Q : ι → Matrix V V ℝ)
    (hQ : ∀ i, Supported (G i) (Q i)) (layers : List ι) :
    Supported (⨆ i, G i) (layers.map Q).prod := by
  induction layers with
  | nil =>
      intro x y hxy
      simp only [List.map_nil, List.prod_nil]
      exact Matrix.one_apply_ne (fun heq => hxy (heq ▸ SimpleGraph.Reachable.refl x))
  | cons i layers ih =>
      simpa only [List.map_cons, List.prod_cons] using
        supported_mul (supported_mono (le_iSup G i) (hQ i)) ih

variable [Fintype Ω]

/-- Expectation when the nonnegative weights sum to one. -/
def average (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

theorem expected_mass_sq_le (p : Ω → ℝ) (G : Ω → SimpleGraph V)
    (Q : Ω → Matrix V V ℝ) (hp : ∀ ω, 0 ≤ p ω) (hQ : ∀ ω, Supported (G ω) (Q ω)) :
    average p (fun ω => mass (Q ω)) ^ 2 ≤
      average p (fun ω => collision (G ω)) * average p (fun ω => energy (Q ω)) := by
  let A := fun ω => Real.sqrt (p ω * collision (G ω))
  let B := fun ω => Real.sqrt (p ω * energy (Q ω))
  have hC (ω : Ω) : 0 ≤ p ω * collision (G ω) :=
    mul_nonneg (hp ω) (Nat.cast_nonneg _)
  have hE (ω : Ω) : 0 ≤ p ω * energy (Q ω) :=
    mul_nonneg (hp ω) (sum_nonneg fun _ _ => sq_nonneg _)
  have hbound (ω : Ω) : |p ω * mass (Q ω)| ≤ A ω * B ω := by
    dsimp [A, B]
    rw [← Real.sqrt_mul (hC ω)]
    apply Real.abs_le_sqrt
    calc
      (p ω * mass (Q ω)) ^ 2 = p ω ^ 2 * mass (Q ω) ^ 2 := by ring
      _ ≤ p ω ^ 2 * (collision (G ω) * energy (Q ω)) :=
        mul_le_mul_of_nonneg_left (mass_sq_le (G ω) (Q ω) (hQ ω)) (sq_nonneg _)
      _ = _ := by ring
  unfold average
  calc
    (∑ ω, p ω * mass (Q ω)) ^ 2 = |∑ ω, p ω * mass (Q ω)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ ω, A ω * B ω) ^ 2 := by
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) _
      exact sum_le_sum fun ω _ => hbound ω
    _ ≤ (∑ ω, A ω ^ 2) * (∑ ω, B ω ^ 2) := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      simp only [A, B, Real.sq_sqrt (hC _), Real.sq_sqrt (hE _)]

/-- Probability that the realized graph contains a component of strictly more than 90%. -/
def giantWeight (p : Ω → ℝ) (G : Ω → SimpleGraph V) : ℝ :=
  average p fun ω =>
    if ∃ c, (9 / 10 : ℝ) * Fintype.card V < componentSize (G ω) c then 1 else 0

theorem expected_collision_le (p : Ω → ℝ) (G : Ω → SimpleGraph V)
    (hp : ∀ ω, 0 ≤ p ω) (hp_total : ∑ ω, p ω = 1) :
    average p (fun ω => collision (G ω)) ≤
      ((41 / 50 : ℝ) + (9 / 50 : ℝ) * giantWeight p G) * (Fintype.card V : ℝ) ^ 2 := by
  let N : ℝ := Fintype.card V
  let I : Ω → ℝ := fun ω =>
    if ∃ c, (9 / 10 : ℝ) * N < componentSize (G ω) c then 1 else 0
  change (∑ ω, p ω * collision (G ω)) ≤ (41 / 50 + 9 / 50 * ∑ ω, p ω * I ω) * N ^ 2
  calc
    _ ≤ ∑ ω, p ω * ((41 / 50 + 9 / 50 * I ω) * N ^ 2) := by
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      dsimp [I]
      split_ifs with h
      · have hb := collision_le (G ω)
        change collision (G ω) ≤ N ^ 2 at hb
        norm_num
        exact hb
      · have hb := collision_le_of_no_giant (G ω) (fun c => le_of_not_gt fun hc => h ⟨c, hc⟩)
        simpa using hb
    _ = _ := by
      simp_rw [← mul_assoc]
      rw [← sum_mul]
      congr 1
      simp_rw [mul_add, sum_add_distrib]
      rw [← sum_mul, hp_total, one_mul]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun ω _ => by ring

/-- A strict energy threshold (with squared expected mass as the normalization)
forces a positive-weight realization with a strict giant. -/
theorem exists_giant_of_expected_energy_lt (p : Ω → ℝ) (G : Ω → SimpleGraph V)
    (Q : Ω → Matrix V V ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp_total : ∑ ω, p ω = 1)
    (hQ : ∀ ω, Supported (G ω) (Q ω))
    (hscore : ((41 / 50 : ℝ) * (Fintype.card V : ℝ) ^ 2) *
      average p (fun ω => energy (Q ω)) < average p (fun ω => mass (Q ω)) ^ 2) :
    ∃ ω, 0 < p ω ∧ ∃ c, (9 / 10 : ℝ) * Fintype.card V < componentSize (G ω) c := by
  by_contra h
  have hz : giantWeight p G = 0 := by
    apply sum_eq_zero
    intro ω _
    by_cases hw : 0 < p ω
    · have hc : ¬ ∃ c, (9 / 10 : ℝ) * Fintype.card V < componentSize (G ω) c :=
        fun hc => h ⟨ω, hw, hc⟩
      simp [hc]
    · have hp0 := le_antisymm (le_of_not_gt hw) (hp ω)
      simp [hp0]
  have hc := expected_collision_le p G hp hp_total
  rw [hz, mul_zero, add_zero] at hc
  have he : 0 ≤ average p (fun ω => energy (Q ω)) :=
    sum_nonneg fun ω _ => mul_nonneg (hp ω) (sum_nonneg fun _ _ => sq_nonneg _)
  exact (not_lt_of_ge ((expected_mass_sq_le p G Q hp hQ).trans
    (mul_le_mul_of_nonneg_right hc he))) hscore

/-- The score test applies directly to products and unions specified separately
in each realization. The finite probability law can have arbitrary dependencies. -/
theorem exists_giant_of_product_score (p : Ω → ℝ) (G : Ω → ι → SimpleGraph V)
    (Q : Ω → ι → Matrix V V ℝ) (layers : Ω → List ι)
    (hp : ∀ ω, 0 ≤ p ω) (hp_total : ∑ ω, p ω = 1)
    (hQ : ∀ ω i, Supported (G ω i) (Q ω i))
    (hscore : ((41 / 50 : ℝ) * (Fintype.card V : ℝ) ^ 2) *
      average p (fun ω => energy ((layers ω).map (Q ω)).prod) <
      average p (fun ω => mass ((layers ω).map (Q ω)).prod) ^ 2) :
    ∃ ω, 0 < p ω ∧ ∃ c, (9 / 10 : ℝ) * Fintype.card V <
      componentSize (⨆ i, G ω i) c :=
  exists_giant_of_expected_energy_lt p (fun ω => ⨆ i, G ω i)
    (fun ω => ((layers ω).map (Q ω)).prod) hp hp_total
    (fun ω => supported_list_prod_iSup (G ω) (Q ω) (hQ ω) (layers ω)) hscore

end

end HelfgottSubstochasticGiant
