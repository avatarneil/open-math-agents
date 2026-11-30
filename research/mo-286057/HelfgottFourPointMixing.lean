import MatchingExactEmbeddings
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The second moment of the atom-to-atom arc table of a relabelled derangement. -/

namespace HelfgottFourPointMixing

open Finset
open scoped BigOperators Classical
open MatchingConfigurationLaw (Marked)

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

local notation "N" => Fintype.card V
local notation "Q" => Fintype.card I
local notation "P" => Equiv.Perm V

noncomputable def mass (w : P → ℝ) (E : P → Prop) : ℝ :=
  ∑ g, if E g then w g else 0

def Upper (w : P → ℝ) (c : ℝ) (t : ℕ) : Prop :=
  ∀ x y : Fin t ↪ V, mass w (fun g => ∀ k, g (x k) = y k) ≤
    c / (Nat.descFactorial N t : ℝ)

private theorem uniform_mass (x y : Fin t ↪ V) :
    mass (fun _ : P => 1 / (Fintype.card P : ℝ)) (fun g => ∀ k, g (x k) = y k) =
      1 / (Nat.descFactorial N t : ℝ) := by
  have he (g : P) : g • (⟨x⟩ : Marked V t) = ⟨y⟩ ↔ ∀ k, g (x k) = y k := by
    constructor
    · intro h k
      exact congrArg (fun z : Marked V t => z.embedding k) h
    · intro h
      exact congrArg Marked.mk (Function.Embedding.ext h : x.trans g.toEmbedding = y)
  have h := congrArg (Rat.castHom ℝ)
    (MatchingExactEmbeddings.uniformWeight_exact (V := V) t t le_rfl ⟨x⟩ ⟨y⟩)
  change ((∑ g : P, if g • (⟨x⟩ : Marked V t) = ⟨y⟩ then
    MatchingExactEmbeddings.uniformWeight V g else 0 : ℚ) : ℝ) =
      ((1 / (Nat.descFactorial N t : ℚ) : ℚ) : ℝ) at h
  rw [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at h
  rw [mass, ← h]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : ∀ k, g (x k) = y k <;>
    simp [he, hg, MatchingExactEmbeddings.uniformWeight]

private def imageTuple (g : P) (x : Fin t ↪ V) : Fin t ↪ V :=
  x.trans g.toEmbedding

private theorem mass_partition (w : P → ℝ) (x : Fin t ↪ V)
    (C : (Fin t ↪ V) → Prop) :
    mass w (fun g => C (imageTuple g x)) =
      ∑ y : Fin t ↪ V, if C y then mass w (fun g => ∀ k, g (x k) = y k) else 0 := by
  classical
  have he (g : P) (y : Fin t ↪ V) :
      (∀ k, g (x k) = y k) ↔ imageTuple g x = y :=
    ⟨fun h => Function.Embedding.ext h, fun h k => congrArg (fun z : Fin t ↪ V => z k) h⟩
  have split (y : Fin t ↪ V) :
      (if C y then ∑ g : P, (if imageTuple g x = y then w g else 0) else 0) =
        ∑ g : P, if imageTuple g x = y then (if C y then w g else 0) else 0 := by
    by_cases h : C y
    · simp [h]
    · simp [h]
  simp only [mass, he, split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp [eq_comm (a := imageTuple g x)]

/-- Marginalizing an injective four-tuple preserves a relative upper bound. -/
theorem upper_of_four {w : P → ℝ} {c : ℝ} (hN : 4 ≤ N) (ht : t ≤ 4)
    (hw : Upper w c 4) : Upper w c t := by
  classical
  intro x y
  let inc : Fin t ↪ Fin 4 := ⟨Fin.castLE ht, Fin.castLE_injective ht⟩
  let base : Fin 4 ↪ V := ⟨(Fintype.equivFin V).symm ∘ Fin.castLE hN,
    (Fintype.equivFin V).symm.injective.comp (Fin.castLE_injective hN)⟩
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (inc.trans base) x
    (inc.trans base).injective x.injective
  let X := imageTuple g base
  have hX (k : Fin t) : X (inc k) = x k := hg k
  let C (Y : Fin 4 ↪ V) : Prop := ∀ k, Y (inc k) = y k
  let u : P → ℝ := fun _ => 1 / (Fintype.card P : ℝ)
  have part (v : P → ℝ) : mass v (fun p => ∀ k, p (x k) = y k) =
      ∑ Y : Fin 4 ↪ V, if C Y then mass v (fun p => ∀ k, p (X k) = Y k) else 0 := by
    have h : (fun p : P => ∀ k, p (x k) = y k) =
        (fun p : P => C (imageTuple p X)) := by
      funext p
      change (∀ k, p (x k) = y k) = (∀ k, p (X (inc k)) = y k)
      simp only [hX]
    rw [h, mass_partition]
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hY : C Y <;> simp only [hY, if_true, if_false]
  calc
    _ = _ := part w
    _ ≤ ∑ Y : Fin 4 ↪ V, if C Y then c * mass u (fun p => ∀ k, p (X k) = Y k) else 0 := by
      apply Finset.sum_le_sum
      intro Y _
      split_ifs
      · simpa only [u, uniform_mass, mul_one_div] using hw X Y
      · rfl
    _ = c / (Nat.descFactorial N t : ℝ) := by
      calc
        _ = c * ∑ Y : Fin 4 ↪ V, if C Y then mass u (fun p => ∀ k, p (X k) = Y k)
            else 0 := by rw [Finset.mul_sum]; simp only [mul_ite, mul_zero]
        _ = _ := by rw [← part]; simp only [u, uniform_mass, mul_one_div]

variable (A : V → I)

noncomputable def size (i : I) : ℝ := ((univ.filter fun v => A v = i).card : ℝ)

omit [DecidableEq V] in
private theorem size_sum : ∑ i, size A i = (N : ℝ) := by
  unfold size
  rw [← Nat.cast_sum]
  exact_mod_cast (card_eq_sum_card_fiberwise (f := A) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm

omit [Fintype I] in
private theorem tuple_box {w : P → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw : Upper w c t) (x : Fin t ↪ V) (b : Fin t → I) :
    mass w (fun g => ∀ k, A (g (x k)) = b k) ≤
      c * (∏ k, size A (b k)) / (Nat.descFactorial N t : ℝ) := by
  classical
  let C (y : Fin t ↪ V) : Prop := ∀ k, A (y k) = b k
  change mass w (fun g => C (imageTuple g x)) ≤ _
  rw [mass_partition]
  have hcard : (univ.filter C).card ≤ ∏ k, (univ.filter fun v => A v = b k).card := by
    rw [← Finset.card_pi]
    apply Finset.card_le_card_of_injOn (fun y k _ => y k)
    · intro y hy
      simp [C, Finset.mem_pi] at hy ⊢
      exact hy
    · intro y _ z _ h
      exact Function.Embedding.ext fun k => congrFun (congrFun h k) (mem_univ k)
  calc
    _ ≤ ∑ y : Fin t ↪ V, if C y then c / (Nat.descFactorial N t : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro y _
      split_ifs <;> first | exact hw x y | rfl
    _ = ((univ.filter C).card : ℝ) * (c / (Nat.descFactorial N t : ℝ)) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by
      rw [mul_comm c, mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [size, Nat.cast_prod] using (Nat.cast_le.mpr hcard : (_ : ℝ) ≤ _)

def arc (s : P) (g : P) (x : V) (i j : I) : Prop :=
  A (g x) = i ∧ A (g (s x)) = j

noncomputable def X (s g : P) (i j : I) : ℝ :=
  ∑ x : V, if arc A s g x i j then 1 else 0

noncomputable def energy (s g : P) : ℝ :=
  ∑ i, ∑ j, X A s g i j ^ 2 / (size A i * size A j)

private noncomputable def pairMass (w : P → ℝ) (s : P) (x y : V) (i j : I) : ℝ :=
  mass w (fun g => arc A s g x i j ∧ arc A s g y i j)

private theorem mass_mono {w : P → ℝ} (hw : ∀ g, 0 ≤ w g) {E F : P → Prop}
    (h : ∀ g, E g → F g) : mass w E ≤ mass w F := by
  classical
  apply Finset.sum_le_sum
  intro g _
  by_cases he : E g
  · simp [he, h g he]
  · by_cases hf : F g <;> simp [he, hf, hw]

omit [Fintype I] in
private theorem two_bound {w : P → ℝ} {c : ℝ} (hw : ∀ g, 0 ≤ w g)
    (hc : 0 ≤ c) (h₂ : Upper w c 2) (s : P) (x y : V) (hx : s x ≠ x) (i j : I) :
    pairMass A w s x y i j ≤ c * (size A i * size A j) / (Nat.descFactorial N 2 : ℝ) := by
  let e : Fin 2 ↪ V := ⟨![x, s x], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hx]⟩
  have h := tuple_box A hc h₂ e ![i, j]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one] at h
  refine le_trans (mass_mono hw ?_) h
  intro g hg
  change arc A s g x i j ∧ arc A s g y i j at hg
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact hg.1

omit [Fintype I] in
private theorem three_bound {w : P → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h₃ : Upper w c 3) (s : P) (x y : V) (hs : ∀ v, s v ≠ v)
    (hxy : y = s x) (hback : s y ≠ x) (i j : I) :
    pairMass A w s x y i j ≤
      if i = j then c * (size A i * (size A i * size A i)) / (Nat.descFactorial N 3 : ℝ)
      else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    let e : Fin 3 ↪ V := ⟨![x, y, s y], by
      have h₁ : y ≠ x := hxy ▸ hs x
      have h₂ := hs y
      intro a b h
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact (h₁ h).elim | exact (h₁ h.symm).elim |
          exact (h₂ h).elim | exact (h₂ h.symm).elim |
          exact (hback h).elim | exact (hback h.symm).elim⟩
    have h := tuple_box A hc h₃ e ![i, i, i]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one] at h
    have heq : (fun g : P => arc A s g x i i ∧ arc A s g y i i) =
        (fun g : P => ∀ k, A (g (e k)) = ![i, i, i] k) := by
      funext g
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
        Fin.forall_fin_zero, and_true]
      change (arc A s g x i i ∧ arc A s g y i i) =
        (A (g x) = i ∧ A (g y) = i ∧ A (g (s y)) = i)
      rw [arc, arc, ← hxy]
      simp [and_assoc]
    unfold pairMass
    rw [heq]
    exact h
  · rw [if_neg hij]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩
    exact hij (h₂.symm.trans (hxy ▸ h₁))

omit [Fintype I] in
private theorem four_bound {w : P → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₄ : Upper w c 4)
    (s : P) (x y : V) (hs : ∀ v, s v ≠ v)
    (hxy : y ≠ x) (hf : y ≠ s x) (hb : s y ≠ x) (i j : I) :
    pairMass A w s x y i j ≤
      c * (size A i * (size A j * (size A i * size A j))) / (Nat.descFactorial N 4 : ℝ) := by
  let e : Fin 4 ↪ V := ⟨![x, s x, y, s y], by
    have hxx := hs x
    have hyy := hs y
    have hss : s y ≠ s x := fun h => hxy (s.injective h)
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [Ne.symm hxx, Ne.symm hyy, Ne.symm hxy, Ne.symm hf, Ne.symm hb, Ne.symm hss]⟩
  have h := tuple_box A hc h₄ e ![i, j, i, j]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one] at h
  have heq : (fun g : P => arc A s g x i j ∧ arc A s g y i j) =
      (fun g : P => ∀ k, A (g (e k)) = ![i, j, i, j] k) := by
    funext g
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    change (arc A s g x i j ∧ arc A s g y i j) =
      (A (g x) = i ∧ A (g (s x)) = j ∧ A (g y) = i ∧ A (g (s y)) = j)
    simp [arc, and_assoc]
  unfold pairMass
  rw [heq]
  exact h

private theorem energy_expansion (s : P) (w : P → ℝ) :
    (∑ g, w g * energy A s g) =
      ∑ x : V, ∑ y : V, ∑ i, ∑ j, pairMass A w s x y i j / (size A i * size A j) := by
  classical
  have expand (g : P) (i j : I) :
      w g * X A s g i j ^ 2 = ∑ x : V, ∑ y : V,
        if arc A s g x i j ∧ arc A s g y i j then w g else 0 := by
    rw [pow_two, X, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : arc A s g x i j <;> by_cases hy : arc A s g y i j <;> simp [hx, hy]
  simp only [energy, Finset.mul_sum, ← mul_div_assoc, expand, Finset.sum_div, pairMass, mass]
  let f (g : P) (i j : I) (x y : V) : ℝ :=
    (if arc A s g x i j ∧ arc A s g y i j then w g else 0) / (size A i * size A j)
  change (∑ g, ∑ i, ∑ j, ∑ x, ∑ y, f g i j x y) = _
  calc
    _ = ∑ g, ∑ ij : I × I, ∑ xy : V × V, f g ij.1 ij.2 xy.1 xy.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ ij : I × I, ∑ xy : V × V, ∑ g, f g ij.1 ij.2 xy.1 xy.2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ xy : V × V, ∑ ij : I × I, ∑ g, f g ij.1 ij.2 xy.1 xy.2 := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun g _ => ?_
      by_cases h : arc A s g x i j ∧ arc A s g y i j <;> simp [f, h]

private theorem pair_sum_bound {w : P → ℝ} {c : ℝ} (hw : ∀ g, 0 ≤ w g)
    (hc : 0 ≤ c) (h₄ : Upper w c 4) (h₃ : Upper w c 3) (h₂ : Upper w c 2)
    (s : P) (hs : ∀ v, s v ≠ v) (ha : ∀ i, 0 < size A i) (x y : V) :
    (∑ i, ∑ j, pairMass A w s x y i j / (size A i * size A j)) ≤
      c * (N : ℝ)^2 / (Nat.descFactorial N 4 : ℝ) +
      (if y ∈ ({s x, s.symm x} : Finset V) then
        c * N / (Nat.descFactorial N 3 : ℝ) else 0) +
      (if y ∈ ({x, s x} : Finset V) then
        c * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ) else 0) := by
  classical
  have H₂ : (∑ i, ∑ j, pairMass A w s x y i j / (size A i * size A j)) ≤
      c * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ) := by
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, c / (Nat.descFactorial N 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply (div_le_iff₀ (mul_pos (ha i) (ha j))).2
        exact (two_bound A hw hc h₂ s x y (hs x) i j).trans_eq (by ring)
      _ = _ := by simp [pow_two]; ring
  have H₃ (z v : V) (hf : v = s z) (hb : s v ≠ z) :
      (∑ i, ∑ j, pairMass A w s z v i j / (size A i * size A j)) ≤
        c * N / (Nat.descFactorial N 3 : ℝ) := by
    calc
      _ ≤ ∑ i : I, ∑ j : I, if i = j then
          c * size A i / (Nat.descFactorial N 3 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply (div_le_iff₀ (mul_pos (ha i) (ha j))).2
        have h := three_bound A hc h₃ s z v hs hf hb i j
        by_cases hij : i = j
        · subst j
          simp only [if_true] at h ⊢
          exact h.trans_eq (by ring)
        · simpa [hij] using h
      _ = _ := by
        simp only [Finset.sum_ite_eq, mem_univ, if_true]
        rw [← Finset.sum_div, ← Finset.mul_sum, size_sum]
  have H₄ (hne : y ≠ x) (hf : y ≠ s x) (hb : s y ≠ x) :
      (∑ i, ∑ j, pairMass A w s x y i j / (size A i * size A j)) ≤
        c * (N : ℝ)^2 / (Nat.descFactorial N 4 : ℝ) := by
    calc
      _ ≤ ∑ i : I, ∑ j : I, c * size A i * size A j / (Nat.descFactorial N 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply (div_le_iff₀ (mul_pos (ha i) (ha j))).2
        exact (four_bound A hc h₄ s x y hs hne hf hb i j).trans_eq (by ring)
      _ = _ := by
        simp_rw [← Finset.sum_div, ← Finset.mul_sum, size_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, size_sum]
        ring
  have h4pos : 0 ≤ c * (N : ℝ)^2 / (Nat.descFactorial N 4 : ℝ) := by positivity
  have h3pos : 0 ≤ c * N / (Nat.descFactorial N 3 : ℝ) := by positivity
  have h2pos : 0 ≤ c * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ) := by positivity
  by_cases he : y = x
  · have hm : y ∈ ({x, s x} : Finset V) := by simp [he]
    rw [if_pos hm]
    split_ifs <;> linarith
  by_cases hf : y = s x
  · have hm : y ∈ ({s x, s.symm x} : Finset V) := by simp [hf]
    rw [if_pos hm]
    by_cases hb : s y = x
    · have hm' : y ∈ ({x, s x} : Finset V) := by simp [hf]
      rw [if_pos hm']
      linarith
    · have h := H₃ x y hf hb
      split_ifs <;> linarith
  by_cases hb : s y = x
  · have hm : y ∈ ({s x, s.symm x} : Finset V) := by
      simp [show y = s.symm x from (s.symm_apply_apply y).symm.trans (congrArg s.symm hb)]
    rw [if_pos hm]
    have eq : (∑ i, ∑ j, pairMass A w s x y i j / (size A i * size A j)) =
        ∑ i, ∑ j, pairMass A w s y x i j / (size A i * size A j) := by
      simp only [pairMass, and_comm (a := arc A s _ x _ _)]
    rw [eq]
    have h := H₃ y x hb.symm (Ne.symm hf)
    split_ifs <;> linarith
  · have h := H₄ he hf hb
    split_ifs <;> linarith

/-- Explicit second-moment bound for an arbitrary finite partition into nonempty atoms. -/
theorem expected_energy_le {w : P → ℝ} {c : ℝ} (hN : 4 ≤ N)
    (hw : ∀ g, 0 ≤ w g) (hc : 0 ≤ c) (h₄ : Upper w c 4)
    (s : P) (hs : ∀ v, s v ≠ v) (ha : ∀ i, 0 < size A i) :
    (∑ g, w g * energy A s g) ≤
      c * ((N : ℝ)^4 / (Nat.descFactorial N 4 : ℝ) +
        2 * (N : ℝ)^2 / (Nat.descFactorial N 3 : ℝ) +
        2 * N * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ)) := by
  classical
  have count (S : Finset V) (hS : S.card ≤ 2) (r : ℝ) (hr : 0 ≤ r) :
      (∑ y : V, if y ∈ S then r else 0) ≤ 2 * r := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hr
  have two (a b : V) : ({a, b} : Finset V).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  rw [energy_expansion]
  calc
    _ ≤ ∑ _x : V, ((N : ℝ) * (c * (N : ℝ)^2 / (Nat.descFactorial N 4 : ℝ)) +
          2 * (c * N / (Nat.descFactorial N 3 : ℝ)) +
          2 * (c * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ))) := by
      apply Finset.sum_le_sum
      intro x _
      refine (Finset.sum_le_sum fun y _ =>
        pair_sum_bound A hw hc h₄ (upper_of_four hN (by decide) h₄)
          (upper_of_four hN (by decide) h₄) s hs ha x y).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
      have h3 := count {s x, s.symm x} (two _ _)
        (c * N / (Nat.descFactorial N 3 : ℝ)) (by positivity)
      have h2 := count {x, s x} (two _ _)
        (c * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ)) (by positivity)
      linarith only [h3, h2]
    _ = _ := by simp only [Finset.sum_const, card_univ, nsmul_eq_mul]; ring

omit [DecidableEq V] in
/-- The centered squared Frobenius norm of the normalized arc table.
The entry of the rank-one matrix `u uᵀ` is `√aᵢ √aⱼ / N`. -/
theorem centered_frobenius (hN : 0 < N) (s g : P) (ha : ∀ i, 0 < size A i) :
    (∑ i, ∑ j, (X A s g i j / (√(size A i) * √(size A j)) -
      (√(size A i) * √(size A j)) / (N : ℝ)) ^ 2) = energy A s g - 1 := by
  classical
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have Xsum : ∑ i, ∑ j, X A s g i j = (N : ℝ) := by
    unfold X
    let f (i j : I) (x : V) : ℝ := if arc A s g x i j then 1 else 0
    change (∑ i, ∑ j, ∑ x, f i j x) = _
    calc
      _ = ∑ ij : I × I, ∑ x, f ij.1 ij.2 x := by rw [Fintype.sum_prod_type]
      _ = ∑ x, ∑ ij : I × I, f ij.1 ij.2 x := Finset.sum_comm
      _ = _ := by
        have h (x : V) (i j : I) : f i j x =
            if A (g (s x)) = j then (if A (g x) = i then 1 else 0) else 0 := by
          by_cases hi : A (g x) = i <;> by_cases hj : A (g (s x)) = j <;>
            simp [f, arc, hi, hj]
        simp only [Fintype.sum_prod_type, h, Finset.sum_ite_eq, mem_univ, if_true,
          sum_const, card_univ, nsmul_eq_mul, mul_one]
  have cell (i j : I) :
      (X A s g i j / (√(size A i) * √(size A j)) -
        (√(size A i) * √(size A j)) / (N : ℝ)) ^ 2 =
      X A s g i j ^ 2 / (size A i * size A j) -
        2 * X A s g i j / (N : ℝ) + size A i * size A j / (N : ℝ)^2 := by
    have hi := Real.sqrt_pos.2 (ha i)
    have hj := Real.sqrt_pos.2 (ha j)
    rw [sub_sq, div_pow, div_pow, mul_pow, Real.sq_sqrt (ha i).le, Real.sq_sqrt (ha j).le]
    field_simp [hi.ne', hj.ne', hn]
  simp_rw [cell, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change energy A s g - _ + _ = energy A s g - 1
  have hcross : (∑ i, ∑ j, 2 * X A s g i j / (N : ℝ)) = 2 := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, Xsum]
    field_simp
  have hrank : (∑ i, ∑ j, size A i * size A j / (N : ℝ)^2) = 1 := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, size_sum, ← Finset.sum_mul]
    field_simp
    exact size_sum A
  rw [hcross, hrank]
  ring

/-- A relabeling of positive weight attains the compression bound.
Subtracting one gives the bound on the centered compression energy. -/
theorem exists_supported_compression {w : P → ℝ} {ε : ℝ} (hN : 4 ≤ N)
    (hw : ∀ g, 0 ≤ w g) (hprob : ∑ g, w g = 1) (he : 0 ≤ ε)
    (h₄ : Upper w (1 + ε) 4) (s : P) (hs : ∀ v, s v ≠ v)
    (ha : ∀ i, 0 < size A i) :
    ∃ g, 0 < w g ∧ energy A s g - 1 ≤
      (1 + ε) * ((N : ℝ)^4 / (Nat.descFactorial N 4 : ℝ) +
        2 * (N : ℝ)^2 / (Nat.descFactorial N 3 : ℝ) +
        2 * N * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ)) - 1 := by
  classical
  let B : ℝ := (1 + ε) * ((N : ℝ)^4 / (Nat.descFactorial N 4 : ℝ) +
    2 * (N : ℝ)^2 / (Nat.descFactorial N 3 : ℝ) +
    2 * N * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ))
  change ∃ g, 0 < w g ∧ energy A s g - 1 ≤ B - 1
  have hav : (∑ g, w g * energy A s g) ≤ B :=
    expected_energy_le A hN hw (by positivity) h₄ s hs ha
  by_contra! h
  have hp : ∃ g : P, g ∈ univ ∧ 0 < w g := by
    apply (Finset.sum_pos_iff_of_nonneg (fun g _ => hw g)).mp
    rw [hprob]
    exact zero_lt_one
  obtain ⟨g, hg, hgpos⟩ := hp
  have hlt : (∑ p, w p * B) < ∑ p, w p * energy A s p := by
    apply Finset.sum_lt_sum
    · intro p _
      by_cases hp : 0 < w p
      · exact mul_le_mul_of_nonneg_left (by linarith [h p hp]) (hw p)
      · have hz : w p = 0 := le_antisymm (le_of_not_gt hp) (hw p)
        simp [hz]
    · exact ⟨g, hg, mul_lt_mul_of_pos_left (by linarith [h g hgpos]) hgpos⟩
  rw [← Finset.sum_mul, hprob, one_mul] at hlt
  exact (not_lt_of_ge hav) hlt

/-- The relabelled derangement on the target labels. Its arc from `g x`
ends at `g (s x)`, the pair counted in `X`. -/
def relabel (s g : P) : P := g.symm.trans (s.trans g)

omit [Fintype V] [DecidableEq V] in
theorem relabel_apply (s g : P) (x : V) : relabel s g (g x) = g (s x) := by
  simp [relabel]

/-- A positive-weight relabeling whose image satisfies the squared Frobenius bound. -/
theorem exists_supported_mixing_image {w : P → ℝ} {ε : ℝ} (hN : 4 ≤ N)
    (hw : ∀ g, 0 ≤ w g) (hprob : ∑ g, w g = 1) (he : 0 ≤ ε)
    (h₄ : Upper w (1 + ε) 4) (s : P) (hs : ∀ v, s v ≠ v)
    (ha : ∀ i, 0 < size A i) :
    ∃ g, 0 < w g ∧
      (∑ i, ∑ j, (X A s g i j / (√(size A i) * √(size A j)) -
        (√(size A i) * √(size A j)) / (N : ℝ)) ^ 2) ≤
      (1 + ε) * ((N : ℝ)^4 / (Nat.descFactorial N 4 : ℝ) +
        2 * (N : ℝ)^2 / (Nat.descFactorial N 3 : ℝ) +
        2 * N * (Q : ℝ)^2 / (Nat.descFactorial N 2 : ℝ)) - 1 := by
  obtain ⟨g, hg, hmix⟩ := exists_supported_compression A hN hw hprob he h₄ s hs ha
  exact ⟨g, hg, (centered_frobenius A (lt_of_lt_of_le (by decide : 0 < 4) hN) s g ha).le.trans hmix⟩

#print axioms upper_of_four
#print axioms centered_frobenius
#print axioms expected_energy_le
#print axioms exists_supported_compression
#print axioms relabel_apply
#print axioms exists_supported_mixing_image

end HelfgottFourPointMixing
