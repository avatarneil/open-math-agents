import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! The 50-step nonbacktracking kernel on the left blocks of a realized stub matching. -/

namespace HelfgottNonbacktrackingKernel

open Finset
open scoped BigOperators

noncomputable section
open Classical

variable {X Y L R : Type*} [Fintype X]

/-- The right endpoint of each physical edge is read after matching the stubs. -/
def matchedRight (r : Y → R) (e : X ≃ Y) : X → R := r ∘ e

variable (l : X → L) (r : X → R)

/-- A physical edge with a choice of direction. -/
abbrev Dart (X : Type*) := X ⊕ X

def reverse : Dart X ≃ Dart X := Equiv.sumComm X X

def source : Dart X → L ⊕ R := Sum.map l r

def target (a : Dart X) : L ⊕ R := source l r (reverse a)

def side : Dart X → Bool := Sum.elim (fun _ => false) (fun _ => true)

def outgoing (v : L ⊕ R) : Finset (Dart X) := univ.filter (fun a => source l r a = v)

@[simp] theorem mem_outgoing {v : L ⊕ R} {a : Dart X} :
    a ∈ outgoing l r v ↔ source l r a = v := by
  simp only [outgoing, mem_filter, mem_univ, true_and]

private theorem filter_mem_darts (s : Finset (Dart X)) :
    univ.filter (· ∈ s) = s := by ext; simp

def degree (v : L ⊕ R) : ℕ := (outgoing l r v).card

def leftDegree (x : L) : ℚ := degree l r (.inl x)

/-- The only disallowed outgoing dart at the arrival vertex is the reverse
of the preceding dart. Parallel edges remain separate choices. -/
def step : Matrix (Dart X) (Dart X) ℚ :=
  fun a b => if b ∈ (outgoing l r (target l r a)).erase (reverse a)
    then ((degree l r (target l r a) : ℚ) - 1)⁻¹ else 0

theorem step_row (h : ∀ v, 2 ≤ degree l r v) (a : Dart X) :
    ∑ b, step l r a b = 1 := by
  have hm : reverse a ∈ outgoing l r (target l r a) := by simp [target]
  have hn : 1 ≤ degree l r (target l r a) := le_trans (by decide) (h _)
  have hp : (1 : ℚ) < degree l r (target l r a) := by exact_mod_cast (show 1 < degree l r (target l r a) from by have := h (target l r a); omega)
  unfold step
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_darts, card_erase_of_mem hm]
  change ((degree l r (target l r a) - 1 : ℕ) : ℚ) * _ = _
  rw [Nat.cast_sub hn, Nat.cast_one, mul_inv_cancel₀ (by linarith)]

theorem step_reverse (a b : Dart X) :
    step l r a b = step l r (reverse b) (reverse a) := by
  have hr (c : Dart X) : reverse (reverse c) = c := by cases c <;> rfl
  have hm : b ∈ (outgoing l r (target l r a)).erase (reverse a) ↔
      reverse a ∈ (outgoing l r (target l r (reverse b))).erase (reverse (reverse b)) := by
    simp only [mem_erase, mem_outgoing, target, hr]
    exact and_congr (not_congr eq_comm) eq_comm
  unfold step
  by_cases h : b ∈ (outgoing l r (target l r a)).erase (reverse a)
  · rw [if_pos h, if_pos (hm.mp h)]
    have he := (mem_outgoing l r).mp (mem_erase.mp h).2
    simpa [target, hr] using congrArg (fun v => ((degree l r v : ℚ) - 1)⁻¹) he.symm
  · rw [if_neg h, if_neg (mt hm.mpr h)]

def power (n : ℕ) : Matrix (Dart X) (Dart X) ℚ := step l r ^ n

theorem power_reverse (n : ℕ) (a b : Dart X) :
    power l r n a b = power l r n (reverse b) (reverse a) := by
  induction n generalizing a b with
  | zero => simp [power, Matrix.one_apply, eq_comm]
  | succ n ih =>
    unfold power at *
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp reverse (fun c =>
      (step l r ^ n) (reverse b) c * step l r c (reverse a))]
    apply sum_congr rfl
    intro c _
    rw [step_reverse l r a c, ih c b, mul_comm]

theorem power_row (h : ∀ v, 2 ≤ degree l r v) (n : ℕ) (a : Dart X) :
    ∑ b, power l r n a b = 1 := by
  induction n generalizing a with
  | zero => simp [power, Matrix.one_apply]
  | succ n ih =>
    simp only [power, pow_succ', Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum]
    change (∑ c, step l r a c * ∑ b, power l r n c b) = 1
    simpa only [ih, mul_one] using step_row l r h a

private theorem step_connect {a b : Dart X} (h : step l r a b ≠ 0) :
    source l r b = target l r a := by
  by_contra hn
  apply h
  simp [step, hn]

private theorem step_side {a b : Dart X} (h : step l r a b ≠ 0) :
    side b = !side a := by
  have he := step_connect l r h
  cases a <;> cases b <;> simp_all [source, target, reverse, side]

private theorem power_support {S : Dart X → Dart X → Prop}
    (hrefl : ∀ a, S a a) (htrans : ∀ {a b c}, S a b → S b c → S a c)
    (hs : ∀ a b, step l r a b ≠ 0 → S a b)
    (n : ℕ) {a b : Dart X} (h : power l r n a b ≠ 0) : S a b := by
  induction n generalizing a b with
  | zero =>
    by_cases hab : a = b
    · subst b
      exact hrefl _
    · simp [power, hab] at h
  | succ n ih =>
    classical
    by_contra hn
    apply h
    rw [power, pow_succ', Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    by_cases hc : step l r a c = 0
    · simp [hc]
    · have hz : power l r n c b = 0 := by
        by_contra hh
        exact hn (htrans (hs _ _ hc) (ih hh))
      rw [← power, hz, mul_zero]

private theorem power_side (n : ℕ) {a b : Dart X} (h : power l r n a b ≠ 0) :
    side b = (if Even n then side a else !side a) := by
  induction n generalizing a b with
  | zero =>
    by_cases hab : a = b
    · subst b
      simp
    · simp [power, hab] at h
  | succ n ih =>
    have hex : ∃ c, step l r a c ≠ 0 ∧ power l r n c b ≠ 0 := by
      by_contra! hn
      apply h
      rw [power, pow_succ', Matrix.mul_apply]
      apply sum_eq_zero
      intro c _
      by_cases hc : step l r a c = 0
      · simp [hc]
      · rw [← power, hn c hc, mul_zero]
    obtain ⟨c, hac, hcb⟩ := hex
    rw [ih hcb, step_side l r hac]
    by_cases hn : Even n <;> simp [Nat.even_add_one, hn]

/-- Total walk weight with the first-edge denominator removed. One initial
dart and 49 transitions give exactly 50 physical traversals. -/
def weight (x y : L) : ℚ :=
  ∑ a ∈ outgoing l r (.inl x),
    ∑ b ∈ univ.filter (fun b => target l r b = .inl y), power l r 49 a b

/-- Endpoint probabilities after a uniform first edge and 49 nonbacktracking steps. -/
def K : Matrix L L ℚ := fun x y => weight l r x y / leftDegree l r x

private theorem power_nonneg (n : ℕ) (a b : Dart X) : 0 ≤ power l r n a b := by
  induction n generalizing a b with
  | zero =>
    rw [power, pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [power, pow_succ', Matrix.mul_apply]
    apply sum_nonneg
    intro c _
    refine mul_nonneg ?_ (ih c b)
    unfold step
    split
    · rename_i hc
      have hr : reverse a ∈ outgoing l r (target l r a) := by simp [target]
      have hn : 1 ≤ degree l r (target l r a) := card_pos.mpr ⟨_, hr⟩
      exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hn))
    · exact le_rfl

theorem K_nonneg (x y : L) : 0 ≤ K l r x y := by
  unfold K
  exact div_nonneg (sum_nonneg fun a _ => sum_nonneg fun b _ =>
    power_nonneg l r 49 a b) (Nat.cast_nonneg _)

private theorem leftDegree_pos (h : ∀ v, 2 ≤ degree l r v) (x : L) :
    0 < leftDegree l r x := by
  unfold leftDegree
  exact_mod_cast (show 0 < degree l r (.inl x) from by have := h (.inl x); omega)

theorem K_row [Fintype L] (h : ∀ v, 2 ≤ degree l r v) (x : L) :
    ∑ y, K l r x y = 1 := by
  have hp := leftDegree_pos l r h x
  have hw : ∑ y, weight l r x y = leftDegree l r x := by
    unfold weight
    rw [sum_comm]
    have ha (a) (ham : a ∈ outgoing l r (.inl x)) :
        (∑ y : L, ∑ b ∈ univ.filter (fun b => target l r b = Sum.inl y),
          power l r 49 a b) = 1 := by
      rw [← power_row l r h 49 a]
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      cases b with
      | inl e =>
        have hz : power l r 49 a (.inl e) = 0 := by
          by_contra hh
          have hh' := power_side l r 49 hh
          have hsa : side a = false := by
            have := (mem_outgoing l r).mp ham
            cases a <;> simp_all [source, side]
          have hodd : ¬ Even (49 : ℕ) := by decide
          rw [if_neg hodd, hsa] at hh'
          cases (show false = true from hh')
        simp [hz]
      | inr e => simp [target, source, reverse, eq_comm]
    rw [sum_congr rfl ha]
    simp [leftDegree, degree]
  simp only [K, ← sum_div, hw, div_self (ne_of_gt hp)]

private theorem weight_symm (x y : L) : weight l r x y = weight l r y x := by
  let f (u v : L) (a b : Dart X) : ℚ :=
    if source l r a = Sum.inl u then
      if target l r b = Sum.inl v then power l r 49 a b else 0
    else 0
  have hw (u v : L) : weight l r u v = ∑ a, ∑ b, f u v a b := by
    simp [weight, outgoing, sum_filter, f, sum_ite_irrel]
  rw [hw, hw, sum_comm (f := fun a b => f y x a b)]
  rw [← Equiv.sum_comp reverse (fun b => ∑ a, f y x a b)]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp reverse (fun c => f y x c (reverse a))]
  apply sum_congr rfl
  intro b _
  have hr : reverse (reverse a) = a := by cases a <;> rfl
  by_cases ha : source l r a = Sum.inl x <;>
    by_cases hb : source l r (reverse b) = Sum.inl y <;>
    simp [f, ha, hb, target, hr, power_reverse l r 49 a b]

theorem K_reversible (x y : L) :
    leftDegree l r x * K l r x y = leftDegree l r y * K l r y x := by
  have hw (u v : L) : leftDegree l r u * K l r u v = weight l r u v := by
    by_cases h : leftDegree l r u = 0
    · have he : outgoing l r (.inl u) = ∅ := by
        apply card_eq_zero.mp
        simpa [leftDegree, degree] using h
      simp [h, weight, he]
    · simp [K, div_eq_mul_inv, mul_comm (leftDegree l r u), mul_assoc, inv_mul_cancel₀ h]
  rw [hw, hw, weight_symm]

/-- The actual join on physical labels. Its edges connect distinct labels in
a common left block or a common matched right block. -/
def joined : SimpleGraph X where
  Adj a b := a ≠ b ∧ (l a = l b ∨ r a = r b)
  symm := ⟨by intro a b h; simpa [eq_comm] using h⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

omit [Fintype X] in
private theorem joined_eq {a b : X} (h : l a = l b ∨ r a = r b) :
    (joined l r).connectedComponentMk a = (joined l r).connectedComponentMk b := by
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨hab, h⟩

private def label : Dart X → X := Sum.elim id id

private theorem step_joined {a b : Dart X} (h : step l r a b ≠ 0) :
    (joined l r).connectedComponentMk (label a) =
      (joined l r).connectedComponentMk (label b) := by
  have he := step_connect l r h
  apply joined_eq
  cases a <;> cases b <;> simp_all [source, target, reverse, label, eq_comm]

private theorem exists_left (h : ∀ v, 2 ≤ degree l r v) (x : L) : ∃ e, l e = x := by
  have hp : 0 < (outgoing l r (.inl x)).card := lt_of_lt_of_le (by decide) (h (.inl x))
  obtain ⟨a, ha⟩ := card_pos.mp hp
  have he := (mem_outgoing l r).mp ha
  cases a with
  | inl e => exact ⟨e, by simpa [source] using he⟩
  | inr e => simp [source] at he

/-- Component of any physical label incident to the left block. -/
def component (h : ∀ v, 2 ≤ degree l r v) (x : L) : (joined l r).ConnectedComponent :=
  (joined l r).connectedComponentMk (exists_left l r h x).choose

theorem component_eq (h : ∀ v, 2 ≤ degree l r v) (e : X) :
    component l r h (l e) = (joined l r).connectedComponentMk e :=
  joined_eq l r (Or.inl (exists_left l r h (l e)).choose_spec)

theorem component_surjective (h : ∀ v, 2 ≤ degree l r v) :
    Function.Surjective (component l r h) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ e => exact ⟨l e, component_eq l r h e⟩

theorem K_support (h : ∀ v, 2 ≤ degree l r v) {x y : L} (hxy : K l r x y ≠ 0) :
    component l r h x = component l r h y := by
  classical
  by_contra hn
  apply hxy
  unfold K weight
  rw [sum_eq_zero, zero_div]
  intro a ha
  apply sum_eq_zero
  intro b hb
  by_contra hc
  have hcomp := power_support l r (S := fun u v =>
    (joined l r).connectedComponentMk (label u) =
      (joined l r).connectedComponentMk (label v)) (fun _ => rfl)
    (fun {_ _ _} huv hvw => huv.trans hvw) (fun _ _ => step_joined l r) 49 hc
  have hax := (mem_outgoing l r).mp ha
  have hby := (mem_filter.mp hb).2
  apply hn
  cases a with
  | inl e =>
    cases b with
    | inl f => simp [target, source, reverse] at hby
    | inr f =>
      have he : l e = x := Sum.inl.inj hax
      have hf : l f = y := Sum.inl.inj hby
      rw [← he, ← hf, component_eq, component_eq]
      exact hcomp
  | inr e => simp [source] at hax

/-- Each actual joined component contributes at least one to the trace.
The proof works over the rationals by summing weighted squares within each
component. -/
theorem componentCount_le_trace [Fintype L] (h : ∀ v, 2 ≤ degree l r v) :
    (Nat.card (joined l r).ConnectedComponent : ℚ) ≤ Matrix.trace (K l r ^ 2) := by
  let c := component l r h
  let d := leftDegree l r
  let k := K l r
  let S (i : (joined l r).ConnectedComponent) := univ.filter (fun x => c x = i)
  let D (i : (joined l r).ConnectedComponent) := ∑ x ∈ S i, d x
  let : Fintype (joined l r).ConnectedComponent := Fintype.ofFinite _
  have hp (i) : 0 < D i := by
    obtain ⟨x, hx⟩ := component_surjective l r h i
    apply sum_pos'
    · exact fun y _ => (leftDegree_pos l r h y).le
    · exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, leftDegree_pos l r h x⟩
  have hz (x y : L) (hn : c x ≠ c y) : k x y = 0 := by
    by_contra hh
    exact hn (K_support l r h hh)
  have hrow (i) (x : L) (hx : x ∈ S i) : ∑ y ∈ S i, k x y = 1 := by
    rw [← K_row l r h x]
    apply sum_subset (subset_univ _)
    intro y _ hy
    apply hz
    intro he
    exact hy (mem_filter.mpr ⟨mem_univ _, he.symm.trans (mem_filter.mp hx).2⟩)
  have hterm (i) (x y : L) :
      2 * (d x / D i) * k x y - (d x / D i) * (d y / D i) ≤ k x y * k y x := by
    have hd : 0 < d y := leftDegree_pos l r h y
    have hb : d x * k x y = d y * k y x := K_reversible l r x y
    have hrev : k y x = d x / d y * k x y := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (ne_of_gt hd)).2
      linear_combination -hb
    rw [hrev]
    have hs := mul_nonneg (div_nonneg (leftDegree_pos l r h x).le hd.le)
      (sq_nonneg (k x y - d y / D i))
    have hid : d x / d y * (k x y - d y / D i) ^ 2 =
        k x y * (d x / d y * k x y) -
          (2 * (d x / D i) * k x y - (d x / D i) * (d y / D i)) := by
      field_simp [ne_of_gt hd, ne_of_gt (hp i)]
      ring
    rw [hid] at hs
    linarith
  have hbound (i) (x : L) (hx : x ∈ S i) :
      d x / D i ≤ ∑ y, k x y * k y x := by
    have hh := sum_le_sum (s := S i) (fun y _ => hterm i x y)
    rw [sum_sub_distrib, ← mul_sum, hrow i x hx, mul_one, ← mul_sum, ← sum_div] at hh
    change 2 * (d x / D i) - (d x / D i) * (D i / D i) ≤ _ at hh
    rw [div_self (ne_of_gt (hp i)), mul_one, two_mul, add_sub_cancel_right] at hh
    rwa [sum_subset (subset_univ (S i)) (fun y _ hy => by
      have hn : c x ≠ c y := fun he => hy (mem_filter.mpr
        ⟨mem_univ _, he.symm.trans (mem_filter.mp hx).2⟩)
      simp [hz x y hn])] at hh
  rw [Nat.card_eq_fintype_card, Matrix.trace, pow_two]
  change _ ≤ ∑ x, ∑ y, k x y * k y x
  rw [← sum_fiberwise_of_maps_to (g := c) (fun _ _ => mem_univ _)]
  calc
    (Fintype.card (joined l r).ConnectedComponent : ℚ) = ∑ _ : (joined l r).ConnectedComponent, (1 : ℚ) := by simp
    _ ≤ ∑ i, ∑ x ∈ S i, ∑ y, k x y * k y x := by
      apply sum_le_sum
      intro i _
      have hh := sum_le_sum (s := S i) (hbound i)
      rw [← sum_div] at hh
      change D i / D i ≤ _ at hh
      simpa [ne_of_gt (hp i)] using hh

/-- The trace bound for a matching between two separately indexed stub sets. -/
theorem matched_componentCount_le_trace [Fintype L] (rightBlock : Y → R) (e : X ≃ Y)
    (h : ∀ v, 2 ≤ degree l (matchedRight rightBlock e) v) :
    (Nat.card (joined l (matchedRight rightBlock e)).ConnectedComponent : ℚ) ≤
      Matrix.trace (K l (matchedRight rightBlock e) ^ 2) :=
  componentCount_le_trace l (matchedRight rightBlock e) h

#print axioms K_nonneg
#print axioms K_row
#print axioms K_reversible
#print axioms K_support
#print axioms componentCount_le_trace
#print axioms matched_componentCount_le_trace

end

end HelfgottNonbacktrackingKernel
