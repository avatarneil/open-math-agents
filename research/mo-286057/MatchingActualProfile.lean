import MatchingUniformMoments
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Actual uniform matchings: insertion/deletion and the component law

Blue perfect matchings are fixed-point-free involutions `Matching α`. The red
matching is a permutation `r`, and alternating structure is read off the
two-step permutation `step b r = b ∘ r`. Its orbit count `orbits` is twice the
number of alternating components (`MatchingCycleClassification`: each component
is two `b ∘ r`-orbits exchanged by red), so `comps b r = orbits (step b r) / 2`.

## Contents (all `sorry`-free; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `insEquiv : Matching α × Option α ≃ Matching (α ⊕ Bool)` (**deletion/insertion
  bijection**). The new red pair `inr false — inr true` is either a new blue
  pair (`none`), or the blue edge `v — b v` is rerouted through it (`some v`).
* `orbits_ins_none`, `orbits_ins_some`: `none` adds two fixed points of `b ∘ r`
  (a new 2-vertex component); `some v` inserts one vertex into each of the two
  `b ∘ r`-orbits of `v`'s component, so the orbit count is unchanged. The
  generic tool is `orbits_eq` (orbit transport through a simulation and a
  retraction).
* `sum_pow_comps_sum` (**Chinese-restaurant step**):
  `∑_B x^{K(B)} = (x + |α|) ∑_b x^{K(b)}` over matchings of `α ⊕ Bool` vs `α`.
* On `Fin m × Bool` with `redFin` (= `MatchingCyclePartition.red` up to `rfl`):
  `sum_pow_components : ∑_B x^{K(B)} = ∏_{k<m} (x + 2k)` and
  `card_matching_fin : |M_m| = ∏_{k<m} (2k+1) = (2m-1)!!`.
* `components_pgf_eq_law`, `components_prob_eq_law` (**bridge for the cycle
  count**): the number of alternating components of a uniform blue matching has
  exactly the law of `∑_j C_j` under `MatchingUniformMoments.law m`. Ingredients:
  `partitionSum_ewens : Z_m(x/(2j)) = ∏_{k<m}(x+2k)/(2^m m!)` and
  `centralMoment_eq_ewens : h_m = ∏_{k<m}(2k+1)/(2^m m!)`.

## Not proved here

The full profile law (`#{B : profile = c} = 2^m m! ∏ (1/(2j))^{c_j}/c_j!`). The
same bijection gives the profile recursion — `some v` turns a component of
half-length `j` into one of half-length `j+1` (`2j` choices of `v` per such
component) — but tracking the orbit *sizes*, rather than their number, under
`insEquiv` is not formalized.
-/

namespace MatchingActualProfile

open Equiv Equiv.Perm
open scoped BigOperators

variable {α : Type*}

/-- Perfect matchings on `α`: fixed-point-free involutions. -/
def Matching (α : Type*) := {b : α → α // Function.Involutive b ∧ ∀ x, b x ≠ x}

noncomputable instance [Fintype α] : Fintype (Matching α) := by
  classical
  unfold Matching
  infer_instance

section Insert

variable [DecidableEq α]

/-- Insert the new red pair `inr false, inr true`. With `none` it is a new blue
pair; with `some v` the blue edge `v — b v` is cut and rerouted through it. -/
def insFun (b : α → α) : Option α → α ⊕ Bool → α ⊕ Bool
  | none, .inl x => .inl (b x)
  | none, .inr c => .inr (!c)
  | some v, .inl x => if x = v then .inr false else if x = b v then .inr true else .inl (b x)
  | some v, .inr false => .inl v
  | some v, .inr true => .inl (b v)

theorem insFun_involutive (b : Matching α) (o : Option α) :
    Function.Involutive (insFun b.1 o) := by
  obtain ⟨b, hb, hb0⟩ := b
  rcases o with _ | v
  · rintro (x | c)
    · simp [insFun, hb x]
    · simp [insFun]
  · have hv : b v ≠ v := hb0 v
    rintro (x | c)
    · by_cases h1 : x = v
      · subst h1; simp [insFun]
      · by_cases h2 : x = b v
        · subst h2; simp [insFun, hv]
        · have h3 : b x ≠ v := fun h => h2 (by rw [← h, hb])
          have h4 : b x ≠ b v := fun h => h1 (hb.injective h)
          simp [insFun, h1, h2, h3, h4, hb x]
    · cases c <;> simp [insFun, hv]

theorem insFun_ne_self (b : Matching α) (o : Option α) (y : α ⊕ Bool) :
    insFun b.1 o y ≠ y := by
  obtain ⟨b, hb, hb0⟩ := b
  rcases o with _ | v <;> rcases y with x | c
  · simpa [insFun] using hb0 x
  · cases c <;> simp [insFun]
  · simp only [insFun]
    split_ifs <;> simp [hb0 x]
  · cases c <;> simp [insFun]

def ins (p : Matching α × Option α) : Matching (α ⊕ Bool) :=
  ⟨insFun p.1.1 p.2, insFun_involutive p.1 p.2, insFun_ne_self p.1 p.2⟩

theorem ins_injective : Function.Injective (ins (α := α)) := by
  rintro ⟨⟨b, hb, hb0⟩, o⟩ ⟨⟨b', hb', hb0'⟩, o'⟩ h
  have h' : ∀ y, insFun b o y = insFun b' o' y := fun y => congrArg (fun B : Matching _ => B.1 y) h
  rcases o with _ | v <;> rcases o' with _ | v'
  · have : b = b' := funext fun x => by simpa [insFun] using h' (.inl x)
    subst this; rfl
  · simpa [insFun] using h' (.inr false)
  · simpa [insFun] using h' (.inr false)
  · have hvv : v = v' := by simpa [insFun] using h' (.inr false)
    subst hvv
    have hbv : b v = b' v := by simpa [insFun] using h' (.inr true)
    have : b = b' := by
      funext x
      by_cases h1 : x = v
      · subst h1; exact hbv
      · by_cases h2 : x = b v
        · subst h2; rw [hb, hbv, hb']
        · have h2' : x ≠ b' v := hbv ▸ h2
          simpa [insFun, h1, h2, h2'] using h' (.inl x)
    subst this; rfl

/-- Read the left value, with a default. -/
def getL (d : α) : α ⊕ Bool → α
  | .inl y => y
  | .inr _ => d

theorem ins_surjective : Function.Surjective (ins (α := α)) := by
  rintro ⟨B, hB, hB0⟩
  rcases hf : B (.inr false) with v | c
  · -- the new red pair is cut: `inr false ↦ inl v`
    have hvB : B (.inl v) = .inr false := by rw [← hf, hB]
    rcases ht : B (.inr true) with w | c
    · have hwB : B (.inl w) = .inr true := by rw [← ht, hB]
      have hvw : v ≠ w := by
        rintro rfl; rw [hvB] at hwB; cases hwB
      have hleft : ∀ x, x ≠ v → x ≠ w → ∃ y, B (.inl x) = .inl y := by
        intro x hxv hxw
        rcases hx : B (.inl x) with y | c
        · exact ⟨y, rfl⟩
        · cases c
          · have := congrArg B hx; rw [hB, hf] at this; exact absurd (Sum.inl_injective this) hxv
          · have := congrArg B hx; rw [hB, ht] at this; exact absurd (Sum.inl_injective this) hxw
      let b : α → α := fun x => if x = v then w else if x = w then v else getL x (B (.inl x))
      have hbx : ∀ x, x ≠ v → x ≠ w → B (.inl x) = .inl (b x) := by
        intro x hxv hxw
        obtain ⟨y, hy⟩ := hleft x hxv hxw
        simp [b, hxv, hxw, hy, getL]
      have hbv : b v = w := by simp [b]
      have hbw : b w = v := by simp [b, hvw.symm]
      have hbinv : Function.Involutive b := by
        intro x
        by_cases hxv : x = v
        · subst hxv; rw [hbv, hbw]
        · by_cases hxw : x = w
          · subst hxw; rw [hbw, hbv]
          · have h1 := hbx x hxv hxw
            have hyv : b x ≠ v := by
              intro h; rw [h] at h1; exact absurd (hB.injective (h1.trans hf.symm)) (by simp)
            have hyw : b x ≠ w := by
              intro h; rw [h] at h1; exact absurd (hB.injective (h1.trans ht.symm)) (by simp)
            have h2 := hbx (b x) hyv hyw
            rw [← h1, hB] at h2
            exact (Sum.inl_injective h2).symm
      have hb0 : ∀ x, b x ≠ x := by
        intro x
        by_cases hxv : x = v
        · subst hxv; rw [hbv]; exact hvw.symm
        · by_cases hxw : x = w
          · subst hxw; rw [hbw]; exact hvw
          · intro h; have := hbx x hxv hxw; rw [h] at this; exact hB0 _ this
      refine ⟨(⟨b, hbinv, hb0⟩, some v), ?_⟩
      apply Subtype.ext
      funext y
      rcases y with x | c
      · change insFun b (some v) (.inl x) = B (.inl x)
        by_cases hxv : x = v
        · subst hxv; simp [insFun, hvB]
        · by_cases hxw : x = w
          · subst hxw; simp [insFun, hxv, hbv, hwB]
          · have hxw' : x ≠ b v := by rw [hbv]; exact hxw
            simp [insFun, hxv, hxw', hbx x hxv hxw]
      · cases c
        · simp [ins, insFun, hf]
        · change insFun b (some v) (.inr true) = B (.inr true)
          simp [insFun, hbv, ht]
    · exfalso
      cases c
      · have := congrArg B ht; rw [hB, hf] at this; cases this
      · exact hB0 _ ht
  · -- the new red pair is a blue pair
    have hc : c = true := by
      cases c
      · exact absurd hf (hB0 _)
      · rfl
    subst hc
    have ht : B (.inr true) = .inr false := by rw [← hf, hB]
    have hleft : ∀ x, ∃ y, B (.inl x) = .inl y := by
      intro x
      rcases hx : B (.inl x) with y | c
      · exact ⟨y, rfl⟩
      · cases c
        · have := congrArg B hx; rw [hB, hf] at this; cases this
        · have := congrArg B hx; rw [hB, ht] at this; cases this
    let b : α → α := fun x => getL x (B (.inl x))
    have hbx : ∀ x, B (.inl x) = .inl (b x) := by
      intro x
      obtain ⟨y, hy⟩ := hleft x
      simp [b, hy, getL]
    have hbinv : Function.Involutive b := by
      intro x
      have h := hbx (b x)
      rw [← hbx x, hB] at h
      exact (Sum.inl_injective h).symm
    have hb0 : ∀ x, b x ≠ x := by
      intro x h; have := hbx x; rw [h] at this; exact hB0 _ this
    refine ⟨(⟨b, hbinv, hb0⟩, none), ?_⟩
    apply Subtype.ext
    funext y
    rcases y with x | c
    · exact (hbx x).symm
    · cases c
      · exact hf.symm
      · exact ht.symm

/-- **Deletion/insertion bijection.** Matchings on `α ⊕ Bool` correspond to a
matching on `α` with either a new blue pair or one of `|α|` rerouting sites. -/
noncomputable def insEquiv : Matching α × Option α ≃ Matching (α ⊕ Bool) :=
  Equiv.ofBijective ins ⟨ins_injective, ins_surjective⟩

end Insert

section Orbits

/-- Number of orbits of a permutation (fixed points included). -/
noncomputable def orbits {β : Type*} (σ : Perm β) : ℕ := Nat.card (Quotient (SameCycle.setoid σ))

theorem sc_one {β : Type*} (f : Perm β) (x : β) : f.SameCycle x (f x) := ⟨1, by simp⟩

theorem sc_two {β : Type*} (f : Perm β) (x : β) : f.SameCycle x (f (f x)) :=
  (sc_one f x).trans (sc_one f (f x))

/-- A map along which each step is simulated by some path transports orbits. -/
theorem sameCycle_map {β γ : Type*} [Finite β] {σ : Perm β} {τ : Perm γ} (e : β → γ)
    (h : ∀ x, τ.SameCycle (e x) (e (σ x))) {x x' : β} (hx : σ.SameCycle x x') :
    τ.SameCycle (e x) (e x') := by
  obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
  clear hx
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (h _)

/-- **Orbit transport.** If `σ`-steps are simulated through `e`, `τ`-steps are
simulated through `p`, `p ∘ e = id`, and every point is in the orbit of `e (p y)`,
the orbit counts agree. -/
theorem orbits_eq {β γ : Type*} [Finite β] [Finite γ] (σ : Perm β) (τ : Perm γ)
    (e : β → γ) (p : γ → β) (hpe : ∀ x, p (e x) = x)
    (h1 : ∀ x, τ.SameCycle (e x) (e (σ x))) (h2 : ∀ y, σ.SameCycle (p y) (p (τ y)))
    (h3 : ∀ y, τ.SameCycle y (e (p y))) : orbits σ = orbits τ := by
  unfold orbits
  apply Nat.card_congr
  refine
    { toFun := Quotient.map e (fun _ _ h => sameCycle_map e h1 h)
      invFun := Quotient.map p (fun _ _ h => sameCycle_map p h2 h)
      left_inv := ?_
      right_inv := ?_ }
  · intro q; induction q using Quotient.ind; simp [Quotient.map_mk, hpe]
  · intro q; induction q using Quotient.ind with
    | _ y =>
      simp only [Quotient.map_mk]
      exact Quotient.sound (h3 y).symm

/-- Adding fixed points on a second summand adds their number of orbits. -/
theorem orbits_sumCongr_one {β γ : Type*} [Finite β] [Finite γ] (σ : Perm β) :
    orbits (Perm.sumCongr σ (1 : Perm γ)) = orbits σ + Nat.card γ := by
  have hpow : ∀ n : ℕ, (Perm.sumCongr σ (1 : Perm γ)) ^ n = Perm.sumCongr (σ ^ n) 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, Perm.sumCongr_mul, pow_succ, one_mul]
  have key : ∀ y y' : β ⊕ γ, (Perm.sumCongr σ (1 : Perm γ)).SameCycle y y' →
      Sum.elim (fun x => Sum.inl (Quotient.mk (SameCycle.setoid σ) x)) (fun c => Sum.inr c) y =
      Sum.elim (fun x => Sum.inl (Quotient.mk (SameCycle.setoid σ) x)) (fun c => Sum.inr c) y' := by
    intro y y' h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [hpow]
    rcases y with x | c
    · simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.inl.injEq]
      exact Quotient.sound ⟨n, by simp⟩
    · simp
  unfold orbits
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine
    { toFun := Quotient.lift _ key
      invFun := Sum.elim
        (Quotient.map Sum.inl (fun _ _ h => sameCycle_map (τ := Perm.sumCongr σ (1 : Perm γ))
          Sum.inl (fun x => ⟨1, by simp⟩) h))
        (fun c => Quotient.mk _ (Sum.inr c))
      left_inv := ?_
      right_inv := ?_ }
  · intro q; induction q using Quotient.ind with
    | _ y => rcases y with x | c <;> rfl
  · rintro (q | c)
    · induction q using Quotient.ind; rfl
    · rfl

end Orbits

section Step

/-- The two-step permutation `x ↦ b (r x)` (red, then blue). -/
def step {β : Type*} (b : Matching β) (r : Perm β) : Perm β where
  toFun x := b.1 (r x)
  invFun x := r.symm (b.1 x)
  left_inv x := by simp [b.2.1 (r x)]
  right_inv x := by simp [b.2.1 x]

@[simp] theorem step_apply {β : Type*} (b : Matching β) (r : Perm β) (x : β) :
    step b r x = b.1 (r x) := rfl

/-- Negation on `Bool` as a permutation. -/
def notPerm : Perm Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The red matching extended by the new red pair `inr false — inr true`. -/
def redExt (r : Perm α) : Perm (α ⊕ Bool) := Perm.sumCongr r notPerm

variable [DecidableEq α]

theorem step_ins_none (b : Matching α) (r : Perm α) :
    step (ins (b, none)) (redExt r) = Perm.sumCongr (step b r) 1 := by
  ext y
  rcases y with x | c
  · rfl
  · cases c <;> rfl

/-- A new blue pair parallel to the new red pair adds two two-step orbits. -/
theorem orbits_ins_none [Finite α] (b : Matching α) (r : Perm α) :
    orbits (step (ins (b, none)) (redExt r)) = orbits (step b r) + 2 := by
  rw [step_ins_none, orbits_sumCongr_one]; simp

/-- Rerouting a blue edge through the new red pair inserts one new vertex into each
of two existing two-step orbits, so the orbit count is unchanged. -/
theorem orbits_ins_some [Finite α] (b : Matching α) (r : Perm α) (v : α) :
    orbits (step b r) = orbits (step (ins (b, some v)) (redExt r)) := by
  set F := step (ins (b, some v)) (redExt r) with hFdef
  have hFl : ∀ x, F (.inl x) = insFun b.1 (some v) (.inl (r x)) := fun _ => rfl
  have hF0 : F (.inr false) = .inl (b.1 v) := rfl
  have hF1 : F (.inr true) = .inl v := rfl
  let p : α ⊕ Bool → α := Sum.elim id (fun c => if c then v else b.1 v)
  apply orbits_eq (step b r) F Sum.inl p (fun _ => rfl)
  · intro x
    change F.SameCycle (.inl x) (.inl (b.1 (r x)))
    by_cases h1 : r x = v
    · have e1 : F (.inl x) = .inr false := by rw [hFl]; simp [insFun, h1]
      have e2 : F (F (.inl x)) = .inl (b.1 (r x)) := by rw [e1, hF0, h1]
      rw [← e2]; exact sc_two F _
    · by_cases h2 : r x = b.1 v
      · have e1 : F (.inl x) = .inr true := by rw [hFl]; simp [insFun, h2, b.2.2 v]
        have e2 : F (F (.inl x)) = .inl (b.1 (r x)) := by rw [e1, hF1, h2, b.2.1]
        rw [← e2]; exact sc_two F _
      · have e1 : F (.inl x) = .inl (b.1 (r x)) := by rw [hFl]; simp [insFun, h1, h2]
        rw [← e1]; exact sc_one F _
  · rintro (x | c)
    · have e : p (F (.inl x)) = step b r x := by
        rw [hFl, step_apply]
        by_cases h1 : r x = v
        · simp [insFun, h1, p]
        · by_cases h2 : r x = b.1 v
          · simp [insFun, h2, p, b.2.1 v, b.2.2 v]
          · simp [insFun, h1, h2, p]
      rw [e]; exact sc_one _ _
    · cases c
      · rw [hF0]; exact SameCycle.refl _ _
      · rw [hF1]; exact SameCycle.refl _ _
  · rintro (x | c)
    · exact SameCycle.refl _ _
    · cases c
      · change F.SameCycle _ (.inl (b.1 v)); rw [← hF0]; exact sc_one F _
      · change F.SameCycle _ (.inl v); rw [← hF1]; exact sc_one F _

end Step

section Count

/-- The cycle statistic: number of alternating components, i.e. half the number
of two-step orbits. -/
noncomputable def comps {β : Type*} (b : Matching β) (r : Perm β) : ℕ := orbits (step b r) / 2

variable [DecidableEq α] [Fintype α]

/-- `|M(α ⊕ Bool)| = (|α| + 1) |M(α)|`. -/
theorem card_matching_sum : Fintype.card (Matching (α ⊕ Bool)) =
    Fintype.card (Matching α) * (Fintype.card α + 1) := by
  rw [← Fintype.card_congr (insEquiv (α := α)), Fintype.card_prod, Fintype.card_option]

theorem comps_ins_none (b : Matching α) (r : Perm α) :
    comps (ins (b, none)) (redExt r) = comps b r + 1 := by
  unfold comps; rw [orbits_ins_none]; omega

theorem comps_ins_some (b : Matching α) (r : Perm α) (v : α) :
    comps (ins (b, some v)) (redExt r) = comps b r := by
  unfold comps; rw [← orbits_ins_some]

/-- **Chinese-restaurant step.** Adding the red pair multiplies the component
generating function by `x + |α|`. -/
theorem sum_pow_comps_sum {R : Type*} [CommSemiring R] (r : Perm α) (x : R) :
    (∑ B : Matching (α ⊕ Bool), x ^ comps B (redExt r)) =
      (x + Fintype.card α) * ∑ b : Matching α, x ^ comps b r := by
  rw [← (insEquiv (α := α)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_option]
  change x ^ comps (ins (b, none)) (redExt r) + ∑ v, x ^ comps (ins (b, some v)) (redExt r) = _
  simp only [comps_ins_none, comps_ins_some, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Count

section Transport

/-- Conjugate a matching along an equivalence. -/
def conj {β γ : Type*} (e : β ≃ γ) (b : Matching β) : Matching γ :=
  ⟨fun y => e (b.1 (e.symm y)), fun y => by simp [b.2.1 _], fun y h => by
    apply b.2.2 (e.symm y); apply e.injective; simpa using h⟩

/-- Conjugation as an equivalence of matching types. -/
def conjEquiv {β γ : Type*} (e : β ≃ γ) : Matching β ≃ Matching γ where
  toFun := conj e
  invFun := conj e.symm
  left_inv b := Subtype.ext (funext fun x => by simp [conj])
  right_inv b := Subtype.ext (funext fun x => by simp [conj])

theorem orbits_conj {β γ : Type*} [Finite β] [Finite γ] (e : β ≃ γ) (r : Perm β) (r' : Perm γ)
    (he : ∀ x, e (r x) = r' (e x)) (b : Matching β) :
    orbits (step b r) = orbits (step (conj e b) r') := by
  have key : ∀ x, step (conj e b) r' (e x) = e (step b r x) := by
    intro x
    change e (b.1 (e.symm (r' (e x)))) = e (b.1 (r x))
    rw [← he, e.symm_apply_apply]
  apply orbits_eq _ _ e e.symm (by simp)
  · intro x; rw [← key]; exact sc_one _ _
  · intro y
    have := key (e.symm y)
    rw [e.apply_symm_apply] at this
    rw [this, e.symm_apply_apply]; exact sc_one _ _
  · intro y; rw [e.apply_symm_apply]

/-- The canonical red matching on `Fin m × Bool`. -/
def redFin (m : ℕ) : Perm (Fin m × Bool) :=
  ⟨fun x => (x.1, !x.2), fun x => (x.1, !x.2), fun x => by simp, fun x => by simp⟩

@[simp] theorem redFin_apply (m : ℕ) (x : Fin m × Bool) : redFin m x = (x.1, !x.2) := rfl

/-- `Fin (m+1) × Bool` is `Fin m × Bool` plus the last red pair. -/
def finSplit (m : ℕ) : Fin (m + 1) × Bool ≃ (Fin m × Bool) ⊕ Bool where
  toFun x := Fin.lastCases (motive := fun _ => (Fin m × Bool) ⊕ Bool) (.inr x.2)
    (fun i => .inl (i, x.2)) x.1
  invFun := Sum.elim (fun y => (y.1.castSucc, y.2)) (fun c => (Fin.last m, c))
  left_inv := by
    rintro ⟨i, c⟩
    induction i using Fin.lastCases <;> simp
  right_inv := by
    rintro (⟨i, c⟩ | c) <;> simp

theorem finSplit_red (m : ℕ) (x : Fin (m + 1) × Bool) :
    finSplit m (redFin (m + 1) x) = redExt (redFin m) (finSplit m x) := by
  rcases x with ⟨i, c⟩
  induction i using Fin.lastCases <;> simp [finSplit, redExt, notPerm]

/-- Components of a matching against the canonical red matching. -/
noncomputable def components {m : ℕ} (b : Matching (Fin m × Bool)) : ℕ := comps b (redFin m)

instance : Unique (Matching (Fin 0 × Bool)) where
  default := ⟨id, fun _ => rfl, fun x => (Fin.elim0 x.1)⟩
  uniq _ := Subtype.ext (funext fun x => Fin.elim0 x.1)

theorem orbits_fin_zero (σ : Perm (Fin 0 × Bool)) : orbits σ = 0 := by
  unfold orbits
  have : IsEmpty (Fin 0 × Bool) := inferInstance
  exact Nat.card_of_isEmpty

/-- **Component law of a uniform matching (unnormalized).** For the canonical
red matching on `2m` vertices, `∑_B x^{K(B)} = ∏_{k<m} (x + 2k)`. -/
theorem sum_pow_components {R : Type*} [CommSemiring R] (m : ℕ) (x : R) :
    (∑ B : Matching (Fin m × Bool), x ^ components B) =
      ∏ k ∈ Finset.range m, (x + 2 * k) := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp [components, comps, orbits_fin_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, mul_comm]
    have h := sum_pow_comps_sum (α := Fin m × Bool) (redFin m) x
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    rw [← (conjEquiv (finSplit m)).symm.sum_comp] at *
    calc _ = ∑ B : Matching ((Fin m × Bool) ⊕ Bool), x ^ comps B (redExt (redFin m)) := by
            refine Fintype.sum_congr _ _ fun B => ?_
            unfold components comps
            rw [orbits_conj (finSplit m).symm (redExt (redFin m)) (redFin (m + 1))]
            · rfl
            · intro y
              apply (finSplit m).injective
              rw [finSplit_red]; simp
      _ = _ := by rw [h]; push_cast; ring_nf; rfl

/-- **Double-factorial count.** `|M(Fin m × Bool)| = ∏_{k<m} (2k+1) = (2m-1)!!`. -/
theorem card_matching_fin (m : ℕ) :
    Fintype.card (Matching (Fin m × Bool)) = ∏ k ∈ Finset.range m, (2 * k + 1) := by
  have h := sum_pow_components (R := ℕ) m 1
  simp only [one_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun k _ => by simp only [Nat.cast_id]; ring

end Transport

section Law

open MatchingUniformMoments

/-- Number of cycles `∑ c_j` of a profile. -/
def size (c : ℕ →₀ ℕ) : ℕ := c.sum fun _ n => n

/-- `∏_{k<m} (x+2k) / (2^m m!)`, the Ewens-type normalizer. -/
noncomputable def ewens (x : ℚ) (m : ℕ) : ℚ :=
  (∏ k ∈ Finset.range m, (x + 2 * k)) / (2 ^ m * (m.factorial : ℚ))

theorem ewens_step (x : ℚ) (n : ℕ) :
    ((n : ℚ) + 1) * ewens x (n + 1) = (x / 2 + n) * ewens x n := by
  unfold ewens
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  push_cast
  have h1 : ((n.factorial : ℚ)) ≠ 0 := by positivity
  field_simp

theorem ewens_recurrence (x : ℚ) (n : ℕ) :
    (n : ℚ) * ewens x n = (x / 2) * ∑ i ∈ Finset.range n, ewens x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    push_cast
    rw [ewens_step]; ring

/-- `Z_m` for the intensities `x/(2j)` is `∏_{k<m}(x+2k)/(2^m m!)`. -/
theorem partitionSum_ewens (x : ℚ) (m : ℕ) :
    partitionSum (fun j => x * matchingLam j) m = ewens x m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [partitionSum_zero]; simp [ewens]
    · have hrec := partitionSum_recurrence (fun j => x * matchingLam j) m
      have hsum : (∑ j ∈ Finset.Icc 1 m, (j : ℚ) * (x * matchingLam j) *
            partitionSum (fun j => x * matchingLam j) (m - j))
          = (x / 2) * ∑ i ∈ Finset.range m, ewens x i := by
        rw [Finset.mul_sum]
        have : ∀ j ∈ Finset.Icc 1 m, (j : ℚ) * (x * matchingLam j) *
            partitionSum (fun j => x * matchingLam j) (m - j) = (x / 2) * ewens x (m - j) := by
          intro j hj
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          rw [ih (m - j) (by omega), matchingLam]
          have : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
          field_simp
        rw [Finset.sum_congr rfl this]
        apply Finset.sum_nbij' (fun j => m - j) (fun i => m - i)
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro i hi; simp only [Finset.mem_range] at hi; omega
        · intro j _; rfl
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      apply mul_left_cancel₀ hm'
      rw [hrec, hsum, ewens_recurrence]

theorem centralMoment_eq_ewens (m : ℕ) : centralMoment m = ewens 1 m := by
  induction m with
  | zero => simp [centralMoment, ewens]
  | succ n ih =>
    have h1 := centralMoment_step n
    have h2 := ewens_step 1 n
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [h1, h2, ih]; ring

theorem weight_smul (x : ℚ) (lam : ℕ → ℚ) (c : ℕ →₀ ℕ) :
    weight (fun j => x * lam j) c = x ^ size c * weight lam c := by
  unfold weight size Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [mul_pow, mul_div_assoc]

/-- **Component law of a uniform matching.** For a uniformly random blue perfect
matching on `Fin m × Bool` against the canonical red matching, the probability
generating function of the number of alternating components equals that of
`∑ⱼ Cⱼ` under the profile law `MatchingUniformMoments.law m`. -/
theorem components_pgf_eq_law (m : ℕ) (x : ℚ) :
    (∑ B : Matching (Fin m × Bool), x ^ components B) /
        (Fintype.card (Matching (Fin m × Bool)) : ℚ) =
      ∑ c ∈ profiles m, law m c * x ^ size c := by
  have hnum := sum_pow_components (R := ℚ) m x
  have hden : (Fintype.card (Matching (Fin m × Bool)) : ℚ) =
      ∏ k ∈ Finset.range m, (1 + 2 * (k : ℚ)) := by
    rw [card_matching_fin]; push_cast
    exact Finset.prod_congr rfl fun k _ => by ring
  have hrhs : (∑ c ∈ profiles m, law m c * x ^ size c) = ewens x m / ewens 1 m := by
    unfold law
    rw [← partitionSum_ewens, ← centralMoment_eq_ewens, partitionSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [weight_smul]; ring
  rw [hrhs, hnum, hden]
  unfold ewens
  have h1 : (2 : ℚ) ^ m * (m.factorial : ℚ) ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ h1]

/-- The same statement as an identity of probabilities: for each `k`,
`P(K = k)` for a uniform matching equals `P(∑ C_j = k)` under `law m`. -/
theorem components_prob_eq_law (m k : ℕ) :
    ((Finset.univ.filter fun B : Matching (Fin m × Bool) => components B = k).card : ℚ) /
        (Fintype.card (Matching (Fin m × Bool)) : ℚ) =
      ∑ c ∈ (profiles m).filter (fun c => size c = k), law m c := by
  have hP : (∑ B : Matching (Fin m × Bool),
        Polynomial.C (1 / (Fintype.card (Matching (Fin m × Bool)) : ℚ)) *
          Polynomial.X ^ components B) =
      ∑ c ∈ profiles m, Polynomial.C (law m c) * Polynomial.X ^ size c := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← components_pgf_eq_law, Finset.sum_div]
    exact Finset.sum_congr rfl fun B _ => by ring
  have hk := congrArg (fun p : Polynomial ℚ => p.coeff k) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hk
  simp only [mul_ite, mul_one, mul_zero, eq_comm (a := k)] at hk
  rw [Finset.sum_filter, ← hk, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

end Law

end MatchingActualProfile
