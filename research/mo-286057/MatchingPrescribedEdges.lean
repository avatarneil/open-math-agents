import MatchingActualProfile
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Prescribed edges in a uniform matching: the reference moment formula

Direct route to the sharp moment formula, independent of profile insertion or
cycle-profile counting.

Blue matchings are `MatchingActualProfile.Matching` (fixed-point-free
involutions). Fix an abstract perfect matching `C` on a finite type `β` and an
injection `e : β ↪ α`. The blue matchings `B` of `α` that *extend* `C` along `e`
(`B (e x) = e (C x)` for all `x`) are in bijection with arbitrary matchings of
the complement `(range e)ᶜ`:

* `extendEquiv : {B : Matching (β ⊕ S) // ∀ x, B (inl x) = inl (C x)} ≃ Matching S`
  (`B ↦ B|_S`, inverse `b ↦ Sum.map C b`);
* `card_extending : #{B : Matching α | B ∘ e = e ∘ C} = |Matching (range e)ᶜ|`.

On `Fin m × Bool` with `t ≤ m`, the complement has `2(m-t)` points, so by
`MatchingActualProfile.card_matching_fin`:

* `card_extending_fin : #{B | B ∘ e = e ∘ C} = ∏_{k<m-t} (2k+1)` for **every**
  injection `e : Fin t × Bool ↪ Fin m × Bool` (no red condition needed);
* `prob_extending_fin : #{B | B ∘ e = e ∘ C} / |M_m| = ∏_{i<t} (2(m-i)-1)⁻¹`.

Red-preserving embeddings of `(Fin t × Bool, redFin t)` into
`(Fin m × Bool, redFin m)`:

* `redEmbEquiv : RedEmb t m ≃ (Fin t ↪ Fin m) × (Fin t → Bool)`;
* `card_redEmb : |RedEmb t m| = m.descFactorial t * 2^t`.

Combined (first moment of the number of red/blue-preserving copies of the
prescribed two-coloured graph `(redFin t, C)` in `(redFin m, uniform B)`):

* `sum_card_compatible : ∑_B #{e ∈ RedEmb t m | B ∘ e = e ∘ C}
    = m.descFactorial t * 2^t * ∏_{k<m-t} (2k+1)`;
* `expected_compatible : (∑_B #{…}) / |M_m| = m.descFactorial t * 2^t * ∏_{i<t} (2(m-i)-1)⁻¹`.

All `sorry`-free; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MatchingPrescribedEdges

open MatchingActualProfile
open scoped BigOperators

section Extend

variable {β S : Type*}

/-- Under the prescription, `B` maps the right summand into itself. -/
theorem exists_inr (C : Matching β) (B : Matching (β ⊕ S))
    (hB : ∀ x, B.1 (.inl x) = .inl (C.1 x)) (s : S) : ∃ s', B.1 (.inr s) = .inr s' := by
  rcases h : B.1 (.inr s) with x | s'
  · exfalso
    have h2 := B.2.1 (.inr s)
    rw [h, hB] at h2
    exact Sum.inl_ne_inr h2
  · exact ⟨s', rfl⟩

/-- The restriction of `B` to the right summand (junk value `s` never used). -/
def rightPart (B : Matching (β ⊕ S)) (s : S) : S := Sum.elim (fun _ => s) id (B.1 (.inr s))

theorem rightPart_spec (C : Matching β) (B : Matching (β ⊕ S))
    (hB : ∀ x, B.1 (.inl x) = .inl (C.1 x)) (s : S) : B.1 (.inr s) = .inr (rightPart B s) := by
  obtain ⟨s', h⟩ := exists_inr C B hB s
  simp [rightPart, h]

/-- Restriction of an extending matching to the complement. -/
def restrict (C : Matching β) (B : {B : Matching (β ⊕ S) // ∀ x, B.1 (.inl x) = .inl (C.1 x)}) :
    Matching S :=
  ⟨rightPart B.1, fun s => by
    have h1 := rightPart_spec C B.1 B.2 s
    have h2 := rightPart_spec C B.1 B.2 (rightPart B.1 s)
    have h3 := B.1.2.1 (.inr s)
    rw [h1, h2] at h3
    exact Sum.inr_injective h3, fun s h => by
    have h1 := rightPart_spec C B.1 B.2 s
    rw [h] at h1
    exact B.1.2.2 _ h1⟩

/-- Extend a matching of the complement by `C`. -/
def extend (C : Matching β) (b : Matching S) :
    {B : Matching (β ⊕ S) // ∀ x, B.1 (.inl x) = .inl (C.1 x)} :=
  ⟨⟨Sum.map C.1 b.1, fun y => by cases y <;> simp [C.2.1 _, b.2.1 _], fun y h => by
    cases y with
    | inl x => exact C.2.2 x (Sum.inl_injective h)
    | inr s => exact b.2.2 s (Sum.inr_injective h)⟩, fun _ => rfl⟩

/-- **Extending matchings ≃ arbitrary matchings of the complement.** -/
def extendEquiv (C : Matching β) :
    {B : Matching (β ⊕ S) // ∀ x, B.1 (.inl x) = .inl (C.1 x)} ≃ Matching S where
  toFun := restrict C
  invFun := extend C
  left_inv B := by
    apply Subtype.ext; apply Subtype.ext; funext y
    cases y with
    | inl x => exact (B.2 x).symm
    | inr s => exact (rightPart_spec C B.1 B.2 s).symm
  right_inv b := by
    apply Subtype.ext; funext s; rfl

end Extend

section General

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

/-- `α ≃ β ⊕ (range e)ᶜ`, sending `inl x` to `e x`. -/
noncomputable def splitEquiv (e : β ↪ α) : β ⊕ ↥(Set.range e)ᶜ ≃ α :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

omit [Fintype α] in
@[simp] theorem splitEquiv_inl (e : β ↪ α) (x : β) : splitEquiv e (.inl x) = e x := by
  simp [splitEquiv]

omit [Fintype α] in
theorem extending_iff (e : β ↪ α) (C : Matching β) (B : Matching α) :
    (∀ x, B.1 (e x) = e (C.1 x)) ↔
      ∀ x, (conj (splitEquiv e).symm B).1 (.inl x) = .inl (C.1 x) := by
  refine forall_congr' fun x => ?_
  change _ ↔ (splitEquiv e).symm (B.1 ((splitEquiv e) (.inl x))) = _
  rw [Equiv.symm_apply_eq, splitEquiv_inl, splitEquiv_inl]

/-- **Count of extensions along an arbitrary injection.** -/
theorem card_extending (e : β ↪ α) (C : Matching β) :
    Fintype.card {B : Matching α // ∀ x, B.1 (e x) = e (C.1 x)} =
      Fintype.card (Matching ↥(Set.range e)ᶜ) := by
  classical
  exact Fintype.card_congr
    (((conjEquiv (splitEquiv e).symm).subtypeEquiv (extending_iff e C)).trans (extendEquiv C))

end General

section Fin

/-- `∏_{k<m} (2k+1) = ∏_{k<m-t} (2k+1) · ∏_{i<t} (2(m-i)-1)` for `t ≤ m`. -/
theorem prod_odd_split (m t : ℕ) (ht : t ≤ m) :
    ∏ k ∈ Finset.range m, (2 * k + 1) =
      (∏ k ∈ Finset.range (m - t), (2 * k + 1)) *
        ∏ i ∈ Finset.range t, (2 * (m - i) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih (by omega), Finset.prod_range_succ _ t]
    have hmt : m - t = (m - (t + 1)) + 1 := by omega
    rw [hmt, Finset.prod_range_succ, ← hmt]
    have : 2 * (m - (t + 1)) + 1 = 2 * (m - t) - 1 := by omega
    rw [this]; ring

theorem prod_odd_pos (m : ℕ) : 0 < ∏ k ∈ Finset.range m, (2 * k + 1) :=
  Finset.prod_pos fun _ _ => by omega

/-- **Prescribed-edge count on `Fin m × Bool`.** For any perfect matching `C` of
`Fin t × Bool` and any injection `e`, the number of blue matchings containing all
edges `e x — e (C x)` is `(2(m-t)-1)!! = ∏_{k<m-t} (2k+1)`. -/
theorem card_extending_fin {t m : ℕ} (e : Fin t × Bool ↪ Fin m × Bool)
    (C : Matching (Fin t × Bool)) :
    Fintype.card {B : Matching (Fin m × Bool) // ∀ x, B.1 (e x) = e (C.1 x)} =
      ∏ k ∈ Finset.range (m - t), (2 * k + 1) := by
  classical
  rw [card_extending, ← card_matching_fin]
  apply Fintype.card_congr
  apply conjEquiv
  apply Fintype.equivOfCardEq
  rw [Fintype.card_compl_set, Set.card_range_of_injective e.injective]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Finset-filter form of `card_extending_fin`. -/
theorem card_filter_extending_fin {t m : ℕ} (e : Fin t × Bool ↪ Fin m × Bool)
    (C : Matching (Fin t × Bool)) :
    (Finset.univ.filter fun B : Matching (Fin m × Bool) => ∀ x, B.1 (e x) = e (C.1 x)).card =
      ∏ k ∈ Finset.range (m - t), (2 * k + 1) := by
  rw [← Fintype.card_subtype, card_extending_fin]

/-- **Sharp prescribed-edge probability.** For uniform `B` on `Fin m × Bool`,
any perfect matching `C` of `Fin t × Bool` (`t ≤ m`) and any injection `e`,
`P(B (e x) = e (C x) ∀ x) = ∏_{i<t} (2(m-i)-1)⁻¹`. -/
theorem prob_extending_fin {t m : ℕ} (ht : t ≤ m) (e : Fin t × Bool ↪ Fin m × Bool)
    (C : Matching (Fin t × Bool)) :
    ((Finset.univ.filter fun B : Matching (Fin m × Bool) =>
        ∀ x, B.1 (e x) = e (C.1 x)).card : ℚ) /
      Fintype.card (Matching (Fin m × Bool)) =
      ∏ i ∈ Finset.range t, ((2 * (m - i) - 1 : ℕ) : ℚ)⁻¹ := by
  rw [card_filter_extending_fin, card_matching_fin, prod_odd_split m t ht]
  have hpos := prod_odd_pos (m - t)
  push_cast
  rw [Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]

/-! ### Red-preserving embeddings -/

/-- Embeddings `(Fin t × Bool, redFin t) ↪ (Fin m × Bool, redFin m)` preserving red. -/
def RedEmb (t m : ℕ) : Type :=
  {e : Fin t × Bool ↪ Fin m × Bool // ∀ x, e (redFin t x) = redFin m (e x)}

noncomputable instance (t m : ℕ) : Fintype (RedEmb t m) := by unfold RedEmb; infer_instance

theorem redEmb_true {t m : ℕ} (e : RedEmb t m) (i : Fin t) :
    e.1 (i, true) = ((e.1 (i, false)).1, !(e.1 (i, false)).2) := by
  have := e.2 (i, false)
  simpa using this

/-- Base map of a red-preserving embedding (injective on red pairs). -/
def redBase {t m : ℕ} (e : RedEmb t m) : Fin t ↪ Fin m :=
  ⟨fun i => (e.1 (i, false)).1, fun i j h => by
    simp only at h
    have key : e.1 (i, false) = e.1 (j, false) ∨ e.1 (i, false) = e.1 (j, true) := by
      rw [redEmb_true]
      rcases hi : (e.1 (i, false)).2 <;> rcases hj : (e.1 (j, false)).2 <;>
        [left; right; right; left] <;> exact Prod.ext h (by simp [hi, hj])
    rcases key with k | k
    · exact (Prod.mk.inj (e.1.injective k)).1
    · exact absurd (Prod.mk.inj (e.1.injective k)).2 (by simp)⟩

/-- Build a red-preserving embedding from a base injection and orientations. -/
def redMk {t m : ℕ} (f : Fin t ↪ Fin m) (s : Fin t → Bool) : RedEmb t m :=
  ⟨⟨fun x => (f x.1, xor (s x.1) x.2), fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hi := f.injective h1
    refine Prod.ext hi ?_
    rw [hi] at h2
    exact (Bool.xor_right_inj).1 h2⟩, fun x => by
    show (f x.1, xor (s x.1) (!x.2)) = (f x.1, !(xor (s x.1) x.2))
    cases s x.1 <;> cases x.2 <;> rfl⟩

@[simp] theorem redMk_apply {t m : ℕ} (f : Fin t ↪ Fin m) (s : Fin t → Bool) (x : Fin t × Bool) :
    (redMk f s).1 x = (f x.1, xor (s x.1) x.2) := rfl

/-- **Red-preserving embeddings ≃ injections of red pairs × orientations.** -/
def redEmbEquiv (t m : ℕ) : RedEmb t m ≃ (Fin t ↪ Fin m) × (Fin t → Bool) where
  toFun e := (redBase e, fun i => (e.1 (i, false)).2)
  invFun p := redMk p.1 p.2
  left_inv e := by
    apply Subtype.ext; ext1 ⟨i, b⟩
    cases b
    · show (redBase e i, xor (e.1 (i, false)).2 false) = _
      rw [Bool.xor_false]; rfl
    · show (redBase e i, xor (e.1 (i, false)).2 true) = _
      rw [redEmb_true e i, Bool.xor_true]; rfl
  right_inv p := by
    obtain ⟨f, s⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · ext i; rfl
    · funext i; exact Bool.xor_false _

/-- **Number of red-preserving embeddings:** `m^{(t)} · 2^t`. -/
theorem card_redEmb (t m : ℕ) : Fintype.card (RedEmb t m) = m.descFactorial t * 2 ^ t := by
  rw [Fintype.card_congr (redEmbEquiv t m), Fintype.card_prod, Fintype.card_embedding_eq]
  simp

/-! ### First moment of compatible copies -/

/-- **Double count.** Summing over blue matchings the number of red-preserving
embeddings carrying `C` into `B`:
`∑_B #{e | B ∘ e = e ∘ C} = m^{(t)} 2^t ∏_{k<m-t}(2k+1)`. -/
theorem sum_card_compatible (t m : ℕ) (C : Matching (Fin t × Bool)) :
    ∑ B : Matching (Fin m × Bool),
        (Finset.univ.filter fun e : RedEmb t m => ∀ x, B.1 (e.1 x) = e.1 (C.1 x)).card =
      m.descFactorial t * 2 ^ t * ∏ k ∈ Finset.range (m - t), (2 * k + 1) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, card_filter_extending_fin, Finset.sum_const,
    Finset.card_univ, card_redEmb, smul_eq_mul]

/-- **Expected number of red/blue-preserving copies** of the prescribed
two-coloured graph `(redFin t, C)` in `(redFin m, B)` for uniform `B`, `t ≤ m`:
`m^{(t)} · 2^t · ∏_{i<t} (2(m-i)-1)⁻¹`. -/
theorem expected_compatible {t m : ℕ} (ht : t ≤ m) (C : Matching (Fin t × Bool)) :
    ((∑ B : Matching (Fin m × Bool),
        (Finset.univ.filter fun e : RedEmb t m => ∀ x, B.1 (e.1 x) = e.1 (C.1 x)).card : ℕ) : ℚ) /
      Fintype.card (Matching (Fin m × Bool)) =
      (m.descFactorial t * 2 ^ t : ℕ) * ∏ i ∈ Finset.range t, ((2 * (m - i) - 1 : ℕ) : ℚ)⁻¹ := by
  obtain ⟨e₀⟩ : Nonempty (Fin t × Bool ↪ Fin m × Bool) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  rw [sum_card_compatible, ← prob_extending_fin ht e₀ C, card_filter_extending_fin, Nat.cast_mul,
    mul_div_assoc]

end Fin

end MatchingPrescribedEdges
