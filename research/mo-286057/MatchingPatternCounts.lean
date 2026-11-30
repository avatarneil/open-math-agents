import Mathlib

/-!
# Hom counts determine injective and induced pattern counts

Reusable link for MathOverflow 286057(a).

A *colored relational structure* on a vertex type `V` is `G : C → V → V → Prop`
(`G c x y` = there is an edge of colour `c` from `x` to `y`).  Several colours on the
same pair are allowed, which is needed for two perfect matchings sharing an edge
(alternating 2-cycles).  Symmetry and looplessness of `G` are *not* assumed.

A *pattern* on `n` labelled vertices is a finite set `P : Finset (C × Fin n × Fin n)` of
coloured constraints.  `f : Fin n → V` is a homomorphism if every constraint is realised.

Main results (for any colours `C`, any finite vertex types `V`, `W`, any `k`):

* `injCount_eq_of_homCount_eq`: if `homCount G P = homCount H P` for every pattern on
  `n ≤ k` vertices, then `injCount G P = injCount H P` for every pattern on `n ≤ k` vertices.
* `indCount_eq_of_homCount_eq` (`C` finite): under the same hypothesis the labelled
  *induced* counts agree for every loopless pattern on `n ≤ k` vertices; `f` is counted when it
  is injective and, for every colour `c` and every pair `i ≠ j`, `(c,i,j) ∈ P ↔ G c (f i) (f j)`.

The key identity (`factorial_mul_rangeCount`) is the partition/double-counting step
`m! · #{f hom, |im f| = m} = ∑_{q : Fin n ↠ Fin m} inj(q_* P)`.
-/

open Classical

set_option linter.unusedSectionVars false

namespace MatchingPatternCounts

variable {C V W : Type*} [Fintype V] [Fintype W]

/-- A pattern on `Fin n`: a finite set of coloured (directed) constraints. -/
abbrev Pattern (C : Type*) (n : ℕ) := Finset (C × Fin n × Fin n)

/-- `f` realises every constraint of `P` in `G`. -/
def IsHom (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) (f : Fin n → V) : Prop :=
  ∀ x ∈ P, G x.1 (f x.2.1) (f x.2.2)

noncomputable def homCount (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) : ℕ :=
  (Finset.univ.filter fun f : Fin n → V => IsHom G P f).card

noncomputable def injSet (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) :
    Finset (Fin n → V) :=
  Finset.univ.filter fun f : Fin n → V => Function.Injective f ∧ IsHom G P f

noncomputable def injCount (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) : ℕ :=
  (injSet G P).card

/-- Homomorphisms whose image has exactly `m` elements. -/
noncomputable def rangeCount (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → V =>
    IsHom G P f ∧ (Finset.univ.image f).card = m).card

/-- Push a pattern forward along a map of labels (the quotient pattern when `q` is onto). -/
noncomputable def push {n m : ℕ} (q : Fin n → Fin m) (P : Pattern C n) : Pattern C m :=
  P.image fun x => (x.1, q x.2.1, q x.2.2)

lemma isHom_push {G : C → V → V → Prop} {n m : ℕ} (q : Fin n → Fin m) (P : Pattern C n)
    (g : Fin m → V) : IsHom G (push q P) g ↔ IsHom G P (g ∘ q) := by
  unfold IsHom push
  simp only [Finset.mem_image, forall_exists_index, and_imp, Function.comp]
  constructor
  · intro h x hx
    exact h _ x hx rfl
  · rintro h _ x hx rfl
    exact h x hx

lemma injCount_eq_rangeCount (G : C → V → V → Prop) {m : ℕ} (Q : Pattern C m) :
    injCount G Q = rangeCount G Q m := by
  unfold injCount injSet rangeCount
  congr 1
  apply Finset.filter_congr
  intro f _
  have : Function.Injective f ↔ (Finset.univ.image f).card = m := by
    constructor
    · intro h; rw [Finset.card_image_of_injective _ h]; simp
    · intro h a b hab
      have h' : (Finset.univ.image f).card = (Finset.univ : Finset (Fin m)).card := by simp [h]
      rw [Finset.card_image_iff] at h'
      exact h' (by simp) (by simp) hab
  rw [this, and_comm]

/-- Fibre count: the pairs `(q, g)` with `q` onto, `g` injective and `g ∘ q = f`
correspond to bijections `Fin m ≃ im f`. -/
lemma card_fiber {n m : ℕ} (f : Fin n → V) (hf : (Finset.univ.image f).card = m)
    (T : Finset ((Fin n → Fin m) × (Fin m → V)))
    (hT : ∀ p, p ∈ T ↔ Function.Surjective p.1 ∧ Function.Injective p.2 ∧ p.2 ∘ p.1 = f) :
    T.card = m.factorial := by
  set S := Finset.univ.image f with hS
  have hcard : Fintype.card (Fin m) = Fintype.card S := by simp [hf]
  have hm : (Finset.univ : Finset (Fin m ≃ S)).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
    simp
  rw [← hm]
  have memS : ∀ j, f j ∈ S := fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)
  have memg : ∀ p ∈ T, ∀ i, p.2 i ∈ S := by
    intro p hp i
    obtain ⟨hs, -, hc⟩ := (hT p).1 hp
    obtain ⟨j, rfl⟩ := hs i
    have := memS j
    rw [← hc] at this
    exact this
  have bij : ∀ p (hp : p ∈ T), Function.Bijective (fun i => (⟨p.2 i, memg p hp i⟩ : S)) := by
    intro p hp
    obtain ⟨hs, hi, hc⟩ := (hT p).1 hp
    constructor
    · intro a b hab
      exact hi (congrArg Subtype.val hab)
    · rintro ⟨v, hv⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨p.1 j, Subtype.ext (congrFun hc j)⟩
  refine Finset.card_bij'
    (fun p hp => Equiv.ofBijective _ (bij p hp))
    (fun e _ => (fun j => e.symm ⟨f j, memS j⟩, fun i => (e i).1)) ?_ ?_ ?_ ?_
  · intro p hp; simp
  · intro e _
    rw [hT]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (e i).2
      refine ⟨j, ?_⟩
      simp only
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hj
    · intro a b hab
      exact e.injective (Subtype.ext hab)
    · funext j
      simp
  · intro p hp
    obtain ⟨hs, hi, hc⟩ := (hT p).1 hp
    refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
    · simp only
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      simp [← hc]
    · simp
  · intro e _
    ext i
    simp

lemma image_comp_surj {n m : ℕ} (q : Fin n → Fin m) (g : Fin m → V)
    (hq : Function.Surjective q) :
    Finset.univ.image (g ∘ q) = Finset.univ.image g := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨q j, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := hq i
    exact ⟨j, rfl⟩

/-- **Partition identity.**  `m! · #{f : Fin n → V hom, |im f| = m}` equals the sum over
surjections `q : Fin n ↠ Fin m` of the injective counts of the quotient patterns `q_* P`. -/
theorem factorial_mul_rangeCount (G : C → V → V → Prop) {n m : ℕ} (P : Pattern C n) :
    m.factorial * rangeCount G P m =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n → Fin m => Function.Surjective q),
        injCount G (push q P) := by
  set T := Finset.univ.filter (fun p : (Fin n → Fin m) × (Fin m → V) =>
    Function.Surjective p.1 ∧ Function.Injective p.2 ∧ IsHom G P (p.2 ∘ p.1)) with hTdef
  set R := Finset.univ.filter (fun f : Fin n → V =>
    IsHom G P f ∧ (Finset.univ.image f).card = m) with hRdef
  have h1 : T.card = ∑ q ∈ Finset.univ.filter (fun q : Fin n → Fin m => Function.Surjective q),
      injCount G (push q P) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := Finset.univ.filter (fun q : Fin n → Fin m => Function.Surjective q))]
    · apply Finset.sum_congr rfl
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      unfold injCount injSet
      refine Finset.card_nbij' (fun p => p.2) (fun g => (q, g)) ?_ ?_ ?_ ?_
      · intro p hp
        simp [hTdef] at hp ⊢
        obtain ⟨⟨-, hi, hh⟩, rfl⟩ := hp
        exact ⟨hi, (isHom_push _ _ _).2 hh⟩
      · intro g hg
        simp [hTdef] at hg ⊢
        obtain ⟨hi, hh⟩ := hg
        exact ⟨hq, hi, (isHom_push _ _ _).1 hh⟩
      · intro p hp
        simp [hTdef] at hp
        rw [← hp.2]
      · intro g _; rfl
    · intro p hp
      simp [hTdef] at hp ⊢
      exact hp.1
  have h2 : T.card = R.card * m.factorial := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.2 ∘ p.1) (t := R)]
    · rw [Finset.card_eq_sum_ones R, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f hf
      rw [one_mul]
      simp [hRdef] at hf
      apply card_fiber f hf.2
      intro p
      simp [hTdef]
      constructor
      · rintro ⟨⟨hs, hi, -⟩, hc⟩; exact ⟨hs, hi, hc⟩
      · rintro ⟨hs, hi, hc⟩; exact ⟨⟨hs, hi, hc ▸ hf.1⟩, hc⟩
    · intro p hp
      simp [hTdef, hRdef] at hp ⊢
      obtain ⟨hs, hi, hh⟩ := hp
      refine ⟨hh, ?_⟩
      rw [image_comp_surj _ _ hs, Finset.card_image_of_injective _ hi]
      simp
  rw [← h1, h2, mul_comm]
  rfl

lemma card_image_le_n {n : ℕ} (f : Fin n → V) : (Finset.univ.image f).card ≤ n := by
  simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f))

lemma homCount_eq_sum_rangeCount (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) :
    homCount G P = ∑ m ∈ Finset.range (n + 1), rangeCount G P m := by
  unfold homCount rangeCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin n → V => (Finset.univ.image f).card)
    (t := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro m _
    rw [Finset.filter_filter]
  · intro f _
    simpa [Nat.lt_succ_iff] using card_image_le_n f

lemma rangeCount_eq_zero_of_lt (G : C → V → V → Prop) {n m : ℕ} (P : Pattern C n)
    (h : n < m) : rangeCount G P m = 0 := by
  unfold rangeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ hf
  have := card_image_le_n f
  omega

/-- **Hom counts determine image-stratified counts.**  If hom counts agree for all patterns on
at most `k` vertices, then for every such pattern and every `m` the numbers of homomorphisms
with exactly `m` image points agree. -/
theorem rangeCount_eq_of_homCount_eq (G : C → V → V → Prop) (H : C → W → W → Prop) (k : ℕ)
    (hhom : ∀ n ≤ k, ∀ P : Pattern C n, homCount G P = homCount H P) :
    ∀ n ≤ k, ∀ P : Pattern C n, ∀ m, rangeCount G P m = rangeCount H P m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn P
  have small : ∀ m < n, rangeCount G P m = rangeCount H P m := by
    intro m hm
    have hsum : (∑ q ∈ Finset.univ.filter (fun q : Fin n → Fin m => Function.Surjective q),
        injCount G (push q P)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin n → Fin m => Function.Surjective q),
        injCount H (push q P) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [injCount_eq_rangeCount, injCount_eq_rangeCount]
      exact ih m hm (by omega) _ m
    rw [← factorial_mul_rangeCount, ← factorial_mul_rangeCount] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hsum
  intro m
  rcases lt_trichotomy m n with h | rfl | h
  · exact small m h
  · have hG := homCount_eq_sum_rangeCount G P
    have hH := homCount_eq_sum_rangeCount H P
    rw [Finset.sum_range_succ] at hG hH
    have hs : ∑ x ∈ Finset.range m, rangeCount G P x = ∑ x ∈ Finset.range m, rangeCount H P x :=
      Finset.sum_congr rfl fun x hx => small x (Finset.mem_range.1 hx)
    have := hhom m hn P
    omega
  · rw [rangeCount_eq_zero_of_lt G P h, rangeCount_eq_zero_of_lt H P h]

/-- **Hom counts determine injective counts** (patterns on at most `k` vertices). -/
theorem injCount_eq_of_homCount_eq (G : C → V → V → Prop) (H : C → W → W → Prop) (k : ℕ)
    (hhom : ∀ n ≤ k, ∀ P : Pattern C n, homCount G P = homCount H P) :
    ∀ n ≤ k, ∀ P : Pattern C n, injCount G P = injCount H P := by
  intro n hn P
  rw [injCount_eq_rangeCount, injCount_eq_rangeCount]
  exact rangeCount_eq_of_homCount_eq G H k hhom n hn P n

/-! ### Induced counts -/

section Induced

variable [Fintype C]

/-- All off-diagonal coloured pairs on `Fin n`. -/
noncomputable def offDiag (C : Type*) [Fintype C] (n : ℕ) : Pattern C n :=
  Finset.univ.filter fun x : C × Fin n × Fin n => x.2.1 ≠ x.2.2

/-- `f` induces exactly `P` on off-diagonal pairs, colour by colour. -/
def IsInduced (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) (f : Fin n → V) : Prop :=
  ∀ x : C × Fin n × Fin n, x.2.1 ≠ x.2.2 → (x ∈ P ↔ G x.1 (f x.2.1) (f x.2.2))

/-- Labelled induced copies of `P`: injective `f` inducing exactly `P`. -/
noncomputable def indCount (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n) : ℕ :=
  (Finset.univ.filter fun f : Fin n → V => Function.Injective f ∧ IsInduced G P f).card

/-- The off-diagonal coloured trace of `f`. -/
noncomputable def trace (G : C → V → V → Prop) {n : ℕ} (f : Fin n → V) : Pattern C n :=
  (offDiag C n).filter fun x => G x.1 (f x.2.1) (f x.2.2)

lemma trace_eq_iff (G : C → V → V → Prop) {n : ℕ} (Q : Pattern C n) (hQ : Q ⊆ offDiag C n)
    (f : Fin n → V) : trace G f = Q ↔ IsInduced G Q f := by
  constructor
  · rintro rfl x hx
    simp [trace, offDiag, hx]
  · intro h
    ext x
    by_cases hx : x.2.1 = x.2.2
    · have : x ∉ Q := fun hm => by
        have := hQ hm
        simp [offDiag, hx] at this
      simp [trace, offDiag, hx, this]
    · simp [trace, offDiag, hx, h x hx]

/-- Loopless injective counts split into induced counts of loopless completions. -/
theorem injCount_eq_sum_indCount (G : C → V → V → Prop) {n : ℕ} (P : Pattern C n)
    (hP : P ⊆ offDiag C n) :
    injCount G P = ∑ Q ∈ (offDiag C n).powerset.filter (P ⊆ ·), indCount G Q := by
  unfold injCount
  rw [Finset.card_eq_sum_card_fiberwise (f := trace G)
    (t := (offDiag C n).powerset.filter (P ⊆ ·))]
  · apply Finset.sum_congr rfl
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hQ
    unfold indCount injSet
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro f _
    rw [trace_eq_iff G Q hQ.1]
    constructor
    · rintro ⟨⟨hi, -⟩, hind⟩; exact ⟨hi, hind⟩
    · rintro ⟨hi, hind⟩
      refine ⟨⟨hi, fun x hx => ?_⟩, hind⟩
      have hxo := hP hx
      simp only [offDiag, Finset.mem_filter] at hxo
      exact (hind x hxo.2).1 (hQ.2 hx)
  · intro f hf
    simp only [injSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
    refine ⟨Finset.filter_subset _ _, fun x hx => ?_⟩
    simp only [trace, Finset.mem_filter]
    exact ⟨hP hx, hf.2 x hx⟩

/-- **Injective counts determine induced counts** (fixed number of vertices `n`). -/
theorem indCount_eq_of_injCount_eq (G : C → V → V → Prop) (H : C → W → W → Prop) (n : ℕ)
    (hinj : ∀ P ⊆ offDiag C n, injCount G P = injCount H P) :
    ∀ Q ⊆ offDiag C n, indCount G Q = indCount H Q := by
  suffices ∀ d, ∀ Q ⊆ offDiag C n, (offDiag C n).card - Q.card = d →
      indCount G Q = indCount H Q from fun Q hQ => this _ Q hQ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro Q hQ hd
  have hmem : Q ∈ (offDiag C n).powerset.filter (Q ⊆ ·) := by simp [hQ]
  have hG := injCount_eq_sum_indCount G Q hQ
  have hH := injCount_eq_sum_indCount H Q hQ
  rw [← Finset.add_sum_erase _ _ hmem] at hG hH
  have hs : ∑ Q' ∈ ((offDiag C n).powerset.filter (Q ⊆ ·)).erase Q, indCount G Q' =
      ∑ Q' ∈ ((offDiag C n).powerset.filter (Q ⊆ ·)).erase Q, indCount H Q' := by
    apply Finset.sum_congr rfl
    intro Q' hQ'
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hQ'
    obtain ⟨hne, hsub, hQQ'⟩ := hQ'
    have hlt : Q.card < Q'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hQQ', Ne.symm hne⟩)
    have hle : Q'.card ≤ (offDiag C n).card := Finset.card_le_card hsub
    exact ih _ (by omega) Q' hsub rfl
  have := hinj Q hQ
  omega

/-- **Main theorem.**  If hom counts agree for every coloured pattern on at most `k` vertices,
then labelled induced counts agree for every loopless coloured pattern on at most `k` vertices. -/
theorem indCount_eq_of_homCount_eq (G : C → V → V → Prop) (H : C → W → W → Prop) (k : ℕ)
    (hhom : ∀ n ≤ k, ∀ P : Pattern C n, homCount G P = homCount H P) :
    ∀ n ≤ k, ∀ Q ⊆ offDiag C n, indCount G Q = indCount H Q := by
  intro n hn
  exact indCount_eq_of_injCount_eq G H n
    (fun P _ => injCount_eq_of_homCount_eq G H k hhom n hn P)

end Induced

end MatchingPatternCounts

#print axioms MatchingPatternCounts.factorial_mul_rangeCount
#print axioms MatchingPatternCounts.injCount_eq_of_homCount_eq
#print axioms MatchingPatternCounts.indCount_eq_of_homCount_eq
