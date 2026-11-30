import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Relation
import Mathlib.Data.Rat.Cast.Order

/-! A component of a labelled incidence multigraph is represented by its left stubs.
Two such edges touch exactly when their left blocks or their matched right blocks coincide. -/

namespace HelfgottStubComponents

open Relation
open scoped BigOperators
noncomputable section
open Classical

variable {X Y L R : Type*}

def Touch (l : X → L) (r : Y → R) (e : X ≃ Y) (x y : X) : Prop :=
  l x = l y ∨ r (e x) = r (e y)

def Reach (l : X → L) (r : Y → R) (e : X ≃ Y) :=
  ReflTransGen (Touch l r e)

def Connected (l : X → L) (r : Y → R) (e : X ≃ Y) : Prop :=
  ∀ x y, Reach l r e x y

theorem reach_symm {l : X → L} {r : Y → R} {e : X ≃ Y} {x y}
    (h : Reach l r e x y) : Reach l r e y x := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih =>
    exact (ReflTransGen.single (show Touch l r e _ _ from ht.elim
      (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))).trans ih

private theorem reach_map {U V : Type*} {p : U → U → Prop} {q : V → V → Prop}
    (f : U → V) (h : ∀ u v, p u v → q (f u) (f v)) {u v : U}
    (huv : ReflTransGen p u v) : ReflTransGen q (f u) (f v) := by
  induction huv with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (h _ _ hs)

private theorem allReach_iff_of_equiv {U V : Type*} {p : U → U → Prop} {q : V → V → Prop}
    (f : U ≃ V) (h : ∀ u v, p u v ↔ q (f u) (f v)) :
    (∀ u v, ReflTransGen p u v) ↔ (∀ u v, ReflTransGen q u v) := by
  constructor
  · intro hp u v
    obtain ⟨a, rfl⟩ := f.surjective u
    obtain ⟨b, rfl⟩ := f.surjective v
    exact reach_map f (fun u v => (h u v).mp) (hp a b)
  · intro hq u v
    have hr := reach_map f.symm (fun a b hab =>
      (h (f.symm a) (f.symm b)).mpr (by simpa using hab)) (hq (f u) (f v))
    simpa using hr

/-- Relabeling stubs on each side by block-preserving equivalences preserves connected matchings.
The left and right block names themselves can change. -/
def connectedRelabel {X' Y' L' R' : Type*} {l : X → L} {r : Y → R}
    {l' : X' → L'} {r' : Y' → R'} (a : X ≃ X') (b : Y ≃ Y')
    (hl : ∀ u v, l u = l v ↔ l' (a u) = l' (a v))
    (hr : ∀ u v, r u = r v ↔ r' (b u) = r' (b v)) :
    {e : X ≃ Y // Connected l r e} ≃ {e' : X' ≃ Y' // Connected l' r' e'} := by
  refine (Equiv.equivCongr a b).subtypeEquiv fun e => ?_
  apply allReach_iff_of_equiv a
  intro u v
  change (l u = l v ∨ r (e u) = r (e v)) ↔
    (l' (a u) = l' (a v) ∨ r' (b (e (a.symm (a u)))) = r' (b (e (a.symm (a v)))))
  simpa only [Equiv.symm_apply_apply] using (hl u v).or (hr (e u) (e v))

abbrev Stubs (l : X → L) (A : Set L) := {x // l x ∈ A}

abbrev Selected (l : X → L) (r : Y → R) (A : Set L) (B : Set R) :=
  {i : Stubs l A ≃ Stubs r B // Connected (l ∘ Subtype.val) (r ∘ Subtype.val) i}

def Extends {l : X → L} {r : Y → R} {A : Set L} {B : Set R}
    (e : X ≃ Y) (i : Stubs l A ≃ Stubs r B) : Prop :=
  ∀ x : Stubs l A, e x = ↑(i x)

/-- Every selected connected matching has arbitrary, independent matching on the complement. -/
def extensionEquiv {l : X → L} {r : Y → R} {A : Set L} {B : Set R}
    (i : Stubs l A ≃ Stubs r B) :
    {e : X ≃ Y // Extends e i} ≃ ({x // l x ∉ A} ≃ {y // r y ∉ B}) :=
  Equiv.Set.compl (s := l ⁻¹' A) (t := r ⁻¹' B) i

theorem mem_iff_match {l : X → L} {r : Y → R} {A : Set L} {B : Set R}
    {e : X ≃ Y} {i : Stubs l A ≃ Stubs r B} (h : Extends e i) (x : X) :
    l x ∈ A ↔ r (e x) ∈ B := by
  constructor
  · intro hx
    rw [h ⟨x, hx⟩]
    exact (i ⟨x, hx⟩).property
  · intro hx
    obtain ⟨u, hu⟩ := i.surjective ⟨e x, hx⟩
    have he : e u = e x := (h u).trans (congrArg Subtype.val hu)
    simpa [e.injective he] using u.property

theorem component_of_extension {l : X → L} {r : Y → R} {A : Set L} {B : Set R}
    {e : X ≃ Y} (i : Selected l r A B) (h : Extends e i.val)
    {x : X} (hx : l x ∈ A) (y : X) : Reach l r e x y ↔ l y ∈ A := by
  constructor
  · intro hr
    induction hr with
    | refl => exact hx
    | @tail u v _ hs ih =>
      rcases hs with hl | hr
      · exact hl ▸ ih
      · exact (mem_iff_match h v).mpr (hr ▸ (mem_iff_match h u).mp ih)
  · intro hy
    have lift (u v : Stubs l A)
        (hr : Reach (l ∘ Subtype.val) (r ∘ Subtype.val) i.val u v) :
        Reach l r e u v := by
      induction hr with
      | refl => exact .refl
      | @tail u v _ hs ih =>
        apply ReflTransGen.tail ih
        change l u = l v ∨ r (e u) = r (e v)
        rw [h u, h v]
        exact hs
    exact lift _ _ (i.property ⟨x, hx⟩ ⟨y, hy⟩)

/-- Block selections of the actual component of the root stub. -/
def rootLeft (l : X → L) (r : Y → R) (e : X ≃ Y) (x : X) : Set L :=
  {b | ∃ y, Reach l r e x y ∧ l y = b}

def rootRight (l : X → L) (r : Y → R) (e : X ≃ Y) (x : X) : Set R :=
  {b | ∃ y, Reach l r e x y ∧ r (e y) = b}

@[simp] theorem mem_rootLeft (l : X → L) (r : Y → R) (e : X ≃ Y) (x y : X) :
    l y ∈ rootLeft l r e x ↔ Reach l r e x y := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact hz.tail (Or.inl he)
  · exact fun h => ⟨y, h, rfl⟩

@[simp] theorem mem_rootRight (l : X → L) (r : Y → R) (e : X ≃ Y) (x y : X) :
    r (e y) ∈ rootRight l r e x ↔ Reach l r e x y := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact hz.tail (Or.inr he)
  · exact fun h => ⟨y, h, rfl⟩

def rootMatching (l : X → L) (r : Y → R) (e : X ≃ Y) (x : X) :
    Selected l r (rootLeft l r e x) (rootRight l r e x) := by
  let i := e.subtypeEquiv (p := fun y => l y ∈ rootLeft l r e x)
    (q := fun y => r y ∈ rootRight l r e x) (fun y => by simp)
  refine ⟨i, fun u v => ?_⟩
  have lift (y : X) (hy : Reach l r e x y) :
      Reach (l ∘ Subtype.val) (r ∘ Subtype.val) i
        (⟨x, (mem_rootLeft l r e x x).mpr .refl⟩ : Stubs l _)
        ⟨y, (mem_rootLeft l r e x y).mpr hy⟩ := by
    induction hy with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail hs
  have hu := lift u ((mem_rootLeft l r e x u).mp u.property)
  have hv := lift v ((mem_rootLeft l r e x v).mp v.property)
  exact (reach_symm hu).trans hv

theorem rootMatching_extends (l : X → L) (r : Y → R) (e : X ≃ Y) (x : X) :
    Extends e (rootMatching l r e x).val := fun _ => rfl

theorem rooted_selections_unique {l : X → L} {r : Y → R}
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    {A : Set L} {B : Set R} {e : X ≃ Y} {x : X}
    (hx : l x ∈ A) (i : Selected l r A B) (h : Extends e i.val) :
    rootLeft l r e x = A ∧ rootRight l r e x = B := by
  constructor
  · ext b
    obtain ⟨y, rfl⟩ := hl b
    rw [mem_rootLeft, component_of_extension i h hx]
  · ext b
    obtain ⟨y, rfl⟩ := hr b
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [mem_rootRight, component_of_extension i h hx, mem_iff_match h]

abbrev Extensions (l : X → L) (r : Y → R) (A : Set L) (B : Set R) :=
  Σ i : Selected l r A B, {e : X ≃ Y // Extends e i.val}

def extensionsEquiv (l : X → L) (r : Y → R) (A : Set L) (B : Set R) :
    Extensions l r A B ≃
      Selected l r A B × ({x // l x ∉ A} ≃ {y // r y ∉ B}) :=
  (Equiv.sigmaCongrRight fun i : Selected l r A B => extensionEquiv i.val).trans (Equiv.sigmaEquivProd _ _)

/-- Root-containing selections with an optional filter. -/
abbrev Rooted (l : X → L) (x : X) (P : Set L × Set R → Prop) :=
  {A : Set L × Set R // l x ∈ A.1 ∧ P A}

/-- Each full matching has exactly one connected block selection containing the root. -/
def rootedEquiv (l : X → L) (r : Y → R) (x : X)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (P : Set L × Set R → Prop) :
    (Σ A : Rooted l x P, Extensions l r A.val.1 A.val.2) ≃
      {e : X ≃ Y // P (rootLeft l r e x, rootRight l r e x)} := by
  refine Equiv.ofBijective (fun p => ⟨p.2.2.val, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨hA, hB⟩ := rooted_selections_unique hl hr p.1.property.1 p.2.1 p.2.2.property
    rw [hA, hB]
    exact p.1.property.2
  · rintro ⟨⟨⟨A, B⟩, hx⟩, i, ⟨e, he⟩⟩ ⟨⟨⟨A', B'⟩, hx'⟩, i', ⟨e', he'⟩⟩ hEq
    have heq : e = e' := congrArg Subtype.val hEq
    subst e'
    obtain ⟨hA, hB⟩ := rooted_selections_unique hl hr hx.1 i he
    obtain ⟨hA', hB'⟩ := rooted_selections_unique hl hr hx'.1 i' he'
    have ha : A = A' := hA.symm.trans hA'
    have hb : B = B' := hB.symm.trans hB'
    subst A'
    subst B'
    have hi : i = i' := Subtype.ext (Equiv.ext fun u =>
      Subtype.ext ((he u).symm.trans (he' u)))
    subst i'
    rfl
  · rintro ⟨e, hP⟩
    exact ⟨⟨⟨(rootLeft l r e x, rootRight l r e x),
      ⟨(mem_rootLeft l r e x x).mpr .refl, hP⟩⟩, rootMatching l r e x,
      e, rootMatching_extends l r e x⟩, rfl⟩

theorem connected_iff_rootLeft_eq_univ {l : X → L} {r : Y → R}
    (e : X ≃ Y) (x : X) (hl : Function.Surjective l) :
    Connected l r e ↔ rootLeft l r e x = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro b
    obtain ⟨y, rfl⟩ := hl b
    exact (mem_rootLeft l r e x y).mpr (h x y)
  · intro h u v
    have fromRoot (y : X) : Reach l r e x y :=
      (mem_rootLeft l r e x y).mp (h ▸ Set.mem_univ _)
    exact (reach_symm (fromRoot u)).trans (fromRoot v)

variable [Fintype X] [Fintype Y]

/-- Number of extensions of all connected matchings on a pair of specified block selections.
Unbalanced selections contribute zero since their selected matching type is empty. -/
theorem card_extensions (l : X → L) (r : Y → R) (A : Set L) (B : Set R)
    (hn : Fintype.card X = Fintype.card Y) :
    Fintype.card (Extensions l r A B) =
      Fintype.card (Selected l r A B) *
        (Fintype.card X - Fintype.card (Stubs l A)).factorial := by
  rw [Fintype.card_congr (extensionsEquiv l r A B), Fintype.card_prod]
  by_cases h : Nonempty (Selected l r A B)
  · obtain ⟨i⟩ := h
    have hc : Fintype.card {x // l x ∉ A} = Fintype.card {y // r y ∉ B} := by
      rw [Fintype.card_subtype_compl (fun x => l x ∈ A), Fintype.card_subtype_compl (fun y => r y ∈ B),
        hn, Fintype.card_congr i.val]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_subtype_compl (fun x => l x ∈ A)]
  · let : IsEmpty (Selected l r A B) := not_nonempty_iff.mp h
    simp

variable [Fintype L] [Fintype R]

/-- The connected recurrence indexed by actual block selections. Each summand corresponds
to a proper component of the fixed left block, and counts all its complement matchings. -/
theorem connected_card (l : X → L) (r : Y → R) (x : X)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hn : Fintype.card X = Fintype.card Y) :
    Fintype.card {e : X ≃ Y // Connected l r e} =
      (Fintype.card X).factorial -
        ∑ A : Rooted l x (fun A : Set L × Set R => A.1 ≠ Set.univ),
          Fintype.card (Selected l r A.val.1 A.val.2) *
            (Fintype.card X - Fintype.card (Stubs l A.val.1)).factorial := by
  let P : Set L × Set R → Prop := fun A => A.1 ≠ Set.univ
  have he : (Σ A : Rooted l x P, Extensions l r A.val.1 A.val.2) ≃
      {e : X ≃ Y // ¬ Connected l r e} :=
    (rootedEquiv l r x hl hr P).trans
      (Equiv.subtypeEquivRight fun e => (not_congr (connected_iff_rootLeft_eq_univ e x hl)).symm)
  have h := Fintype.card_congr he
  simp only [Fintype.card_sigma, card_extensions l r _ _ hn] at h
  change Fintype.card {e : X ≃ Y // Connected l r e} =
    (Fintype.card X).factorial -
      ∑ A : Rooted l x P, Fintype.card (Selected l r A.val.1 A.val.2) *
        (Fintype.card X - Fintype.card (Stubs l A.val.1)).factorial
  rw [h, Fintype.card_subtype_compl (Connected l r), Fintype.card_equiv (Fintype.equivOfCardEq hn)]
  have hb := Fintype.card_le_of_injective
    (Subtype.val : {e : X ≃ Y // Connected l r e} → X ≃ Y) Subtype.val_injective
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hn)] at hb
  omega

abbrev SizeSelection (l : X → L) (R : Type*) (s : ℕ) :=
  {A : Set L × Set R // Fintype.card (Stubs l A.1) = s}

abbrev Marked (l : X → L) (r : Y → R) (e : X ≃ Y) (s : ℕ) :=
  {A : SizeSelection l R s // ∃ i : Selected l r A.val.1 A.val.2, Extends e i.val}

omit [Fintype Y] [Fintype L] [Fintype R] in
/-- At positive size a mark is exactly the pair of block sets of an actual component. -/
theorem marked_iff (l : X → L) (r : Y → R) (e : X ≃ Y) (s : ℕ)
    (hl : Function.Surjective l) (hr : Function.Surjective r) (hs : 0 < s)
    (A : SizeSelection l R s) :
    (∃ i : Selected l r A.val.1 A.val.2, Extends e i.val) ↔
      ∃ x, (rootLeft l r e x, rootRight l r e x) = A.val := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (A.property ▸ hs)
    obtain ⟨hA, hB⟩ := rooted_selections_unique hl hr x.property i hi
    exact ⟨x, Prod.ext hA hB⟩
  · rintro ⟨x, hx⟩
    let h (p : Set L × Set R) : Prop := ∃ i : Selected l r p.1 p.2, Extends e i.val
    change h A.val
    rw [← hx]
    exact ⟨rootMatching l r e x, rootMatching_extends l r e x⟩

/-- Double count pairs of a full matching and a marked component of size `s`.
For positive `s`, dividing by `N!` gives the uniform expected component count. -/
theorem sum_marked_card (l : X → L) (r : Y → R) (s : ℕ)
    (hn : Fintype.card X = Fintype.card Y) :
    (∑ e : X ≃ Y, Fintype.card (Marked l r e s)) =
      (∑ A : SizeSelection l R s, Fintype.card (Selected l r A.val.1 A.val.2)) *
        (Fintype.card X - s).factorial := by
  let f : (Σ A : SizeSelection l R s, Extensions l r A.val.1 A.val.2) →
      (Σ e : X ≃ Y, Marked l r e s) :=
    fun p => ⟨p.2.2.val, p.1, p.2.1, p.2.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨A, i, e, he⟩ ⟨A', i', e', he'⟩ hEq
      have heq : e = e' := congrArg Sigma.fst hEq
      subst e'
      have hA : A = A' := congrArg (fun p => p.2.val) hEq
      subst A'
      have hi : i = i' := Subtype.ext (Equiv.ext fun u =>
        Subtype.ext ((he u).symm.trans (he' u)))
      subst i'
      rfl
    · rintro ⟨e, A, i, hi⟩
      exact ⟨⟨A, i, e, hi⟩, rfl⟩
  rw [← Fintype.card_sigma, ← Fintype.card_congr (Equiv.ofBijective f hf),
    Fintype.card_sigma, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => by rw [card_extensions l r _ _ hn, A.property]

/-- The uniform expectation with the denominator used in the Python calculation. -/
theorem uniform_component_mean (l : X → L) (r : Y → R) (s : ℕ)
    (hn : Fintype.card X = Fintype.card Y) (hs : s ≤ Fintype.card X) :
    (↑(∑ e : X ≃ Y, Fintype.card (Marked l r e s)) : ℚ) /
        ((Fintype.card X).factorial : ℚ) =
      (↑(∑ A : SizeSelection l R s, Fintype.card (Selected l r A.val.1 A.val.2)) : ℚ) /
        (((Fintype.card X).choose s * s.factorial : ℕ) : ℚ) := by
  rw [sum_marked_card l r s hn]
  nth_rewrite 1 [← Nat.choose_mul_factorial_mul_factorial hs]
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

section Profiles

variable {P T : Type*} [Fintype P] [Fintype T]

/-- Block labels separated by size, with the stubs inside each block still labelled. -/
abbrev PairTripleStubs (P T : Type*) := (P × Fin 2) ⊕ (T × Fin 3)

def block : PairTripleStubs P T → P ⊕ T :=
  Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)

omit [Fintype P] [Fintype T] in
theorem block_surjective : Function.Surjective (block : PairTripleStubs P T → P ⊕ T) := by
  rintro (p | t)
  · exact ⟨.inl (p, 0), rfl⟩
  · exact ⟨.inr (t, 0), rfl⟩

def selectedStubEquiv (A : Set (P ⊕ T)) :
    Stubs block A ≃ ((Sum.inl ⁻¹' A : Set P) × Fin 2) ⊕
      ((Sum.inr ⁻¹' A : Set T) × Fin 3) where
  toFun
    | ⟨.inl (p, x), h⟩ => .inl (⟨p, h⟩, x)
    | ⟨.inr (t, x), h⟩ => .inr (⟨t, h⟩, x)
  invFun
    | .inl (p, x) => ⟨.inl (p, x), p.property⟩
    | .inr (t, x) => ⟨.inr (t, x), t.property⟩
  left_inv := by rintro ⟨⟨p, x⟩ | ⟨t, x⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨p, x⟩ | ⟨t, x⟩) <;> rfl

theorem card_selectedStubs (A : Set (P ⊕ T)) :
    Fintype.card (Stubs block A) =
      Fintype.card (Sum.inl ⁻¹' A : Set P) * 2 +
      Fintype.card (Sum.inr ⁻¹' A : Set T) * 3 := by
  rw [Fintype.card_congr (selectedStubEquiv A)]
  simp

variable {P' T' : Type*} [Fintype P'] [Fintype T']

/-- Two concrete selections with the same pair/triple profile have block-preserving
stub relabelings, so they can be interchanged in the connected recurrence. -/
def profileStubEquiv (A : Set (P ⊕ T)) (A' : Set (P' ⊕ T'))
    (hp : Fintype.card (Sum.inl ⁻¹' A : Set P) = Fintype.card (Sum.inl ⁻¹' A' : Set P'))
    (ht : Fintype.card (Sum.inr ⁻¹' A : Set T) = Fintype.card (Sum.inr ⁻¹' A' : Set T')) :
    Stubs block A ≃ Stubs block A' :=
  (selectedStubEquiv A).trans
    ((((Fintype.equivOfCardEq hp).prodCongr (Equiv.refl (Fin 2))).sumCongr
      ((Fintype.equivOfCardEq ht).prodCongr (Equiv.refl (Fin 3)))).trans
      (selectedStubEquiv A').symm)

theorem profileStubEquiv_block (A : Set (P ⊕ T)) (A' : Set (P' ⊕ T'))
    (hp : Fintype.card (Sum.inl ⁻¹' A : Set P) = Fintype.card (Sum.inl ⁻¹' A' : Set P'))
    (ht : Fintype.card (Sum.inr ⁻¹' A : Set T) = Fintype.card (Sum.inr ⁻¹' A' : Set T'))
    (u v : Stubs block A) :
    block u.val = block v.val ↔
      block (profileStubEquiv A A' hp ht u).val = block (profileStubEquiv A A' hp ht v).val := by
  rcases u with ⟨⟨p, x⟩ | ⟨t, x⟩, hu⟩ <;>
    rcases v with ⟨⟨q, y⟩ | ⟨w, y⟩, hv⟩
  · change Sum.inl p = (Sum.inl q : P ⊕ T) ↔ Sum.inl
      ((Fintype.equivOfCardEq hp) ⟨p, hu⟩).val = (Sum.inl
      ((Fintype.equivOfCardEq hp) ⟨q, hv⟩).val : P' ⊕ T')
    simp only [Sum.inl.injEq, Subtype.val_inj, Equiv.apply_eq_iff_eq]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · change Sum.inl p = (Sum.inr w : P ⊕ T) ↔ Sum.inl
      ((Fintype.equivOfCardEq hp) ⟨p, hu⟩).val = (Sum.inr
      ((Fintype.equivOfCardEq ht) ⟨w, hv⟩).val : P' ⊕ T')
    simp
  · change Sum.inr t = (Sum.inl q : P ⊕ T) ↔ Sum.inr
      ((Fintype.equivOfCardEq ht) ⟨t, hu⟩).val = (Sum.inl
      ((Fintype.equivOfCardEq hp) ⟨q, hv⟩).val : P' ⊕ T')
    simp
  · change Sum.inr t = (Sum.inr w : P ⊕ T) ↔ Sum.inr
      ((Fintype.equivOfCardEq ht) ⟨t, hu⟩).val = (Sum.inr
      ((Fintype.equivOfCardEq ht) ⟨w, hv⟩).val : P' ⊕ T')
    simp only [Sum.inr.injEq, Subtype.val_inj, Equiv.apply_eq_iff_eq]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- A choice of `i` freely selectable labels from a finite block class. -/
abbrev Choose (P : Type*) (i : ℕ) := {A : Finset P // A.card = i}

/-- The root is labelled `none`, and the `i` other labels are chosen from `P`. -/
abbrev ChooseRoot (P : Type*) (i : ℕ) :=
  {A : Finset (Option P) // none ∈ A ∧ A.card = i + 1}

def chooseRootEquiv (i : ℕ) : Choose P i ≃ ChooseRoot P i where
  toFun A := ⟨A.val.insertNone, Finset.none_mem_insertNone, by
    rw [Finset.card_insertNone, A.property]⟩
  invFun A := ⟨A.val.eraseNone, by
    rw [Finset.card_eraseNone_of_mem A.property.1, A.property.2, Nat.add_sub_cancel]⟩
  left_inv A := Subtype.ext (Finset.eraseNone_insertNone A.val)
  right_inv A := Subtype.ext (by
    dsimp
    rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem A.property.1])

/-- Profile multiplicities with no marked root. -/
theorem card_profile (i j : ℕ) :
    Fintype.card (Choose P i × Choose T j) =
      (Fintype.card P).choose i * (Fintype.card T).choose j := by
  simp [Choose]

/-- Profile multiplicities with a fixed pair root. `P` labels the remaining pairs. -/
theorem card_pair_root_profile (i j : ℕ) :
    Fintype.card (ChooseRoot P i × Choose T j) =
      (Fintype.card P).choose i * (Fintype.card T).choose j := by
  rw [Fintype.card_prod, ← Fintype.card_congr (chooseRootEquiv (P := P) i)]
  simp [Choose]

/-- Profile multiplicities with a fixed triple root. `T` labels the remaining triples. -/
theorem card_triple_root_profile (i j : ℕ) :
    Fintype.card (Choose P i × ChooseRoot T j) =
      (Fintype.card P).choose i * (Fintype.card T).choose j := by
  rw [Fintype.card_prod, ← Fintype.card_congr (chooseRootEquiv (P := T) j)]
  simp [Choose]

end Profiles

end
end HelfgottStubComponents
