import Mathlib.Logic.Equiv.Fintype

/-!
# Tuple-pattern transitivity for a perfect matching

Model the matched pairs by `α × Bool`, with the partner operation flipping
the Boolean coordinate. Two injective tuples in this space lie in the same
orbit under matching-preserving permutations exactly when the same positions
are paired.
-/

namespace MatchingTupleExtension

universe u v

/-- The other endpoint of a fixed matching edge. -/
def partner {α : Type u} (p : α × Bool) : α × Bool :=
  (p.1, !p.2)

private theorem fst_eq_iff_eq_or_partner {α : Type u} (p q : α × Bool) :
    p.1 = q.1 ↔ p = q ∨ partner p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  cases b <;> cases d <;> simp [partner]

private noncomputable def rangeEquiv {ι : Type v} {α : Type u}
    (f g : ι → α) (h : ∀ i j, f i = f j ↔ g i = g j) :
    Set.range f ≃ Set.range g := by
  classical
  let toRange : Set.range f → Set.range g :=
    fun x => ⟨g (Classical.choose x.property), Set.mem_range_self _⟩
  refine Equiv.ofBijective toRange ⟨?_, ?_⟩
  · intro x y hxy
    have hvalues := congrArg Subtype.val hxy
    change g (Classical.choose x.property) = g (Classical.choose y.property)
      at hvalues
    apply Subtype.ext
    rw [← Classical.choose_spec x.property, ← Classical.choose_spec y.property]
    exact (h _ _).mpr hvalues
  · rintro ⟨_, ⟨i, rfl⟩⟩
    refine ⟨⟨f i, Set.mem_range_self i⟩, Subtype.ext ?_⟩
    exact (h _ _).mp (Classical.choose_spec (Set.mem_range_self i))

private theorem rangeEquiv_apply {ι : Type v} {α : Type u}
    (f g : ι → α) (h : ∀ i j, f i = f j ↔ g i = g j) (i : ι) :
    (rangeEquiv f g h ⟨f i, Set.mem_range_self i⟩ : α) = g i := by
  change g (Classical.choose (Set.mem_range_self i)) = g i
  exact (h _ _).mp (Classical.choose_spec (Set.mem_range_self i))

private def flip (flag bit : Bool) : Bool :=
  if flag then !bit else bit

private theorem flip_involutive (flag bit : Bool) : flip flag (flip flag bit) = bit := by
  cases flag <;> simp [flip]

private theorem flip_commutes (flag bit : Bool) : flip flag (!bit) = !(flip flag bit) := by
  cases flag <;> simp [flip]

private theorem flip_matches (a b c d : Bool) (h : a = b ↔ c = d) :
    flip (a != c) b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [flip]

private def pairPerm {α : Type u} (e : Equiv.Perm α) (flags : α → Bool) :
    Equiv.Perm (α × Bool) where
  toFun p := (e p.1, flip (flags p.1) p.2)
  invFun p := (e.symm p.1, flip (flags (e.symm p.1)) p.2)
  left_inv p := by simp [flip_involutive]
  right_inv p := by simp [flip_involutive]

/-- An injective tuple can be carried to any tuple with the same internal
pair pattern by a permutation of the ambient matching. -/
theorem exists_perm_of_same_pattern {ι : Type v} {α : Type u} [Finite α]
    {x y : ι → α × Bool} (hx : Function.Injective x) (hy : Function.Injective y)
    (hPattern : ∀ i j, partner (x i) = x j ↔ partner (y i) = y j) :
    ∃ e : Equiv.Perm (α × Bool), (∀ p, e (partner p) = partner (e p)) ∧
      ∀ i, e (x i) = y i := by
  classical
  let f := fun i => (x i).1
  let g := fun i => (y i).1
  have hFiber : ∀ i j, f i = f j ↔ g i = g j := by
    intro i j
    have hEquality : x i = x j ↔ y i = y j :=
      ⟨fun hij => congrArg y (hx hij), fun hij => congrArg x (hy hij)⟩
    exact (fst_eq_iff_eq_or_partner (x i) (x j)).trans <|
      (or_congr hEquality (hPattern i j)).trans (fst_eq_iff_eq_or_partner (y i) (y j)).symm
  let e : Equiv.Perm α := (rangeEquiv f g hFiber).extendSubtype
  let flags : α → Bool := fun a =>
    if ha : a ∈ Set.range f then
      (x (Classical.choose ha)).2 != (y (Classical.choose ha)).2
    else false
  refine ⟨pairPerm e flags, ?_, ?_⟩
  · intro p
    change (e p.1, flip (flags p.1) (!p.2)) = (e p.1, !(flip (flags p.1) p.2))
    rw [flip_commutes]
  · intro i
    apply Prod.ext
    · change (rangeEquiv f g hFiber).extendSubtype (f i) = g i
      rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self i)]
      exact rangeEquiv_apply f g hFiber i
    · change flip (flags (f i)) (x i).2 = (y i).2
      let hi : f i ∈ Set.range f := Set.mem_range_self i
      dsimp only [flags]
      rw [dif_pos hi]
      let j := Classical.choose hi
      have hj : f j = f i := Classical.choose_spec hi
      have hj' : g j = g i := (hFiber j i).mp hj
      apply flip_matches
      exact ⟨
        fun h => congrArg Prod.snd (congrArg y (hx (Prod.ext hj h))),
        fun h => congrArg Prod.snd (congrArg x (hy (Prod.ext hj' h)))⟩

/-- Internal pair patterns classify the orbits of injective tuples under
the stabilizer of the matching. -/
theorem same_pattern_iff_exists_perm {ι : Type v} {α : Type u} [Finite α]
    {x y : ι → α × Bool} (hx : Function.Injective x) (hy : Function.Injective y) :
    (∀ i j, partner (x i) = x j ↔ partner (y i) = y j) ↔
      ∃ e : Equiv.Perm (α × Bool), (∀ p, e (partner p) = partner (e p)) ∧
        ∀ i, e (x i) = y i := by
  refine ⟨exists_perm_of_same_pattern hx hy, ?_⟩
  rintro ⟨e, he, hem⟩ i j
  rw [← hem i, ← hem j, ← he, e.injective.eq_iff]

private def pairSetoid {Ω : Type u} {p : Ω → Ω} (hp : Function.Involutive p) :
    Setoid Ω where
  r a b := a = b ∨ p a = b
  iseqv := {
    refl := fun a => Or.inl rfl
    symm := by
      rintro a b (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hp a)
    trans := by
      rintro a b c (rfl | rfl) h
      · exact h
      · rcases h with (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (hp a).symm }

private theorem pairModel {Ω : Type u} {p : Ω → Ω} (hp : Function.Involutive p)
    (hn : ∀ a, p a ≠ a) :
    ∃ e : Quotient (pairSetoid hp) × Bool ≃ Ω, ∀ a, e (partner a) = p (e a) := by
  let q := Quotient.mk (pairSetoid hp)
  let pick : Quotient (pairSetoid hp) × Bool → Ω :=
    fun a => if a.2 then p a.1.out else a.1.out
  have hclass (a : Quotient (pairSetoid hp) × Bool) : q (pick a) = a.1 := by
    rcases a with ⟨c, b⟩
    cases b
    · exact c.out_eq
    · change q (p c.out) = c
      exact (Quotient.sound (Or.inr rfl : c.out = p c.out ∨ p c.out = p c.out)).symm.trans
        c.out_eq
  have hInjective : Function.Injective pick := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hac : a = c := (hclass (a, b)).symm.trans ((congrArg q h).trans (hclass (c, d)))
    subst c
    cases b <;> cases d
    · rfl
    · exact (hn a.out h.symm).elim
    · exact (hn a.out h).elim
    · rfl
  have hSurjective : Function.Surjective pick := by
    intro a
    have h : (q a).out = a ∨ p (q a).out = a := Quotient.exact (q a).out_eq
    rcases h with ha | ha
    · exact ⟨(q a, false), ha⟩
    · exact ⟨(q a, true), ha⟩
  refine ⟨Equiv.ofBijective pick ⟨hInjective, hSurjective⟩, ?_⟩
  rintro ⟨a, b⟩
  cases b
  · rfl
  · exact (hp a.out).symm

/-- For every fixed perfect matching on a finite type, internal pair patterns
classify the orbits of injective tuples under its stabilizer. -/
theorem same_pattern_iff_exists_perm_of_involution {ι : Type v} {Ω : Type u} [Finite Ω]
    {p : Ω → Ω} (hp : Function.Involutive p) (hn : ∀ a, p a ≠ a)
    {x y : ι → Ω} (hx : Function.Injective x) (hy : Function.Injective y) :
    (∀ i j, p (x i) = x j ↔ p (y i) = y j) ↔
      ∃ e : Equiv.Perm Ω, (∀ a, e (p a) = p (e a)) ∧ ∀ i, e (x i) = y i := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := pairModel hp hn
    have hback (a : Ω) : f.symm (p a) = partner (f.symm a) := by
      apply f.injective
      rw [f.apply_symm_apply, hf, f.apply_symm_apply]
    have hm (i j : ι) :
        partner (f.symm (x i)) = f.symm (x j) ↔
          partner (f.symm (y i)) = f.symm (y j) := by
      rw [← hback, ← hback, f.symm.injective.eq_iff, f.symm.injective.eq_iff]
      exact h i j
    obtain ⟨e, he, hem⟩ :=
      exists_perm_of_same_pattern (f.symm.injective.comp hx) (f.symm.injective.comp hy) hm
    refine ⟨f.symm.trans (e.trans f), ?_, ?_⟩
    · intro a
      change f (e (f.symm (p a))) = p (f (e (f.symm a)))
      rw [hback, he, hf]
    · intro i
      change f (e (f.symm (x i))) = y i
      have hi : e (f.symm (x i)) = f.symm (y i) := hem i
      rw [hi, f.apply_symm_apply]
  · rintro ⟨e, he, hem⟩ i j
    rw [← hem i, ← hem j, ← he, e.injective.eq_iff]

end MatchingTupleExtension
