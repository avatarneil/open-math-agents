import MatchingPatternCounts
import MatchingLocalCover

/-!
# Connected source patterns suffice

Reusable link for MathOverflow 286057(a).

For `Bool`-coloured patterns (`MatchingPatternCounts.Pattern Bool n`, which is definitionally
`MatchingLocalCover.Pattern n`) and arbitrary finite targets `G : Bool → V → V → Prop`,
`H : Bool → W → W → Prop`:

* `homCount_eq_of_connected_homCount_eq`: if `homCount G P = homCount H P` for every pattern
  `P` on `n ≤ k` labels that is `ConnectedFrom` some label, then the hom counts agree for
  **every** pattern on `n ≤ k` labels (empty, disconnected, isolated labels, loops, …).
* `injCount_eq_of_connected_homCount_eq`, `indCount_eq_of_connected_homCount_eq`: the
  same hypothesis gives equal injective and induced counts (via `MatchingPatternCounts`).

Proof: strong induction on the number of labels, for patterns indexed by an arbitrary finite
type.  Pick a label `a₀` and let `S` be the set of labels reachable from it in the undirected
constraint graph.  If `S` is everything, transport to `Fin n` and use the hypothesis.
Otherwise no constraint crosses `S`, so homs of `P` are pairs of homs of `P|S` and `P|Sᶜ`
(both on fewer labels), and the count is the product.  The empty index type has exactly
one (vacuous) hom on both sides.  The theorem is about the source only; nothing is assumed
about `G`, `H` (no symmetry, involutivity or looplessness).
-/

open Classical

set_option linter.unusedSectionVars false

namespace MatchingSourceComponents

/-- A `Bool`-coloured pattern on an arbitrary label type. -/
abbrev GPat (α : Type*) := Finset (Bool × α × α)

variable {V W : Type*} [Fintype V] [Fintype W]

def IsHomG (G : Bool → V → V → Prop) {α : Type*} (P : GPat α) (f : α → V) : Prop :=
  ∀ x ∈ P, G x.1 (f x.2.1) (f x.2.2)

noncomputable def cnt (G : Bool → V → V → Prop) {α : Type*} [Fintype α] (P : GPat α) : ℕ :=
  Fintype.card {f : α → V // IsHomG G P f}

/-- Undirected adjacency of the constraint graph (same as `MatchingLocalCover.Adj`). -/
def GAdj {α : Type*} (P : GPat α) (i j : α) : Prop := ∃ c, (c, i, j) ∈ P ∨ (c, j, i) ∈ P

lemma homCount_eq_cnt (G : Bool → V → V → Prop) {n : ℕ}
    (P : MatchingPatternCounts.Pattern Bool n) :
    MatchingPatternCounts.homCount G P = cnt G P := by
  unfold MatchingPatternCounts.homCount cnt
  rw [Fintype.card_subtype]
  rfl

/-! ### Relabelling -/

/-- Push a pattern along a bijection of labels. -/
def mapPat {α β : Type*} (e : α ≃ β) (P : GPat α) : GPat β :=
  P.map ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr e e)).toEmbedding)

lemma mem_mapPat {α β : Type*} (e : α ≃ β) (P : GPat α) (c : Bool) (a b : α) :
    (c, e a, e b) ∈ mapPat e P ↔ (c, a, b) ∈ P := by
  unfold mapPat
  rw [Finset.mem_map_equiv]
  simp

lemma isHomG_mapPat (G : Bool → V → V → Prop) {α β : Type*} (e : α ≃ β) (P : GPat α)
    (g : β → V) : IsHomG G (mapPat e P) g ↔ IsHomG G P (g ∘ e) := by
  unfold IsHomG mapPat
  constructor
  · intro h x hx
    exact h _ (Finset.mem_map_of_mem _ hx)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact h x hx

lemma cnt_mapPat (G : Bool → V → V → Prop) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : GPat α) : cnt G (mapPat e P) = cnt G P := by
  unfold cnt
  symm
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl V)) ?_)
  intro f
  rw [isHomG_mapPat]
  have : ((Equiv.arrowCongr e (Equiv.refl V)) f) ∘ e = f := by
    funext a; simp
  rw [this]

/-! ### Splitting along a closed set of labels -/

/-- The sub-pattern induced on the labels satisfying `p`. -/
noncomputable def restr {α : Type*} [Fintype α] (P : GPat α) (p : α → Prop) :
    GPat {a // p a} :=
  Finset.univ.filter fun y => (y.1, y.2.1.1, y.2.2.1) ∈ P

lemma mem_restr {α : Type*} [Fintype α] (P : GPat α) (p : α → Prop)
    (y : Bool × {a // p a} × {a // p a}) : y ∈ restr P p ↔ (y.1, y.2.1.1, y.2.2.1) ∈ P := by
  simp [restr]

/-- Glue homs on the two sides of a closed set of labels. -/
noncomputable def glue {α : Type*} (p : α → Prop) (g : {a // p a} → V)
    (h : {a // ¬ p a} → V) : α → V :=
  fun a => if ha : p a then g ⟨a, ha⟩ else h ⟨a, ha⟩

lemma isHomG_glue (G : Bool → V → V → Prop) {α : Type*} [Fintype α] (P : GPat α)
    (p : α → Prop) (hP : ∀ x ∈ P, (p x.2.1 ↔ p x.2.2)) (g : {a // p a} → V)
    (h : {a // ¬ p a} → V) (hg : IsHomG G (restr P p) g)
    (hh : IsHomG G (restr P fun a => ¬ p a) h) : IsHomG G P (glue p g h) := by
  intro x hx
  have hiff := hP x hx
  by_cases h1 : p x.2.1
  · have h2 : p x.2.2 := hiff.1 h1
    have := hg (x.1, ⟨x.2.1, h1⟩, ⟨x.2.2, h2⟩) ((mem_restr _ _ _).2 hx)
    simpa only [glue, h1, h2, dite_true] using this
  · have h2 : ¬ p x.2.2 := fun h => h1 (hiff.2 h)
    have := hh (x.1, ⟨x.2.1, h1⟩, ⟨x.2.2, h2⟩) ((mem_restr _ _ _).2 hx)
    simpa only [glue, h1, h2, dite_false] using this

lemma isHomG_restr (G : Bool → V → V → Prop) {α : Type*} [Fintype α] (P : GPat α)
    (p : α → Prop) (f : α → V) (hf : IsHomG G P f) :
    IsHomG G (restr P p) (fun a => f a.1) :=
  fun _ hy => hf _ ((mem_restr _ _ _).1 hy)

/-- The splitting bijection. -/
noncomputable def splitEquiv (G : Bool → V → V → Prop) {α : Type*} [Fintype α] (P : GPat α)
    (p : α → Prop) (hP : ∀ x ∈ P, (p x.2.1 ↔ p x.2.2)) :
    {f : α → V // IsHomG G P f} ≃
      {g : {a // p a} → V // IsHomG G (restr P p) g} ×
        {h : {a // ¬ p a} → V // IsHomG G (restr P fun a => ¬ p a) h} where
  toFun f := (⟨fun a => f.1 a.1, isHomG_restr G P p f.1 f.2⟩,
    ⟨fun a => f.1 a.1, isHomG_restr G P _ f.1 f.2⟩)
  invFun gh := ⟨glue p gh.1.1 gh.2.1, isHomG_glue G P p hP _ _ gh.1.2 gh.2.2⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    by_cases ha : p a <;> simp [glue, ha]
  right_inv gh := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext a; simp [glue, a.2]
    · funext a; simp [glue, a.2]

/-- If no constraint crosses `p`, hom counts multiply. -/
theorem cnt_split (G : Bool → V → V → Prop) {α : Type*} [Fintype α] (P : GPat α)
    (p : α → Prop) (hP : ∀ x ∈ P, (p x.2.1 ↔ p x.2.2)) :
    cnt G P = cnt G (restr P p) * cnt G (restr P (fun a => ¬ p a)) := by
  unfold cnt
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    ← Nat.card_prod]
  exact Nat.card_congr (splitEquiv G P p hP)

/-! ### Reachable sets -/

lemma reach_closed {α : Type*} (P : GPat α) (a₀ : α) :
    ∀ x ∈ P, (Relation.ReflTransGen (GAdj P) a₀ x.2.1 ↔
      Relation.ReflTransGen (GAdj P) a₀ x.2.2) := by
  intro x hx
  constructor
  · intro h; exact h.tail ⟨x.1, Or.inl hx⟩
  · intro h; exact h.tail ⟨x.1, Or.inr hx⟩

lemma connectedFrom_mapPat {α : Type*} {n : ℕ} (e : α ≃ Fin n) (P : GPat α) (a₀ : α)
    (h : ∀ a, Relation.ReflTransGen (GAdj P) a₀ a) :
    MatchingLocalCover.ConnectedFrom (mapPat e P) (e a₀) := by
  intro j
  have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
  rw [hj]
  refine Relation.ReflTransGen.lift e ?_ _ _ (h (e.symm j))
  rintro a b ⟨c, hab | hab⟩
  · exact ⟨c, Or.inl ((mem_mapPat e P c a b).2 hab)⟩
  · exact ⟨c, Or.inr ((mem_mapPat e P c b a).2 hab)⟩

lemma cnt_of_isEmpty (G : Bool → V → V → Prop) {α : Type*} [Fintype α] [IsEmpty α]
    (P : GPat α) : cnt G P = 1 := by
  unfold cnt
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨isEmptyElim, fun x _ => isEmptyElim x.2.1⟩,
    fun f => Subtype.ext (funext fun a => isEmptyElim a)⟩

/-! ### Main theorem -/

/-- General-index form: connected hom counts on `≤ k` labels determine all hom counts on
`≤ k` labels, for patterns on any finite label type. -/
theorem cnt_eq_of_connected (G : Bool → V → V → Prop) (H : Bool → W → W → Prop) (k : ℕ)
    (hconn : ∀ n ≤ k, ∀ (P : MatchingLocalCover.Pattern n) (i₀ : Fin n),
      MatchingLocalCover.ConnectedFrom P i₀ →
        MatchingPatternCounts.homCount G P = MatchingPatternCounts.homCount H P) :
    ∀ (m : ℕ) (α : Type) [Fintype α], Fintype.card α = m → m ≤ k →
      ∀ P : GPat α, cnt G P = cnt H P := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro α _ hm hk P
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let p : α → Prop := fun a => Relation.ReflTransGen (GAdj P) a₀ a
    by_cases hall : ∀ a, p a
    · let e := Fintype.equivFin α
      have hc := connectedFrom_mapPat e P a₀ hall
      have := hconn (Fintype.card α) (by omega) (mapPat e P) (e a₀) hc
      rw [homCount_eq_cnt, homCount_eq_cnt, cnt_mapPat, cnt_mapPat] at this
      exact this
    · push Not at hall
      obtain ⟨b, hb⟩ := hall
      have hcl := reach_closed P a₀
      rw [cnt_split G P p hcl, cnt_split H P p hcl]
      have h1 : Fintype.card {a // p a} < m := hm ▸ Fintype.card_subtype_lt hb
      have h2 : Fintype.card {a // ¬ p a} < m :=
        hm ▸ Fintype.card_subtype_lt (p := fun a => ¬ p a) (x := a₀)
          (not_not.2 Relation.ReflTransGen.refl)
      rw [ih _ h1 {a // p a} rfl (by omega) (restr P p),
        ih _ h2 {a // ¬ p a} rfl (by omega) (restr P fun a => ¬ p a)]
  · have : IsEmpty α := not_nonempty_iff.1 hne
    rw [cnt_of_isEmpty, cnt_of_isEmpty]

/-- **Connected source patterns suffice.**  If two finite `Bool`-coloured targets have equal
hom counts for every connected pattern on at most `k` labels, they have equal hom counts for
every pattern on at most `k` labels (including the empty pattern on `Fin 0`, disconnected
patterns and isolated labels). -/
theorem homCount_eq_of_connected_homCount_eq (G : Bool → V → V → Prop)
    (H : Bool → W → W → Prop) (k : ℕ)
    (hconn : ∀ n ≤ k, ∀ (P : MatchingLocalCover.Pattern n) (i₀ : Fin n),
      MatchingLocalCover.ConnectedFrom P i₀ →
        MatchingPatternCounts.homCount G P = MatchingPatternCounts.homCount H P) :
    ∀ n ≤ k, ∀ P : MatchingPatternCounts.Pattern Bool n,
      MatchingPatternCounts.homCount G P = MatchingPatternCounts.homCount H P := by
  intro n hn P
  rw [homCount_eq_cnt, homCount_eq_cnt]
  exact cnt_eq_of_connected G H k hconn n (Fin n) (Fintype.card_fin n) hn P

/-- Connected hom counts determine injective counts (patterns on `≤ k` labels). -/
theorem injCount_eq_of_connected_homCount_eq (G : Bool → V → V → Prop)
    (H : Bool → W → W → Prop) (k : ℕ)
    (hconn : ∀ n ≤ k, ∀ (P : MatchingLocalCover.Pattern n) (i₀ : Fin n),
      MatchingLocalCover.ConnectedFrom P i₀ →
        MatchingPatternCounts.homCount G P = MatchingPatternCounts.homCount H P) :
    ∀ n ≤ k, ∀ P : MatchingPatternCounts.Pattern Bool n,
      MatchingPatternCounts.injCount G P = MatchingPatternCounts.injCount H P :=
  MatchingPatternCounts.injCount_eq_of_homCount_eq G H k
    (homCount_eq_of_connected_homCount_eq G H k hconn)

/-- Connected hom counts determine labelled induced counts of loopless patterns
(patterns on `≤ k` labels). -/
theorem indCount_eq_of_connected_homCount_eq (G : Bool → V → V → Prop)
    (H : Bool → W → W → Prop) (k : ℕ)
    (hconn : ∀ n ≤ k, ∀ (P : MatchingLocalCover.Pattern n) (i₀ : Fin n),
      MatchingLocalCover.ConnectedFrom P i₀ →
        MatchingPatternCounts.homCount G P = MatchingPatternCounts.homCount H P) :
    ∀ n ≤ k, ∀ Q ⊆ MatchingPatternCounts.offDiag Bool n,
      MatchingPatternCounts.indCount G Q = MatchingPatternCounts.indCount H Q :=
  MatchingPatternCounts.indCount_eq_of_homCount_eq G H k
    (homCount_eq_of_connected_homCount_eq G H k hconn)

end MatchingSourceComponents

#print axioms MatchingSourceComponents.cnt_split
#print axioms MatchingSourceComponents.homCount_eq_of_connected_homCount_eq
#print axioms MatchingSourceComponents.injCount_eq_of_connected_homCount_eq
#print axioms MatchingSourceComponents.indCount_eq_of_connected_homCount_eq
