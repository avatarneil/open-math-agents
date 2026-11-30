import Mathlib
import MatchingLocalCover
import MatchingPatternCounts

/-!
# Connected hom counts into a disjoint union of alternating cycles, and cycle surgery

Reusable link for MathOverflow 286057(a) (`MatchingCycleSurgery`).

The union of two perfect matchings `R, B` is modelled exactly as a disjoint union of
alternating even cycles: `Cycles N := Σ i : ι, ZMod (N i)` with partner maps acting on
each block by `MatchingLocalCover.cycP (N i)`.  (A common edge of `R` and `B` is the
block `N i = 2`.)

Main results, for a pattern `P : Finset (Bool × Fin n × Fin n)` whose constraint graph
is connected (`MatchingLocalCover.ConnectedFrom P i₀`):

* `homCount_sigma`: the hom count into `Cycles N` is `∑ i, cycHom (N i) P`, the sum
  of the hom counts into the individual cycles.
* `homCount_sigma_split`: if every `N i` is even, this equals
  `∑_{short lengths ℓ ≤ n} cycHom ℓ P + (total long length) * lineCount P i₀ 0`.
* `homCount_surgery` (**the surgery lemma**): two cycle families with the same
  multiset of short (`≤ n`) lengths and the same total long length have equal
  hom counts for every connected pattern on `n` labels.
* `homCount_surgery_rel`: the same, stated with `MatchingPatternCounts.homCount` for the
  relational structure `fun c x y => y = σ c x`, i.e. exactly the hypothesis shape of
  `MatchingPatternCounts.injCount_eq_of_homCount_eq` (restricted to connected sources).

Disconnected sources (products over components) are handled elsewhere.
-/

open Classical

set_option linter.unusedSectionVars false

namespace MatchingSurgeryCounts

open MatchingLocalCover

/-! ### The model -/

variable {ι : Type*} [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]

/-- Disjoint union of alternating cycles of lengths `N i`. -/
abbrev Cycles := Σ i : ι, ZMod (N i)

/-- Partner maps on the disjoint union: `cycP` on each block. -/
def sigP (c : Bool) (p : Cycles N) : Cycles N := ⟨p.1, cycP (N p.1) c p.2⟩

lemma sigP_involutive (h2 : ∀ i, 2 ∣ N i) (c : Bool) : Function.Involutive (sigP N c) := by
  rintro ⟨i, x⟩
  simp [sigP, cycP_involutive (h2 i) c x]

/-- Hom count of a pattern into a single cycle `ZMod N`. -/
noncomputable def cycHom (L : ℕ) [NeZero L] {n : ℕ} (P : Pattern n) : ℕ :=
  (Finset.univ.filter fun f : Fin n → ZMod L => IsHomP (cycP L) P f).card

/-- `cycHom` as a total function of the length (`0` at length `0`), so that it can be
mapped over a multiset of lengths. -/
noncomputable def cycHom' {n : ℕ} (P : Pattern n) (L : ℕ) : ℕ :=
  if h : L = 0 then 0 else haveI : NeZero L := ⟨h⟩; cycHom L P

lemma cycHom'_eq {n : ℕ} (P : Pattern n) (L : ℕ) [NeZero L] : cycHom' P L = cycHom L P := by
  simp [cycHom', NeZero.ne L]

/-- Total hom count into the disjoint union. -/
noncomputable def sigHom {n : ℕ} (P : Pattern n) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Cycles N => IsHomP (sigP N) P f).card

/-! ### Connected patterns land in a single block -/

variable {N}

lemma block_const {n : ℕ} {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀)
    {f : Fin n → Cycles N} (hf : IsHomP (sigP N) P f) (j : Fin n) : (f j).1 = (f i₀).1 := by
  induction hc j with
  | refl => rfl
  | @tail i j _ hij ih =>
    obtain ⟨c, h | h⟩ := hij
    · rw [hf _ h]; exact ih
    · have e : f i = sigP N c (f j) := hf _ h
      rw [← ih, e]; rfl

/-- Coordinate on block `i` (junk `0` off the block). -/
noncomputable def coord (i : ι) (p : Cycles N) : ZMod (N i) :=
  if h : p.1 = i then h ▸ p.2 else 0

@[simp] lemma coord_mk (i : ι) (x : ZMod (N i)) : coord i (⟨i, x⟩ : Cycles N) = x := by
  simp [coord]

lemma mk_coord {i : ι} {p : Cycles N} (h : p.1 = i) : (⟨i, coord i p⟩ : Cycles N) = p := by
  obtain ⟨i', x⟩ := p
  simp only at h; subst h; simp

lemma coord_sigP {i : ι} {p : Cycles N} (h : p.1 = i) (c : Bool) :
    coord i (sigP N c p) = cycP (N i) c (coord i p) := by
  obtain ⟨i', x⟩ := p
  simp only at h; subst h; simp [sigP]

/-- Homs of a connected pattern into the union = Σ over blocks of homs into that block. -/
noncomputable def sigmaEquiv {n : ℕ} {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    (Σ i : ι, {g : Fin n → ZMod (N i) // IsHomP (cycP (N i)) P g}) ≃
      {f : Fin n → Cycles N // IsHomP (sigP N) P f} where
  toFun q := ⟨fun j => ⟨q.1, q.2.1 j⟩, fun x hx => by
    simp only [sigP]; rw [q.2.2 x hx]⟩
  invFun f := ⟨(f.1 i₀).1, ⟨fun j => coord (f.1 i₀).1 (f.1 j), fun x hx => by
    simp only
    rw [f.2 x hx, coord_sigP (block_const hc f.2 _)]⟩⟩
  left_inv q := by
    obtain ⟨i, g, hg⟩ := q
    simp
  right_inv f := by
    apply Subtype.ext; funext j
    exact mk_coord (block_const hc f.2 j)

/-- **Connected hom counts add over the cycles of the target.** -/
theorem homCount_sigma {n : ℕ} {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    sigHom N P = ∑ i, cycHom (N i) P := by
  have h1 : sigHom N P = Fintype.card {f : Fin n → Cycles N // IsHomP (sigP N) P f} := by
    rw [sigHom, Fintype.card_subtype]
  rw [h1, ← Fintype.card_congr (sigmaEquiv hc), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cycHom, Fintype.card_subtype]

/-! ### Splitting into short and long cycles -/

/-- The multiset of cycle lengths. -/
def lengths (N : ι → ℕ) : Multiset ℕ := Finset.univ.val.map N

lemma homCount_sigma_lengths {n : ℕ} {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    sigHom N P = ((lengths N).map (cycHom' P)).sum := by
  rw [homCount_sigma hc, lengths, Multiset.map_map]
  simp only [Function.comp_def, cycHom'_eq]
  rfl

/-- Split by length: short cycles (`ℓ ≤ n`) contribute their own counts; each long cycle
contributes `ℓ * lineCount P i₀ 0` by `MatchingLocalCover.homCount_cycle`. -/
theorem homCount_sigma_split (h2 : ∀ i, 2 ∣ N i) {n : ℕ} {P : Pattern n} {i₀ : Fin n}
    (hc : ConnectedFrom P i₀) :
    sigHom N P = (((lengths N).filter (· ≤ n)).map (cycHom' P)).sum
      + ((lengths N).filter (n < ·)).sum * lineCount P i₀ 0 := by
  rw [homCount_sigma_lengths hc]
  conv_lhs => rw [← Multiset.filter_add_not (· ≤ n) (lengths N)]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  have hfilt : (lengths N).filter (fun x => ¬ x ≤ n) = (lengths N).filter (n < ·) :=
    Multiset.filter_congr fun x _ => by simp
  rw [hfilt]
  have hmul : ∀ (s : Multiset ℕ) (b : ℕ), s.sum * b = (s.map fun x => x * b).sum := by
    intro s b
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [add_mul, ih]
  rw [hmul]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  obtain ⟨hxm, hlt⟩ := Multiset.mem_filter.1 hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hxm
  rw [cycHom'_eq, cycHom, homCount_cycle (h2 i) hlt hc]

/-- **Surgery invariance.**  Two disjoint unions of even alternating cycles with the same
multiset of short lengths (`≤ n`) and the same total long length (`> n`) have the same
hom count for every connected pattern on `n` labels. -/
theorem homCount_surgery {ι' : Type*} [Fintype ι'] {N' : ι' → ℕ} [∀ i, NeZero (N' i)]
    (h2 : ∀ i, 2 ∣ N i) (h2' : ∀ i, 2 ∣ N' i) {n : ℕ}
    (hshort : (lengths N).filter (· ≤ n) = (lengths N').filter (· ≤ n))
    (hlong : ((lengths N).filter (n < ·)).sum = ((lengths N').filter (n < ·)).sum)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    sigHom N P = sigHom N' P := by
  rw [homCount_sigma_split h2 hc, homCount_sigma_split h2' hc, hshort, hlong]

/-! ### In the language of `MatchingPatternCounts` -/

/-- The coloured relational structure of a partner map family. -/
def rel {V : Type*} (σ : Bool → V → V) : Bool → V → V → Prop := fun c x y => y = σ c x

lemma isHom_rel_iff {V : Type*} (σ : Bool → V → V) {n : ℕ} (P : Pattern n) (f : Fin n → V) :
    MatchingPatternCounts.IsHom (rel σ) P f ↔ IsHomP σ P f := Iff.rfl

lemma homCount_rel_eq (N : ι → ℕ) [∀ i, NeZero (N i)] {n : ℕ} (P : Pattern n) :
    MatchingPatternCounts.homCount (rel (sigP N)) P = sigHom N P := rfl

/-- Surgery invariance, stated for `MatchingPatternCounts.homCount`. -/
theorem homCount_surgery_rel {ι' : Type*} [Fintype ι'] {N' : ι' → ℕ} [∀ i, NeZero (N' i)]
    (h2 : ∀ i, 2 ∣ N i) (h2' : ∀ i, 2 ∣ N' i) {n : ℕ}
    (hshort : (lengths N).filter (· ≤ n) = (lengths N').filter (· ≤ n))
    (hlong : ((lengths N).filter (n < ·)).sum = ((lengths N').filter (n < ·)).sum)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    MatchingPatternCounts.homCount (rel (sigP N)) P
      = MatchingPatternCounts.homCount (rel (sigP N')) P :=
  homCount_surgery h2 h2' hshort hlong hc

/-- Concrete form with cycle lengths `2 * r i`, `r i > 0`. -/
theorem homCount_surgery_two_mul {ι' : Type*} [Fintype ι'] {r : ι → ℕ} {r' : ι' → ℕ}
    [∀ i, NeZero (r i)] [∀ i, NeZero (r' i)] {n : ℕ}
    (hshort : (lengths (fun i => 2 * r i)).filter (· ≤ n)
      = (lengths (fun i => 2 * r' i)).filter (· ≤ n))
    (hlong : ((lengths (fun i => 2 * r i)).filter (n < ·)).sum
      = ((lengths (fun i => 2 * r' i)).filter (n < ·)).sum)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    sigHom (fun i => 2 * r i) P = sigHom (fun i => 2 * r' i) P :=
  homCount_surgery (fun _ => dvd_mul_right 2 _) (fun _ => dvd_mul_right 2 _) hshort hlong hc

end MatchingSurgeryCounts

#print axioms MatchingSurgeryCounts.homCount_sigma
#print axioms MatchingSurgeryCounts.homCount_sigma_split
#print axioms MatchingSurgeryCounts.homCount_surgery
#print axioms MatchingSurgeryCounts.homCount_surgery_rel
