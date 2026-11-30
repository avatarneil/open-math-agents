import MatchingConcreteSurgery
import MatchingUniformEmbeddingLaw
import MatchingProfileLaw

/-!
# Transport of prescribed copies to the modular cycle model

For blue matchings `C` on `Fin t × Bool` and `B` on `Fin m × Bool` (both over the
canonical red matching), and any concrete cycle models `M : Model C.1`,
`N : Model B.1`, the red-preserving embeddings carrying `C` into `B` are in
bijection with the injective two-colour partner homomorphisms
`Cycles M.evenLength → Cycles N.evenLength`; the bijection is conjugation by
`M.modEquiv` and `N.modEquiv`.

* `compatibleEquiv`: the explicit equivalence (embedding-subtype form).
* `copies_eq_filter_card`: `copies C B` as a `Finset.filter.card` over
  embeddings of the cycle unions.
* `copies_eq_natCard_hom`: the same count for the function-subtype
  `{f // Injective f ∧ ∀ c x, f (sigP c x) = sigP c (f x)}`
  (definitionally `MatchingCycleEmbeddings.Emb`).

We also build, for a profile `a : Profile r`, a canonical source matching on
`Fin (size a) × Bool` with a model whose widths are `j+1` repeated `a j` times.
-/

open Classical
open scoped BigOperators

namespace MatchingEmbeddingTransport

open MatchingActualProfile MatchingPrescribedEdges MatchingConcreteSurgery
  MatchingSurgeryCounts

/-- Every modular cycle of a model is nonempty. -/
instance Model.instNeZeroEvenLength {m : ℕ} {b : Vertices m → Vertices m} (a : Model b)
    (i : Fin a.widths.length) : NeZero (a.evenLength i) :=
  a.evenLength_neZero i

theorem modEquiv_symm_partner {m : ℕ} {b : Vertices m → Vertices m} (a : Model b)
    (c : Bool) (y : Vertices m) :
    a.modEquiv.symm (partner b c y) = sigP a.evenLength c (a.modEquiv.symm y) := by
  apply a.modEquiv.injective
  rw [Equiv.apply_symm_apply]
  have h := a.modEquiv_partner c (a.modEquiv.symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-! ### Step 1: compatible red embeddings are two-colour partner embeddings -/

/-- Red-preserving embeddings carrying `C` into `B`. -/
abbrev Compatible {t m : ℕ} (C : Matching (Fin t × Bool)) (B : Matching (Fin m × Bool)) :=
  {e : RedEmb t m // ∀ x, B.1 (e.1 x) = e.1 (C.1 x)}

/-- Embeddings of vertex sets intertwining both partner maps. -/
abbrev PartnerPres {t m : ℕ} (C : Matching (Fin t × Bool)) (B : Matching (Fin m × Bool)) :=
  {g : Vertices t ↪ Vertices m // ∀ c y, g (partner C.1 c y) = partner B.1 c (g y)}

def compatiblePartnerEquiv {t m : ℕ} (C : Matching (Fin t × Bool))
    (B : Matching (Fin m × Bool)) : Compatible C B ≃ PartnerPres C B where
  toFun e := ⟨e.1.1, fun c y => by
    cases c
    · exact (e.2 y).symm
    · exact e.1.2 y⟩
  invFun g := ⟨⟨g.1, fun x => g.2 true x⟩, fun x => (g.2 false x).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Step 2: conjugation by colour-preserving equivalences -/

/-- Conjugating intertwining embeddings by intertwining equivalences. -/
def conjEquiv {X Y V W : Type*} (pX : Bool → X → X) (pY : Bool → Y → Y)
    (pV : Bool → V → V) (pW : Bool → W → W) (φ : X ≃ V) (ψ : Y ≃ W)
    (hφ : ∀ c x, φ (pX c x) = pV c (φ x)) (hψ : ∀ c y, ψ (pY c y) = pW c (ψ y)) :
    {g : V ↪ W // ∀ c v, g (pV c v) = pW c (g v)} ≃
      {f : X ↪ Y // ∀ c x, f (pX c x) = pY c (f x)} where
  toFun g := ⟨(φ.toEmbedding.trans g.1).trans ψ.symm.toEmbedding, fun c x => by
    apply ψ.injective
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    rw [hφ, g.2, hψ, Equiv.apply_symm_apply]⟩
  invFun f := ⟨(φ.symm.toEmbedding.trans f.1).trans ψ.toEmbedding, fun c v => by
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    obtain ⟨x, rfl⟩ := φ.surjective v
    rw [← hφ, Equiv.symm_apply_apply, Equiv.symm_apply_apply, f.2, hψ]⟩
  left_inv g := by
    apply Subtype.ext; ext v
    simp
  right_inv f := by
    apply Subtype.ext; ext x
    simp

/-- Injective two-colour partner homomorphisms between the modular cycle unions. -/
abbrev CycleEmb {t m : ℕ} {C : Matching (Fin t × Bool)} {B : Matching (Fin m × Bool)}
    (M : Model C.1) (N : Model B.1) :=
  {f : Cycles M.evenLength ↪ Cycles N.evenLength //
    ∀ c x, f (sigP M.evenLength c x) = sigP N.evenLength c (f x)}

/-- **Transport.** Compatible red embeddings `≃` cycle-union partner embeddings,
by conjugation with `M.modEquiv` and `N.modEquiv`. -/
noncomputable def compatibleEquiv {t m : ℕ} {C : Matching (Fin t × Bool)}
    {B : Matching (Fin m × Bool)} (M : Model C.1) (N : Model B.1) :
    Compatible C B ≃ CycleEmb M N :=
  (compatiblePartnerEquiv C B).trans
    (conjEquiv (sigP M.evenLength) (sigP N.evenLength) (partner C.1) (partner B.1)
      M.modEquiv N.modEquiv (fun c x => (M.modEquiv_partner c x).symm)
      (fun c y => (N.modEquiv_partner c y).symm))

@[simp] theorem compatibleEquiv_apply {t m : ℕ} {C : Matching (Fin t × Bool)}
    {B : Matching (Fin m × Bool)} (M : Model C.1) (N : Model B.1) (e : Compatible C B)
    (x : Cycles M.evenLength) :
    (compatibleEquiv M N e).1 x = N.modEquiv.symm (e.1.1 (M.modEquiv x)) := rfl

theorem copies_eq_natCard {t m : ℕ} {C : Matching (Fin t × Bool)}
    {B : Matching (Fin m × Bool)} (M : Model C.1) (N : Model B.1) :
    MatchingUniformEmbeddingLaw.copies C B = Nat.card (CycleEmb M N) := by
  rw [MatchingUniformEmbeddingLaw.copies, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (compatibleEquiv M N)

/-- **Concrete count.** `copies C B` as a filter-card over embeddings of the
modular cycle unions, for any models of `C` and `B`. -/
theorem copies_eq_filter_card {t m : ℕ} {C : Matching (Fin t × Bool)}
    {B : Matching (Fin m × Bool)} (M : Model C.1) (N : Model B.1) :
    MatchingUniformEmbeddingLaw.copies C B =
      (Finset.univ.filter fun f : Cycles M.evenLength ↪ Cycles N.evenLength =>
        ∀ c x, f (sigP M.evenLength c x) = sigP N.evenLength c (f x)).card := by
  rw [copies_eq_natCard M N, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Embeddings with the property `≃` injective functions with the property. -/
def embSubtypeEquiv {X Y : Type*} (P : (X → Y) → Prop) :
    {f : X ↪ Y // P f} ≃ {f : X → Y // Function.Injective f ∧ P f} where
  toFun f := ⟨f.1, f.1.injective, f.2⟩
  invFun f := ⟨⟨f.1, f.2.1⟩, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The count in the function-subtype spelling (definitionally the type
`MatchingCycleEmbeddings.Emb M.evenLength N.evenLength`). -/
theorem copies_eq_natCard_hom {t m : ℕ} {C : Matching (Fin t × Bool)}
    {B : Matching (Fin m × Bool)} (M : Model C.1) (N : Model B.1) :
    MatchingUniformEmbeddingLaw.copies C B =
      Nat.card {f : Cycles M.evenLength → Cycles N.evenLength //
        Function.Injective f ∧
          ∀ c x, f (sigP M.evenLength c x) = sigP N.evenLength c (f x)} := by
  rw [copies_eq_natCard M N]
  exact Nat.card_congr
    (embSubtypeEquiv (fun f : Cycles M.evenLength → Cycles N.evenLength =>
      ∀ c x, f (sigP M.evenLength c x) = sigP N.evenLength c (f x)))

/-- Independence of the chosen models. -/
theorem natCard_cycleEmb_eq {t m : ℕ} {C : Matching (Fin t × Bool)}
    {B : Matching (Fin m × Bool)} (M M' : Model C.1) (N N' : Model B.1) :
    Nat.card (CycleEmb M N) = Nat.card (CycleEmb M' N') := by
  rw [← copies_eq_natCard, ← copies_eq_natCard]

/-! ### A canonical model for a prescribed profile -/

section Profile

open MatchingProfileLaw

/-- Half-lengths `j+1`, each repeated `a j` times, in increasing order. -/
def profileWidths {r : ℕ} (a : Profile r) : List ℕ :=
  (List.finRange r).flatMap fun j => List.replicate (a j) (j.val + 1)

theorem mem_profileWidths {r : ℕ} {a : Profile r} {n : ℕ} :
    n ∈ profileWidths a ↔ ∃ j : Fin r, 0 < a j ∧ n = j.val + 1 := by
  simp only [profileWidths, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_replicate]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Nat.pos_of_ne_zero hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Nat.pos_iff_ne_zero.mp hj, rfl⟩

theorem profileWidths_sum {r : ℕ} (a : Profile r) : (profileWidths a).sum = size a := by
  rw [profileWidths, List.flatMap, List.sum_flatten, List.map_map, MatchingProfileLaw.size,
    Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [List.sum_replicate, Nat.mul_comm]

theorem profileWidths_pos {r : ℕ} (a : Profile r) :
    ∀ i : Fin (profileWidths a).length, 0 < (profileWidths a).get i := by
  intro i
  obtain ⟨j, _, h⟩ := mem_profileWidths.1 (List.get_mem (profileWidths a) i)
  omega

/-- Short widths: every half-length is at most `r`. -/
theorem profileWidths_le {r : ℕ} (a : Profile r) : ∀ n ∈ profileWidths a, n ≤ r := by
  intro n hn
  obtain ⟨j, _, rfl⟩ := mem_profileWidths.1 hn
  exact j.isLt

/-- The histogram: half-length `j+1` occurs exactly `a j` times. -/
theorem profileWidths_count {r : ℕ} (a : Profile r) (j : Fin r) :
    (profileWidths a).count (j.val + 1) = a j := by
  rw [profileWidths, List.count_flatMap, ← Fin.sum_univ_def]
  simp only [Function.comp_apply, List.count_replicate]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : (i.val + 1 == j.val + 1) = false := by
      simpa using fun h : i.val = j.val => hij (Fin.ext h)
    simp only [this]; rfl
  · simp

/-- Half-lengths outside `{1, …, r}` do not occur. -/
theorem profileWidths_count_eq_zero {r : ℕ} (a : Profile r) {n : ℕ}
    (h : n = 0 ∨ r < n) : (profileWidths a).count n = 0 := by
  apply List.count_eq_zero.2
  intro hn
  obtain ⟨j, _, rfl⟩ := mem_profileWidths.1 hn
  have := j.isLt
  omega

/-- The canonical source matching for the profile `a`. -/
def profileMatching {r : ℕ} (a : Profile r) : Matching (Fin (size a) × Bool) :=
  ⟨blueFor (profileWidths a) (profileWidths_sum a),
    blueFor_involutive _ _, blueFor_ne_self _ _⟩

/-- Its model, with widths exactly `profileWidths a`. -/
def profileModel {r : ℕ} (a : Profile r) : Model (profileMatching a).1 :=
  constructedModel (profileWidths a) (profileWidths_sum a) (profileWidths_pos a)

@[simp] theorem profileModel_widths {r : ℕ} (a : Profile r) :
    (profileModel a).widths = profileWidths a := rfl

/-- The full-length histogram of the profile model: `a j` cycles of length `2(j+1)`. -/
theorem profileModel_lengths_count {r : ℕ} (a : Profile r) (j : Fin r) :
    (lengths (profileModel a).evenLength).count (2 * (j.val + 1)) = a j := by
  rw [Model.lengths_eq, Multiset.coe_count, profileModel_widths,
    List.count_map_of_injective _ _ (fun x y h => by simpa using h), profileWidths_count]

end Profile

end MatchingEmbeddingTransport
