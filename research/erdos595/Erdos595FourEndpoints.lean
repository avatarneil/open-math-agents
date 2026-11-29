import OMAReductions.R_Erdos595_erdos_595_R3_H1_R1

/-!
# Four endpoints: any three of the four test faces force a 4-clique

Fix endpoint values `a < b < c < d` and one decision per pair,
`ab ac ad bc bd cd`, with `lo`/`hi` equal to the indicated endpoints
(a *coherent* choice: exactly one decision per pair; nothing is claimed for
families containing repeated decisions on the same pair).

The four possible tests (in the role order `T x y z` of `R3.H1.R1`) are
`ABC = (ab,ac,bc)`, `ABD = (ab,ad,bd)`, `ACD = (ac,ad,cd)`, `BCD = (bc,bd,cd)`.

`three_faces_force`: if all faces but one satisfy the exact fit condition of
`R3.H1.R1`'s `H1` (three triangle edges in `g z`, exact prefix agreement of
`g x` and `g y` with `g z`), then `g cd` contains a 4-clique on `{a,b,c,d}`.

`two_faces_realizable` (sharpness on the isolated pattern): any two faces are
simultaneously realized by the constant family `K4` minus an edge that neither
face uses, which is `CliqueFree 4`.
-/

namespace Erdos595FourEndpoints

open SimpleGraph

/-- The exact fit condition on a test `T x y z` from `R3.H1.R1`'s `H1`. -/
def Fits {I X : Type*} [LinearOrder I] (lo hi : X → I) (g : X → SimpleGraph I)
    (x y z : X) : Prop :=
  (g z).Adj (lo x) (hi x) ∧ (g z).Adj (lo x) (hi z) ∧ (g z).Adj (hi x) (hi z) ∧
    (∀ i ≤ hi x, ∀ j ≤ hi x, (g x).Adj i j ↔ (g z).Adj i j) ∧
    (∀ i ≤ hi y, ∀ j ≤ hi y, (g y).Adj i j ↔ (g z).Adj i j)

/-- The four faces of the tetrahedron on `a < b < c < d`. -/
inductive Face | ABC | ABD | ACD | BCD
  deriving DecidableEq

/-- A coherent four-endpoint pattern: one decision for each of the six pairs. -/
structure Pattern {I X : Type*} [LinearOrder I] (lo hi : X → I) where
  (a b c d : I)
  (ab ac ad bc bd cd : X)
  (hab : a < b) (hbc : b < c) (hcd : c < d)
  (lo_ab : lo ab = a) (hi_ab : hi ab = b)
  (lo_ac : lo ac = a) (hi_ac : hi ac = c)
  (lo_ad : lo ad = a) (hi_ad : hi ad = d)
  (lo_bc : lo bc = b) (hi_bc : hi bc = c)
  (lo_bd : lo bd = b) (hi_bd : hi bd = d)
  (lo_cd : lo cd = c) (hi_cd : hi cd = d)

namespace Pattern

variable {I X : Type*} [LinearOrder I] {lo hi : X → I}

/-- The test triple `(x, y, z)` of a face. -/
def test (P : Pattern lo hi) : Face → X × X × X
  | .ABC => (P.ab, P.ac, P.bc)
  | .ABD => (P.ab, P.ad, P.bd)
  | .ACD => (P.ac, P.ad, P.cd)
  | .BCD => (P.bc, P.bd, P.cd)

/-- The face `f` fits the family `g`. -/
def FaceFits (P : Pattern lo hi) (g : X → SimpleGraph I) (f : Face) : Prop :=
  Fits lo hi g (P.test f).1 (P.test f).2.1 (P.test f).2.2

/-- Each test triple has the exact shape required by `H1`. -/
theorem test_shape (P : Pattern lo hi) (f : Face) :
    let x := (P.test f).1; let y := (P.test f).2.1; let z := (P.test f).2.2
    lo x < hi x ∧ hi x < hi z ∧ lo y = lo x ∧ hi y = hi z ∧ lo z = hi x := by
  have := P.hab; have := P.hbc; have := P.hcd
  cases f <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [test, P.lo_ab, P.hi_ab, P.lo_ac, P.hi_ac, P.lo_ad, P.hi_ad, P.lo_bc, P.hi_bc,
      P.lo_bd, P.hi_bd, P.lo_cd, P.hi_cd] <;> order

section unfold
variable (P : Pattern lo hi) (g : X → SimpleGraph I)

theorem fits_ABC (h : P.FaceFits g .ABC) :
    (g P.bc).Adj P.a P.b ∧ (g P.bc).Adj P.a P.c ∧ (g P.bc).Adj P.b P.c ∧
    (∀ i ≤ P.b, ∀ j ≤ P.b, (g P.ab).Adj i j ↔ (g P.bc).Adj i j) ∧
    (∀ i ≤ P.c, ∀ j ≤ P.c, (g P.ac).Adj i j ↔ (g P.bc).Adj i j) := by
  simpa only [FaceFits, Fits, test, P.lo_ab, P.hi_ab, P.hi_ac, P.hi_bc] using h

theorem fits_ABD (h : P.FaceFits g .ABD) :
    (g P.bd).Adj P.a P.b ∧ (g P.bd).Adj P.a P.d ∧ (g P.bd).Adj P.b P.d ∧
    (∀ i ≤ P.b, ∀ j ≤ P.b, (g P.ab).Adj i j ↔ (g P.bd).Adj i j) ∧
    (∀ i ≤ P.d, ∀ j ≤ P.d, (g P.ad).Adj i j ↔ (g P.bd).Adj i j) := by
  simpa only [FaceFits, Fits, test, P.lo_ab, P.hi_ab, P.hi_ad, P.hi_bd] using h

theorem fits_ACD (h : P.FaceFits g .ACD) :
    (g P.cd).Adj P.a P.c ∧ (g P.cd).Adj P.a P.d ∧ (g P.cd).Adj P.c P.d ∧
    (∀ i ≤ P.c, ∀ j ≤ P.c, (g P.ac).Adj i j ↔ (g P.cd).Adj i j) ∧
    (∀ i ≤ P.d, ∀ j ≤ P.d, (g P.ad).Adj i j ↔ (g P.cd).Adj i j) := by
  simpa only [FaceFits, Fits, test, P.lo_ac, P.hi_ac, P.hi_ad, P.hi_cd] using h

theorem fits_BCD (h : P.FaceFits g .BCD) :
    (g P.cd).Adj P.b P.c ∧ (g P.cd).Adj P.b P.d ∧ (g P.cd).Adj P.c P.d ∧
    (∀ i ≤ P.c, ∀ j ≤ P.c, (g P.bc).Adj i j ↔ (g P.cd).Adj i j) ∧
    (∀ i ≤ P.d, ∀ j ≤ P.d, (g P.bd).Adj i j ↔ (g P.cd).Adj i j) := by
  simpa only [FaceFits, Fits, test, P.lo_bc, P.hi_bc, P.hi_bd, P.hi_cd] using h

end unfold

/-- Six edges on `a,b,c,d` give a 4-clique. -/
theorem k4 {G : SimpleGraph I} {a b c d : I}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) :
    G.IsNClique 4 {a, b, c, d} := by
  classical
  apply (is3Clique_triple_iff.mpr ⟨bc, bd, cd⟩).insert
  intro i h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ab
  · exact ac
  · exact ad

/-- **Any three faces force a 4-clique.** If every face other than `skip`
fits `g`, then `g cd` contains the 4-clique `{a,b,c,d}`. -/
theorem three_faces_force (P : Pattern lo hi) (g : X → SimpleGraph I) (skip : Face)
    (h : ∀ f, f ≠ skip → P.FaceFits g f) :
    (g P.cd).IsNClique 4 {P.a, P.b, P.c, P.d} := by
  have hb : P.a ≤ P.b := P.hab.le
  have hc : P.b ≤ P.c := P.hbc.le
  have hd : P.c ≤ P.d := P.hcd.le
  have ac : P.a ≤ P.c := hb.trans hc
  have ad : P.a ≤ P.d := ac.trans hd
  have bd : P.b ≤ P.d := hc.trans hd
  cases skip with
  | ABC =>
    -- ABD, ACD, BCD: every edge reaches `g cd` through a face meeting `d`.
    obtain ⟨eab, -, -, -, -⟩ := P.fits_ABD g (h .ABD (by decide))
    obtain ⟨eac, ead, ecd, -, -⟩ := P.fits_ACD g (h .ACD (by decide))
    obtain ⟨ebc, ebd, -, -, sbd⟩ := P.fits_BCD g (h .BCD (by decide))
    exact k4 ((sbd _ ad _ bd).mp eab) eac ead ebc ebd ecd
  | ABD =>
    -- `ab` moves from `g bc` (ABC) to `g cd` along the stage-`c` prefix (BCD).
    obtain ⟨eab, -, -, -, -⟩ := P.fits_ABC g (h .ABC (by decide))
    obtain ⟨eac, ead, ecd, -, -⟩ := P.fits_ACD g (h .ACD (by decide))
    obtain ⟨ebc, ebd, -, sbc, -⟩ := P.fits_BCD g (h .BCD (by decide))
    exact k4 ((sbc _ ac _ hc).mp eab) eac ead ebc ebd ecd
  | ACD =>
    -- `ab, ad` via `g bd` (ABD, BCD); `ac` via `g bc` (ABC, BCD).
    obtain ⟨-, eac, -, -, -⟩ := P.fits_ABC g (h .ABC (by decide))
    obtain ⟨eab, ead, -, -, -⟩ := P.fits_ABD g (h .ABD (by decide))
    obtain ⟨ebc, ebd, ecd, sbc, sbd⟩ := P.fits_BCD g (h .BCD (by decide))
    exact k4 ((sbd _ ad _ bd).mp eab) ((sbc _ ac _ le_rfl).mp eac)
      ((sbd _ ad _ le_rfl).mp ead) ebc ebd ecd
  | BCD =>
    -- `ab, bd` via `g bd → g ad → g cd`; `bc` via `g bc → g ac → g cd`.
    obtain ⟨-, -, ebc, -, sac⟩ := P.fits_ABC g (h .ABC (by decide))
    obtain ⟨eab, -, ebd, -, sadbd⟩ := P.fits_ABD g (h .ABD (by decide))
    obtain ⟨eac, ead, ecd, saccd, sadcd⟩ := P.fits_ACD g (h .ACD (by decide))
    have tr {i j} (hi : i ≤ P.d) (hj : j ≤ P.d) (e : (g P.bd).Adj i j) : (g P.cd).Adj i j :=
      (sadcd _ hi _ hj).mp ((sadbd _ hi _ hj).mpr e)
    have tr' {i j} (hi : i ≤ P.c) (hj : j ≤ P.c) (e : (g P.bc).Adj i j) : (g P.cd).Adj i j :=
      (saccd _ hi _ hj).mp ((sac _ hi _ hj).mpr e)
    exact k4 (tr ad bd eab) eac ead (tr' hc le_rfl ebc) (tr bd le_rfl ebd) ecd

/-- Contrapositive form: clique-freeness of `g cd` excludes any three fitting faces. -/
theorem not_three_faces (P : Pattern lo hi) (g : X → SimpleGraph I)
    (free : (g P.cd).CliqueFree 4) (skip : Face) :
    ¬ ∀ f, f ≠ skip → P.FaceFits g f :=
  fun h => free _ (P.three_faces_force g skip h)

/-- Formulation in the exact terms of `H1`'s finite clause: if `T` holds on
three face triples of a coherent pattern, no family of graphs satisfies the
clause on a finite set `S` containing the six decisions. -/
theorem no_finite_model (P : Pattern lo hi) (T : X → X → X → Prop) (skip : Face)
    (hT : ∀ f, f ≠ skip → T (P.test f).1 (P.test f).2.1 (P.test f).2.2)
    (S : Finset X)
    (hS : P.ab ∈ S ∧ P.ac ∈ S ∧ P.ad ∈ S ∧ P.bc ∈ S ∧ P.bd ∈ S ∧ P.cd ∈ S) :
    ¬ ∃ g : X → SimpleGraph I,
      (∀ x ∈ S, (g x).CliqueFree 4 ∧ ∀ i j, (g x).Adj i j →
        (∃ w ∈ S, i = lo w ∨ i = hi w) ∧ (∃ w ∈ S, j = lo w ∨ j = hi w)) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T x y z →
        (g z).Adj (lo x) (hi x) ∧ (g z).Adj (lo x) (hi z) ∧ (g z).Adj (hi x) (hi z) ∧
        (∀ i ≤ hi x, ∀ j ≤ hi x, (g x).Adj i j ↔ (g z).Adj i j) ∧
        (∀ i ≤ hi y, ∀ j ≤ hi y, (g y).Adj i j ↔ (g z).Adj i j) := by
  rintro ⟨g, legal, fit⟩
  obtain ⟨sab, sac, sad, sbc, sbd, scd⟩ := hS
  refine P.not_three_faces g (legal _ scd).1 skip fun f hf => ?_
  have mem : (P.test f).1 ∈ S ∧ (P.test f).2.1 ∈ S ∧ (P.test f).2.2 ∈ S := by
    cases f <;> exact ⟨‹_›, ‹_›, ‹_›⟩
  exact fit _ mem.1 _ mem.2.1 _ mem.2.2 (hT f hf)

end Pattern

/- ## Sharpness: any two faces are realizable on the isolated pattern -/

/-- The six decisions of the isolated pattern. -/
inductive Dec | ab | ac | ad | bc | bd | cd
  deriving DecidableEq

/-- Endpoints `a,b,c,d = 0,1,2,3`. -/
def dlo : Dec → Fin 4
  | .ab | .ac | .ad => 0
  | .bc | .bd => 1
  | .cd => 2

def dhi : Dec → Fin 4
  | .ab => 1
  | .ac | .bc => 2
  | .ad | .bd | .cd => 3

/-- The isolated pattern on `Fin 4`. -/
def iso : Pattern dlo dhi where
  a := 0
  b := 1
  c := 2
  d := 3
  ab := .ab
  ac := .ac
  ad := .ad
  bc := .bc
  bd := .bd
  cd := .cd
  hab := by decide
  hbc := by decide
  hcd := by decide
  lo_ab := rfl
  hi_ab := rfl
  lo_ac := rfl
  hi_ac := rfl
  lo_ad := rfl
  hi_ad := rfl
  lo_bc := rfl
  hi_bc := rfl
  lo_bd := rfl
  hi_bd := rfl
  lo_cd := rfl
  hi_cd := rfl

/-- `K4` on `Fin 4` minus the edge `{u, v}`. -/
def minus (u v : Fin 4) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (u v : Fin 4) : DecidableRel (minus u v).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))))

theorem minus_free {u v : Fin 4} (huv : u ≠ v) : (minus u v).CliqueFree 4 := by
  intro s hs
  have huniv : s = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hs.card_eq]; rfl)
  have hu : u ∈ s := huniv ▸ Finset.mem_univ u
  have hv : v ∈ s := huniv ▸ Finset.mem_univ v
  exact (hs.isClique hu hv huv).2 (Or.inl ⟨rfl, rfl⟩)

/-- An edge of `K4` used by neither of two faces. -/
def unused : Face → Face → Fin 4 × Fin 4
  | .ABC, .ABC => (2, 3) | .ABC, .ABD => (2, 3) | .ABC, .ACD => (1, 3) | .ABC, .BCD => (0, 3)
  | .ABD, .ABC => (2, 3) | .ABD, .ABD => (2, 3) | .ABD, .ACD => (1, 2) | .ABD, .BCD => (0, 2)
  | .ACD, .ABC => (1, 3) | .ACD, .ABD => (1, 2) | .ACD, .ACD => (1, 2) | .ACD, .BCD => (0, 1)
  | .BCD, .ABC => (0, 3) | .BCD, .ABD => (0, 2) | .BCD, .ACD => (0, 1) | .BCD, .BCD => (0, 1)

/-- **Sharpness.** For any two faces `f₁, f₂` of the isolated pattern, the
constant family `K4 − e` (with `e` unused by both) is clique-free, has edges only
between endpoints, and fits both faces. Hence "three" in `three_faces_force`
cannot be lowered to "two". -/
theorem two_faces_realizable (f₁ f₂ : Face) :
    ∃ g : Dec → SimpleGraph (Fin 4),
      (∀ x, (g x).CliqueFree 4 ∧ ∀ i j, (g x).Adj i j →
        (∃ w : Dec, i = dlo w ∨ i = dhi w) ∧ (∃ w : Dec, j = dlo w ∨ j = dhi w)) ∧
      iso.FaceFits g f₁ ∧ iso.FaceFits g f₂ := by
  have endpoint (i : Fin 4) : ∃ w : Dec, i = dlo w ∨ i = dhi w := by
    fin_cases i
    · exact ⟨.ab, Or.inl rfl⟩
    · exact ⟨.ab, Or.inr rfl⟩
    · exact ⟨.ac, Or.inr rfl⟩
    · exact ⟨.ad, Or.inr rfl⟩
  refine ⟨fun _ => minus (unused f₁ f₂).1 (unused f₁ f₂).2, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · apply minus_free; cases f₁ <;> cases f₂ <;> decide
  · exact fun i j _ => ⟨endpoint i, endpoint j⟩
  all_goals
    refine ⟨?_, ?_, ?_, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩ <;>
    cases f₁ <;> cases f₂ <;> decide

end Erdos595FourEndpoints
