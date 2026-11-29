import OMAReductions.R_Erdos595_erdos_595_R3_H1_R1

/-!
# Necessary conditions for an Erdős 595 decision system

Each accepted test has three decisions indexed by the three edges of an ordered
triangle. Compatible finite models force the shadow on the decisions to split
into two prescribed triangle-free graphs. For every finite palette a finite
set of tests forces a non-colourable graph on the lower endpoints in one prefix.
These statements are necessary conditions on the witness requested in H1.
-/

namespace OMA.Erdos595ShadowSplit

/-- No three mutually related elements. -/
def TriangleFree {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ a b c, R a b → R b c → R a c → False

section Shape

variable {I X : Type*} [LinearOrder I] (lo hi : X → I) (T : X → X → X → Prop)

/-- The exact shape hypothesis on tests from `R3.H1.R1`'s `H1`. -/
def Shape : Prop :=
  ∀ x y z, T x y z → lo x < hi x ∧ hi x < hi z ∧
    lo y = lo x ∧ hi y = hi z ∧ lo z = hi x

/-- Undirected pair relation of roles `x` and `y`. -/
def XY (a b : X) : Prop := ∃ c, T a b c ∨ T b a c

/-- Undirected pair relation of roles `y` and `z`. -/
def YZ (a b : X) : Prop := ∃ c, T c a b ∨ T c b a

/-- Undirected pair relation of roles `x` and `z`. -/
def XZ (a b : X) : Prop := ∃ c, T a c b ∨ T b c a

/-- The shadow of all tests: `a` and `b` occupy two distinct roles of a common test. -/
def Shadow (a b : X) : Prop :=
  ∃ x y z, T x y z ∧
    ((a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (a = y ∧ b = z) ∨
     (a = z ∧ b = y) ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x))

/- ### The pure rook lemma -/

/-- Generic rook lemma: if every `R₁`-edge keeps `lo` and changes `hi`, and every
`R₂`-edge keeps `hi` and changes `lo`, then a triangle in `R₁ ∪ R₂` is monochromatic.
Hence the union of two triangle-free such relations is triangle-free. -/
theorem rook_union_triangleFree {X I J : Type*} (p : X → I) (q : X → J)
    (R₁ R₂ : X → X → Prop)
    (h₁ : ∀ a b, R₁ a b → p a = p b ∧ q a ≠ q b)
    (h₂ : ∀ a b, R₂ a b → q a = q b ∧ p a ≠ p b)
    (t₁ : TriangleFree R₁) (t₂ : TriangleFree R₂) :
    TriangleFree (fun a b => R₁ a b ∨ R₂ a b) := by
  intro a b c ab bc ac
  rcases ab with ab | ab <;> rcases bc with bc | bc <;> rcases ac with ac | ac
  · exact t₁ a b c ab bc ac
  · have := h₁ _ _ ab; have := h₁ _ _ bc; have := h₂ _ _ ac; grind
  · have := h₁ _ _ ab; have := h₂ _ _ bc; have := h₁ _ _ ac; grind
  · have := h₁ _ _ ab; have := h₂ _ _ bc; have := h₂ _ _ ac; grind
  · have := h₂ _ _ ab; have := h₁ _ _ bc; have := h₁ _ _ ac; grind
  · have := h₂ _ _ ab; have := h₁ _ _ bc; have := h₂ _ _ ac; grind
  · have := h₂ _ _ ab; have := h₂ _ _ bc; have := h₁ _ _ ac; grind
  · exact t₂ a b c ab bc ac

variable {lo hi T}

theorem xy_coords (shape : Shape lo hi T) {a b : X} (h : XY T a b) :
    lo a = lo b ∧ hi a ≠ hi b := by
  obtain ⟨c, t | t⟩ := h
  · obtain ⟨h1, h2, h3, h4, -⟩ := shape _ _ _ t
    exact ⟨h3.symm, by rw [h4]; exact h2.ne⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := shape _ _ _ t
    exact ⟨h3, by rw [h4]; exact h2.ne'⟩

theorem yz_coords (shape : Shape lo hi T) {a b : X} (h : YZ T a b) :
    hi a = hi b ∧ lo a ≠ lo b := by
  obtain ⟨c, t | t⟩ := h
  · obtain ⟨h1, -, h3, h4, h5⟩ := shape _ _ _ t
    exact ⟨h4, by rw [h3, h5]; exact h1.ne⟩
  · obtain ⟨h1, -, h3, h4, h5⟩ := shape _ _ _ t
    exact ⟨h4.symm, by rw [h3, h5]; exact h1.ne'⟩

/-- Roles `x`–`y` and `y`–`z`: if each pair relation is triangle-free, so is their union. -/
theorem xy_yz_union_triangleFree (shape : Shape lo hi T)
    (tXY : TriangleFree (XY T)) (tYZ : TriangleFree (YZ T)) :
    TriangleFree (fun a b => XY T a b ∨ YZ T a b) :=
  rook_union_triangleFree lo hi (XY T) (YZ T) (fun _ _ h => xy_coords shape h)
    (fun _ _ h => yz_coords shape h) tXY tYZ

/- ### The shift-graph lemma -/

/-- Generic shift-graph lemma: if every edge joins two intervals `lo < hi` where one ends
exactly where the other starts, there is no triangle. -/
theorem shift_triangleFree {X I : Type*} [LinearOrder I] (lo hi : X → I)
    (R : X → X → Prop)
    (h : ∀ a b, R a b → lo a < hi a ∧ lo b < hi b ∧ (hi a = lo b ∨ hi b = lo a)) :
    TriangleFree R := by
  intro a b c ab bc ac
  obtain ⟨a1, b1, e1⟩ := h _ _ ab
  obtain ⟨-, c1, e2⟩ := h _ _ bc
  obtain ⟨-, -, e3⟩ := h _ _ ac
  -- Every orientation of the triangle contains a directed 2-path, which is impossible.
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> grind

theorem xz_coords (shape : Shape lo hi T) {a b : X} (h : XZ T a b) :
    lo a < hi a ∧ lo b < hi b ∧ (hi a = lo b ∨ hi b = lo a) := by
  obtain ⟨c, t | t⟩ := h
  · obtain ⟨h1, h2, -, -, h5⟩ := shape _ _ _ t
    exact ⟨h1, by rw [h5]; exact h2, Or.inl h5.symm⟩
  · obtain ⟨h1, h2, -, -, h5⟩ := shape _ _ _ t
    exact ⟨by rw [h5]; exact h2, h1, Or.inr h5.symm⟩

/-- Roles `x`–`z` never form a triangle. -/
theorem xz_triangleFree (shape : Shape lo hi T) : TriangleFree (XZ T) :=
  shift_triangleFree lo hi (XZ T) (fun _ _ h => xz_coords shape h)

/- ### Conclusion -/

theorem shadow_iff (a b : X) :
    Shadow T a b ↔ (XY T a b ∨ YZ T a b) ∨ XZ T a b := by
  constructor
  · rintro ⟨x, y, z, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩⟩
    · exact Or.inl (Or.inl ⟨_, Or.inl t⟩)
    · exact Or.inl (Or.inl ⟨_, Or.inr t⟩)
    · exact Or.inl (Or.inr ⟨_, Or.inl t⟩)
    · exact Or.inl (Or.inr ⟨_, Or.inr t⟩)
    · exact Or.inr ⟨_, Or.inl t⟩
    · exact Or.inr ⟨_, Or.inr t⟩
  · rintro ((⟨c, t | t⟩ | ⟨c, t | t⟩) | ⟨c, t | t⟩)
    · exact ⟨_, _, _, t, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, _, t, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, _, _, t, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨_, _, _, t, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨_, _, _, t, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact ⟨_, _, _, t, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

/-- **Shadow split.** Under the `R3.H1.R1` shape, the shadow of all tests is the union of
`A := XY ∪ YZ` (roles `x`–`y` and `y`–`z`) and `B := XZ` (roles `x`–`z`).
`B` is always triangle-free; `A` is triangle-free provided `XY` and `YZ` each are. -/
theorem shadow_split (shape : Shape lo hi T)
    (tXY : TriangleFree (XY T)) (tYZ : TriangleFree (YZ T)) :
    (∀ a b, Shadow T a b ↔ (XY T a b ∨ YZ T a b) ∨ XZ T a b) ∧
    TriangleFree (fun a b => XY T a b ∨ YZ T a b) ∧
    TriangleFree (XZ T) :=
  ⟨shadow_iff, xy_yz_union_triangleFree shape tXY tYZ, xz_triangleFree shape⟩

end Shape

end OMA.Erdos595ShadowSplit

/-
# Erdős 595, R3.H1.R1.H1 helper: the lower fan graph is triangle-free

Given the `shape` constraint of `OMA.R_Erdos595_erdos_595_R3_H1_R1.H1` and a global
model `g` (as produced by `compact_models`) that is `K₄`-free and satisfies the triangle
edges and prefix agreements, the graph on decisions joining `x` to `y` whenever
`T x y z` for some `z` is triangle-free.
-/

namespace Erdos595LowerFan

open SimpleGraph

variable {I X : Type} [LinearOrder I]

/-- The graph joining first and second decisions of some test. -/
def fan (T : X → X → X → Prop) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y => ∃ z, T x y z

theorem fan_cliqueFree (lo hi : X → I) (T : X → X → X → Prop)
    (shape : ∀ x y z, T x y z → lo x < hi x ∧ hi x < hi z ∧
      lo y = lo x ∧ hi y = hi z ∧ lo z = hi x)
    (g : X → SimpleGraph I) (legal : ∀ x, (g x).CliqueFree 4)
    (test : ∀ x y z, T x y z →
      (g z).Adj (lo x) (hi x) ∧ (g z).Adj (lo x) (hi z) ∧ (g z).Adj (hi x) (hi z) ∧
      (∀ i ≤ hi x, ∀ j ≤ hi x, (g x).Adj i j ↔ (g z).Adj i j) ∧
      (∀ i ≤ hi y, ∀ j ≤ hi y, (g y).Adj i j ↔ (g z).Adj i j)) :
    (fan T).CliqueFree 3 := by
  classical
  let R := fun x y => ∃ z, T x y z
  -- What a single oriented fan edge `R u v` gives in the model of `v`.
  have step : ∀ u v, R u v → lo u < hi u ∧ hi u < hi v ∧ lo v = lo u ∧
      (g v).Adj (lo u) (hi u) ∧ (g v).Adj (lo u) (hi v) ∧ (g v).Adj (hi u) (hi v) ∧
      (∀ i ≤ hi u, ∀ j ≤ hi u, (g u).Adj i j ↔ (g v).Adj i j) := by
    rintro u v ⟨w, t⟩
    obtain ⟨a, b, ly, hy, _⟩ := shape u v w t
    obtain ⟨e1, e2, e3, au, av⟩ := test u v w t
    have hle : hi u ≤ hi v := hy ▸ b.le
    have back : ∀ i ≤ hi v, ∀ j ≤ hi v, (g w).Adj i j ↔ (g v).Adj i j :=
      fun i hi' j hj => (av i hi' j hj).symm
    refine ⟨a, hy ▸ b, ly, ?_, ?_, ?_, ?_⟩
    · exact (back _ ((a.trans b).le.trans hy.symm.le) _ (hle)).mp e1
    · exact (back _ ((a.trans b).le.trans hy.symm.le) _ le_rfl).mp (hy ▸ e2)
    · exact (back _ hle _ le_rfl).mp (hy ▸ e3)
    · intro i hi' j hj
      exact (au i hi' j hj).trans (back i (hi'.trans hle) j (hj.trans hle))
  -- A transitive oriented triangle forces a K₄ in the model of the top decision.
  have tri : ∀ a b c, R a b → R b c → R a c → False := by
    intro a b c rab rbc rac
    obtain ⟨la, ab, lb, -, -, eab, -⟩ := step a b rab
    obtain ⟨-, bc, lc, -, -, -, sbc⟩ := step b c rbc
    obtain ⟨-, -, -, e1, e2, e3, -⟩ := step a c rac
    obtain ⟨-, -, -, e4, -, e5, -⟩ := step b c rbc
    rw [lb] at e4
    have e6 : (g c).Adj (hi a) (hi b) := (sbc _ ab.le _ le_rfl).mp eab
    apply legal c {lo a, hi a, hi b, hi c}
    have n1 : lo a ≠ hi a := la.ne
    have n2 : lo a ≠ hi b := (la.trans ab).ne
    have n3 : lo a ≠ hi c := (la.trans (ab.trans bc)).ne
    have n4 : hi a ≠ hi b := ab.ne
    have n5 : hi a ≠ hi c := (ab.trans bc).ne
    have n6 : hi b ≠ hi c := bc.ne
    constructor
    · simp only [Finset.coe_insert, Finset.coe_singleton, isClique_insert,
        isClique_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨⟨⟨trivial, fun _ => e5⟩, fun _ => e6, fun _ => e3⟩,
        fun _ => e1, fun _ => e4, fun _ => e2⟩
    · rw [Finset.card_insert_of_notMem (by simp [n1, n2, n3]),
        Finset.card_insert_of_notMem (by simp [n4, n5]),
        Finset.card_insert_of_notMem (by simp [n6]), Finset.card_singleton]
  have lt : ∀ u v, R u v → hi u < hi v := fun u v r => (step u v r).2.1
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := (is3Clique_iff.mp hs)
  simp only [fan, fromRel_adj] at hab hac hbc
  rcases hab.2 with r1 | r1 <;> rcases hac.2 with r2 | r2 <;> rcases hbc.2 with r3 | r3
  · exact tri a b c r1 r3 r2
  · exact tri a c b r2 r3 r1
  · exact absurd ((lt _ _ r1).trans (lt _ _ r3)) (lt_asymm (lt _ _ r2))
  · exact tri c a b r2 r1 r3
  · exact tri b a c r1 r2 r3
  · exact absurd ((lt _ _ r1).trans (lt _ _ r2)) (lt_asymm (lt _ _ r3))
  · exact tri b c a r3 r2 r1
  · exact tri c b a r3 r1 r2

/- # Terminal decisions in the Erdős 595 triple system -/

end Erdos595LowerFan

namespace Erdos595UpperFan

open SimpleGraph

variable {I X : Type} [LinearOrder I]

/-- The graph on the decisions with an edge whenever they are tested as the two
decisions ending at the latest stage. -/
def fan (T : X → X → X → Prop) (u v : X) : Prop :=
  (∃ x, T x u v) ∨ (∃ x, T x v u)

/-- A decision records its upper endpoint and the graph revealed by that stage. -/
def state (hi : X → I) (g : X → SimpleGraph I) (x : X) : I × Set (I × I) :=
  (hi x, {p | p.1 ≤ hi x ∧ p.2 ≤ hi x ∧ (g x).Adj p.1 p.2})

theorem fan_edges {T : X → X → X → Prop} {lo hi : X → I} {g : X → SimpleGraph I}
    (shape : ∀ x y z, T x y z → lo x < hi x ∧ hi x < hi z ∧
      lo y = lo x ∧ hi y = hi z ∧ lo z = hi x)
    (fits : ∀ x y z, T x y z →
      (g z).Adj (lo x) (hi x) ∧ (g z).Adj (lo x) (hi z) ∧ (g z).Adj (hi x) (hi z) ∧
      ∀ i ≤ hi y, ∀ j ≤ hi y, (g y).Adj i j ↔ (g z).Adj i j)
    {u v : X} (h : fan T u v) :
    state hi g u = state hi g v ∧
      (lo u, lo v) ∈ (state hi g v).2 ∧
      (lo u, hi v) ∈ (state hi g v).2 ∧ (lo v, hi v) ∈ (state hi g v).2 := by
  have directed {x y z} (t : T x y z) :
      state hi g y = state hi g z ∧ (lo y, lo z) ∈ (state hi g z).2 ∧
        (lo y, hi z) ∈ (state hi g z).2 ∧ (lo z, hi z) ∈ (state hi g z).2 := by
    obtain ⟨ab,bc,ly,hy,lz⟩ := shape x y z t
    obtain ⟨edge,aj,bj,same⟩ := fits x y z t
    refine ⟨Prod.ext hy ?_, ?_⟩
    · ext ⟨i,j⟩
      change (i ≤ hi y ∧ j ≤ hi y ∧ _) ↔ (i ≤ hi z ∧ j ≤ hi z ∧ _)
      rw [← hy]
      exact and_congr_right fun a => and_congr_right fun b => same i a j b
    · rw [ly,lz]
      exact ⟨⟨(ab.trans bc).le,bc.le,edge⟩,⟨(ab.trans bc).le,le_rfl,aj⟩,⟨bc.le,le_rfl,bj⟩⟩
  rcases h with ⟨x,t⟩ | ⟨x,t⟩
  · exact directed t
  · obtain ⟨eq,uv,uj,vj⟩ := directed t
    have top : hi v = hi u := congrArg Prod.fst eq
    rw [eq,top]
    exact ⟨rfl,⟨uv.2.1,uv.1,uv.2.2.symm⟩,vj,uj⟩

theorem fan_triangle_free {T : X → X → X → Prop} {lo hi : X → I} {g : X → SimpleGraph I}
    (free : ∀ x, (g x).CliqueFree 4)
    (edges : ∀ u v, fan T u v → state hi g u = state hi g v ∧
      (lo u, lo v) ∈ (state hi g v).2 ∧
      (lo u, hi v) ∈ (state hi g v).2 ∧ (lo v, hi v) ∈ (state hi g v).2)
    (a b c : X) (ab : fan T a b) (ac : fan T a c) (bc : fan T b c) : False := by
  classical
  obtain ⟨_,A,_,_⟩ := edges _ _ ab
  obtain ⟨_,B,U,_⟩ := edges _ _ ac
  obtain ⟨eq,C,V,W⟩ := edges _ _ bc
  rw [eq] at A
  apply free c (insert (hi c) {lo a, lo b, lo c})
  apply (is3Clique_triple_iff.mpr ⟨A.2.2,B.2.2,C.2.2⟩).insert
  intro i h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact U.2.2.symm
  · exact V.2.2.symm
  · exact W.2.2.symm

omit [LinearOrder I] in
/-- The edges of actual tests in one state and one original colour already
defeat every countable colouring of their lower endpoints. -/
theorem localized_tests {K : Type} {T : X → X → X → Prop} {lo : X → I} {key : X → K}
    (hard : ∀ d : X → ℕ, ∃ x y z, T x y z ∧ d x = d y ∧ d x = d z)
    (same : ∀ x y z, T x y z → key y = key z) (label : X → ℕ) :
    ∃ k n, ∀ f : I → ℕ, ∃ x y z, T x y z ∧ key y = k ∧ key z = k ∧
      label x = n ∧ label y = n ∧ label z = n ∧ f (lo y) = f (lo z) := by
  classical
  by_contra! none
  choose f avoids using none
  let d (u : X) := Nat.pair (label u) (f (key u) (label u) (lo u))
  obtain ⟨x,y,z,t,xy,xz⟩ := hard d
  have eq₁ := Nat.pair_eq_pair.mp xy
  have eq₂ := Nat.pair_eq_pair.mp xz
  have yz := same x y z t
  have col := eq₁.2.symm.trans eq₂.2
  rw [yz,←eq₁.1,←eq₂.1] at col
  exact avoids (key z) (label x) x y z t yz rfl rfl eq₁.1.symm eq₂.1.symm col

end Erdos595UpperFan

namespace Erdos595UpperFan

open SimpleGraph Filter
variable {I X : Type} [LinearOrder I]

/-- A finite palette can already be defeated using finitely many decisions.
The surviving triples can also be required to be monochrome for any earlier
countable colouring. -/
theorem finite_tests {T : X → X → X → Prop}
    (hard : ∀ d : X → ℕ, ∃ x y z, T x y z ∧ d x = d y ∧ d x = d z)
    (label : X → ℕ) (k : ℕ) :
    ∃ S : Finset X, ∀ paint : X → Fin (k+1), ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      T x y z ∧ label x = label y ∧ label x = label z ∧
        paint x = paint y ∧ paint x = paint z := by
  classical
  by_contra! none
  choose colors avoids using none
  let U := Ultrafilter.of (Filter.atTop : Filter (Finset X))
  have fine (x : X) : ∀ᶠ S : Finset X in U, x ∈ S :=
    Ultrafilter.of_le _ (Filter.eventually_finset_mem_atTop x)
  have stabilize (x : X) : ∃ a : Fin (k+1), ∀ᶠ S : Finset X in U, colors S x = a :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  choose c hc using stabilize
  obtain ⟨x,y,z,t,h₁,h₂⟩ := hard (fun u => Nat.pair (label u) (c u))
  obtain ⟨lxy,xy⟩ := Nat.pair_eq_pair.mp h₁
  obtain ⟨lxz,xz⟩ := Nat.pair_eq_pair.mp h₂
  have together : ∀ᶠ S : Finset X in U, False := by
    filter_upwards [fine x, fine y, fine z, hc x, hc y, hc z] with S xs ys zs cx cy cz
    exact avoids S x xs y ys z zs t lxy lxz (by simpa [cx,cy] using Fin.ext xy)
      (by simpa [cx,cz] using Fin.ext xz)
  exact together.exists.choose_spec

/-- In every compatible model on this same finite set there is one upper
endpoint and one graph prefix where the tested pairs need more than k+1
vertex colours. The conclusion only counts pairs explicitly required by T. -/
theorem finite_forced_fan {T : X → X → X → Prop} {lo hi : X → I}
    (hard : ∀ d : X → ℕ, ∃ x y z, T x y z ∧ d x = d y ∧ d x = d z)
    (shape : ∀ x y z, T x y z → lo x < hi x ∧ hi x < hi z ∧
      lo y = lo x ∧ hi y = hi z ∧ lo z = hi x)
    (label : X → ℕ) (k : ℕ) :
    ∃ S : Finset X, ∀ g : X → SimpleGraph I,
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T x y z →
        (g z).Adj (lo x) (hi x) ∧ (g z).Adj (lo x) (hi z) ∧ (g z).Adj (hi x) (hi z) ∧
        ∀ i ≤ hi y, ∀ j ≤ hi y, (g y).Adj i j ↔ (g z).Adj i j) →
      ∃ key : I × Set (I × I), ∀ f : I → Fin (k+1), ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
        T x y z ∧ label x = label y ∧ label x = label z ∧
          state hi g y = key ∧ state hi g z = key ∧
          (lo y, lo z) ∈ key.2 ∧ (lo y, key.1) ∈ key.2 ∧ (lo z, key.1) ∈ key.2 ∧
          f (lo y) = f (lo z) := by
  classical
  obtain ⟨S,force⟩ := finite_tests hard label k
  refine ⟨S, ?_⟩
  intro g fits
  by_contra! none
  choose color avoids using none
  obtain ⟨x,xs,y,ys,z,zs,t,xy,xz,py,pz⟩ := force (fun u => color (state hi g u) (lo u))
  let tests (u v w : X) := u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ T u v w
  have edge : fan tests y z := Or.inl ⟨x,xs,ys,zs,t⟩
  obtain ⟨eq,ab,aj,bj⟩ := fan_edges
    (T := tests) (fun u v w h => shape u v w h.2.2.2)
    (fun u v w h => fits u h.1 v h.2.1 w h.2.2.1 h.2.2.2) edge
  have yz := py.symm.trans pz
  rw [eq] at yz
  exact avoids (state hi g z) x xs y ys z zs t xy xz eq rfl ab aj bj yz

end Erdos595UpperFan

namespace Erdos595DecisionObstructions

open SimpleGraph OMA.Erdos595ShadowSplit
open OMA.R_Erdos595_erdos_595_R3_H1_R1

theorem finite_models_shadow {I X : Type} [LinearOrder I] {lo hi : X → I}
    {T : X → X → X → Prop} (shape : Shape lo hi T)
    (localModels : ∀ S : Finset X, ∃ g : X → SimpleGraph I,
      (∀ x ∈ S, (g x).CliqueFree 4) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T x y z →
        (g z).Adj (lo x) (hi x) ∧ (g z).Adj (lo x) (hi z) ∧ (g z).Adj (hi x) (hi z) ∧
        (∀ i ≤ hi x, ∀ j ≤ hi x, (g x).Adj i j ↔ (g z).Adj i j) ∧
        (∀ i ≤ hi y, ∀ j ≤ hi y, (g y).Adj i j ↔ (g z).Adj i j)) :
    TriangleFree (fun a b => XY T a b ∨ YZ T a b) ∧ TriangleFree (XZ T) := by
  classical
  obtain ⟨g,free,test⟩ := compact_models I X lo hi T localModels
  have xy := Erdos595LowerFan.fan_cliqueFree lo hi T shape g free test
  have adj {a b} (h : XY T a b) : (Erdos595LowerFan.fan T).Adj a b := by
    have ne : a ≠ b := fun eq => (xy_coords shape h).2 (congrArg hi eq)
    rcases h with ⟨z,t | t⟩
    · exact ⟨ne,Or.inl ⟨z,t⟩⟩
    · exact ⟨ne,Or.inr ⟨z,t⟩⟩
  have txy : TriangleFree (XY T) := by
    intro a b c ab bc ac
    exact xy _ (is3Clique_triple_iff.mpr ⟨adj ab,adj ac,adj bc⟩)
  have liftEdge {a b} (h : YZ T a b) : Erdos595UpperFan.fan T a b := by
    rcases h with ⟨x,t | t⟩
    · exact Or.inl ⟨x,t⟩
    · exact Or.inr ⟨x,t⟩
  have edges := @Erdos595UpperFan.fan_edges I X _ T lo hi g shape
    (fun x y z t => let h := test x y z t; ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)
  have tyz : TriangleFree (YZ T) := by
    intro a b c ab bc ac
    exact Erdos595UpperFan.fan_triangle_free free (fun _ _ => edges) a b c
      (liftEdge ab) (liftEdge ac) (liftEdge bc)
  exact (shadow_split shape txy tyz).2

/-- The Ramsey test triples of H1 themselves have a two-colour triangle-free
edge cover, with the parts fixed by their roles. -/
theorem shadow_from_H1 (h : H1) :
    ∃ (X : Type) (T : X → X → X → Prop),
      (∀ d : X → ℕ, ∃ x y z, T x y z ∧ d x = d y ∧ d x = d z) ∧
      (∀ a b, Shadow T a b ↔ (XY T a b ∨ YZ T a b) ∨ XZ T a b) ∧
      TriangleFree (fun a b => XY T a b ∨ YZ T a b) ∧ TriangleFree (XZ T) := by
  obtain ⟨I,order,_,_,X,lo,hi,T,hard,shape,models⟩ := h
  let : LinearOrder I := order
  refine ⟨X,T,hard,shadow_iff,finite_models_shadow shape ?_⟩
  intro S
  obtain ⟨g,ok,test⟩ := models S
  exact ⟨g,fun x hx => (ok x hx).1,test⟩

end Erdos595DecisionObstructions
