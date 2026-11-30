import HelfgottQuotientPruning

/-!
The incidence quotient of the two length-50 half-walks in the trace word.
Physical edge identities determine the pattern, and the cyclic positions
serve as raw vertex slots as well as edge positions.
-/

namespace HelfgottIncidenceWordQuotient

open HelfgottNonbacktrackingCore

abbrev Slot := Fin 100

/-- Slot `i` departs along edge `i` and arrives at `next i`. -/
def next : Equiv.Perm Slot where
  toFun i := ⟨(i.val + 1) % 100, by omega⟩
  invFun i := ⟨(i.val + 99) % 100, by omega⟩
  left_inv i := Fin.ext (by change ((i.val + 1) % 100 + 99) % 100 = i.val; omega)
  right_inv i := Fin.ext (by change ((i.val + 99) % 100 + 1) % 100 = i.val; omega)

def seam (i : Slot) : Prop := i = 0 ∨ i = 50

def oldSlot (i : Slot) : Bool := decide (i.val % 2 = 0)

private theorem next_oldSlot (i : Slot) : oldSlot (next i) = !oldSlot i := by
  unfold oldSlot
  change decide (((i.val + 1) % 100) % 2 = 0) = !decide (i.val % 2 = 0)
  by_cases h : i.val % 2 = 0 <;> simp [h, show
    ((i.val + 1) % 100) % 2 = (i.val + 1) % 2 by omega] <;> omega

/-- The raw endpoint of the indicated color of the edge occurrence at `i`. -/
def endpoint (old : Bool) (i : Slot) : Slot :=
  if oldSlot i = old then i else next i

@[simp] theorem endpoint_color (old : Bool) (i : Slot) :
    oldSlot (endpoint old i) = old := by
  unfold endpoint
  split
  · assumption
  · rename_i h
    rw [next_oldSlot]
    cases old <;> cases hi : oldSlot i <;> simp_all

private theorem next_orbit (i j : Slot) : ∃ n : ℕ, (next^[n]) i = j := by
  have h (n : ℕ) : ((next^[n]) i).val = (i.val + n) % 100 := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (((next^[n]) i).val + 1) % 100 = (i.val + (n + 1)) % 100
      rw [ih]
      omega
  refine ⟨j.val + 100 - i.val, Fin.ext ?_⟩
  rw [h]
  omega

/-- The successive physical edge IDs of a nonbacktracking half-walk. -/
structure HalfWord (A : Type*) where
  physical : Fin 50 → A
  nonbacktracking : ∀ (k : ℕ) (hk : k + 1 < 50),
    physical ⟨k, by omega⟩ ≠ physical ⟨k + 1, hk⟩

/-- A cyclic word cut into two nonbacktracking halves. The cyclic indexing shares
the arrival slot of each half with the departure slot of the other. -/
structure Word (A : Type*) where
  physical : Slot → A
  nonbacktracking : ∀ i, ¬ seam (next i) → physical i ≠ physical (next i)

/-- Concatenate the two halves in traversal order. -/
def HalfWord.join {A : Type*} (first second : HalfWord A) : Word A where
  physical i := if h : i.val < 50 then first.physical ⟨i.val, h⟩
    else second.physical ⟨i.val - 50, by omega⟩
  nonbacktracking i hs := by
    have hn : (next i).val = (i.val + 1) % 100 := rfl
    have h50 : (next i).val ≠ 50 := fun h => hs (Or.inr (Fin.ext h))
    have h0 : (next i).val ≠ 0 := fun h => hs (Or.inl (Fin.ext h))
    have hi : i.val + 1 < 100 := by omega
    rw [Nat.mod_eq_of_lt hi] at hn
    by_cases h : i.val < 50
    · have h' : (next i).val < 50 := by omega
      simp only [dif_pos h, dif_pos h']
      simpa only [hn] using first.nonbacktracking i.val (by omega)
    · have h' : ¬ (next i).val < 50 := by omega
      simp only [dif_neg h, dif_neg h']
      have hstep : (next i).val - 50 = (i.val - 50) + 1 := by omega
      simpa only [hstep] using second.nonbacktracking (i.val - 50) (by omega)

namespace Word

variable {A : Type*} (W : Word A)

/-- Abstract edges are exactly the physical equality classes of occurrences. -/
def edgeSetoid : Setoid Slot where
  r i j := W.physical i = W.physical j
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev Edge := _root_.Quotient W.edgeSetoid

def edge (i : Slot) : W.Edge := _root_.Quotient.mk _ i

theorem edge_eq_iff (i j : Slot) : W.edge i = W.edge j ↔ W.physical i = W.physical j :=
  ⟨_root_.Quotient.exact, @_root_.Quotient.sound Slot W.edgeSetoid i j⟩

/-- Each abstract edge names a distinct physical edge used by the word. -/
def physicalEdge : W.Edge ↪ A where
  toFun := _root_.Quotient.lift W.physical (fun _ _ h => h)
  inj' := by
    intro e f
    refine _root_.Quotient.inductionOn₂ e f (fun i j h => ?_)
    exact (W.edge_eq_iff i j).mpr h

/-- Generating identifications of raw vertex slots. Each repeat identifies its
old endpoints and its fresh endpoints separately. -/
inductive Identify : Slot → Slot → Prop
  | sameEdge (old : Bool) (i j : Slot) (h : W.physical i = W.physical j) :
      Identify (endpoint old i) (endpoint old j)

def vertexSetoid : Setoid Slot :=
  Relation.EqvGen.setoid W.Identify

abbrev Vertex := _root_.Quotient W.vertexSetoid

def vertex (i : Slot) : W.Vertex := _root_.Quotient.mk _ i

theorem vertex_eq_iff (i j : Slot) :
    W.vertex i = W.vertex j ↔ Relation.EqvGen W.Identify i j :=
  ⟨_root_.Quotient.exact, @_root_.Quotient.sound Slot W.vertexSetoid i j⟩

/-- Every block assignment respecting the edge identifications descends
uniquely. The descended assignment may identify further abstract vertices. -/
theorem existsUnique_vertexLift {B : Type*} (assign : Slot → B)
    (h : ∀ b i j, W.physical i = W.physical j →
      assign (endpoint b i) = assign (endpoint b j)) :
    ∃! lift : W.Vertex → B, ∀ i, lift (W.vertex i) = assign i := by
  have respects (i j : Slot) (hij : Relation.EqvGen W.Identify i j) :
      assign i = assign j := by
    induction hij with
    | rel _ _ hr =>
      cases hr with
      | sameEdge b i j he => exact h b i j he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨_root_.Quotient.lift assign respects, fun _ => rfl, ?_⟩
  intro other ho
  funext x
  refine _root_.Quotient.inductionOn x ?_
  exact ho

def old : W.Vertex → Bool :=
  _root_.Quotient.lift oldSlot (by
    intro i j h
    change Relation.EqvGen W.Identify i j at h
    induction h with
    | rel _ _ hr => cases hr; simp
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

def endVertex (b : Bool) : W.Edge → W.Vertex :=
  _root_.Quotient.lift (fun i => W.vertex (endpoint b i))
    (fun i j h => (W.vertex_eq_iff _ _).mpr (.rel _ _ (.sameEdge b i j h)))

/-- A concrete incidence walk supplies a block assignment on raw slots.
Its descent to abstract vertices preserves both endpoints of every used edge. -/
theorem exists_vertexRealization {B : Type*} (assign : Slot → B)
    (physicalEnd : Bool → A → B)
    (h : ∀ b i, assign (endpoint b i) = physicalEnd b (W.physical i)) :
    ∃ lift : W.Vertex → B, (∀ i, lift (W.vertex i) = assign i) ∧
      ∀ b e, lift (W.endVertex b e) = physicalEnd b (W.physicalEdge e) := by
  obtain ⟨lift, hlift, _⟩ := W.existsUnique_vertexLift assign (fun b i j he =>
    (h b i).trans ((congrArg (physicalEnd b) he).trans (h b j).symm))
  refine ⟨lift, hlift, fun b e => ?_⟩
  refine _root_.Quotient.inductionOn e (fun i => ?_)
  exact (hlift (endpoint b i)).trans (h b i)

def graph : HelfgottNonbacktrackingCore.Quotient W.Vertex W.Edge where
  old := W.old
  left := W.endVertex true
  right := W.endVertex false
  left_old e := by
    refine _root_.Quotient.inductionOn e (fun i => ?_)
    exact endpoint_color true i
  right_fresh e := by
    refine _root_.Quotient.inductionOn e (fun i => ?_)
    exact endpoint_color false i

theorem edge_surjective : Function.Surjective W.edge := by
  intro e
  exact _root_.Quotient.inductionOn e (fun i => ⟨i, rfl⟩)

theorem vertex_surjective : Function.Surjective W.vertex := by
  intro v
  exact _root_.Quotient.inductionOn v (fun i => ⟨i, rfl⟩)

noncomputable instance : DecidableEq W.Edge := Classical.decEq _
noncomputable instance : DecidableEq W.Vertex := Classical.decEq _
noncomputable instance : Fintype W.Edge := Fintype.ofSurjective _ W.edge_surjective
noncomputable instance : Fintype W.Vertex := Fintype.ofSurjective _ W.vertex_surjective

def closedWord : ClosedWord W.graph Slot where
  next := next
  edge := W.edge
  depart := W.vertex
  seam := seam
  ends i := by
    change (W.vertex (endpoint true i) = W.vertex i ∧
        W.vertex (endpoint false i) = W.vertex (next i)) ∨
      (W.vertex (endpoint false i) = W.vertex i ∧
        W.vertex (endpoint true i) = W.vertex (next i))
    cases h : oldSlot i <;> simp [endpoint, h]
  covers := W.edge_surjective
  seam_old i hi := by
    change oldSlot i = true
    rcases hi with rfl | rfl <;> rfl
  reversal i he := by
    have h := W.nonbacktracking (next.symm i)
    rw [next.apply_symm_apply] at h
    by_contra hs
    exact h hs ((W.edge_eq_iff _ _).mp he)

theorem connected : W.graph.ConnectedOn Finset.univ Finset.univ :=
  W.closedWord.connectedOn_of_orbit W.vertex_surjective next_orbit

/-- A repeated physical edge has multiplicity at least two in the quotient. -/
theorem multiplicity_of_repeat {i j : Slot} (hne : i ≠ j)
    (h : W.physical i = W.physical j) : 2 ≤ W.closedWord.multiplicity (W.edge i) := by
  have he : W.edge j = W.edge i := (W.edge_eq_iff _ _).mpr h.symm
  have hc : 1 < (Finset.univ.filter (fun k => W.edge k = W.edge i)).card :=
    Finset.one_lt_card.mpr ⟨i, by simp, j, by simp [he], hne⟩
  change (2 : ℤ) ≤ ∑ k : Slot, if W.edge k = W.edge i then 1 else 0
  rw [← Finset.sum_filter]
  simpa using (show (2 : ℤ) ≤
    ((Finset.univ.filter (fun k => W.edge k = W.edge i)).card : ℤ) by exact_mod_cast hc)

/-- The repeated cyclic saving for the incidence word. With `e` edge classes
and `v` vertex classes, either the residual exponent is at least one below
`e - v`, or it equals `e - v` and an old vertex has nonpositive `d - a`. -/
theorem repeated_cyclic_saving (hcycle : W.graph.CyclicSupport Finset.univ)
    {i j : Slot} (hne : i ≠ j) (h : W.physical i = W.physical j) :
    W.closedWord.u + 1 ≤ (Fintype.card W.Edge : ℤ) - Fintype.card W.Vertex ∨
      (W.closedWord.u = (Fintype.card W.Edge : ℤ) - Fintype.card W.Vertex ∧
        ∃ x, W.graph.old x = true ∧ W.closedWord.q x ≤ 0) := by
  obtain ⟨C, K, _, _, _⟩ := W.closedWord.exists_coreCertificate W.connected hcycle
  have hu := core_excess_bound W.closedWord K
  by_cases he : W.closedWord.u = (Fintype.card W.Edge : ℤ) - Fintype.card W.Vertex
  · exact Or.inr ⟨he, old_saving_at_equality W.closedWord K he (W.multiplicity_of_repeat hne h)⟩
  · exact Or.inl (by omega)

#print axioms HalfWord.join
#print axioms edge_eq_iff
#print axioms vertex_eq_iff
#print axioms existsUnique_vertexLift
#print axioms exists_vertexRealization
#print axioms closedWord
#print axioms connected
#print axioms repeated_cyclic_saving

end Word
end HelfgottIncidenceWordQuotient
