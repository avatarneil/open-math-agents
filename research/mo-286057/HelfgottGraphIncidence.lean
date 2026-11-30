import HelfgottIncidenceSplice
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-! Graph images give incidence edges labelled by the original vertices. -/

namespace HelfgottGraphIncidence

open HelfgottIncidenceSplice
open scoped BigOperators

variable {V C : Type*}

/-- Every vertex has a neighbor. Looplessness makes that neighbor distinct. -/
def NoIsolates (G : SimpleGraph V) : Prop := ∀ v, ∃ w, G.Adj v w

private theorem crosses (A B : SimpleGraph V) (x : V) :
    Reach A.connectedComponentMk B.connectedComponentMk
      (.inl (A.connectedComponentMk x)) (.inr (B.connectedComponentMk x)) :=
  Relation.ReflTransGen.single ⟨x, Or.inl ⟨rfl, rfl⟩⟩

theorem reachable_union_iff (A B : SimpleGraph V) (x y : V) :
    (A ⊔ B).Reachable x y ↔ Reach A.connectedComponentMk B.connectedComponentMk
      (.inl (A.connectedComponentMk x)) (.inl (A.connectedComponentMk y)) := by
  constructor
  · intro h
    have hpath := (SimpleGraph.reachable_iff_reflTransGen x y).mp h
    clear h
    induction hpath with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      change A.Adj u v ∨ B.Adj u v at huv
      rcases huv with ha | hb
      · exact ih.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm ▸ Relation.ReflTransGen.refl)
      · apply ih.trans
        exact (crosses A B u).trans
          ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hb).symm ▸ (crosses A B v).symm)
  · let project : A.ConnectedComponent ⊕ B.ConnectedComponent → (A ⊔ B).ConnectedComponent :=
      Sum.elim (fun c => c.map (.ofLE le_sup_left)) (fun c => c.map (.ofLE le_sup_right))
    intro h
    suffices project (.inl (A.connectedComponentMk x)) =
        project (.inl (A.connectedComponentMk y)) from
      SimpleGraph.ConnectedComponent.exact this
    have eq_of_reach (a b) (hab : Reach A.connectedComponentMk B.connectedComponentMk a b) :
        project a = project b := by
      induction hab with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨e, he⟩ := hstep
        apply ih.trans
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    exact eq_of_reach _ _ h

theorem connected_union_iff [Nonempty V] (A B : SimpleGraph V) :
    (A ⊔ B).Connected ↔ ∀ u v, Reach A.connectedComponentMk B.connectedComponentMk u v := by
  constructor
  · intro h
    let l : V → A.ConnectedComponent ⊕ B.ConnectedComponent :=
      fun x => .inl (A.connectedComponentMk x)
    have hrep (u : A.ConnectedComponent ⊕ B.ConnectedComponent) :
        ∃ x, Reach A.connectedComponentMk B.connectedComponentMk u (l x) := by
      cases u with
      | inl c => exact c.ind fun x => ⟨x, .refl⟩
      | inr c => exact c.ind fun x => ⟨x, (crosses A B x).symm⟩
    intro u v
    obtain ⟨x, hx⟩ := hrep u
    obtain ⟨y, hy⟩ := hrep v
    exact hx.trans (((reachable_union_iff A B x y).mp (h.preconnected x y)).trans hy.symm)
  · intro h
    exact { preconnected := fun x y => (reachable_union_iff A B x y).mpr (h _ _) }

theorem degreeTwo (A B : SimpleGraph V) (hA : NoIsolates A) (hB : NoIsolates B) :
    DegreeTwo A.connectedComponentMk B.connectedComponentMk := by
  intro u
  cases u with
  | inl c =>
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      obtain ⟨y, hy⟩ := hA x
      refine ⟨x, y, .inr (B.connectedComponentMk x), .inr (B.connectedComponentMk y),
        hy.ne, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨congrArg Sum.inl
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hy), rfl⟩⟩
  | inr c =>
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      obtain ⟨y, hy⟩ := hB x
      refine ⟨x, y, .inl (A.connectedComponentMk x), .inl (A.connectedComponentMk y),
        hy.ne, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨congrArg Sum.inr
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hy), rfl⟩⟩

/-- Relabel an edge on `x, y` as an edge on `p x, p y`. -/
def relabel (p : Equiv.Perm V) (G : SimpleGraph V) : SimpleGraph V :=
  G.comap p.symm

theorem NoIsolates.relabel {G : SimpleGraph V} (h : NoIsolates G) (p : Equiv.Perm V) :
    NoIsolates (relabel p G) := by
  intro x
  obtain ⟨y, hy⟩ := h (p.symm x)
  refine ⟨p y, ?_⟩
  change G.Adj (p.symm x) (p.symm (p y))
  rwa [Equiv.symm_apply_apply]

def relabelComponents (p : Equiv.Perm V) (G : SimpleGraph V) :
    (relabel p G).ConnectedComponent ≃ G.ConnectedComponent :=
  (SimpleGraph.Iso.comap p.symm G).connectedComponentEquiv

@[simp] theorem relabelComponents_mk (p : Equiv.Perm V) (G : SimpleGraph V) (x : V) :
    relabelComponents p G ((relabel p G).connectedComponentMk x) =
      G.connectedComponentMk (p.symm x) := rfl

theorem exists_connected_relabel [Fintype V] [Nonempty V] (color : V → C)
    (A B : SimpleGraph V) (hA : NoIsolates A) (hB : NoIsolates B) {seed : List V}
    (hs : ClosedTrail A.connectedComponentMk B.connectedComponentMk seed)
    (hc : Covers color seed) :
    ∃ p : Equiv.Perm V, (∀ x, color (p x) = color x) ∧ (A ⊔ relabel p B).Connected := by
  classical
  obtain ⟨p, _, hp, _, _, _, hreach⟩ := connect_by_perm color (degreeTwo A B hA hB) hs hc
  refine ⟨p.symm, fun x => (hp (p.symm x)).symm.trans (congrArg color (p.apply_symm_apply x)), ?_⟩
  let e := relabelComponents p.symm B
  let f := Sum.map (id : A.ConnectedComponent → A.ConnectedComponent) e.symm
  apply (connected_union_iff _ _).mpr
  intro u v
  have transport (a b) (hstep : ∃ x, Step A.connectedComponentMk (B.connectedComponentMk ∘ p) x a b) :
      ∃ x, Step A.connectedComponentMk (relabel p.symm B).connectedComponentMk x (f a) (f b) := by
    obtain ⟨x, hx⟩ := hstep
    have hr : e.symm (B.connectedComponentMk (p x)) =
        (relabel p.symm B).connectedComponentMk x := e.symm_apply_eq.mpr rfl
    refine ⟨x, ?_⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, congrArg Sum.inr hr⟩
    · exact Or.inr ⟨congrArg Sum.inr hr, rfl⟩
  let back := Sum.map (id : A.ConnectedComponent → A.ConnectedComponent) e
  have cancel (a : A.ConnectedComponent ⊕ (relabel p.symm B).ConnectedComponent) :
      f (back a) = a := by cases a <;> simp [f, back]
  have hnew : Reach A.connectedComponentMk (relabel p.symm B).connectedComponentMk
      (f (back u)) (f (back v)) :=
    Relation.ReflTransGen.lift (p := fun a b =>
      ∃ x, Step A.connectedComponentMk (relabel p.symm B).connectedComponentMk x a b)
      f (fun a b => transport a b) _ _ (hreach (back u) (back v))
  simpa only [cancel] using hnew

section Laws

variable [Fintype V]

/-- Pushforward weight on graph images of the fixed source graph. -/
noncomputable def imageMass (G : SimpleGraph V) (w : Equiv.Perm V → ℝ)
    (A : SimpleGraph V) : ℝ := by
  classical
  exact ∑ g, if relabel g G = A then w g else 0

theorem imageMass_pos_iff (G : SimpleGraph V) (w : Equiv.Perm V → ℝ)
    (hw : ∀ g, 0 ≤ w g) (A : SimpleGraph V) :
    0 < imageMass G w A ↔ ∃ g, 0 < w g ∧ relabel g G = A := by
  classical
  unfold imageMass
  rw [Finset.sum_pos_iff_of_nonneg (fun g _ => by split_ifs <;> simp [hw g])]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg⟩
    split_ifs at hg with h
    · exact ⟨g, hg, h⟩
    · exact (lt_irrefl _ hg).elim
  · rintro ⟨g, hg, he⟩
    exact ⟨g, by simp [he, hg]⟩

/-- Block closure of the positive support of the second image law. -/
def BlockSupportClosed (color : V → C) (mass : SimpleGraph V → ℝ) : Prop :=
  ∀ A p, 0 < mass A → (∀ x, color (p x) = color x) → 0 < mass (relabel p A)

theorem exists_supported_connected [Nonempty V] (color : V → C)
    (mass₁ mass₂ : SimpleGraph V → ℝ) (hclosed : BlockSupportClosed color mass₂)
    {A B : SimpleGraph V} (hA : NoIsolates A) (hB : NoIsolates B)
    (ha : 0 < mass₁ A) (hb : 0 < mass₂ B) {seed : List V}
    (hs : ClosedTrail A.connectedComponentMk B.connectedComponentMk seed)
    (hc : Covers color seed) :
    ∃ A' B', 0 < mass₁ A' ∧ 0 < mass₂ B' ∧ (A' ⊔ B').Connected := by
  obtain ⟨p, hp, hconn⟩ := exists_connected_relabel color A B hA hB hs hc
  exact ⟨A, relabel p B, ha, hclosed B p hb hp, hconn⟩

/-- Mass of the connected event under independent permutation draws. -/
noncomputable def connectedMass (G H : SimpleGraph V) (w z : Equiv.Perm V → ℝ) : ℝ := by
  classical
  exact ∑ q : Equiv.Perm V × Equiv.Perm V,
    if (relabel q.1 G ⊔ relabel q.2 H).Connected then w q.1 * z q.2 else 0

theorem connectedMass_pos [Nonempty V] (color : V → C)
    (G H : SimpleGraph V) (w z : Equiv.Perm V → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hclosed : BlockSupportClosed color (imageMass H z))
    {A B : SimpleGraph V} (hA : NoIsolates A) (hB : NoIsolates B)
    (ha : 0 < imageMass G w A) (hb : 0 < imageMass H z B) {seed : List V}
    (hs : ClosedTrail A.connectedComponentMk B.connectedComponentMk seed)
    (hc : Covers color seed) :
    0 < connectedMass G H w z := by
  classical
  obtain ⟨A', B', ha', hb', hconn⟩ :=
    exists_supported_connected color _ _ hclosed hA hB ha hb hs hc
  obtain ⟨g, hg, rfl⟩ := (imageMass_pos_iff G w hw A').mp ha'
  obtain ⟨k, hk, rfl⟩ := (imageMass_pos_iff H z hz B').mp hb'
  unfold connectedMass
  apply (Finset.sum_pos_iff_of_nonneg (fun q _ => by
    split_ifs <;> simp [mul_nonneg (hw q.1) (hz q.2)])).mpr
  exact ⟨(g, k), Finset.mem_univ _, by simpa [hconn] using mul_pos hg hk⟩

/-- Positivity of every ordered tuple prescription of length 100, expressed
as a witness in the support of the permutation law. -/
def PositiveTupleTargets (w : Equiv.Perm V → ℝ) : Prop :=
  ∀ x y : Fin 100 ↪ V, ∃ g, 0 < w g ∧ ∀ i, g (x i) = y i

/-- Mass of a prescribed ordered 100-tuple under the permutation law. -/
noncomputable def tupleMass (w : Equiv.Perm V → ℝ) (x y : Fin 100 ↪ V) : ℝ := by
  classical
  exact ∑ g : Equiv.Perm V, if ∀ i, g (x i) = y i then w g else 0

theorem positiveTupleTargets_of_tupleMass (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g)
    (ht : ∀ x y : Fin 100 ↪ V, 0 < tupleMass w x y) :
    PositiveTupleTargets w := by
  classical
  intro x y
  have h := ht x y
  unfold tupleMass at h
  rw [Finset.sum_pos_iff_of_nonneg (fun g _ => by split_ifs <;> simp [hw g])] at h
  obtain ⟨g, _, hg⟩ := h
  split_ifs at hg with hm
  · exact ⟨g, hg, hm⟩
  · exact (lt_irrefl _ hg).elim

private def evenSlot (i : Fin 50) : Fin 100 := ⟨2 * i.val, by omega⟩
private def oddSlot (i : Fin 50) : Fin 100 := ⟨2 * i.val + 1, by omega⟩

private def rotateSlot : Fin 100 ↪ Fin 100 :=
  ⟨fun i => ⟨(i.val + 1) % 100, by omega⟩, by
    intro i j h
    have he := congrArg Fin.val h
    exact Fin.ext (by change (i.val + 1) % 100 = (j.val + 1) % 100 at he; omega)⟩

/-- A component of size `s ≥ 2` supplies `s / 2 ≥ s / 3` disjoint pairs. -/
private theorem exists_source_pairs (G : SimpleGraph V) (hG : NoIsolates G)
    (hN : 150 ≤ Fintype.card V) :
    ∃ x : Fin 100 ↪ V, ∀ i : Fin 50,
      G.connectedComponentMk (x (evenSlot i)) = G.connectedComponentMk (x (oddSlot i)) := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  let fiber (c : G.ConnectedComponent) := {v // G.connectedComponentMk v = c}
  let (c : G.ConnectedComponent) : Fintype (fiber c) := inferInstanceAs (Fintype {v // _})
  let size (c : G.ConnectedComponent) := Fintype.card (fiber c)
  have hsize (c : G.ConnectedComponent) : 2 ≤ size c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      obtain ⟨u, hu⟩ := hG v
      let a : fiber (G.connectedComponentMk v) := ⟨v, rfl⟩
      let b : fiber (G.connectedComponentMk v) := ⟨u, SimpleGraph.ConnectedComponent.sound hu.reachable.symm⟩
      have hab : a ≠ b := fun h => hu.ne (congrArg Subtype.val h)
      by_contra! h
      have : Subsingleton (fiber (G.connectedComponentMk v)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by change size _ ≤ 1; omega)
      exact hab (Subsingleton.elim _ _)
  let P := Σ c : G.ConnectedComponent, Fin (size c / 2)
  have htotal : (∑ c, size c) = Fintype.card V := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have hpairs : 50 ≤ Fintype.card P := by
    have hbound : (∑ c, size c) ≤ ∑ c, 3 * (size c / 2) :=
      Finset.sum_le_sum fun c _ => by have := hsize c; omega
    rw [htotal, ← Finset.mul_sum] at hbound
    have hcard : Fintype.card P = ∑ c, size c / 2 := by simp [P]
    omega
  obtain ⟨pairs⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 50) (β := P) (by simpa using hpairs)
  let localPair (c : G.ConnectedComponent) : Fin (size c / 2) × Bool ↪ Fin (size c) :=
    ⟨fun ab => ⟨2 * ab.1.val + ab.2.toNat, by
      have h := ab.1.isLt
      cases ab.2 <;> simp_all <;> omega⟩, by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have he : 2 * a.val + b.toNat = 2 * a'.val + b'.toNat := congrArg Fin.val h
      have hb : b = b' := by cases b <;> cases b' <;> simp at he ⊢ <;> omega
      subst b'
      exact Prod.ext (Fin.ext (by change a.val = a'.val; omega)) rfl⟩
  let slot : Fin 100 ↪ P × Bool :=
    ⟨fun j => (pairs ⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1)), by
      intro i j h
      have hdiv : i.val / 2 = j.val / 2 :=
        congrArg Fin.val (pairs.injective (congrArg Prod.fst h))
      have hmod := decide_eq_decide.mp (congrArg Prod.snd h)
      exact Fin.ext (by change (i.val % 2 = 1 ↔ j.val % 2 = 1) at hmod; omega)⟩
  let rearrange : P × Bool ↪ Σ c : G.ConnectedComponent, Fin (size c / 2) × Bool :=
    (Equiv.sigmaProdDistrib (fun c : G.ConnectedComponent => Fin (size c / 2)) Bool).toEmbedding
  let toFiber : (Σ c : G.ConnectedComponent, Fin (size c / 2) × Bool) ↪ Σ c, fiber c :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) fun c =>
      (localPair c).trans (Fintype.equivFin (fiber c)).symm.toEmbedding
  let x := slot.trans (rearrange.trans (toFiber.trans (Equiv.sigmaFiberEquiv G.connectedComponentMk).toEmbedding))
  refine ⟨x, fun i => ?_⟩
  have he : (⟨(evenSlot i).val / 2, by have := (evenSlot i).isLt; omega⟩ : Fin 50) = i :=
    Fin.ext (by simp [evenSlot])
  have ho : (⟨(oddSlot i).val / 2, by have := (oddSlot i).isLt; omega⟩ : Fin 50) = i :=
    Fin.ext (by dsimp [oddSlot]; omega)
  exact ((toFiber (rearrange (slot (evenSlot i)))).2.property.trans
    (congrArg (fun j => (pairs j).1) (he.trans ho.symm))).trans
    (toFiber (rearrange (slot (oddSlot i)))).2.property.symm

private theorem exists_target (color : V → C) [Fintype C] (hblocks : Fintype.card C ≤ 100)
    (hcolor : Function.Surjective color) (hN : 100 ≤ Fintype.card V) :
    ∃ y : Fin 100 ↪ V, Covers color (List.ofFn y) := by
  classical
  let rep : C → V := fun c => Classical.choose (hcolor c)
  have hrep (c : C) : color (rep c) = c := Classical.choose_spec (hcolor c)
  let s : Finset V := Finset.univ.image rep
  have hs : s.card ≤ 100 := Finset.card_image_le.trans (by simpa using hblocks)
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
    (by simpa using hN)
  have hcard : Fintype.card t = 100 := by simpa using ht
  let e : Fin 100 ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  let y := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  refine ⟨y, fun v => ?_⟩
  let a : t := ⟨rep (color v), hst (Finset.mem_image.mpr ⟨color v, Finset.mem_univ _, rfl⟩)⟩
  have hy : y (e.symm a) = rep (color v) := congrArg Subtype.val (e.apply_symm_apply a)
  exact ⟨y (e.symm a), List.mem_ofFn.mpr ⟨e.symm a, rfl⟩, (congrArg color hy).trans (hrep _)⟩

omit [Fintype V] in
private theorem walk_ofFn {L R : Type*} (l : V → L) (r : V → R) {n : ℕ}
    (es : Fin n → V) (nodes : Fin (n + 1) → L ⊕ R)
    (h : ∀ i, Step l r (es i) (nodes i.castSucc) (nodes i.succ)) :
    Walk l r (nodes 0) (List.ofFn es) (nodes (Fin.last n)) := by
  induction n with
  | zero => simpa using Walk.nil (l := l) (r := r) (nodes 0)
  | succ n ih =>
    rw [List.ofFn_succ]
    exact Walk.cons (h 0)
      (ih (es ∘ Fin.succ) (nodes ∘ Fin.succ) fun i => h i.succ)

omit [Fintype V] in
private theorem closedTrail_of_tuple (A B : SimpleGraph V) (y : Fin 100 ↪ V)
    (hA : ∀ i, A.connectedComponentMk (y (evenSlot i)) = A.connectedComponentMk (y (oddSlot i)))
    (hB : ∀ i, B.connectedComponentMk (y (rotateSlot (evenSlot i))) =
      B.connectedComponentMk (y (rotateSlot (oddSlot i)))) :
    ClosedTrail A.connectedComponentMk B.connectedComponentMk (List.ofFn y) := by
  let wrap (j : Fin 101) : Fin 100 := ⟨j.val % 100, by omega⟩
  let nodes (j : Fin 101) : A.ConnectedComponent ⊕ B.ConnectedComponent :=
    if j.val % 2 = 0 then .inr (B.connectedComponentMk (y (wrap j)))
    else .inl (A.connectedComponentMk (y (wrap j)))
  have hwrap (j : Fin 100) : wrap j.castSucc = j := Fin.ext (by
    change j.val % 100 = j.val
    exact Nat.mod_eq_of_lt j.isLt)
  have hnext (j : Fin 100) : wrap j.succ = rotateSlot j := rfl
  have heven (j : Fin 100) (hj : j.val % 2 = 0) :
      evenSlot ⟨j.val / 2, by omega⟩ = j := Fin.ext (by dsimp [evenSlot]; omega)
  have hodd (j : Fin 100) (hj : j.val % 2 ≠ 0) :
      oddSlot ⟨j.val / 2, by omega⟩ = j := Fin.ext (by dsimp [oddSlot]; omega)
  have hstep (j : Fin 100) : Step A.connectedComponentMk B.connectedComponentMk (y j)
      (nodes j.castSucc) (nodes j.succ) := by
    let i : Fin 50 := ⟨j.val / 2, by omega⟩
    change Step _ _ _ (if j.val % 2 = 0 then _ else _) (if (j.val + 1) % 2 = 0 then _ else _)
    by_cases hj : j.val % 2 = 0
    · have hk : (j.val + 1) % 2 ≠ 0 := by omega
      have hi : evenSlot i = j := heven j hj
      have hr : rotateSlot j = oddSlot i := Fin.ext (by
        change (j.val + 1) % 100 = 2 * (j.val / 2) + 1
        omega)
      rw [if_pos hj, if_neg hk, hwrap, hnext, hr]
      exact Or.inr ⟨rfl, congrArg Sum.inl ((hA i).symm.trans (congrArg (A.connectedComponentMk ∘ y) hi))⟩
    · have hk : (j.val + 1) % 2 = 0 := by omega
      have hi : oddSlot i = j := hodd j hj
      have hr : rotateSlot (evenSlot i) = j := Fin.ext (by
        change (2 * (j.val / 2) + 1) % 100 = j.val
        omega)
      rw [if_neg hj, if_pos hk, hwrap, hnext]
      exact Or.inl ⟨rfl, congrArg Sum.inr (by simpa only [hi, hr] using (hB i).symm)⟩
  refine ⟨List.nodup_ofFn_ofInjective y.injective, ?_, nodes 0, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    contradiction
  · have hend : nodes (Fin.last 100) = nodes 0 := rfl
    exact hend ▸ walk_ofFn _ _ y nodes hstep

/-- Ordered tuple positivity produces a supported seed, using 50 disjoint
pairs in each source graph and one target vertex from each block. -/
theorem connectedMass_pos_of_tupleTargets [Nonempty V] [Fintype C]
    (color : V → C) (hcolor : Function.Surjective color) (hblocks : Fintype.card C ≤ 100)
    (hN : 150 ≤ Fintype.card V) (G H : SimpleGraph V) (hG : NoIsolates G) (hH : NoIsolates H)
    (w z : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hwt : PositiveTupleTargets w) (hzt : PositiveTupleTargets z)
    (hclosed : BlockSupportClosed color (imageMass H z)) :
    0 < connectedMass G H w z := by
  obtain ⟨x, hx⟩ := exists_source_pairs G hG hN
  obtain ⟨x', hx'⟩ := exists_source_pairs H hH hN
  obtain ⟨y, hy⟩ := exists_target color hblocks hcolor (by omega)
  obtain ⟨g, hg, hgy⟩ := hwt x y
  obtain ⟨k, hk, hky⟩ := hzt x' (rotateSlot.trans y)
  let A := relabel g G
  let B := relabel k H
  have hA (i : Fin 50) :
      A.connectedComponentMk (y (evenSlot i)) = A.connectedComponentMk (y (oddSlot i)) := by
    apply (relabelComponents g G).injective
    simpa [A, ← hgy] using hx i
  have hB (i : Fin 50) :
      B.connectedComponentMk (y (rotateSlot (evenSlot i))) =
        B.connectedComponentMk (y (rotateSlot (oddSlot i))) := by
    apply (relabelComponents k H).injective
    change (relabelComponents k H) (B.connectedComponentMk ((rotateSlot.trans y) (evenSlot i))) =
      (relabelComponents k H) (B.connectedComponentMk ((rotateSlot.trans y) (oddSlot i)))
    simpa [B, ← hky] using hx' i
  exact connectedMass_pos color G H w z hw hz hclosed (hG.relabel g) (hH.relabel k)
    ((imageMass_pos_iff G w hw A).2 ⟨g, hg, rfl⟩)
    ((imageMass_pos_iff H z hz B).2 ⟨k, hk, rfl⟩) (closedTrail_of_tuple A B y hA hB) hy

/-- Independent images have positive connected probability when the weights
are probability laws with positive ordered 100-tuple mass. -/
theorem connectedMass_pos_of_tupleMass [Nonempty V] [Fintype C]
    (color : V → C) (hcolor : Function.Surjective color) (hblocks : Fintype.card C ≤ 100)
    (hN : 150 ≤ Fintype.card V) (G H : SimpleGraph V) (hG : NoIsolates G) (hH : NoIsolates H)
    (w z : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hz : ∀ g, 0 ≤ z g)
    (hwt : ∀ x y : Fin 100 ↪ V, 0 < tupleMass w x y)
    (hzt : ∀ x y : Fin 100 ↪ V, 0 < tupleMass z x y)
    (hclosed : BlockSupportClosed color (imageMass H z)) :
    0 < connectedMass G H w z :=
  connectedMass_pos_of_tupleTargets color hcolor hblocks hN G H hG hH w z hw hz
    (positiveTupleTargets_of_tupleMass w hw hwt) (positiveTupleTargets_of_tupleMass z hz hzt) hclosed

end Laws

end HelfgottGraphIncidence

#print axioms HelfgottIncidenceSplice.connect_by_perm
#print axioms HelfgottGraphIncidence.connected_union_iff
#print axioms HelfgottGraphIncidence.degreeTwo
#print axioms HelfgottGraphIncidence.exists_connected_relabel
#print axioms HelfgottGraphIncidence.connectedMass_pos

#print axioms HelfgottGraphIncidence.connectedMass_pos_of_tupleMass
