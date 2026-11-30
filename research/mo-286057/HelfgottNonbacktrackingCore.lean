import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
The degree argument of HelfgottMeanTraceAudit.html. Vertices on the old side have
color `true`. Edges have their own identities, so parallel edges are allowed.
The core theorem takes a pruning certificate. It uses the degree floor,
preservation of excess, double traversal of deleted edges, and the existence
of a quotient leaf when the core is proper. Its scope is the cyclic case.
-/

namespace HelfgottNonbacktrackingCore

open scoped BigOperators

structure Quotient (V E : Type*) where
  old : V → Bool
  left : E → V
  right : E → V
  left_old : ∀ f, old (left f) = true
  right_fresh : ∀ f, old (right f) = false

variable {V E I : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype I]

def Quotient.incides (G : Quotient V E) (x : V) (f : E) : Prop :=
  G.left f = x ∨ G.right f = x

instance (G : Quotient V E) (x : V) (f : E) : Decidable (G.incides x f) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Quotient.incident (G : Quotient V E) (F : Finset E) (x : V) : Finset E :=
  F.filter (G.incides x)

def Quotient.degree (G : Quotient V E) (F : Finset E) (x : V) : ℤ :=
  (G.incident F x).card

/-- Positions follow the cyclic successor. For the audit, take the successor
modulo 100 and mark 0 and 50 as seams. Adjacent equality is tested on edge IDs.
The argument uses only that each seam is old, so allows the two starts to
project to the same quotient vertex. -/
structure ClosedWord (G : Quotient V E) (I : Type*) where
  next : Equiv.Perm I
  edge : I → E
  depart : I → V
  seam : I → Prop
  ends : ∀ i,
    (G.left (edge i) = depart i ∧ G.right (edge i) = depart (next i)) ∨
    (G.right (edge i) = depart i ∧ G.left (edge i) = depart (next i))
  covers : Function.Surjective edge
  seam_old : ∀ i, seam i → G.old (depart i) = true
  reversal : ∀ i, edge (next.symm i) = edge i → seam i

variable {G : Quotient V E} (W : ClosedWord G I)

def ClosedWord.multiplicity (f : E) : ℤ :=
  ∑ i, if W.edge i = f then 1 else 0

def ClosedWord.departures (x : V) : ℤ :=
  ∑ i, if W.depart i = x then 1 else 0

def ClosedWord.q (x : V) : ℤ :=
  G.degree Finset.univ x - W.departures x

def ClosedWord.u : ℤ := ∑ x, max (W.q x - 1) 0

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem ClosedWord.multiplicity_pos (f : E) : 1 ≤ W.multiplicity f := by
  obtain ⟨i, hi⟩ := W.covers f
  unfold ClosedWord.multiplicity
  calc
    1 = (if W.edge i = f then (1 : ℤ) else 0) := by simp [hi]
    _ ≤ ∑ j, if W.edge j = f then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun j => if W.edge j = f then (1 : ℤ) else 0)
        (fun _ _ => by split <;> omega) (Finset.mem_univ i)

omit [Fintype V] [DecidableEq E] [Fintype I] in
include W in
theorem ClosedWord.leaf_old {x : V} (h : G.degree Finset.univ x = 1) :
    G.old x = true := by
  have hc : (G.incident Finset.univ x).card = 1 := by
    unfold Quotient.degree at h
    exact_mod_cast h
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc
  have hmem : f ∈ G.incident Finset.univ x := by simp [hf]
  have hit : G.incides x f := (Finset.mem_filter.mp hmem).2
  obtain ⟨i, hi⟩ := W.covers f
  have hvisit : ∃ j, W.depart j = x := by
    rcases W.ends i with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rw [hi] at hl hr
      rcases hit with he | he
      · exact ⟨i, hl.symm.trans he⟩
      · exact ⟨W.next i, hr.symm.trans he⟩
    · rw [hi] at hl hr
      rcases hit with he | he
      · exact ⟨W.next i, hl.symm.trans he⟩
      · exact ⟨i, hr.symm.trans he⟩
  obtain ⟨j, hj⟩ := hvisit
  have hout : G.incides x (W.edge j) := by
    rcases W.ends j with ⟨hl, _⟩ | ⟨hr, _⟩
    · exact Or.inl (hl.trans hj)
    · exact Or.inr (hr.trans hj)
  have hin : G.incides x (W.edge (W.next.symm j)) := by
    rcases W.ends (W.next.symm j) with ⟨_, hr⟩ | ⟨_, hl⟩
    · exact Or.inr (hr.trans (by simpa using hj))
    · exact Or.inl (hl.trans (by simpa using hj))
  have unique (e : E) (he : G.incides x e) : e = f := by
    have hm : e ∈ G.incident Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    simpa [hf] using hm
  have hs := W.seam_old j (W.reversal j ((unique _ hin).trans (unique _ hout).symm))
  simpa [hj] using hs

omit [Fintype V] in
theorem ClosedWord.departure_balance (x : V) :
    2 * W.departures x = ∑ f ∈ G.incident Finset.univ x, W.multiplicity f := by
  classical
  let visit : I → ℤ := fun i => if W.depart i = x then 1 else 0
  have hstep (i : I) :
      (if G.incides x (W.edge i) then (1 : ℤ) else 0) =
        visit i + visit (W.next i) := by
    have hne : G.left (W.edge i) ≠ G.right (W.edge i) := by
      intro he
      have hc := G.left_old (W.edge i)
      rw [he, G.right_fresh] at hc
      contradiction
    change _ = (if W.depart i = x then 1 else 0) +
      (if W.depart (W.next i) = x then 1 else 0)
    unfold Quotient.incides
    rcases W.ends i with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
      rw [← hl, ← hr] <;>
      by_cases h₁ : G.left (W.edge i) = x <;>
      by_cases h₂ : G.right (W.edge i) = x <;>
      simp_all
  -- Expand the product of the two indicators before summing over edge IDs.
  have hone (i : I) :
      (∑ f : E, if G.incides x f then (if W.edge i = f then (1 : ℤ) else 0) else 0) =
        if G.incides x (W.edge i) then 1 else 0 := by
    rw [Finset.sum_eq_single (W.edge i)]
    · simp
    · intro f _ hf
      simp [Ne.symm hf]
    · simp
  -- Interchange the incidence-filtered edge sum with the sum over positions.
  change 2 * (∑ i, visit i) =
    ∑ f ∈ Finset.univ.filter (G.incides x), ∑ i, if W.edge i = f then 1 else 0
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_filter, hone, hstep]
  rw [Finset.sum_add_distrib, Equiv.sum_comp W.next visit]
  omega

omit [Fintype E] [DecidableEq E] in
theorem Quotient.degree_sum (G : Quotient V E) (F : Finset E) :
    ∑ x, G.degree F x = 2 * (F.card : ℤ) := by
  classical
  have h (x : V) (f : E) :
      (if G.incides x f then (1 : ℤ) else 0) =
        (if G.left f = x then 1 else 0) + (if G.right f = x then 1 else 0) := by
    have hn : G.left f ≠ G.right f := by
      intro he
      have hc := G.left_old f
      rw [he, G.right_fresh] at hc
      contradiction
    unfold Quotient.incides
    by_cases hl : G.left f = x <;> by_cases hr : G.right f = x <;> simp_all
  calc
    ∑ x, G.degree F x = ∑ x : V, ∑ f ∈ F, if G.incides x f then (1 : ℤ) else 0 := by
      simp [Quotient.degree, Quotient.incident]
    _ = ∑ f ∈ F, ∑ x : V, if G.incides x f then (1 : ℤ) else 0 := Finset.sum_comm
    _ = 2 * (F.card : ℤ) := by
      simp_rw [h, Finset.sum_add_distrib]
      simp [eq_comm (a := G.left _), eq_comm (a := G.right _), two_mul]

/-- Structural input from pruning a connected cyclic multigraph down to its
2-core. `deleted_twice` also uses that the word is closed and covers the edges.
`proper_has_leaf` concerns a leaf of the original quotient. -/
structure CoreCertificate (C : Finset E) : Prop where
  degree_floor : ∀ x, G.degree C x = 0 ∨ 2 ≤ G.degree C x
  excess : (C.card : ℤ) - (Finset.univ.filter (fun x => G.degree C x ≠ 0)).card =
    (Fintype.card E : ℤ) - Fintype.card V
  deleted_twice : ∀ f ∉ C, 2 ≤ W.multiplicity f
  proper_has_leaf : C ≠ Finset.univ → ∃ x, G.degree Finset.univ x = 1

variable {C : Finset E}

omit [Fintype V] in
private theorem core_degree_as_sum (x : V) :
    G.degree C x = ∑ f ∈ G.incident Finset.univ x, if f ∈ C then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter]
  have he : (G.incident Finset.univ x).filter (· ∈ C) = G.incident C x := by
    ext f
    simp [Quotient.incident, and_comm]
  simp [he, Quotient.degree]

omit [Fintype V] in
private theorem twice_q (x : V) :
    2 * W.q x = ∑ f ∈ G.incident Finset.univ x, (2 - W.multiplicity f) := by
  rw [Finset.sum_sub_distrib, ← W.departure_balance]
  simp [ClosedWord.q, Quotient.degree, mul_sub, mul_comm]

private theorem incidence_le (K : CoreCertificate W C) (f : E) :
    2 - W.multiplicity f ≤ if f ∈ C then (1 : ℤ) else 0 := by
  split
  · have := W.multiplicity_pos f
    omega
  · have := K.deleted_twice f ‹_›
    omega

/-- The local estimate, with strictness at either endpoint of a repeated
core edge. Off the core it gives `q ≤ 0`. -/
theorem core_local (K : CoreCertificate W C) (x : V) :
    2 * W.q x ≤ G.degree C x ∧
      (∀ f ∈ G.incident C x, 2 ≤ W.multiplicity f → 2 * W.q x < G.degree C x) := by
  rw [twice_q, core_degree_as_sum]
  refine ⟨Finset.sum_le_sum (fun f _ => incidence_le W K f), ?_⟩
  intro f hf hm
  obtain ⟨hc, hx⟩ := Finset.mem_filter.mp hf
  apply Finset.sum_lt_sum (fun g _ => incidence_le W K g)
  refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
  simp [hc]
  omega

private def coreBudget (G : Quotient V E) (C : Finset E) (x : V) : ℤ :=
  G.degree C x - if G.degree C x = 0 then 0 else 2

private theorem budget_sum (K : CoreCertificate W C) :
    ∑ x, coreBudget G C x = 2 * ((Fintype.card E : ℤ) - Fintype.card V) := by
  unfold coreBudget
  rw [Finset.sum_sub_distrib, G.degree_sum]
  have h : (∑ x : V, if G.degree C x = 0 then (0 : ℤ) else 2) =
      2 * ((Finset.univ.filter (fun x => G.degree C x ≠ 0)).card : ℤ) := by
    calc
      _ = ∑ x ∈ Finset.univ.filter (fun x => G.degree C x ≠ 0), (2 : ℤ) := by
        rw [Finset.sum_filter]
        simp [ite_not]
      _ = _ := by simp [mul_comm]
  rw [h]
  linarith [K.excess]

private theorem residual_le (K : CoreCertificate W C) (x : V) :
    2 * max (W.q x - 1) 0 ≤ coreBudget G C x := by
  have h := (core_local W K x).1
  rcases K.degree_floor x with hc | hc
  · simp [coreBudget, hc, max_eq_right (by omega : W.q x - 1 ≤ 0)]
  · have hn : G.degree C x ≠ 0 := by omega
    simp only [coreBudget, if_neg hn]
    by_cases hq : W.q x - 1 ≤ 0
    · rw [max_eq_right hq]
      omega
    · rw [max_eq_left (by omega)]
      omega

theorem core_excess_bound (K : CoreCertificate W C) :
    W.u ≤ (Fintype.card E : ℤ) - Fintype.card V := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => residual_le W K x)
  rw [← Finset.mul_sum, budget_sum W K] at h
  change 2 * W.u ≤ _ at h
  omega

/-- At equality every vertex attains its share of the doubled core budget. -/
private theorem residual_eq (K : CoreCertificate W C)
    (hu : W.u = (Fintype.card E : ℤ) - Fintype.card V) (x : V) :
    2 * max (W.q x - 1) 0 = coreBudget G C x := by
  apply le_antisymm (residual_le W K x)
  by_contra! hn
  have h := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (fun y _ => residual_le W K y) ⟨x, Finset.mem_univ x, hn⟩
  rw [← Finset.mul_sum, budget_sum W K] at h
  change 2 * W.u < _ at h
  omega

/-- A repeated cyclic pattern at equality has an old vertex whose exponent
`d - a` is nonpositive. The old vertex is a quotient leaf if the core is proper,
and can be taken to be the old endpoint of any repeated edge otherwise. -/
theorem old_saving_at_equality (K : CoreCertificate W C)
    (hu : W.u = (Fintype.card E : ℤ) - Fintype.card V)
    {f : E} (hm : 2 ≤ W.multiplicity f) : ∃ x, G.old x = true ∧ W.q x ≤ 0 := by
  by_cases hC : C = Finset.univ
  · let x := G.left f
    have hf : f ∈ G.incident C x := by
      rw [hC]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hp : 0 < G.degree C x := by
      unfold Quotient.degree
      exact_mod_cast Finset.card_pos.mpr ⟨f, hf⟩
    have hb := residual_eq W K hu x
    simp only [coreBudget, if_neg (ne_of_gt hp)] at hb
    have hs := (core_local W K x).2 f hf hm
    refine ⟨x, G.left_old f, ?_⟩
    by_contra! hq
    rw [max_eq_left (by omega)] at hb
    omega
  · obtain ⟨x, hx⟩ := K.proper_has_leaf hC
    have hm' : G.degree C x ≤ G.degree Finset.univ x := by
      unfold Quotient.degree
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter (G.incides x) (Finset.subset_univ C))
    have hc : G.degree C x = 0 := by
      rcases K.degree_floor x with hc | hc <;> omega
    refine ⟨x, W.leaf_old hx, ?_⟩
    have := (core_local W K x).1
    omega

#print axioms ClosedWord.leaf_old
#print axioms ClosedWord.departure_balance
#print axioms Quotient.degree_sum
#print axioms core_local
#print axioms core_excess_bound
#print axioms old_saving_at_equality

end HelfgottNonbacktrackingCore
