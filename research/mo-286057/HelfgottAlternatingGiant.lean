import Mathlib.Analysis.Real.Sqrt

import Mathlib.Logic.Equiv.Fin.Rotate

import HelfgottExplorationTree
import HelfgottResidualIntersection
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Option

/-! Successful exploration leaves in the two-image argument. -/

namespace HelfgottAlternatingGiant

open scoped Classical BigOperators
open HelfgottAlternatingWalk HelfgottExplorationTree

variable {V : Type*} [Fintype V]

/-- A transcript records exposed labels on both sides and their matching. -/
structure Transcript (V : Type*) where
  left : Finset V
  right : Finset V
  matching : left ≃ right

structure Leaf (V : Type*) where
  tr : Transcript V
  target : Sum V V

def Leaf.flip (a : Leaf V) : Leaf V :=
  ⟨⟨a.tr.right, a.tr.left, a.tr.matching.symm⟩, a.target.swap⟩

omit [Fintype V] in
@[simp] theorem Leaf.flip_flip (a : Leaf V) : a.flip.flip = a := by
  rcases a with ⟨⟨L, R, e⟩, x | x⟩ <;> rfl

private theorem reverse_mem {L R : Finset V} (e : L ≃ R) (p : Equiv.Perm V) :
    p.symm ∈ completions e.symm ↔ p ∈ completions e := by
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a
    have he := congrArg Subtype.val (e.symm_apply_apply a)
    exact ((p.symm_apply_eq).mp ((h (e a)).trans he)).symm
  · intro h b
    have he := congrArg Subtype.val (e.apply_symm_apply b)
    exact (p.symm_apply_eq).mpr ((h (e.symm b)).trans he).symm

/-- Execute the walk on an actual completion. The result uses the input
orientation, regardless of how many times the queries changed sides. -/
noncomputable def trace (G H : Finset V) (s t : Equiv.Perm V) :
    (k : ℕ) → {L R : Finset V} → (e : L ≃ R) → (x : V) →
    (p : Equiv.Perm V) → p ∈ completions e → Option (Leaf V)
  | 0, L, R, e, x, _, _ =>
      if x ∈ G then some ⟨⟨L, R, e⟩, .inl x⟩ else none
  | k + 1, L, R, e, x, p, hp =>
      if x ∈ G then some ⟨⟨L, R, e⟩, .inl x⟩
      else if x ∈ L then none
      else
        let a := reveal hp x
        if p x ∈ H then some ⟨⟨_, _, a⟩, .inr (p x)⟩
        else if t (p x) ∈ insert (p x) R then none
        else (trace H G t s k a.symm (t (p x)) p.symm
          ((reverse_mem a p).mpr ((mem_reveal hp x p).mpr ⟨hp, rfl⟩))).map Leaf.flip

theorem trace_success (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V)
    (p : Equiv.Perm V) (hp : p ∈ completions e) :
    (trace G H s t k e x p hp).isSome ↔ Hits G H s t k L R x p := by
  induction k generalizing L R G H s t x p with
  | zero => by_cases h : x ∈ G <;> simp [trace, Hits, h]
  | succ k ih =>
    by_cases hg : x ∈ G
    · simp [trace, Hits, hg]
    by_cases hl : x ∈ L
    · simp [trace, Hits, hg, hl]
    by_cases hy : p x ∈ H
    · simp [trace, Hits, hg, hl, hy]
    by_cases ht : t (p x) ∈ insert (p x) R
    · simp [trace, Hits, hg, hl, hy, ht]
    · simpa [trace, Hits, hg, hl, hy, ht, Option.isSome_map] using
        ih H G t s (reveal hp x).symm (t (p x)) p.symm
          ((reverse_mem _ _).mpr ((mem_reveal hp x p).mpr ⟨hp, rfl⟩))

omit [Fintype V] in
private theorem transcript_eq {L R₁ R₂ : Finset V} (e₁ : L ≃ R₁) (e₂ : L ≃ R₂)
    (h : R₁ = R₂) (ha : ∀ a : L, (e₁ a : V) = e₂ a) :
    (⟨L, R₁, e₁⟩ : Transcript V) = ⟨L, R₂, e₂⟩ := by
  subst R₂
  have : e₁ = e₂ := Equiv.ext fun a => Subtype.ext (ha a)
  subst e₂
  rfl

private theorem reveal_eq {L R : Finset V} {e : L ≃ R} {p q : Equiv.Perm V}
    (hp : p ∈ completions e) (hq : q ∈ completions e) (x : V) (h : q x = p x) :
    (⟨_, _, reveal hq x⟩ : Transcript V) = ⟨_, _, reveal hp x⟩ := by
  apply transcript_eq _ _ (congrArg (fun y => insert y R) h)
  intro a
  change q a = p a
  rcases Finset.mem_insert.mp a.property with ha | ha
  · simpa only [ha] using h
  · exact ((Finset.mem_filter.mp hq).2 ⟨a, ha⟩).trans
      (((Finset.mem_filter.mp hp).2 ⟨a, ha⟩).symm)

/-- A returned leaf refines the starting transcript, and exposes at most
one new pair per available query. -/
theorem trace_refines (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V)
    (p : Equiv.Perm V) (hp : p ∈ completions e) (a : Leaf V)
    (ha : trace G H s t k e x p hp = some a) :
    completions a.tr.matching ⊆ completions e ∧
      a.tr.left.card ≤ L.card + k := by
  induction k generalizing L R G H s t x p a with
  | zero =>
    by_cases hg : x ∈ G <;> simp [trace, hg] at ha
    subst a
    simp
  | succ k ih =>
    by_cases hg : x ∈ G
    · simp [trace, hg] at ha
      subst a
      exact ⟨le_rfl, by dsimp; omega⟩
    by_cases hl : x ∈ L
    · simp [trace, hg, hl] at ha
    by_cases hy : p x ∈ H
    · simp [trace, hg, hl, hy] at ha
      subst a
      exact ⟨fun q hq => ((mem_reveal hp x q).mp hq).1, by
        dsimp
        rw [Finset.card_insert_of_notMem hl]
        omega⟩
    by_cases ht : t (p x) ∈ insert (p x) R
    · simp [trace, hg, hl, hy, ht] at ha
    simp only [trace, if_neg hg, if_neg hl, if_neg hy, if_neg ht, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, hba⟩ := ha
    subst a
    obtain ⟨hsub, hcard⟩ := ih H G t s (reveal hp x).symm (t (p x)) p.symm _ b hb
    refine ⟨?_, ?_⟩
    · intro q hq
      have hrev : q.symm ∈ completions b.tr.matching :=
        (reverse_mem b.tr.matching.symm q).mpr hq
      exact ((mem_reveal hp x q).mp ((reverse_mem _ q).mp (hsub hrev))).1
    · change b.tr.right.card ≤ _
      have h₁ : b.tr.right.card = b.tr.left.card := by
        simpa using Fintype.card_congr b.tr.matching.symm
      have h₂ : (insert (p x) R).card = (insert x L).card := by
        simpa only [Fintype.card_coe] using Fintype.card_congr (reveal hp x).symm
      rw [Finset.card_insert_of_notMem hl] at h₂
      omega

/-- The permutation that produced a leaf satisfies its equations. -/
theorem mem_trace (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V)
    (p : Equiv.Perm V) (hp : p ∈ completions e) (a : Leaf V)
    (ha : trace G H s t k e x p hp = some a) :
    p ∈ completions a.tr.matching := by
  induction k generalizing L R G H s t x p a with
  | zero =>
    by_cases hg : x ∈ G <;> simp [trace, hg] at ha
    subst a
    exact hp
  | succ k ih =>
    by_cases hg : x ∈ G
    · simp [trace, hg] at ha
      subst a
      exact hp
    by_cases hl : x ∈ L
    · simp [trace, hg, hl] at ha
    have he := (mem_reveal hp x p).mpr ⟨hp, rfl⟩
    by_cases hy : p x ∈ H
    · simp [trace, hg, hl, hy] at ha
      subst a
      exact he
    by_cases ht : t (p x) ∈ insert (p x) R
    · simp [trace, hg, hl, hy, ht] at ha
    simp only [trace, if_neg hg, if_neg hl, if_neg hy, if_neg ht, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, hba⟩ := ha
    subst a
    exact (reverse_mem b.tr.matching.symm p).mp
      (ih H G t s (reveal hp x).symm (t (p x)) p.symm _ b hb)

private theorem trace_transport (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) (a b : Transcript V) (h : a = b) (x y : V) (hxy : x = y)
    (p : Equiv.Perm V) (hp : p ∈ completions a.matching)
    (hq : p ∈ completions b.matching) :
    trace G H s t k a.matching x p hp = trace G H s t k b.matching y p hq := by
  subst b
  subst y
  rfl

/-- Every completion of the returned equations makes the same query
and stopping decisions and returns the identical leaf. -/
theorem trace_stable (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V)
    (p : Equiv.Perm V) (hp : p ∈ completions e) (a : Leaf V)
    (ha : trace G H s t k e x p hp = some a)
    (q : Equiv.Perm V) (hq : q ∈ completions a.tr.matching)
    (he : q ∈ completions e := (trace_refines G H s t k e x p hp a ha).1 hq) :
    trace G H s t k e x q he = some a := by
  induction k generalizing L R G H s t x p q a with
  | zero => simpa only [trace] using ha
  | succ k ih =>
    by_cases hg : x ∈ G
    · simpa only [trace, if_pos hg] using ha
    by_cases hl : x ∈ L
    · simp [trace, hg, hl] at ha
    by_cases hy : p x ∈ H
    · simp [trace, hg, hl, hy] at ha
      subst a
      have heq := ((mem_reveal hp x q).mp hq).2
      have htr := reveal_eq hp he x heq
      have hleaf : (⟨⟨_, _, reveal he x⟩, .inr (q x)⟩ : Leaf V) =
          ⟨⟨_, _, reveal hp x⟩, .inr (p x)⟩ := by rw [htr, heq]
      have hyq : q x ∈ H := by simpa only [heq] using hy
      simpa only [trace, if_neg hg, if_neg hl, if_pos hyq] using congrArg some hleaf
    by_cases ht : t (p x) ∈ insert (p x) R
    · simp [trace, hg, hl, hy, ht] at ha
    simp only [trace, if_neg hg, if_neg hl, if_neg hy, if_neg ht, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, hba⟩ := ha
    subst a
    have hq' : q.symm ∈ completions b.tr.matching :=
      (reverse_mem b.tr.matching.symm q).mpr hq
    have he' := (trace_refines H G t s k (reveal hp x).symm
      (t (p x)) p.symm _ b hb).1 hq'
    have heq := ((mem_reveal hp x q).mp ((reverse_mem _ q).mp he')).2
    have heqH : q x ∉ H := by simpa only [heq] using hy
    have heqR : t (q x) ∉ insert (q x) R := by simpa only [heq] using ht
    have htr := congrArg (fun a : Transcript V => (⟨a.right, a.left, a.matching.symm⟩ :
      Transcript V)) (reveal_eq hp he x heq)
    have hc := trace_transport H G t s k _ _ htr _ _ (congrArg t heq) q.symm ((reverse_mem _ q).mpr ((mem_reveal he x q).mpr ⟨he, rfl⟩)) he'
    have hr := ih H G t s (reveal hp x).symm (t (p x)) p.symm _ b hb q.symm hq' he'
    simp only [trace, if_neg hg, if_neg hl, if_neg heqH, if_neg heqR, hc, hr, Option.map_some]

/-- A successful target is good and belongs to the starting vertex's
component in any relation that contains the two successor maps. -/
theorem trace_reaches (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V)
    (p : Equiv.Perm V) (hp : p ∈ completions e) (a : Leaf V)
    (ha : trace G H s t k e x p hp = some a)
    {W : Type*} (r : W → W → Prop) (hrefl : ∀ z, r z z) (htrans : ∀ ⦃u v w⦄, r u v → r v w → r u w)
    (f g : V → W) (hmatch : ∀ y, f y = g (p y))
    (hs : ∀ y, r (f y) (f (s y))) (ht : ∀ y, r (g y) (g (t y))) :
    match a.target with
    | .inl y => y ∈ G ∧ r (f x) (f y)
    | .inr y => y ∈ H ∧ r (f x) (g y) := by
  induction k generalizing L R G H s t x p a f g with
  | zero =>
    by_cases hg : x ∈ G <;> simp [trace, hg] at ha
    subst a
    exact ⟨hg, hrefl _⟩
  | succ k ih =>
    by_cases hg : x ∈ G
    · simp [trace, hg] at ha
      subst a
      exact ⟨hg, hrefl _⟩
    by_cases hl : x ∈ L
    · simp [trace, hg, hl] at ha
    by_cases hy : p x ∈ H
    · simp [trace, hg, hl, hy] at ha
      subst a
      exact ⟨hy, hmatch x ▸ hrefl _⟩
    by_cases hz : t (p x) ∈ insert (p x) R
    · simp [trace, hg, hl, hy, hz] at ha
    simp only [trace, if_neg hg, if_neg hl, if_neg hy, if_neg hz, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, hba⟩ := ha
    subst a
    have hm : ∀ y, g y = f (p.symm y) := fun y => by rw [hmatch, p.apply_symm_apply]
    have hrec := ih H G t s (reveal hp x).symm (t (p x)) p.symm _ b hb g f hm ht hs
    have hstep : r (f x) (g (t (p x))) := by rw [hmatch x]; exact ht _
    cases htarget : b.target with
    | inl y =>
      simp only [htarget] at hrec
      simp only [Leaf.flip, htarget, Sum.swap]
      exact ⟨hrec.1, htrans hstep hrec.2⟩
    | inr y =>
      simp only [htarget] at hrec
      simp only [Leaf.flip, htarget, Sum.swap]
      exact ⟨hrec.1, htrans hstep hrec.2⟩

/-- Successful leaves that actually occur, including leaves with different widths. -/
noncomputable def successLeaves (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V) : Finset (Leaf V) :=
  (completions e).attach.biUnion (fun p => (trace G H s t k e x p p.property).toFinset)

theorem mem_successLeaves (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V) (a : Leaf V) :
    a ∈ successLeaves G H s t k e x ↔
      ∃ (p : Equiv.Perm V) (hp : p ∈ completions e), trace G H s t k e x p hp = some a := by
  simp only [successLeaves, Finset.mem_biUnion, Finset.mem_attach, true_and, Option.mem_toFinset, Option.mem_def]
  exact ⟨fun ⟨p, h⟩ => ⟨p, p.property, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

/-- The successful event partitions into the cylinders of the observed leaves. -/
theorem success_cylinder_partition (G H : Finset V) (s t : Equiv.Perm V)
    (k : ℕ) {L R : Finset V} (e : L ≃ R) (x : V) (p : Equiv.Perm V) :
    p ∈ completions e ∧ Hits G H s t k L R x p ↔
      ∃! a, a ∈ successLeaves G H s t k e x ∧ p ∈ completions a.tr.matching := by
  have stable (a : Leaf V) (ha : a ∈ successLeaves G H s t k e x)
      (hq : p ∈ completions a.tr.matching) :
      ∃ hp : p ∈ completions e, trace G H s t k e x p hp = some a := by
    obtain ⟨q, hq', hqa⟩ := (mem_successLeaves G H s t k e x a).mp ha
    exact ⟨_, trace_stable G H s t k e x q hq' a hqa p hq⟩
  constructor
  · rintro ⟨hp, hh⟩
    have ht := (trace_success G H s t k e x p hp).mpr hh
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ht
    refine ⟨a, ⟨(mem_successLeaves G H s t k e x a).mpr ⟨p, hp, ha⟩,
      mem_trace G H s t k e x p hp a ha⟩, ?_⟩
    rintro b ⟨hb, hbp⟩
    obtain ⟨_, h⟩ := stable b hb hbp
    exact Option.some.inj (h.symm.trans ha)
  · rintro ⟨a, ⟨ha, hpa⟩, _⟩
    obtain ⟨hp, h⟩ := stable a ha hpa
    exact ⟨hp, (trace_success G H s t k e x p hp).mp (by simp [h])⟩

/-- The union in red coordinates: red is fixed and blue is relabeled by `p`. -/
def overlay (red blue : SimpleGraph V) (p : Equiv.Perm V) : SimpleGraph V :=
  red ⊔ blue.map p.toEmbedding

/-- Returning to ambient labels sends the red-coordinate overlay to the
union of the two independently relabeled graphs. -/
def overlayIso (red blue : SimpleGraph V) (r b : Equiv.Perm V) :
    overlay red blue (b⁻¹ * r).symm ≃g
      (red.map r.toEmbedding ⊔ blue.map b.toEmbedding) where
  __ := r
  map_rel_iff' := by
    intro u v
    let q : Equiv.Perm V := b⁻¹ * r
    have hq (z : V) : b (q z) = r z := by
      change b (b.symm (r z)) = r z
      exact b.apply_symm_apply _
    have redAdj : (red.map r.toEmbedding).Adj (r u) (r v) ↔ red.Adj u v :=
      SimpleGraph.map_adj_apply (f := r.toEmbedding)
    have blueAdj : (blue.map b.toEmbedding).Adj (r u) (r v) ↔
        (blue.map q.symm.toEmbedding).Adj u v := by
      have h₁ : (blue.map b.toEmbedding).Adj (b (q u)) (b (q v)) ↔ blue.Adj (q u) (q v) :=
        SimpleGraph.map_adj_apply (f := b.toEmbedding)
      have h₂ : (blue.map q.symm.toEmbedding).Adj (q.symm (q u)) (q.symm (q v)) ↔
          blue.Adj (q u) (q v) := SimpleGraph.map_adj_apply (f := q.symm.toEmbedding)
      rw [hq, hq] at h₁
      rw [q.symm_apply_apply, q.symm_apply_apply] at h₂
      exact h₁.trans h₂.symm
    exact or_congr redAdj blueAdj

/-- A residual match from the reached block to the opposite anchor connects
the start to the red anchor. The pin connects the two anchors. -/
theorem overlay_reaches_anchor (red blue : SimpleGraph V)
    (redGood blueGood : Finset V) (redNext blueNext : Equiv.Perm V)
    (hr : ∀ y, red.Reachable y (redNext y)) (hb : ∀ y, blue.Reachable y (blueNext y))
    (h : ℕ) (redPin bluePin x : V) (p : Equiv.Perm V)
    (hp : p.symm ∈ completions (pin redPin bluePin)) (a : Leaf V)
    (ha : trace redGood blueGood redNext blueNext h (pin redPin bluePin) x p.symm hp = some a)
    (hjoin : match a.target with
      | .inl y => ∃ u, red.Reachable y u ∧ blue.Reachable (p.symm u) bluePin
      | .inr y => ∃ u, blue.Reachable y u ∧ red.Reachable (p u) redPin) :
    (overlay red blue p).Reachable x redPin := by
  have redReach {u v : V} (h : red.Reachable u v) : (overlay red blue p).Reachable u v :=
    h.mono le_sup_left
  have blueReach {u v : V} (h : blue.Reachable u v) :
      (overlay red blue p).Reachable (p u) (p v) :=
    (h.map (SimpleGraph.Embedding.map p.toEmbedding blue).toHom).mono le_sup_right
  have hd := trace_reaches redGood blueGood redNext blueNext h (pin redPin bluePin)
    x p.symm hp a ha (overlay red blue p).Reachable (fun _ => SimpleGraph.Reachable.rfl)
    (fun {_ _ _} h₁ h₂ => h₁.trans h₂) id p (by simp) (fun y => redReach (hr y))
    (fun y => blueReach (hb y))
  have hpin : p bluePin = redPin :=
    by rw [← (mem_pin p.symm redPin bluePin).mp hp, p.apply_symm_apply]
  cases ht : a.target with
  | inl y =>
    rw [ht] at hjoin hd
    obtain ⟨u, hyu, hub⟩ := hjoin
    have hh := blueReach hub
    rw [hpin, p.apply_symm_apply] at hh
    exact hd.2.trans ((redReach hyu).trans hh)
  | inr y =>
    rw [ht] at hjoin hd
    obtain ⟨u, hyu, hur⟩ := hjoin
    exact hd.2.trans ((blueReach hyu).trans (redReach hur))

section Marked

open MatchingConfigurationLaw (Marked)

private noncomputable def Transcript.enumerate (a : Transcript V) : Fin a.left.card ≃ a.left :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe a.left)).symm

/-- Enumerate the equations of a transcript in the tuple-marginal format. -/
noncomputable def Transcript.source (a : Transcript V) : Marked V a.left.card :=
  ⟨a.enumerate.toEmbedding.trans (Function.Embedding.subtype _)⟩

noncomputable def Transcript.target (a : Transcript V) : Marked V a.left.card :=
  ⟨(a.enumerate.trans a.matching).toEmbedding.trans (Function.Embedding.subtype _)⟩

theorem Transcript.mem_cylinder (a : Transcript V) (p : Equiv.Perm V) :
    p ∈ completions a.matching ↔ p • a.source = a.target := by
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    change Marked.mk (a.source.embedding.trans p.toEmbedding) = Marked.mk a.target.embedding
    congr 1
    exact Function.Embedding.ext fun i => hp (a.enumerate i)
  · intro hp x
    have h := congrArg (fun z : Marked V a.left.card => z.embedding (a.enumerate.symm x)) hp
    change p (a.enumerate (a.enumerate.symm x)) = a.matching (a.enumerate (a.enumerate.symm x)) at h
    simpa only [Equiv.apply_symm_apply] using h

omit [Fintype V] in
theorem Transcript.range_source (a : Transcript V) :
    Set.range a.source.embedding = (a.left : Set V) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (a.enumerate i).property
  · intro hx
    exact ⟨a.enumerate.symm ⟨x, hx⟩, congrArg Subtype.val (a.enumerate.apply_symm_apply ⟨x, hx⟩)⟩

omit [Fintype V] in
theorem Transcript.range_target (a : Transcript V) :
    Set.range a.target.embedding = (a.right : Set V) := by
  ext x
  let e := a.enumerate.trans a.matching
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

end Marked

section PinMass

open MatchingApproximateCopies (RelativeUpTo)
open HelfgottResidualIntersection (transcriptMass hitMass residual_intersection)

noncomputable def component (G : SimpleGraph V) (u : V) : Finset V :=
  Finset.univ.filter (G.Reachable u)

/-- The available red and blue stubs whose matching joins this leaf to the anchor. -/
noncomputable def residualBlocks (red blue : SimpleGraph V) (redPin bluePin : V)
    (a : Leaf V) : Finset V × Finset V :=
  match a.target with
  | .inl y => (component red y \ a.tr.left, component blue bluePin \ a.tr.right)
  | .inr y => (component red redPin \ a.tr.left, component blue y \ a.tr.right)

/-- Sum the residual second-moment lower bounds over the disjoint leaves.
This is a bound for the anchor connection event on actual permutations,
with the pin included in the event. -/
theorem pinned_connection_mass (red blue : SimpleGraph V)
    (redGood blueGood : Finset V) (redNext blueNext : Equiv.Perm V)
    (hr : ∀ y, red.Reachable y (redNext y)) (hb : ∀ y, blue.Reachable y (blueNext y))
    (h : ℕ) (room : h + 3 ≤ Fintype.card V) (redPin bluePin x : V)
    (w : Equiv.Perm V → ℚ) (hw₀ : ∀ q, 0 ≤ w q) (δ : ℚ) (hδ : δ < 1)
    (hw : RelativeUpTo (h + 3) δ w) :
    let e := pin redPin bluePin
    let leaves := successLeaves redGood blueGood redNext blueNext h e x
    (∑ a ∈ leaves,
      let C := residualBlocks red blue redPin bluePin a
      let l := a.tr.left.card
      let lam := (C.1.card : ℚ) * C.2.card / ((Fintype.card V - l : ℕ) : ℚ)
      transcriptMass V l * ((1 - δ)^2 / (1 + δ)) * (lam / (1 + lam))) ≤
    ∑ q, if q redPin = bluePin ∧ (overlay red blue q.symm).Reachable x redPin
      then w q else 0 := by
  let e := pin redPin bluePin
  let leaves := successLeaves redGood blueGood redNext blueNext h e x
  let C := residualBlocks red blue redPin bluePin
  let good (a : Leaf V) (q : Equiv.Perm V) :=
    q ∈ completions a.tr.matching ∧ ∃ u ∈ (C a).1, q u ∈ (C a).2
  change _ ≤ _
  calc
    _ ≤ ∑ a ∈ leaves, hitMass a.tr.source a.tr.target (C a).1 (C a).2 w := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨p, hp, hpa⟩ := (mem_successLeaves redGood blueGood redNext blueNext h e x a).mp ha
      have hl := (trace_refines redGood blueGood redNext blueNext h e x p hp a hpa).2
      change a.tr.left.card ≤ ({redPin} : Finset V).card + h at hl
      rw [Finset.card_singleton] at hl
      apply residual_intersection _ _ _ _ (fun k hk => hw k (by omega)) hw₀ hδ (by omega)
      · rw [a.tr.range_source]
        intro u hu
        cases ht : a.target with
        | inl y => exact (Finset.mem_sdiff.mp (show u ∈ component red y \ a.tr.left by
            simpa [C, residualBlocks, ht] using hu)).2
        | inr y => exact (Finset.mem_sdiff.mp (show u ∈ component red redPin \ a.tr.left by
            simpa [C, residualBlocks, ht] using hu)).2
      · rw [a.tr.range_target]
        intro u hu
        cases ht : a.target with
        | inl y => exact (Finset.mem_sdiff.mp (show u ∈ component blue bluePin \ a.tr.right by
            simpa [C, residualBlocks, ht] using hu)).2
        | inr y => exact (Finset.mem_sdiff.mp (show u ∈ component blue y \ a.tr.right by
            simpa [C, residualBlocks, ht] using hu)).2
    _ = ∑ q, ∑ a ∈ leaves, if good a q then w q else 0 := by
      simp only [hitMass, ← Transcript.mem_cylinder, good]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hex : ∃ a ∈ leaves, good a q
      · obtain ⟨a, ha, hq⟩ := hex
        obtain ⟨p, hp, hpa⟩ := (mem_successLeaves redGood blueGood redNext blueNext h e x a).mp ha
        have hqe := (trace_refines redGood blueGood redNext blueNext h e x p hp a hpa).1 hq.1
        have hqa := trace_stable redGood blueGood redNext blueNext h e x p hp a hpa q hq.1 hqe
        have hconn := overlay_reaches_anchor red blue redGood blueGood redNext blueNext
          hr hb h redPin bluePin x q.symm (by simpa using hqe) a (by simpa using hqa)
        have hj : (overlay red blue q.symm).Reachable x redPin := by
          apply hconn
          obtain ⟨u, hu, hqu⟩ := hq.2
          cases ht : a.target with
          | inl y =>
            have h₁ : red.Reachable y u := by simpa [C, residualBlocks, ht, component] using
              (Finset.mem_sdiff.mp (show u ∈ component red y \ a.tr.left by simpa [C, residualBlocks, ht] using hu)).1
            have h₂ : blue.Reachable bluePin (q u) := by simpa [component] using
              (Finset.mem_sdiff.mp (show q u ∈ component blue bluePin \ a.tr.right by simpa [C, residualBlocks, ht] using hqu)).1
            simpa only [ht, Equiv.symm_symm] using (show ∃ u, red.Reachable y u ∧
              blue.Reachable (q u) bluePin from ⟨u, h₁, h₂.symm⟩)
          | inr y =>
            have h₁ : red.Reachable redPin u := by simpa [component] using
              (Finset.mem_sdiff.mp (show u ∈ component red redPin \ a.tr.left by simpa [C, residualBlocks, ht] using hu)).1
            have h₂ : blue.Reachable y (q u) := by simpa [component] using
              (Finset.mem_sdiff.mp (show q u ∈ component blue y \ a.tr.right by simpa [C, residualBlocks, ht] using hqu)).1
            exact ⟨q u, h₂, by simpa only [Equiv.symm_apply_apply] using h₁.symm⟩
        rw [if_pos ⟨(mem_pin q redPin bluePin).mp hqe, hj⟩]
        rw [Finset.sum_eq_single a]
        · rw [if_pos hq]
        · intro b hb' hba
          apply if_neg
          intro hqb
          obtain ⟨r, hr', hrb⟩ := (mem_successLeaves redGood blueGood redNext blueNext h e x b).mp hb'
          exact hba (Option.some.inj ((trace_stable redGood blueGood redNext blueNext h e x r hr' b hrb q hqb.1).symm.trans hqa))
        · intro hna
          exact (hna ha).elim
      · have hz : ∑ a ∈ leaves, (if good a q then w q else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => if_neg (fun hga => hex ⟨a, ha, hga⟩)
        rw [hz]
        exact ite_nonneg (hw₀ q) le_rfl

end PinMass


section UniformLeaves

open MatchingApproximateCopies (tupleMass)
open MatchingExactEmbeddings (uniformWeight)
open HelfgottResidualIntersection (transcriptMass uniform_transcriptMass)

/-- The leaf masses add up to the successful fraction of the starting cylinder. -/
theorem uniform_leaf_mass (G H : Finset V) (s t : Equiv.Perm V) (k : ℕ)
    {L R : Finset V} (e : L ≃ R) (x : V) :
    (∑ a ∈ successLeaves G H s t k e x, transcriptMass V a.tr.left.card) =
      transcriptMass V L.card * chance e (Hits G H s t k L R x) := by
  let A := successLeaves G H s t k e x
  let event (q : Equiv.Perm V) := q ∈ completions e ∧ Hits G H s t k L R x q
  let u := uniformWeight V
  have pinMass : transcriptMass V L.card =
      ((completions e).card : ℚ) / (Fintype.card (Equiv.Perm V) : ℚ) := by
    let tr : Transcript V := ⟨L, R, e⟩
    change transcriptMass V tr.left.card = _
    rw [← uniform_transcriptMass tr.source tr.target]
    unfold tupleMass
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun q : Equiv.Perm V => q • tr.source = tr.target) =
        completions e := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (tr.mem_cylinder q).symm
    rw [hf]
    simp [uniformWeight, div_eq_mul_inv]
  calc
    _ = ∑ a ∈ A, tupleMass u a.tr.source a.tr.target :=
      Finset.sum_congr rfl (fun a _ => (uniform_transcriptMass a.tr.source a.tr.target).symm)
    _ = ∑ q, ∑ a ∈ A, if q ∈ completions a.tr.matching then u q else 0 := by
      simp only [tupleMass, ← Transcript.mem_cylinder]
      exact Finset.sum_comm
    _ = ∑ q, if event q then u q else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : event q
      · obtain ⟨a, ⟨ha, hqa⟩, unique⟩ := (success_cylinder_partition G H s t k e x q).mp hq
        rw [if_pos hq, Finset.sum_eq_single a, if_pos hqa]
        · exact fun b hb hba => if_neg (fun hqb => hba (unique b ⟨hb, hqb⟩))
        · exact fun hna => (hna ha).elim
      · rw [if_neg hq]
        apply Finset.sum_eq_zero
        intro a ha
        by_contra hne
        have hqa : q ∈ completions a.tr.matching := by
          by_contra hna
          exact hne (if_neg hna)
        obtain ⟨p, hp, hpa⟩ := (mem_successLeaves G H s t k e x a).mp ha
        have he := (trace_refines G H s t k e x p hp a hpa).1 hqa
        have hs := trace_stable G H s t k e x p hp a hpa q hqa he
        exact hq ⟨he, (trace_success G H s t k e x q he).mp (by simp [hs])⟩
    _ = _ := by
      rw [pinMass, ← Finset.sum_filter]
      have hf : Finset.univ.filter event = (completions e).filter (Hits G H s t k L R x) := by
        ext q
        simp [event]
      rw [hf]
      simp [u, uniformWeight, chance, div_eq_mul_inv]
      have hn : ((completions e).card : ℚ) ≠ 0 := by
        exact_mod_cast (completions_nonempty e).card_pos.ne'
      field_simp

end UniformLeaves


section IndependentImages

open MatchingApproximateCopies (RelativeUpTo)
open HelfgottResidualIntersection (transcriptMass)
open HelfgottRelativeCylinder

/-- The uniform exploration estimate transfers to independent images. The
parameter `F` is any nonnegative lower bound for the residual intersection
factor over the successful leaves. The event includes the specified pin. -/
theorem independent_pinned_connection
    (red blue : SimpleGraph V) (redGood blueGood : Finset V)
    (redNext blueNext : Equiv.Perm V)
    (hr : ∀ y, red.Reachable y (redNext y)) (hb : ∀ y, blue.Reachable y (blueNext y))
    (redFixed : ∀ y, redNext y ≠ y) (blueFixed : ∀ y, blueNext y ≠ y)
    (redPreserves : ∀ y, redNext y ∈ redGood ↔ y ∈ redGood)
    (bluePreserves : ∀ y, blueNext y ∈ blueGood ↔ y ∈ blueGood)
    (B h : ℕ) (redLarge : B ≤ redGood.card) (blueLarge : B ≤ blueGood.card)
    (room : h + 3 ≤ Fintype.card V) (redPin bluePin x : V)
    (redPinned : redPin ∈ redGood) (bluePinned : bluePin ∈ blueGood)
    (wR wB : Equiv.Perm V → ℚ)
    (hwR₀ : ∀ q, 0 ≤ wR q) (hwB₀ : ∀ q, 0 ≤ wB q)
    (hwR₁ : ∑ q, wR q = 1) (hwB₁ : ∑ q, wB q = 1)
    (εR εB : ℚ) (hδ : εR * εB < 1)
    (hwR : RelativeUpTo (h + 3) εR wR) (hwB : RelativeUpTo (h + 3) εB wB)
    (F : ℚ) (hF : 0 ≤ F)
    (hFactor : ∀ a ∈ successLeaves redGood blueGood redNext blueNext h (pin redPin bluePin) x,
      let C := residualBlocks red blue redPin bluePin a
      let lam := (C.1.card : ℚ) * C.2.card / ((Fintype.card V - a.tr.left.card : ℕ) : ℚ)
      F ≤ ((1 - εR * εB)^2 / (1 + εR * εB)) * (lam / (1 + lam))) :
    let bound := (1 - (1 - ((B - 1 : ℕ) : ℚ) / Fintype.card V)^h -
      (h : ℚ) * (h + 1) / (2 * (Fintype.card V - h : ℕ))) /
      Fintype.card V * F
    (bound ≤ ∑ q, if q redPin = bluePin ∧ (overlay red blue q.symm).Reachable x redPin
      then relativeWeight wR wB q else 0) ∧
    (bound ≤ ∑ r, ∑ b, if r redPin = b bluePin ∧
        (red.map r.toEmbedding ⊔ blue.map b.toEmbedding).Reachable (r x) (r redPin)
      then wR r * wB b else 0) := by
  let e := pin redPin bluePin
  let leaves := successLeaves redGood blueGood redNext blueNext h e x
  let C := residualBlocks red blue redPin bluePin
  let δ := εR * εB
  let w := relativeWeight wR wB
  let event (q : Equiv.Perm V) :=
    q redPin = bluePin ∧ (overlay red blue q.symm).Reachable x redPin
  have hund := pinned_connection_mass red blue redGood blueGood redNext blueNext hr hb h room
    redPin bluePin x w (relativeWeight_nonneg hwR₀ hwB₀) δ hδ
    (relativeUpTo_relativeWeight hwR₁ hwB₁ hwR hwB)
  have hchance := chance_hits_from_red blueGood redGood blueNext redNext blueFixed redFixed
    bluePreserves redPreserves B h blueLarge redLarge (by omega)
    bluePin redPin x bluePinned redPinned
  have hpin : (pin bluePin redPin).symm = e := by
    apply Equiv.ext
    intro u
    apply Subtype.ext
    exact (Finset.mem_singleton.mp ((pin bluePin redPin).symm u).property).trans
      (Finset.mem_singleton.mp (e u).property).symm
  rw [chance_reverse, hpin] at hchance
  have hm := uniform_leaf_mass redGood blueGood redNext blueNext h e x
  rw [show ({redPin} : Finset V).card = 1 from Finset.card_singleton _, transcriptMass,
    Nat.descFactorial_one] at hm
  have htransfer := relativeWeight_expectation wR wB (fun q => if event q then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, event] at htransfer
  dsimp only
  have lower :
      (1 - (1 - ((B - 1 : ℕ) : ℚ) / Fintype.card V)^h -
        (h : ℚ) * (h + 1) / (2 * (Fintype.card V - h : ℕ))) /
        Fintype.card V * F ≤ ∑ q, if event q then w q else 0 := by
    calc
      _ ≤ (∑ a ∈ leaves, transcriptMass V a.tr.left.card) * F := by
          rw [hm, div_eq_mul_inv (1 : ℚ), one_mul, mul_comm ((Fintype.card V : ℚ)⁻¹)]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [div_eq_mul_inv] using
              div_le_div_of_nonneg_right hchance (by positivity : (0 : ℚ) ≤ Fintype.card V)) hF
      _ ≤ ∑ a ∈ leaves,
            let lam := ((C a).1.card : ℚ) * (C a).2.card /
              ((Fintype.card V - a.tr.left.card : ℕ) : ℚ)
            transcriptMass V a.tr.left.card * ((1 - δ)^2 / (1 + δ)) * (lam / (1 + lam)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro a ha
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hFactor a ha) (by unfold transcriptMass; positivity)
      _ ≤ ∑ q, if event q then w q else 0 := hund
  refine ⟨lower, lower.trans (le_of_eq (htransfer.trans ?_))⟩
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  have hm : (b⁻¹ * r) redPin = bluePin ↔ r redPin = b bluePin := by
    change b.symm (r redPin) = bluePin ↔ r redPin = b bluePin
    constructor
    · intro h
      rw [← h, b.apply_symm_apply]
    · intro h
      rw [h, b.symm_apply_apply]
  have hc := SimpleGraph.Iso.reachable_iff (φ := overlayIso red blue r b)
    (u := x) (v := redPin)
  change (red.map r.toEmbedding ⊔ blue.map b.toEmbedding).Reachable (r x) (r redPin) ↔
    (overlay red blue (b⁻¹ * r).symm).Reachable x redPin at hc
  simp only [hm, hc]

end IndependentImages


/-- Starting component sizes give uniform lower bounds for the two residual
block sizes, independent of the transcript length and stopping side. -/
theorem residual_block_sizes (red blue : SimpleGraph V)
    (redGood blueGood : Finset V) (redNext blueNext : Equiv.Perm V)
    (s m h : ℕ) (redPin bluePin x : V)
    (hr : ∀ y ∈ redGood, s ≤ (component red y).card)
    (hb : ∀ y ∈ blueGood, s ≤ (component blue y).card)
    (hrPin : m ≤ (component red redPin).card)
    (hbPin : m ≤ (component blue bluePin).card)
    (a : Leaf V)
    (ha : a ∈ successLeaves redGood blueGood redNext blueNext h (pin redPin bluePin) x) :
    let C := residualBlocks red blue redPin bluePin a
    (s - (h + 1)) * (m - (h + 1)) ≤ C.1.card * C.2.card := by
  obtain ⟨p, hp, hpa⟩ :=
    (mem_successLeaves redGood blueGood redNext blueNext h (pin redPin bluePin) x a).mp ha
  have hl := (trace_refines redGood blueGood redNext blueNext h
    (pin redPin bluePin) x p hp a hpa).2
  rw [show ({redPin} : Finset V).card = 1 from Finset.card_singleton _] at hl
  have he : a.tr.left.card = a.tr.right.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr a.tr.matching
  have htarget := trace_reaches redGood blueGood redNext blueNext h
    (pin redPin bluePin) x p hp a hpa (fun (_ _ : Unit) => True)
    (fun _ => trivial) (fun {_ _ _} _ _ => trivial) (fun _ => ()) (fun _ => ())
    (fun _ => rfl) (fun _ => trivial) (fun _ => trivial)
  have cardDiff (A T : Finset V) (j : ℕ) (hA : j ≤ A.card) (hT : T.card ≤ h + 1) :
      j - (h + 1) ≤ (A \ T).card :=
     (show j - (h + 1) ≤ A.card - T.card by omega).trans (Finset.le_card_sdiff T A)
  cases ht : a.target with
  | inl y =>
    simp only [ht] at htarget
    simp only [residualBlocks, ht]
    exact Nat.mul_le_mul (cardDiff _ _ _ (hr y htarget.1) (by omega))
      (cardDiff _ _ _ hbPin (by omega))
  | inr y =>
    simp only [ht] at htarget
    simp only [residualBlocks, ht]
    rw [Nat.mul_comm (s - (h + 1))]
    exact Nat.mul_le_mul (cardDiff _ _ _ hrPin (by omega))
      (cardDiff _ _ _ (hb y htarget.1) (by omega))


/-- The uniform residual factor from the product of the remaining block sizes. -/
theorem residual_factor_of_sizes {N l s m h u v : ℕ} {δ : ℚ}
    (hroom : l < N) (hδ : 0 ≤ δ)
    (hsizes : (s - (h + 1)) * (m - (h + 1)) ≤ u * v) :
    let K := ((s - (h + 1) : ℕ) : ℚ) * ((m - (h + 1) : ℕ) : ℚ) / N
    let lam := (u : ℚ) * v / ((N - l : ℕ) : ℚ)
    ((1 - δ)^2 / (1 + δ)) * (K / (1 + K)) ≤
    ((1 - δ)^2 / (1 + δ)) * (lam / (1 + lam)) := by
  dsimp
  have hs : ((s - (h + 1) : ℕ) : ℚ) * ((m - (h + 1) : ℕ) : ℚ) ≤ (u : ℚ) * v := by
    exact_mod_cast hsizes
  have hn : (0 : ℚ) < ((N - l : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hroom
  have hn' : ((N - l : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.sub_le N l
  let K := ((s - (h + 1) : ℕ) : ℚ) * ((m - (h + 1) : ℕ) : ℚ) / N
  let lam := (u : ℚ) * v / ((N - l : ℕ) : ℚ)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hl : K ≤ lam :=
    (div_le_div_of_nonneg_right hs (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hn hn')
  have hl₀ := hk.trans hl
  change _ * (K / (1 + K)) ≤ _ * (lam / (1 + lam))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + K) (by positivity : 0 < 1 + lam)).mpr
  nlinarith only [hl]


/-- The final tail inequality for a nonnegative size-biased count. -/
theorem size_biased_tail {Ω : Type*} [Fintype Ω]
    (w X Z : Ω → ℚ) (hw : ∀ q, 0 ≤ w q) (hX : ∀ q, 0 ≤ X q)
    (hZ : ∀ q, Z q ≤ 1) {t a b c : ℚ}
    (ht : 0 ≤ t) (ht' : t < 1) (hc : 0 < c)
    (hXZ : a ≤ ∑ q, w q * X q * Z q)
    (hmean : (∑ q, w q * X q) ≤ b)
    (hsecond : (∑ q, w q * X q ^ 2) ≤ c) :
    (max 0 (a - t * b)) ^ 2 / ((1 - t) ^ 2 * c) ≤
      ∑ q, if t < Z q then w q else 0 := by
  let P := ∑ q, if t < Z q then w q else 0
  let S := ∑ q, if t < Z q then w q * X q else 0
  let T := ∑ q, if t < Z q then w q * X q ^ 2 else 0
  have hP : 0 ≤ P := Finset.sum_nonneg fun q _ => ite_nonneg (hw q) le_rfl
  have hS : 0 ≤ S := Finset.sum_nonneg fun q _ => ite_nonneg (mul_nonneg (hw q) (hX q)) le_rfl
  have hpoint : ∀ q, w q * X q * Z q ≤
      t * (w q * X q) + (1 - t) * (if t < Z q then w q * X q else 0) := by
    intro q
    have hn := mul_nonneg (hw q) (hX q)
    by_cases h : t < Z q
    · rw [if_pos h]
      nlinarith only [mul_le_mul_of_nonneg_left (hZ q) hn]
    · rw [if_neg h]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h) hn]
  have hsum : (∑ q, w q * X q * Z q) ≤ t * (∑ q, w q * X q) + (1 - t) * S := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, S] using
      (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hpoint q)
  have hgap : max 0 (a - t * b) ≤ (1 - t) * S := by
    apply max_le (by positivity)
    have htb := mul_le_mul_of_nonneg_left hmean ht
    linarith only [hXZ, hsum, htb]
  have hT : T ≤ c := by
    apply le_trans _ hsecond
    apply Finset.sum_le_sum
    intro q _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw q) (sq_nonneg _)
  have hcs : S ^ 2 ≤ P * T := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun q _ => ite_nonneg (hw q) le_rfl
    · exact fun q _ => ite_nonneg (mul_nonneg (hw q) (sq_nonneg _)) le_rfl
    · intro q _
      by_cases h : t < Z q
      · simp only [if_pos h]
        rw [mul_pow]
        exact le_of_eq (by ring)
      · simp [h]
  apply (div_le_iff₀ (by positivity : 0 < (1 - t) ^ 2 * c)).mpr
  calc
    _ ≤ ((1 - t) * S)^2 := pow_le_pow_left₀ (le_max_left _ _) hgap 2
    _ = (1 - t)^2 * S^2 := mul_pow _ _ _
    _ ≤ (1 - t)^2 * (P * c) :=
      mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hT hP)) (sq_nonneg _)
    _ = _ := by ring


/-- Anchor moments are the residual moments on the empty transcript. -/
theorem anchor_moments (A B : Finset V) (w : Equiv.Perm V → ℚ) (δ : ℚ)
    (hw : MatchingApproximateCopies.RelativeUpTo 2 δ w) (hδ : 0 ≤ 1 + δ)
    (hN : 2 ≤ Fintype.card V) :
    let X := HelfgottResidualIntersection.hits A B
    let lam := (A.card : ℚ) * B.card / Fintype.card V
    (∑ q, w q * X q) ≤ (1 + δ) * lam ∧
    (∑ q, w q * X q ^ 2) ≤ (1 + δ) * (lam + lam ^ 2) := by
  let t : Transcript V := ⟨∅, ∅, Equiv.refl _⟩
  have hcond (q : Equiv.Perm V) : q • t.source = t.target :=
    (t.mem_cylinder q).mp (by simp [t, completions])
  have hs (u : V) : u ∉ Set.range t.source.embedding := by rw [t.range_source]; simp [t]
  have ht (u : V) : u ∉ Set.range t.target.embedding := by rw [t.range_target]; simp [t]
  obtain ⟨_, h₁, h₂⟩ := HelfgottResidualIntersection.residual_moment_bounds
    t.source t.target A B (l := t.left.card) (by simpa [t] using hw) hδ
    (by simpa [t] using hN) (fun u _ => hs u) (fun u _ => ht u)
  simp only [if_pos (hcond _)] at h₁ h₂
  exact ⟨by simpa [HelfgottResidualIntersection.transcriptMass, t] using h₁,
    by simpa [HelfgottResidualIntersection.transcriptMass, t] using h₂⟩


/-- Sum pins and starting vertices to obtain the mixed anchor moment. -/
theorem pinned_mixed_moment (red blue : SimpleGraph V) (r₀ b₀ : V)
    (w : Equiv.Perm V → ℚ) (D : ℚ)
    (hpin : ∀ r ∈ component red r₀, ∀ b ∈ component blue b₀, ∀ x,
      D / Fintype.card V ≤ ∑ q, if q r = b ∧ (overlay red blue q.symm).Reachable x r
        then w q else 0) :
    let A := component red r₀
    let B := component blue b₀
    let Z (q : Equiv.Perm V) := ((component (overlay red blue q.symm) r₀).card : ℚ) /
      Fintype.card V
    ((A.card : ℚ) * B.card / Fintype.card V) * D ≤
      ∑ q, w q * HelfgottResidualIntersection.hits A B q * Z q := by
  let A := component red r₀
  let B := component blue b₀
  let N := (Fintype.card V : ℚ)
  let G (q : Equiv.Perm V) := overlay red blue q.symm
  let T (q : Equiv.Perm V) := component (G q) r₀
  let f (q : Equiv.Perm V) (r b x : V) :=
    if q r = b ∧ (G q).Reachable x r then w q else 0
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨r₀⟩
  have hsum : (∑ r ∈ A, ∑ b ∈ B, ∑ x : V, D / N) ≤
      ∑ r ∈ A, ∑ b ∈ B, ∑ x : V, ∑ q, f q r b x :=
    Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun b hb =>
      Finset.sum_le_sum fun x _ => hpin r hr b hb x
  have hswap : (∑ r ∈ A, ∑ b ∈ B, ∑ x : V, ∑ q, f q r b x) =
      ∑ q, ∑ r ∈ A, ∑ b ∈ B, ∑ x : V, f q r b x := by
    calc
      _ = ∑ r ∈ A, ∑ b ∈ B, ∑ q, ∑ x : V, f q r b x := by
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
      _ = ∑ r ∈ A, ∑ q, ∑ b ∈ B, ∑ x : V, f q r b x :=
        Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hpoint (q : Equiv.Perm V) : (∑ r ∈ A, ∑ b ∈ B, ∑ x : V, f q r b x) =
      w q * HelfgottResidualIntersection.hits A B q * (T q).card := by
    calc
      _ = ∑ r ∈ A, ∑ b ∈ B, if q r = b then w q * (T q).card else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : red.Reachable r₀ r := by simpa [A, component] using hr
        have hrq : (G q).Reachable r₀ r := hr'.mono le_sup_left
        apply Finset.sum_congr rfl
        intro b _
        by_cases he : q r = b
        · simp only [f, he, true_and, if_true]
          rw [← Finset.sum_filter]
          have htq : Finset.univ.filter (fun x => (G q).Reachable x r) = T q := by
            ext x
            simp only [T, component, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hh => hrq.trans hh.symm, fun hh => hh.symm.trans hrq⟩
          rw [htq]
          simp [mul_comm]
        · simp [f, he]
      _ = _ := by
        classical
        simp only [Finset.sum_ite_eq, HelfgottResidualIntersection.hits]
        rw [← Finset.sum_filter]
        simp; ring
  rw [hswap] at hsum
  simp_rw [hpoint] at hsum
  have hleft : (∑ r ∈ A, ∑ b ∈ B, ∑ x : V, D / N) =
      (A.card : ℚ) * B.card * D := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    change _ * (_ * (N * (D / N))) = _
    rw [show N * (D / N) = D by field_simp]
    ring
  rw [hleft] at hsum
  have hm := div_le_div_of_nonneg_right hsum hN.le
  rw [Finset.sum_div] at hm
  change (A.card : ℚ) * B.card / N * D ≤
    ∑ q, w q * HelfgottResidualIntersection.hits A B q * ((T q).card / N)
  calc
    _ = ((A.card : ℚ) * B.card * D) / N := by ring
    _ ≤ _ := by simpa only [mul_div_assoc] using hm


open MatchingApproximateCopies (RelativeUpTo)
open HelfgottRelativeCylinder

theorem overlay_component_card (red blue : SimpleGraph V) (r b : Equiv.Perm V) (x : V) :
    (component (overlay red blue (b⁻¹ * r).symm) x).card =
      (component (red.map r.toEmbedding ⊔ blue.map b.toEmbedding) (r x)).card := by
  let e := overlayIso red blue r b
  have reach (y : V) : (red.map r.toEmbedding ⊔ blue.map b.toEmbedding).Reachable
      (r x) (r y) ↔ (overlay red blue (b⁻¹ * r).symm).Reachable x y :=
    SimpleGraph.Iso.reachable_iff (φ := e)
  apply Finset.card_bij (fun y _ => r y)
  · intro y hy
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (reach y).mpr hy
  · intro y _ z _ hz
    exact r.injective hz
  · intro z hz
    refine ⟨r.symm z, ?_, r.apply_symm_apply z⟩
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    apply (reach _).mp
    rwa [r.apply_symm_apply]

theorem giant_mass_ambient (red blue : SimpleGraph V) (r₀ : V) (t : ℚ)
    (wR wB : Equiv.Perm V → ℚ) :
    (∑ q, if t < ((component (overlay red blue q.symm) r₀).card : ℚ) / Fintype.card V
      then relativeWeight wR wB q else 0) =
    ∑ r, ∑ b, if t < ((component (red.map r.toEmbedding ⊔ blue.map b.toEmbedding)
      (r r₀)).card : ℚ) / Fintype.card V then wR r * wB b else 0 := by
  simpa only [mul_ite, mul_zero, mul_one, overlay_component_card] using
    relativeWeight_expectation wR wB
      (fun q => if t < ((component (overlay red blue q.symm) r₀).card : ℚ) / Fintype.card V
        then 1 else 0)

/-- A finite giant-component lower bound from independent tuple-marginal laws
and graph component sizes. The event is measured in the actual union of
the two independently relabeled graphs. -/
theorem alternating_giant
    (red blue : SimpleGraph V) (redGood blueGood : Finset V) (redNext blueNext : Equiv.Perm V)
    (hr : ∀ y, red.Reachable y (redNext y)) (hb : ∀ y, blue.Reachable y (blueNext y))
    (redFixed : ∀ y, redNext y ≠ y) (blueFixed : ∀ y, blueNext y ≠ y)
    (redPreserves : ∀ y, redNext y ∈ redGood ↔ y ∈ redGood)
    (bluePreserves : ∀ y, blueNext y ∈ blueGood ↔ y ∈ blueGood)
    (B s m h : ℕ) (redLarge : B ≤ redGood.card) (blueLarge : B ≤ blueGood.card)
    (room : h + 3 ≤ Fintype.card V) (r₀ b₀ : V)
    (redPinned : component red r₀ ⊆ redGood) (bluePinned : component blue b₀ ⊆ blueGood)
    (redSizes : ∀ y ∈ redGood, s ≤ (component red y).card)
    (blueSizes : ∀ y ∈ blueGood, s ≤ (component blue y).card)
    (redAnchorSize : m ≤ (component red r₀).card) (blueAnchorSize : m ≤ (component blue b₀).card)
    (wR wB : Equiv.Perm V → ℚ)
    (hwR₀ : ∀ q, 0 ≤ wR q) (hwB₀ : ∀ q, 0 ≤ wB q)
    (hwR₁ : ∑ q, wR q = 1) (hwB₁ : ∑ q, wB q = 1)
    (εR εB : ℚ) (hδ₀ : 0 ≤ εR * εB) (hδ₁ : εR * εB < 1)
    (hwR : RelativeUpTo (h + 3) εR wR) (hwB : RelativeUpTo (h + 3) εB wB)
    (t : ℚ) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    let N := (Fintype.card V : ℚ)
    let δ := εR * εB
    let lam := ((component red r₀).card : ℚ) * (component blue b₀).card / N
    let H := 1 - (1 - ((B - 1 : ℕ) : ℚ) / N)^h -
      (h : ℚ) * (h + 1) / (2 * (Fintype.card V - h : ℕ))
    let K := ((s - (h + 1) : ℕ) : ℚ) * ((m - (h + 1) : ℕ) : ℚ) / N
    let F := ((1 - δ)^2 / (1 + δ)) * (K / (1 + K))
    (max 0 (lam * (H * F) - t * ((1 + δ) * lam)))^2 /
        ((1 - t)^2 * ((1 + δ) * (lam + lam^2))) ≤
      ∑ r, ∑ b, if t < ((component (red.map r.toEmbedding ⊔ blue.map b.toEmbedding)
        (r r₀)).card : ℚ) / N then wR r * wB b else 0 := by
  intro N δ lam H K F
  rw [← giant_mass_ambient red blue r₀ t wR wB]
  let A := component red r₀
  let C := component blue b₀
  let w := relativeWeight wR wB
  let X := HelfgottResidualIntersection.hits A C
  let Z (q : Equiv.Perm V) := ((component (overlay red blue q.symm) r₀).card : ℚ) / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨r₀⟩
  have hF : 0 ≤ F := by dsimp [F, K]; positivity
  have component_eq (G : SimpleGraph V) {x y : V} (hxy : G.Reachable x y) :
      component G x = component G y := by
    ext z
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hXZ : lam * (H * F) ≤ ∑ q, w q * X q * Z q := by
    apply pinned_mixed_moment red blue r₀ b₀ w (H * F)
    intro r hr' b hb' x
    have hrr : red.Reachable r₀ r := by simpa [component] using hr'
    have hbb : blue.Reachable b₀ b := by simpa [component] using hb'
    have hsR : m ≤ (component red r).card := by rwa [← component_eq red hrr]
    have hsB : m ≤ (component blue b).card := by rwa [← component_eq blue hbb]
    have hp := independent_pinned_connection red blue redGood blueGood redNext blueNext hr hb
      redFixed blueFixed redPreserves bluePreserves B h redLarge blueLarge room r b x
      (redPinned hr') (bluePinned hb') wR wB hwR₀ hwB₀ hwR₁ hwB₁ εR εB hδ₁ hwR hwB F hF
      (by
        intro a ha
        obtain ⟨p, hp, hpa⟩ :=
          (mem_successLeaves redGood blueGood redNext blueNext h (pin r b) x a).mp ha
        have hl := (trace_refines redGood blueGood redNext blueNext h (pin r b) x p hp a hpa).2
        change a.tr.left.card ≤ ({r} : Finset V).card + h at hl
        rw [Finset.card_singleton] at hl
        exact residual_factor_of_sizes (by omega) hδ₀
          (residual_block_sizes red blue redGood blueGood redNext blueNext s m h r b x
            redSizes blueSizes hsR hsB a ha))
    convert hp.1 using 1; dsimp [H, N]; ring
  have hw := relativeUpTo_relativeWeight hwR₁ hwB₁ hwR hwB
  have hδ : 0 < 1 + δ := by dsimp [δ]; linarith
  obtain ⟨hm, hs⟩ := anchor_moments A C w δ (fun k hk => hw k (by omega)) hδ.le (by omega)
  have hpos (G : SimpleGraph V) (x : V) : 0 < (component G x).card := by
    exact Finset.card_pos.mpr ⟨x, by simp [component, SimpleGraph.Reachable.rfl]⟩
  have hlam : 0 < lam := by
    change 0 < (A.card : ℚ) * C.card / N
    have ha : 0 < (A.card : ℚ) := by exact_mod_cast hpos red r₀
    have hc : 0 < (C.card : ℚ) := by exact_mod_cast hpos blue b₀
    positivity
  apply size_biased_tail w X Z (relativeWeight_nonneg hwR₀ hwB₀)
    (fun q => by unfold X HelfgottResidualIntersection.hits; positivity)
    (fun _ => (div_le_one hN).mpr (by dsimp [N]; exact_mod_cast Finset.card_le_univ _))
    ht₀ ht₁ (by positivity) hXZ hm hs


/-- Exact rational comparison at the parameter values used for the
distributed-block example. -/
theorem distributed_numerical_floor :
    let H : ℚ := 1 - (1 - 29999 / 1000000)^97 - 97 * 98 / (2 * 999903)
    let F : ℚ := (1 - 1 / 256)^2 / (1 + 1 / 256) * (100 / 101)
    37 / 1000 < 100 * (H * F - (9 / 10) * (1 + 1 / 256))^2 /
      ((1 + 1 / 256) * (1 + 1 / 100)) := by
  norm_num


/-- The 97-query discovery bound is worst at the minimum vertex count
and the minimum three-percent mass of selected vertices. -/
theorem distributed_discovery_floor (N B : ℕ) (hN : 1000000 ≤ N) (hBN : B ≤ N)
    (hB : (3 / 100 : ℚ) * N ≤ B) :
    1 - (1 - 29999 / 1000000 : ℚ)^97 - 97 * 98 / (2 * 999903) ≤
      1 - (1 - ((B - 1 : ℕ) : ℚ) / N)^97 - 97 * 98 / (2 * (N - 97 : ℕ)) := by
  have hn : (1000000 : ℚ) ≤ N := by exact_mod_cast hN
  have hn₀ : (0 : ℚ) < N := by linarith
  have hb : 1 ≤ B := by
    by_contra! hb
    have hzero : B = 0 := by omega
    rw [hzero, Nat.cast_zero] at hB
    linarith
  have hb₁ : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
  have hbn : ((B - 1 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast (Nat.sub_le B 1).trans hBN
  have hmiss₀ : (0 : ℚ) ≤ 1 - ((B - 1 : ℕ) : ℚ) / N :=
    sub_nonneg.mpr ((div_le_one hn₀).mpr hbn)
  have hrate : (29999 / 1000000 : ℚ) ≤ ((B - 1 : ℕ) : ℚ) / N := by
    apply (le_div_iff₀ hn₀).mpr
    rw [hb₁]
    linarith
  have hp := pow_le_pow_left₀ hmiss₀ (sub_le_sub_left hrate 1) 97
  have hrem : (999903 : ℚ) ≤ ((N - 97 : ℕ) : ℚ) := by
    exact_mod_cast (show 999903 ≤ N - 97 by omega)
  have hcollision : (97 * 98 : ℚ) / (2 * ((N - 97 : ℕ) : ℚ)) ≤
      (97 * 98 : ℚ) / (2 * 999903) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hrem (by norm_num))
  linarith only [hp, hcollision]

/-- Monotonicity reduces the finite bound at the distributed-block
parameters to the exact rational comparison above. -/
theorem distributed_bound_gt (H K lam δ : ℚ)
    (hH : 1 - (1 - 29999 / 1000000 : ℚ)^97 - 97 * 98 / (2 * 999903) ≤ H)
    (hK : 100 ≤ K) (hlam : 100 ≤ lam) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 256) :
    let F := ((1 - δ)^2 / (1 + δ)) * (K / (1 + K))
    37 / 1000 <
      (max 0 (lam * (H * F) - (9 / 10) * ((1 + δ) * lam)))^2 /
        ((1 - 9 / 10)^2 * ((1 + δ) * (lam + lam^2))) := by
  intro F
  let H₀ : ℚ := 1 - (1 - 29999 / 1000000)^97 - 97 * 98 / (2 * 999903)
  let F₀ : ℚ := (1 - 1 / 256)^2 / (1 + 1 / 256) * (100 / 101)
  let d : ℚ := H₀ * F₀ - (9 / 10) * (1 + 1 / 256)
  have hH₀ : 0 ≤ H₀ := by norm_num [H₀]
  have hd : 0 < d := by norm_num [d, H₀, F₀]
  have hF₀ : 0 ≤ F₀ := by norm_num [F₀]
  have hK₀ : 0 ≤ K := by linarith
  have hfac : F₀ ≤ F := by
    dsimp [F₀, F]
    apply mul_le_mul
    · apply div_le_div₀
      · positivity
      · exact pow_le_pow_left₀ (by norm_num) (sub_le_sub_left hδ₁ 1) 2
      · positivity
      · linarith
    · apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 101) (by positivity : 0 < 1 + K)).mpr
      nlinarith only [hK]
    · norm_num
    · positivity
  have hprod : H₀ * F₀ ≤ H * F :=
    mul_le_mul hH hfac hF₀ (hH₀.trans hH)
  have hgap : d ≤ H * F - (9 / 10) * (1 + δ) := by
    exact sub_le_sub hprod
      (mul_le_mul_of_nonneg_left (show 1 + δ ≤ 1 + 1 / 256 by linarith) (by norm_num))
  have hlam₀ : 0 < lam := by linarith
  have hmax : lam * d ≤ max 0 (lam * (H * F) - (9 / 10) * ((1 + δ) * lam)) := by
    calc
      _ ≤ lam * (H * F - (9 / 10) * (1 + δ)) :=
        mul_le_mul_of_nonneg_left hgap hlam₀.le
      _ = lam * (H * F) - (9 / 10) * ((1 + δ) * lam) := by ring
      _ ≤ _ := le_max_right _ _
  have hinv : 1 / lam ≤ (1 / 100 : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
  have hinv₀ : (0 : ℚ) ≤ 1 / lam := by positivity
  have hden : (1 + δ) * (1 + 1 / lam) ≤ (1 + 1 / 256) * (1 + 1 / 100) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  calc
    _ < 100 * d^2 / ((1 + 1 / 256) * (1 + 1 / 100)) := distributed_numerical_floor
    _ ≤ 100 * d^2 / ((1 + δ) * (1 + 1 / lam)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (lam * d)^2 / ((1 - 9 / 10)^2 * ((1 + δ) * (lam + lam^2))) := by
      have hδne : 1 + δ ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hmax 2) (by positivity)


/-- The 3.7 percent corollary, using integer component sizes and rational
permutation laws. The integer size-product hypothesis follows from
`s,m ≥ 98 + 10 √N`. -/
theorem distributed_giant
    (red blue : SimpleGraph V) (redGood blueGood : Finset V) (redNext blueNext : Equiv.Perm V)
    (hr : ∀ y, red.Reachable y (redNext y)) (hb : ∀ y, blue.Reachable y (blueNext y))
    (redFixed : ∀ y, redNext y ≠ y) (blueFixed : ∀ y, blueNext y ≠ y)
    (redPreserves : ∀ y, redNext y ∈ redGood ↔ y ∈ redGood)
    (bluePreserves : ∀ y, blueNext y ∈ blueGood ↔ y ∈ blueGood)
    (B s m : ℕ) (redLarge : B ≤ redGood.card) (blueLarge : B ≤ blueGood.card)
    (hN : 1000000 ≤ Fintype.card V) (hB : (3 / 100 : ℚ) * Fintype.card V ≤ B)
    (hsm : s ≤ m) (hprod : 100 * Fintype.card V ≤ (s - 98) * (m - 98)) (r₀ b₀ : V)
    (redPinned : component red r₀ ⊆ redGood) (bluePinned : component blue b₀ ⊆ blueGood)
    (redSizes : ∀ y ∈ redGood, s ≤ (component red y).card)
    (blueSizes : ∀ y ∈ blueGood, s ≤ (component blue y).card)
    (redAnchorSize : m ≤ (component red r₀).card) (blueAnchorSize : m ≤ (component blue b₀).card)
    (wR wB : Equiv.Perm V → ℚ)
    (hwR₀ : ∀ q, 0 ≤ wR q) (hwB₀ : ∀ q, 0 ≤ wB q)
    (hwR₁ : ∑ q, wR q = 1) (hwB₁ : ∑ q, wB q = 1)
    (εR εB : ℚ) (hεR₀ : 0 ≤ εR) (hεB₀ : 0 ≤ εB)
    (hεR₁ : εR ≤ 1 / 16) (hεB₁ : εB ≤ 1 / 16)
    (hwR : RelativeUpTo 100 εR wR) (hwB : RelativeUpTo 100 εB wB) :
    (37 / 1000 : ℚ) <
      ∑ r, ∑ b, if (9 / 10 : ℚ) < ((component (red.map r.toEmbedding ⊔ blue.map b.toEmbedding)
        (r r₀)).card : ℚ) / Fintype.card V then wR r * wB b else 0 := by
  let N := Fintype.card V
  let H := 1 - (1 - ((B - 1 : ℕ) : ℚ) / N)^97 - 97 * 98 / (2 * (N - 97 : ℕ))
  let K := ((s - 98 : ℕ) : ℚ) * ((m - 98 : ℕ) : ℚ) / N
  let lam := ((component red r₀).card : ℚ) * (component blue b₀).card / N
  have hn : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hK : 100 ≤ K := by
    apply (le_div_iff₀ hn).mpr
    exact_mod_cast hprod
  have hlam : 100 ≤ lam := by
    apply (le_div_iff₀ hn).mpr
    have hh := Nat.mul_le_mul (show s - 98 ≤ (component red r₀).card by omega)
      (show m - 98 ≤ (component blue b₀).card by omega)
    exact_mod_cast hprod.trans hh
  have hδ₀ := mul_nonneg hεR₀ hεB₀
  have hδ₁ : εR * εB ≤ 1 / 256 := by
    have hh := mul_le_mul hεR₁ hεB₁ hεB₀ (by norm_num : (0 : ℚ) ≤ 1 / 16)
    norm_num at hh ⊢
    exact hh
  have hH := distributed_discovery_floor N B hN
    (redLarge.trans (Finset.card_le_univ _)) hB
  have hnum := distributed_bound_gt H K lam (εR * εB) hH hK hlam hδ₀ hδ₁
  have hmain := alternating_giant red blue redGood blueGood redNext blueNext hr hb redFixed blueFixed
    redPreserves bluePreserves B s m 97 redLarge blueLarge (by omega) r₀ b₀ redPinned bluePinned
    redSizes blueSizes redAnchorSize blueAnchorSize wR wB hwR₀ hwB₀ hwR₁ hwB₁ εR εB hδ₀
    (hδ₁.trans_lt (by norm_num)) hwR hwB (9 / 10) (by norm_num) (by norm_num)
  apply hnum.trans_le
  norm_num [H, K, lam, N] at hmain ⊢
  exact hmain


private theorem exists_fixedPointFree (W : Type*) [Fintype W] (h : 1 < Fintype.card W) :
    ∃ p : Equiv.Perm W, ∀ x, p x ≠ x := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card W = n + 1 := ⟨Fintype.card W - 1, by omega⟩
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨e.trans ((finRotate (n + 1)).trans e.symm), ?_⟩
  intro x hx
  have hh := congrArg e hx
  change e (e.symm (finRotate (n + 1) (e x))) = e x at hh
  rw [e.apply_symm_apply] at hh
  have hv := congrArg Fin.val hh
  rw [coe_finRotate] at hv
  split_ifs at hv with he
  · rw [he, Fin.val_last] at hv
    omega
  · omega

/-- A graph without isolated vertices has a fixed-point-free successor
permutation that stays inside each connected component. -/
theorem exists_component_successor (G : SimpleGraph V) (h : ∀ x, ∃ y, G.Adj x y) :
    ∃ p : Equiv.Perm V, (∀ x, p x ≠ x) ∧ ∀ x, G.Reachable x (p x) := by
  let f := G.connectedComponentMk
  let W (c : G.ConnectedComponent) := {x // f x = c}
  have hf : ∀ c, ∃ P : Equiv.Perm (W c), ∀ x, P x ≠ x := by
    intro c
    let : Fintype (W c) := Fintype.ofFinite _
    apply exists_fixedPointFree
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      obtain ⟨y, hy⟩ := h x
      exact ⟨⟨⟨x, rfl⟩, ⟨y, (SimpleGraph.ConnectedComponent.eq.mpr hy.reachable).symm⟩,
        fun he => hy.ne (congrArg Subtype.val he)⟩⟩
  choose P hp using hf
  let e := Equiv.sigmaFiberEquiv f
  let p : Equiv.Perm V := e.symm.trans ((Equiv.sigmaCongrRight P).trans e)
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    change ((P (f x) ⟨x, rfl⟩ : W (f x)) : V) = x at hx
    exact hp (f x) ⟨x, rfl⟩ (Subtype.ext hx)
  · intro x
    apply SimpleGraph.ConnectedComponent.eq.mp
    exact (P (f x) ⟨x, rfl⟩).property.symm


/-- Two independent images of a graph with no isolated vertices have a
component larger than 90 percent with probability greater than 3.7 percent
if at least three percent of the vertices begin in components of size at
least `98 + 10 √N`. -/
theorem two_images_giant_037 (G : SimpleGraph V) (noIsolated : ∀ x, ∃ y, G.Adj x y)
    (hN : 1000000 ≤ Fintype.card V)
    (hLarge : (3 / 100 : ℚ) * Fintype.card V ≤
      ((Finset.univ.filter fun x => (98 + 10 * Real.sqrt (Fintype.card V : ℝ)) ≤
        ((component G x).card : ℝ)).card : ℚ))
    (wR wB : Equiv.Perm V → ℚ)
    (hwR₀ : ∀ q, 0 ≤ wR q) (hwB₀ : ∀ q, 0 ≤ wB q)
    (hwR₁ : ∑ q, wR q = 1) (hwB₁ : ∑ q, wB q = 1)
    (εR εB : ℚ) (hεR₀ : 0 ≤ εR) (hεB₀ : 0 ≤ εB)
    (hεR₁ : εR ≤ 1 / 16) (hεB₁ : εB ≤ 1 / 16)
    (hwR : RelativeUpTo 100 εR wR) (hwB : RelativeUpTo 100 εB wB) :
    (37 / 1000 : ℚ) <
      ∑ r, ∑ b, if ∃ x, (9 / 10 : ℚ) <
        ((component (G.map r.toEmbedding ⊔ G.map b.toEmbedding) x).card : ℚ) /
          Fintype.card V then wR r * wB b else 0 := by
  let N := Fintype.card V
  let T : ℝ := 98 + 10 * Real.sqrt N
  let s := ⌈T⌉₊
  let good := Finset.univ.filter fun x => T ≤ ((component G x).card : ℝ)
  have hv : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : (3 / 100 : ℚ) * N ≤ (good.card : ℚ) := hLarge
  have hg : 0 < good.card := by
    exact_mod_cast (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℚ) < 3 / 100) hv) hl)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hg
  have hsizes : ∀ x ∈ good, s ≤ (component G x).card := by
    intro x hx
    exact Nat.ceil_le.mpr (Finset.mem_filter.mp hx).2
  have hcomp {x y : V} (hxy : G.Reachable x y) : component G x = component G y := by
    ext z
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hmem : component G a ⊆ good := by
    intro y hy
    have hy' : G.Reachable a y := by simpa [component] using hy
    have he := hcomp hy'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← he]; exact (Finset.mem_filter.mp ha).2⟩
  have hT : T ≤ (s : ℝ) := Nat.le_ceil T
  have hroot : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hs₀ : 98 ≤ s := by
    have hh : (98 : ℝ) ≤ (s : ℝ) := by dsimp [T] at hT; linarith
    exact_mod_cast hh
  have hdiff : (10 : ℝ) * Real.sqrt N ≤ ((s - 98 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs₀, Nat.cast_ofNat]
    dsimp [T] at hT
    linarith
  have hprod : 100 * N ≤ (s - 98) * (s - 98) := by
    have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hroot) hdiff 2
    have hn : (0 : ℝ) ≤ N := by positivity
    rw [mul_pow, Real.sq_sqrt hn] at hh
    have hh' : (100 : ℝ) * N ≤ (((s - 98 : ℕ) : ℝ)) * ((s - 98 : ℕ) : ℝ) := by
      norm_num [pow_two] at hh
      exact hh
    exact_mod_cast hh'
  obtain ⟨next, hfixed, hreach⟩ := exists_component_successor G noIsolated
  have hpreserves (x : V) : next x ∈ good ↔ x ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, ← hcomp (hreach x)]
  have hb := distributed_giant G G good good next next hreach hreach hfixed hfixed
    hpreserves hpreserves good.card s s le_rfl le_rfl hN hl le_rfl hprod a a hmem hmem
    hsizes hsizes (hsizes a ha) (hsizes a ha) wR wB hwR₀ hwB₀ hwR₁ hwB₁ εR εB
    hεR₀ hεB₀ hεR₁ hεB₁ hwR hwB
  apply hb.trans_le
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro b _
  split_ifs with he he'
  · exact le_rfl
  · exact (he' ⟨r a, he⟩).elim
  · exact mul_nonneg (hwR₀ r) (hwB₀ b)
  · exact le_rfl

end HelfgottAlternatingGiant
