import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Basic

/-! Labelled incidence multigraphs and same-color endpoint switches. -/

namespace HelfgottIncidenceSplice

variable {E L R C : Type*}

/-- An oriented traversal of a physical edge. Different labels may have the same endpoints. -/
def Step (left : E → L) (right : E → R) (e : E) (u v : L ⊕ R) : Prop :=
  (u = Sum.inl (left e) ∧ v = Sum.inr (right e)) ∨
  (u = Sum.inr (right e) ∧ v = Sum.inl (left e))

theorem Step.symm {l : E → L} {r : E → R} {e : E} {u v}
    (h : Step l r e u v) : Step l r e v u := by
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inr ⟨k, h⟩
  · exact Or.inl ⟨k, h⟩

/-- A walk indexed by the ordered list of its physical edge labels. -/
inductive Walk (l : E → L) (r : E → R) : (L ⊕ R) → List E → (L ⊕ R) → Prop
  | nil (u) : Walk l r u [] u
  | cons {u v w e es} : Step l r e u v → Walk l r v es w → Walk l r u (e :: es) w

variable {l : E → L} {r : E → R}

theorem Walk.append {u v w p q} (h : Walk l r u p v) (k : Walk l r v q w) :
    Walk l r u (p ++ q) w := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

theorem Walk.reverse {u v p} (h : Walk l r u p v) : Walk l r v p.reverse u := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons he.symm (.nil _))

theorem Walk.split {u v} {p q : List E} (h : Walk l r u (p ++ q) v) :
    ∃ w, Walk l r u p w ∧ Walk l r w q v := by
  induction p generalizing u with
  | nil => exact ⟨u, .nil _, h⟩
  | cons e p ih =>
    cases h with
    | cons he ht =>
      obtain ⟨w, hp, hq⟩ := ih ht
      exact ⟨w, .cons he hp, hq⟩

theorem Walk.congr_right {r' : E → R} {u v p} (h : Walk l r u p v)
    (hEq : ∀ e ∈ p, r' e = r e) : Walk l r' u p v := by
  induction h with
  | nil => exact .nil _
  | @cons u v w e es he _ ih =>
    refine .cons ?_ (ih fun f hf => hEq f (List.mem_cons_of_mem _ hf))
    simpa only [Step, hEq e List.mem_cons_self] using he

/-- A nonempty closed walk with no repeated physical edge. -/
def ClosedTrail (l : E → L) (r : E → R) (es : List E) : Prop :=
  es.Nodup ∧ es ≠ [] ∧ ∃ u, Walk l r u es u

/-- A trail covers all colors attained by the edge-label map. -/
def Covers (color : E → C) (es : List E) : Prop :=
  ∀ e : E, ∃ f ∈ es, color f = color e

private theorem Walk.cut {u es} (h : Walk l r u es u) {a : E} (ha : a ∈ es)
    (hn : es.Nodup) :
    ∃ p, Walk l r (.inl (l a)) p (.inr (r a)) ∧ (a :: p).Nodup ∧
      ∀ e, e ∈ a :: p ↔ e ∈ es := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  obtain ⟨v, hs, ht⟩ := h.split
  cases ht with
  | cons he ht =>
    have hp := ht.append hs
    have hperm : (a :: (t ++ s)).Perm (s ++ a :: t) := by
      simpa only [List.cons_append] using (List.perm_append_comm (l₁ := a :: t) (l₂ := s))
    have hnp := hperm.nodup_iff.mpr hn
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(t ++ s).reverse, hp.reverse, ?_, ?_⟩
      · simpa only [List.nodup_cons, List.mem_reverse, List.nodup_reverse] using hnp
      · intro e
        simpa only [List.mem_cons, List.mem_reverse] using hperm.mem_iff (a := e)
    · exact ⟨t ++ s, hp, hnp, fun _ => hperm.mem_iff⟩

/-- Swapping the right endpoints splices two edge-disjoint closed trails into one.
Component separation is sufficient for disjointness, but is unnecessary here. -/
theorem splice [DecidableEq E] {s t : List E} {a b : E}
    (hs : ClosedTrail l r s) (ht : ClosedTrail l r t)
    (hd : s.Disjoint t) (ha : a ∈ s) (hb : b ∈ t) :
    ∃ es, ClosedTrail l (r ∘ Equiv.swap a b) es ∧
      ∀ e, e ∈ es ↔ e ∈ s ∨ e ∈ t := by
  obtain ⟨hns, _, u, hs⟩ := hs
  obtain ⟨hnt, _, v, ht⟩ := ht
  obtain ⟨p, hp, hnp, hps⟩ := hs.cut ha hns
  obtain ⟨q, hq, hnq, hqt⟩ := ht.cut hb hnt
  have hn := List.nodup_append.mpr ⟨hnp, hnq,
    fun e he f hf hef => by subst f; exact hd ((hps e).mp he) ((hqt e).mp hf)⟩
  have hp' : Walk l (r ∘ Equiv.swap a b) (.inl (l a)) p (.inr (r a)) := by
    apply hp.congr_right
    intro e he
    have h₁ : e ≠ a := fun h => (List.nodup_cons.mp hnp).1 (h ▸ he)
    have h₂ : e ≠ b := fun h => hd ((hps e).mp (List.mem_cons_of_mem _ he)) (h.symm ▸ hb)
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hq' : Walk l (r ∘ Equiv.swap a b) (.inl (l b)) q (.inr (r b)) := by
    apply hq.congr_right
    intro e he
    have h₁ : e ≠ a := fun h => hd (h.symm ▸ ha) ((hqt e).mp (List.mem_cons_of_mem _ he))
    have h₂ : e ≠ b := fun h => (List.nodup_cons.mp hnq).1 (h ▸ he)
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hfinal : Walk l (r ∘ Equiv.swap a b) (.inl (l a))
      (p ++ (b :: (q ++ [a]))) (.inl (l a)) :=
    hp'.append (.cons (Or.inr ⟨by simp, rfl⟩)
      (hq'.append (.cons (Or.inr ⟨by simp, rfl⟩) (.nil _))))
  have hperm : (p ++ (b :: (q ++ [a]))).Perm ((a :: p) ++ (b :: q)) := by
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
      (List.perm_append_comm (l₁ := p ++ (b :: q)) (l₂ := [a]))
  refine ⟨_, ⟨hperm.nodup_iff.mpr hn, by simp, _, hfinal⟩, ?_⟩
  intro e
  rw [hperm.mem_iff, List.mem_append, hps, hqt]

theorem splice_preserves_colors [DecidableEq E] (color : E → C) {s t : List E} {a b : E}
    (hs : ClosedTrail l r s) (ht : ClosedTrail l r t)
    (hd : s.Disjoint t) (ha : a ∈ s) (hb : b ∈ t)
    (hc : color a = color b) (hcov : Covers color s) :
    (∀ e, color (Equiv.swap a b e) = color e) ∧
    ∃ es, ClosedTrail l (r ∘ Equiv.swap a b) es ∧ Covers color es ∧
      ∀ e, e ∈ es ↔ e ∈ s ∨ e ∈ t := by
  refine ⟨?_, ?_⟩
  · intro e
    by_cases h₁ : e = a
    · subst e
      simpa using hc.symm
    by_cases h₂ : e = b
    · subst e
      simpa using hc
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · obtain ⟨es, hw, he⟩ := splice hs ht hd ha hb
    exact ⟨es, hw, fun e => by
      obtain ⟨f, hf, hfc⟩ := hcov e
      exact ⟨f, (he f).mpr (Or.inl hf), hfc⟩, he⟩

/-- Every incidence vertex has at least two distinct incident physical labels. -/
def DegreeTwo (l : E → L) (r : E → R) : Prop :=
  ∀ u, ∃ a b v w, a ≠ b ∧ Step l r a u v ∧ Step l r b u w

/-- Connectivity uses vertices in the disjoint sum of the left and right node types. -/
def Reach (l : E → L) (r : E → R) : (L ⊕ R) → (L ⊕ R) → Prop :=
  Relation.ReflTransGen fun u v => ∃ e, Step l r e u v

theorem Reach.symm {u v} (h : Reach l r u v) : Reach l r v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e, he⟩ := he
    exact (Relation.ReflTransGen.single ⟨e, he.symm⟩).trans ih

theorem Walk.reach {u v es} (h : Walk l r u es v) : Reach l r u v := by
  induction h with
  | nil => exact .refl
  | cons he _ ih => exact (Relation.ReflTransGen.single ⟨_, he⟩).trans ih

theorem Walk.reach_left {u v es} (h : Walk l r u es v) {e} (he : e ∈ es) :
    Reach l r u (.inl (l e)) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem he
  obtain ⟨w, hp, hq⟩ := h.split
  cases hq with
  | cons hs _ =>
    rcases hs with ⟨rfl, _⟩ | ⟨hx, rfl⟩
    · exact hp.reach
    · exact hp.reach.tail ⟨e, Or.inr ⟨hx, rfl⟩⟩

private theorem exists_max_length [Fintype E] {P : List E → Prop}
    (hex : ∃ es, P es ∧ es.Nodup) :
    ∃ es, P es ∧ es.Nodup ∧ ∀ fs, P fs → fs.Nodup → fs.length ≤ es.length := by
  classical
  let Q : ℕ → Prop := fun n => ∃ es, P es ∧ es.Nodup ∧ es.length = n
  obtain ⟨es, hp, hn⟩ := hex
  obtain ⟨ts, hpt, hnt, hlen⟩ :=
    Nat.findGreatest_spec (P := Q) (n := Fintype.card E)
      (List.Nodup.length_le_card hn) ⟨es, hp, hn, rfl⟩
  exact ⟨ts, hpt, hnt, fun fs hf hnf => hlen ▸
    Nat.le_findGreatest (P := Q) (List.Nodup.length_le_card hnf) ⟨fs, hf, hnf, rfl⟩⟩

/-- Each component of a finite graph of minimum degree two contains a closed trail.
A longest trail can be closed along a prefix from its terminal vertex. -/
theorem exists_closedTrail_in_component [Fintype E] (hdeg : DegreeTwo l r) (start : L ⊕ R) :
    ∃ u es, Reach l r start u ∧ es.Nodup ∧ es ≠ [] ∧ Walk l r u es u := by
  classical
  obtain ⟨es, ⟨u, hw⟩, hn, hmax⟩ :=
    exists_max_length (P := fun es => ∃ u, Walk l r u es start)
      ⟨[], ⟨start, .nil _⟩, List.nodup_nil⟩
  obtain ⟨a, b, v, w, hab, ha, hb⟩ := hdeg u
  have extend : ∀ {e z}, Step l r e u z → e ∈ es := by
    intro e z he
    by_contra hnot
    have hle := hmax (e :: es) ⟨z, .cons he.symm hw⟩ (List.nodup_cons.mpr ⟨hnot, hn⟩)
    simp at hle
    omega
  cases es with
  | nil => exact False.elim (List.not_mem_nil (extend ha))
  | cons f fs =>
    have close : ∀ {e z}, Step l r e u z → e ≠ f →
        ∃ ts, ts.Nodup ∧ ts ≠ [] ∧ Walk l r u ts u := by
      intro e z he hef
      have hem : e ∈ fs := (List.mem_cons.mp (extend he)).resolve_left hef
      obtain ⟨p, q, hfs⟩ := List.append_of_mem hem
      subst fs
      change Walk l r u ((f :: p) ++ e :: q) start at hw
      obtain ⟨x, hp, hq⟩ := hw.split
      change ((f :: p) ++ e :: q).Nodup at hn
      have hnp := (List.nodup_append.mp hn).1
      cases hq with
      | @cons _ y _ _ _ hxy _ =>
        have hx : x = u ∨ y = u := by
          rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            rcases hxy with ⟨h, k⟩ | ⟨h, k⟩ <;> first | exact Or.inl h | exact Or.inr k
        rcases hx with rfl | rfl
        · exact ⟨f :: p, hnp, by simp, hp⟩
        · have hnd : ((f :: p) ++ [e]).Nodup := by
            apply List.nodup_append.mpr
            exact ⟨hnp, by simp, fun g hg j hj =>
              (List.nodup_append.mp hn).2.2 g hg j (List.mem_cons.mpr
                (Or.inl (List.mem_singleton.mp hj)))⟩
          exact ⟨_, hnd, by simp, hp.append (.cons hxy (.nil _))⟩
    have hc := if haf : a = f then close hb (by intro h; exact hab (haf.trans h.symm))
      else close ha haf
    obtain ⟨ts, hnt, hne, ht⟩ := hc
    exact ⟨u, ts, hw.reach.symm, hnt, hne, ht⟩

/-- Right endpoint maps attainable by a finite sequence of same-color swaps. -/
inductive Switches [DecidableEq E] (color : E → C) (r : E → R) : (E → R) → Prop
  | refl : Switches color r r
  | swap {r' : E → R} {a b : E} : Switches color r r' → color a = color b →
      Switches color r (r' ∘ Equiv.swap a b)

theorem DegreeTwo.swap [DecidableEq E] (h : DegreeTwo l r) (a b : E) :
    DegreeTwo l (r ∘ Equiv.swap a b) := by
  intro u
  obtain ⟨e, f, v, w, hef, he, hf⟩ := h u
  cases u with
  | inl x =>
    have hleft {g : E} {z} (hg : Step l r g (.inl x) z) : x = l g := by
      rcases hg with ⟨hg, _⟩ | ⟨hg, _⟩
      · exact Sum.inl.inj hg
      · cases hg
    refine ⟨e, f, .inr ((r ∘ Equiv.swap a b) e), .inr ((r ∘ Equiv.swap a b) f),
      hef, Or.inl ⟨congrArg Sum.inl (hleft he), rfl⟩, Or.inl ⟨congrArg Sum.inl (hleft hf), rfl⟩⟩
  | inr y =>
    have hright {g : E} {z} (hg : Step l r g (.inr y) z) : y = r g := by
      rcases hg with ⟨hg, _⟩ | ⟨hg, _⟩
      · cases hg
      · exact Sum.inr.inj hg
    let s := Equiv.swap a b
    refine ⟨s e, s f, .inl (l (s e)), .inl (l (s f)), fun h => hef (s.injective h),
      Or.inr ⟨?_, rfl⟩, Or.inr ⟨?_, rfl⟩⟩
    · simpa [s] using congrArg (Sum.inr : R → L ⊕ R) (hright he)
    · simpa [s] using congrArg (Sum.inr : R → L ⊕ R) (hright hf)

theorem Switches.degreeTwo [DecidableEq E] {color : E → C} {r' : E → R}
    (h : Switches color r r') (hd : DegreeTwo l r) : DegreeTwo l r' := by
  induction h with
  | refl => exact hd
  | swap _ _ ih => exact ih.swap _ _

/-- With minimum degree two, same-color swaps suffice to connect the incidence graph.
Maximize the size of a color-covering trail over finite switch sequences. The initial
trail's labels are kept throughout the maximization. -/
theorem connect [Fintype E] [DecidableEq E] (color : E → C) {seed : List E}
    (hdeg : DegreeTwo l r) (hs : ClosedTrail l r seed) (hc : Covers color seed) :
    ∃ r' es, Switches color r r' ∧ ClosedTrail l r' es ∧ Covers color es ∧
      (∀ e ∈ seed, e ∈ es) ∧ ∀ u v, Reach l r' u v := by
  classical
  let P : List E → Prop := fun es =>
    ∃ r', Switches color r r' ∧ ClosedTrail l r' es ∧ Covers color es ∧
      ∀ e ∈ seed, e ∈ es
  obtain ⟨es, ⟨r', hsw, hclosed, hcov, hseed⟩, hn, hmax⟩ :=
    exists_max_length (P := P) ⟨seed, ⟨r, .refl, hs, hc, fun _ he => he⟩, hs.1⟩
  obtain ⟨u, hu⟩ := hclosed.2.2
  refine ⟨r', es, hsw, hclosed, hcov, hseed, ?_⟩
  suffices hall : ∀ v, Reach l r' u v from fun x y => (hall x).symm.trans (hall y)
  intro v
  by_contra hno
  obtain ⟨w, fs, hvw, hnf, hne, hw⟩ :=
    exists_closedTrail_in_component (hsw.degreeTwo hdeg) v
  have hdis : es.Disjoint fs := by
    intro e he hf
    exact hno ((hu.reach_left he).trans (Reach.symm (hvw.trans (hw.reach_left hf))))
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil fs hne
  obtain ⟨a, ha, hab⟩ := hcov b
  obtain ⟨_, ts, ht, htcolor, hmem⟩ :=
    splice_preserves_colors color hclosed ⟨hnf, hne, w, hw⟩ hdis ha hb hab hcov
  have hle := hmax ts
    ⟨_, hsw.swap hab, ht, htcolor, fun e he => (hmem e).mpr (Or.inl (hseed e he))⟩ ht.1
  have hnd : (es ++ fs).Nodup := List.nodup_append.mpr
    ⟨hn, hnf, fun e he f hf hef => by subst f; exact hdis he hf⟩
  have hperm := (List.perm_ext_iff_of_nodup ht.1 hnd).mpr
    (fun e => (hmem e).trans List.mem_append.symm)
  have hlen := hperm.length_eq
  have hpos : 0 < fs.length := List.length_pos_of_ne_nil hne
  simp only [List.length_append] at hlen
  omega

/-- A sequence of same-color swaps acts by a single color-preserving permutation. -/
theorem Switches.exists_perm [DecidableEq E] {color : E → C} {r' : E → R}
    (h : Switches color r r') :
    ∃ p : Equiv.Perm E, (∀ e, color (p e) = color e) ∧ r' = r ∘ p := by
  induction h with
  | refl => exact ⟨Equiv.refl E, fun _ => rfl, rfl⟩
  | @swap r' a b _ hab ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    refine ⟨(Equiv.swap a b).trans p, ?_, rfl⟩
    intro e
    change color (p (Equiv.swap a b e)) = color e
    rw [hp]
    by_cases hea : e = a
    · subst e
      simpa using hab.symm
    by_cases heb : e = b
    · subst e
      simpa using hab
    rw [Equiv.swap_apply_of_ne_of_ne hea heb]

/-- The connected configuration is obtained by a relabeling within the color blocks. -/
theorem connect_by_perm [Fintype E] [DecidableEq E] (color : E → C) {seed : List E}
    (hdeg : DegreeTwo l r) (hs : ClosedTrail l r seed) (hc : Covers color seed) :
    ∃ (p : Equiv.Perm E) (es : List E), (∀ e, color (p e) = color e) ∧
      ClosedTrail l (r ∘ p) es ∧ Covers color es ∧ (∀ e ∈ seed, e ∈ es) ∧
      ∀ u v, Reach l (r ∘ p) u v := by
  obtain ⟨r', es, hsw, ht, hcov, hseed, hconn⟩ := connect color hdeg hs hc
  obtain ⟨p, hp, rfl⟩ := hsw.exists_perm
  exact ⟨p, es, hp, ht, hcov, hseed, hconn⟩

end HelfgottIncidenceSplice

#print axioms HelfgottIncidenceSplice.splice_preserves_colors
#print axioms HelfgottIncidenceSplice.exists_closedTrail_in_component
#print axioms HelfgottIncidenceSplice.connect
#print axioms HelfgottIncidenceSplice.connect_by_perm
