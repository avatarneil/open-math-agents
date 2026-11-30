import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

namespace EnrichedOrientationForcing

/-- A plot with distinct horizontal and vertical coordinates. -/
structure Realization (α : Type*) where
  x : α → ℤ
  y : α → ℤ
  x_injective : Function.Injective x
  y_injective : Function.Injective y

variable {α : Type*}

/-- Red is `true` and blue is `false`. -/
def height (p : Realization α) (c : Bool) (v : α) : ℤ :=
  if c then p.y v else -p.y v

def before (p : Realization α) (c : Bool) (a b : α) : Prop :=
  p.x a < p.x b ∧ height p c a < height p c b

def cover (p : Realization α) (c : Bool) (a b : α) : Prop :=
  before p c a b ∧ ¬ ∃ v, before p c a v ∧ before p c v b

def edge (p : Realization α) (c : Bool) (a b : α) : Prop :=
  cover p c a b ∨ cover p c b a

/-- An opposite-color edge within the set of neighbors in color `c`. -/
def fanStep (p : Realization α) (c : Bool) (v a b : α) : Prop :=
  edge p c v a ∧ edge p c v b ∧ edge p (!c) a b

theorem height_neg (p : Realization α) (c : Bool) (a : α) :
    height p (!c) a = -height p c a := by
  cases c <;> simp [height]

theorem before_opp_iff (p : Realization α) (c : Bool) (a b : α) :
    before p (!c) a b ↔ p.x a < p.x b ∧ height p c b < height p c a := by
  simp [before, height_neg]

theorem before_trans {p : Realization α} {c : Bool} {a b d : α}
    (hab : before p c a b) (hbd : before p c b d) : before p c a d :=
  ⟨hab.1.trans hbd.1, hab.2.trans hbd.2⟩

theorem cover_not_reverse {p : Realization α} {c : Bool} {a b : α}
    (h : cover p c a b) : ¬cover p c b a :=
  fun hr => h.1.1.asymm hr.1.1

theorem edge_symm {p : Realization α} {c : Bool} {a b : α}
    (h : edge p c a b) : edge p c b a := h.symm

theorem before_path (p : Realization α) (c : Bool) (a b : α)
    (h : before p c a b) : Relation.TransGen (cover p c) a b := by
  by_cases hin : ∃ v, before p c a v ∧ before p c v b
  · obtain ⟨v, hav, hvb⟩ := hin
    exact (before_path p c a v hav).trans (before_path p c v b hvb)
  · exact .single ⟨h, hin⟩
termination_by (p.x b - p.x a).toNat
decreasing_by all_goals unfold before at *; omega

private theorem first_cover (p : Realization α) (c : Bool) (a b : α)
    (h : before p c a b) :
    ∃ w, cover p c a w ∧ p.x w ≤ p.x b ∧ height p c w ≤ height p c b := by
  have hp := before_path p c a b h
  clear h
  induction hp with
  | single hc => exact ⟨_, hc, le_rfl, le_rfl⟩
  | tail _ hc ih =>
    obtain ⟨w, haw, hx, hy⟩ := ih
    exact ⟨w, haw, hx.trans hc.1.1.le, hy.trans hc.1.2.le⟩

private theorem upper_fan_sorted (p : Realization α) (c : Bool) (v a b : α)
    (ha : cover p c v a) (hb : cover p c v b) (hx : p.x a < p.x b) :
    Relation.ReflTransGen (fanStep p c v) a b := by
  have hy : height p c b < height p c a := by
    have hne : height p c a ≠ height p c b := by
      have hn : p.y a ≠ p.y b := fun e => hx.ne (congrArg p.x (p.y_injective e))
      cases c <;> simpa [height] using hn
    by_contra! hle
    exact hb.2 ⟨a, ha.1, hx, lt_of_le_of_ne hle hne⟩
  have hab : before p (!c) a b := (before_opp_iff p c a b).2 ⟨hx, hy⟩
  by_cases hin : ∃ u, before p (!c) a u ∧ before p (!c) u b
  · obtain ⟨u, hau, hub⟩ := hin
    rw [before_opp_iff] at hau hub
    have hvu : before p c v u :=
      ⟨ha.1.1.trans hau.1, hb.1.2.trans hub.2⟩
    obtain ⟨w, hcw, hxw, hyw⟩ := first_cover p c v u hvu
    have hxaw : p.x a < p.x w := by
      by_contra! hle
      have hne : p.x a ≠ p.x w := by
        intro eq
        have e := p.x_injective eq
        subst w
        exact hau.2.not_ge hyw
      exact ha.2
        ⟨w, hcw.1, lt_of_le_of_ne hle (Ne.symm hne), lt_of_le_of_lt hyw hau.2⟩
    have hxwb : p.x w < p.x b := hxw.trans_lt hub.1
    exact (upper_fan_sorted p c v a w ha hcw hxaw).trans
      (upper_fan_sorted p c v w b hcw hb hxwb)
  · exact .single ⟨Or.inl ha, Or.inl hb, Or.inl ⟨hab, hin⟩⟩
termination_by (p.x b - p.x a).toNat
decreasing_by all_goals omega

private theorem fanStep_symm {p : Realization α} {c : Bool} {v a b : α}
    (h : fanStep p c v a b) : fanStep p c v b a := ⟨h.2.1, h.1, edge_symm h.2.2⟩

private theorem fanPath_symm {p : Realization α} {c : Bool} {v a b : α}
    (h : Relation.ReflTransGen (fanStep p c v) a b) :
    Relation.ReflTransGen (fanStep p c v) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.head (fanStep_symm hstep)

theorem upper_fan_connected (p : Realization α) (c : Bool) (v a b : α)
    (ha : cover p c v a) (hb : cover p c v b) :
    Relation.ReflTransGen (fanStep p c v) a b := by
  rcases lt_trichotomy (p.x a) (p.x b) with h | h | h
  · exact upper_fan_sorted p c v a b ha hb h
  · obtain rfl := p.x_injective h
    exact .refl
  · exact fanPath_symm (upper_fan_sorted p c v b a hb ha h)

/-- A half-turn reverses both orientations and leaves the undirected colored graph. -/
def reverse (p : Realization α) : Realization α where
  x v := -p.x v
  y v := -p.y v
  x_injective := fun _ _ h => p.x_injective (neg_injective h)
  y_injective := fun _ _ h => p.y_injective (neg_injective h)

@[simp] theorem reverse_before (p : Realization α) (c : Bool) (a b : α) :
    before (reverse p) c a b ↔ before p c b a := by
  cases c <;> simp [before, reverse, height]

@[simp] theorem reverse_cover (p : Realization α) (c : Bool) (a b : α) :
    cover (reverse p) c a b ↔ cover p c b a := by
  simp [cover, and_comm]

@[simp] theorem reverse_edge (p : Realization α) (c : Bool) (a b : α) :
    edge (reverse p) c a b ↔ edge p c a b := by
  simp [edge, or_comm]

theorem lower_fan_connected (p : Realization α) (c : Bool) (v a b : α)
    (ha : cover p c a v) (hb : cover p c b v) :
    Relation.ReflTransGen (fanStep p c v) a b := by
  have h := upper_fan_connected (reverse p) c v a b
      ((reverse_cover p c v a).2 ha) ((reverse_cover p c v b).2 hb)
  have eq : fanStep (reverse p) c v = fanStep p c v := by
    ext u w
    simp [fanStep]
  rwa [eq] at h

private theorem no_opposite_edge {p : Realization α} {c : Bool} {a b : α}
    (h : before p c a b) : ¬ edge p (!c) a b := by
  intro hOpp
  rcases hOpp with hOpp | hOpp
  · exact h.2.asymm ((before_opp_iff p c a b).1 hOpp.1).2
  · exact h.1.asymm hOpp.1.1

private theorem fanStep_same_side {p : Realization α} {c : Bool} {v a b : α}
    (h : fanStep p c v a b) : cover p c v a ↔ cover p c v b := by
  obtain ⟨ha, hb, hc⟩ := h
  constructor
  · intro hva
    rcases hb with hvb | hbv
    · exact hvb
    · exact (no_opposite_edge (before_trans hbv.1 hva.1) (edge_symm hc)).elim
  · intro hvb
    rcases ha with hva | hav
    · exact hva
    · exact (no_opposite_edge (before_trans hav.1 hvb.1) hc).elim

/-- The two nonempty sides of a color at a vertex are exactly the connected
components of the opposite-color graph induced on its neighbors in that color. -/
theorem fan_connected_iff (p : Realization α) (c : Bool) (v a b : α)
    (ha : edge p c v a) (hb : edge p c v b) :
    Relation.ReflTransGen (fanStep p c v) a b ↔
      (cover p c v a ↔ cover p c v b) := by
  constructor
  · intro hp
    induction hp with
    | refl => rfl
    | tail _ hs ih => exact (ih hs.1).trans (fanStep_same_side hs)
  · intro ho
    rcases ha with hva | hav
    · exact upper_fan_connected p c v a b hva (ho.mp hva)
    · rcases hb with hvb | hbv
      · exact (cover_not_reverse hav (ho.mpr hvb)).elim
      · exact lower_fan_connected p c v a b hav hbv

end EnrichedOrientationForcing
