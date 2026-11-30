import Mathlib.Order.OrderDual
import Mathlib.Logic.Relation
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Reconstruction from the two colored cover graphs of a permutation

Source: https://mathoverflow.net/questions/434625
Credit: @avatarneil

Vertices retain their labels under the displayed bijection. Red means increasing in both
coordinates and blue means increasing in position and decreasing in value. Only cover pairs
retain their color.

The conclusion describes the source's global and split reflections in rank coordinates.
After a possible half-turn, cut the first plot into consecutive blocks forming a direct sum
or a skew sum. In a direct sum each selected block is transposed; in a skew sum it is
reflected in its anti-diagonal. Outside such a block both orders are preserved. The
one-block case includes either global diagonal reflection. An interior block reflection
can be obtained by reflecting the prefix ending with that block and then the earlier prefix.
-/

namespace OMA.S_mo_434625

def before {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  a < b ∧ if red then p a < p b else p b < p a

def cover {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  before p red a b ∧ ¬ ∃ t, before p red a t ∧ before p red t b

def visible {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  cover p red a b ∨ cover p red b a

def orientedLT {n : ℕ} (backwards : Bool) (a b : Fin n) : Prop :=
  if backwards then b < a else a < b

/-- A partition into intervals of positions whose distinct blocks are increasingly
ordered in value for a direct sum and decreasingly ordered for a skew sum. -/
def splitBlocks {n : ℕ} (p : Equiv.Perm (Fin n)) (skew : Bool) (B : Setoid (Fin n)) : Prop :=
  (∀ a t b, B.r a b → a < t → t < b → B.r a t) ∧
  ∀ a b, ¬ B.r a b → a < b → orientedLT skew (p a) (p b)

/-- Order comparison in the second plot, with labels transported by the given
bijection. Reflecting within a block exchanges its two coordinate orders. -/
def relatedByReflections {n : ℕ} (p q labels : Equiv.Perm (Fin n)) : Prop :=
  ∃ (halfTurn skew : Bool) (B : Setoid (Fin n)) (reflect : Fin n → Bool),
    splitBlocks p skew B ∧ (∀ a b, B.r a b → reflect a = reflect b) ∧
    ∀ a b, (B.r a b ∧ reflect a = true →
      (orientedLT halfTurn (labels a) (labels b) ↔ orientedLT skew (p a) (p b)) ∧
      (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ orientedLT skew a b)) ∧
      (¬ (B.r a b ∧ reflect a = true) →
      (orientedLT halfTurn (labels a) (labels b) ↔ a < b) ∧
      (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ p a < p b))

end OMA.S_mo_434625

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

namespace EnrichedOrientationForcing

variable {α : Type*}

private theorem edgePath_symm {p : Realization α} {c : Bool} {u v : α}
    (h : Relation.ReflTransGen (edge p c) u v) :
    Relation.ReflTransGen (edge p c) v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (edge_symm he)

private theorem edgePath_of_before {p : Realization α} {c : Bool} {u v : α}
    (h : before p c u v) : Relation.ReflTransGen (edge p c) u v := by
  have hp := before_path p c u v h
  clear h
  induction hp with
  | single he => exact .single (Or.inl he)
  | tail _ he ih => exact .tail ih (Or.inl he)

private theorem edgePath_either (p : Realization α) (u v : α) :
    Relation.ReflTransGen (edge p true) u v ∨
      Relation.ReflTransGen (edge p false) u v := by
  have forward (a b : α) (hx : p.x a < p.x b) :
      Relation.ReflTransGen (edge p true) a b ∨
        Relation.ReflTransGen (edge p false) a b := by
    rcases lt_trichotomy (p.y a) (p.y b) with hy | hy | hy
    · exact Or.inl (edgePath_of_before ⟨hx, by simpa [height] using hy⟩)
    · exact (hx.ne (congrArg p.x (p.y_injective hy))).elim
    · exact Or.inr (edgePath_of_before ⟨hx, by simpa [height] using hy⟩)
  rcases lt_trichotomy (p.x u) (p.x v) with hx | hx | hx
  · exact forward u v hx
  · obtain rfl := p.x_injective hx
    exact Or.inl .refl
  · obtain hu | hv := forward v u hx
    · exact Or.inl (edgePath_symm hu)
    · exact Or.inr (edgePath_symm hv)

/-- At least one color spans the whole vertex set by undirected cover paths. -/
theorem exists_connected_color (p : Realization α) :
    ∃ c : Bool, ∀ u v : α, Relation.ReflTransGen (edge p c) u v := by
  classical
  by_cases h : ∀ u v : α, Relation.ReflTransGen (edge p true) u v
  · exact ⟨true, h⟩
  · obtain ⟨a, ha⟩ := not_forall.mp h
    obtain ⟨b, hab⟩ := not_forall.mp ha
    refine ⟨false, ?_⟩
    have blue_from_a (u : α) : Relation.ReflTransGen (edge p false) a u := by
      by_cases hau : Relation.ReflTransGen (edge p true) a u
      · have hub : ¬ Relation.ReflTransGen (edge p true) u b :=
          fun hr => hab (hau.trans hr)
        exact ((edgePath_either p a b).resolve_left hab).trans
          (edgePath_symm ((edgePath_either p u b).resolve_left hub))
      · exact (edgePath_either p a u).resolve_left hau
    intro u v
    exact (edgePath_symm (blue_from_a u)).trans (blue_from_a v)

end EnrichedOrientationForcing

/-!
# Propagating a local orientation comparison along a graph (MO 434625)

Abstract, geometry-free step. `D` and `E` are two orientations of the same
undirected graph `U` (each asymmetric, and `U a b ↔ D a b ∨ D b a`, likewise for
`E`). Suppose that at every vertex `v` the two orientations induce the same
partition of the neighbours of `v` into "out" and "in":
`(D v a ↔ D v b) ↔ (E v a ↔ E v b)` for all neighbours `a, b` of `v`.
Then on every connected component of `U`, `E` equals `D` or equals its reverse.
Isolated vertices are covered trivially.
-/

namespace EnrichedPropagation

variable {α : Type*}

/-- The edge-agreement bit: `E` and `D` orient the edge `x y` the same way. -/
def agree (D E : α → α → Prop) (x y : α) : Prop := E x y ↔ D x y

section
variable (D E U : α → α → Prop)
  (hD : ∀ a b, D a b → ¬ D b a) (hE : ∀ a b, E a b → ¬ E b a)
  (hUD : ∀ a b, U a b ↔ D a b ∨ D b a) (hUE : ∀ a b, U a b ↔ E a b ∨ E b a)

include hD hE hUD hUE in
/-- The agreement bit does not depend on the direction in which the edge is read. -/
theorem agree_symm {x y : α} (h : U x y) : agree D E x y ↔ agree D E y x := by
  unfold agree
  have h1 := (hUD x y).1 h
  have h2 := (hUE x y).1 h
  have a1 := hD x y; have a2 := hD y x; have a3 := hE x y; have a4 := hE y x
  tauto

include hD hE hUD hUE in
/-- Main theorem: on the component of `v`, `E` is `D` or the reverse of `D`. -/
theorem propagate
    (hloc : ∀ v a b, U v a → U v b → ((D v a ↔ D v b) ↔ (E v a ↔ E v b)))
    (v : α) :
    ∃ rev : Bool, ∀ x, Relation.ReflTransGen U v x → ∀ y, U x y →
      (E x y ↔ if rev then D y x else D x y) := by
  classical
  -- local constancy of the agreement bit at each vertex
  have hconst : ∀ w a b, U w a → U w b → (agree D E w a ↔ agree D E w b) := by
    intro w a b ha hb
    have := hloc w a b ha hb
    unfold agree; tauto
  let rev : Bool := decide (∃ a, U v a ∧ ¬ agree D E v a)
  -- invariant: every edge at a reachable vertex has agreement bit `¬ rev`
  have key : ∀ x, Relation.ReflTransGen U v x → ∀ y, U x y →
      (agree D E x y ↔ rev = false) := by
    intro x hx
    induction hx with
    | refl =>
      intro y hy
      by_cases hr : ∃ a, U v a ∧ ¬ agree D E v a
      · obtain ⟨a, ha, hna⟩ := hr
        have hrev : rev = true := by simp [rev]; exact ⟨a, ha, hna⟩
        rw [hrev]
        have := hconst v y a hy ha
        simp only [Bool.true_eq_false, iff_false]
        exact fun h => hna (this.1 h)
      · have hrev : rev = false := by simp [rev]; push Not at hr; exact hr
        rw [hrev]
        simp only [iff_true]
        push Not at hr
        exact hr y hy
    | @tail x z _ hxz ih =>
      intro y hy
      have hzx : U z x := by
        rcases (hUD x z).1 hxz with h | h
        · exact (hUD z x).2 (Or.inr h)
        · exact (hUD z x).2 (Or.inl h)
      rw [hconst z y x hy hzx, ← agree_symm D E U hD hE hUD hUE hxz]
      exact ih z hxz
  refine ⟨rev, fun x hx y hy => ?_⟩
  have hk := key x hx y hy
  have h1 := (hUD x y).1 hy
  have a1 := hD x y; have a2 := hD y x
  unfold agree at hk
  cases hrv : rev
  · simp only [hrv, Bool.false_eq_true, if_false] at hk ⊢
    exact hk.2 trivial
  · simp only [hrv, if_true, Bool.true_eq_false, iff_false] at hk ⊢
    constructor
    · intro he; rcases h1 with h | h
      · exact absurd (Iff.intro (fun _ => h) (fun _ => he)) hk
      · exact h
    · intro h
      have hnd : ¬ D x y := a2 h
      by_contra hne
      exact hk (Iff.intro (fun he => absurd he hne) (fun hd => absurd hd hnd))

end

end EnrichedPropagation

namespace EnrichedModuleGluing

/-- Discordance of the position and value orders, as an undirected relation. -/
def discord {α β : Type*} [LinearOrder α] [LinearOrder β] (p : α → β) (a b : α) : Prop :=
  (a < b ∧ p b < p a) ∨ (b < a ∧ p a < p b)

/-- Concordance of the position and value orders, as an undirected relation. -/
def concord {α β : Type*} [LinearOrder α] [LinearOrder β] (p : α → β) (a b : α) : Prop :=
  (a < b ∧ p a < p b) ∨ (b < a ∧ p b < p a)

abbrev component {α : Type*} (r : α → α → Prop) := Relation.ReflTransGen r

section
variable {α β : Type*} [LinearOrder α] [LinearOrder β]
variable {p : α → β}

theorem discord_symm {a b : α} (h : discord p a b) : discord p b a :=
  h.symm

private theorem between_discord (hp : Function.Injective p) {a b z : α}
    (h : discord p a b) (haz : a < z) (hzb : z < b) :
    discord p a z ∨ discord p z b := by
  have hba : p b < p a := by
    rcases h with h | h
    · exact h.2
    · exact False.elim ((haz.trans hzb).asymm h.1)
  by_cases hza : p z < p a
  · exact Or.inl (Or.inl ⟨haz,hza⟩)
  · have hpaz : p a < p z := lt_of_le_of_ne (le_of_not_gt hza)
      (fun e => haz.ne (hp e))
    exact Or.inr (Or.inl ⟨hzb,hba.trans hpaz⟩)

/-- Distinct positions between members of one inversion component stay in that component. -/
theorem discord_component_between (hp : Function.Injective p) {a b z : α}
    (path : component (discord p) a b) (haz : a < z) (hzb : z < b) :
    component (discord p) a z := by
  by_contra hout
  have avoid (t : α) (ht : component (discord p) a t) : t < z := by
    induction ht with
    | refl => exact haz
    | @tail u v au uv hu =>
      rcases lt_trichotomy v z with h | rfl | h
      · exact h
      · exact False.elim (hout (au.tail uv))
      · rcases between_discord hp uv hu h with uz | zv
        · exact False.elim (hout (au.tail uz))
        · exact False.elim (hout ((au.tail uv).tail (discord_symm zv)))
  exact (avoid b path).asymm hzb

/-- Between values of one inversion component also stay in the component. -/
theorem discord_component_value_between (p : α ≃ β) {a b z : α}
    (path : component (discord p) a b) (haz : p a < p z) (hzb : p z < p b) :
    component (discord p) a z := by
  have swap (u v : α) (h : discord p u v) : discord p.symm (p u) (p v) := by
    simpa [discord, and_comm, or_comm] using h
  have swap' (u v : β) (h : discord p.symm u v) : discord p (p.symm u) (p.symm v) := by
    simpa [discord, and_comm, or_comm] using h
  have path' : component (discord p.symm) (p a) (p b) := path.lift p swap
  have back := (discord_component_between p.symm.injective path' haz hzb).lift p.symm swap'
  simpa [Function.onFun] using back

/-- Distinct position orders between members of an ascent component stay in it. -/
theorem concord_component_between (hp : Function.Injective p) {a b z : α}
    (path : component (concord p) a b) (haz : a < z) (hzb : z < b) :
    component (concord p) a z :=
  discord_component_between (α := α) (β := βᵒᵈ) (p := p) hp path haz hzb

/-- Between values of one ascent component also stay in the component. -/
theorem concord_component_value_between (p : α ≃ β) {a b z : α}
    (path : component (concord p) a b) (haz : p a < p z) (hzb : p z < p b) :
    component (concord p) a z := by
  have swap (u v : α) (h : concord p u v) : concord p.symm (p u) (p v) := by
    simpa [concord, and_comm] using h
  have swap' (u v : β) (h : concord p.symm u v) : concord p (p.symm u) (p.symm v) := by
    simpa [concord, and_comm] using h
  have path' : component (concord p.symm) (p a) (p b) := path.lift p swap
  have back := (concord_component_between p.symm.injective path' haz hzb).lift p.symm swap'
  simpa [Function.onFun] using back

/-- A pair in distinct inversion components is increasing. -/
theorem between_discord_components (hp : Function.Injective p) {a b : α}
    (hab : a < b) (h : ¬ component (discord p) a b) : p a < p b := by
  by_contra! h'
  have h'' : p b < p a := lt_of_le_of_ne h' (fun e => hab.ne (hp e.symm))
  exact h (.single (Or.inl ⟨hab,h''⟩))

/-- A pair in distinct ascent components is decreasing. -/
theorem between_concord_components (hp : Function.Injective p) {a b : α}
    (hab : a < b) (h : ¬ component (concord p) a b) : p b < p a :=
  between_discord_components (α := α) (β := βᵒᵈ) (p := p) hp hab h

end

open EnrichedOrientationForcing

variable {α : Type*}

theorem component_symm {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : component r a b) :
    component r b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (hsym _ _ h)

/-- The comparability graph for one of the two orders. -/
def comparable (p : Realization α) (c : Bool) (a b : α) : Prop :=
  before p c a b ∨ before p c b a

theorem component_cover_iff_comparable (p : Realization α) (c : Bool) (a b : α) :
    component (edge p c) a b ↔ component (comparable p c) a b := by
  constructor
  · apply Relation.ReflTransGen.mono
    intro u v h
    exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  · apply Relation.ReflTransGen.lift' id
    intro u v h
    rcases h with h | h
    · exact Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) u v (before_path p c u v h).to_reflTransGen
    · exact component_symm (fun _ _ h => edge_symm h)
        (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) v u (before_path p c v u h).to_reflTransGen)

theorem height_injective (p : Realization α) (c : Bool) : Function.Injective (height p c) := by
  cases c
  · intro a b h
    exact p.y_injective (neg_injective h)
  · exact p.y_injective

/-- A cover component is convex in the position order. -/
theorem cover_component_x_between (p : Realization α) (c : Bool) {a b z : α}
    (h : component (edge p c) a b) (haz : p.x a < p.x z) (hzb : p.x z < p.x b) :
    component (edge p c) a z := by
  let : LinearOrder α := LinearOrder.lift' p.x p.x_injective
  have hh : component (concord (height p c)) a b :=
    (component_cover_iff_comparable p c a b).1 h
  exact (component_cover_iff_comparable p c a z).2
    (concord_component_between (height_injective p c) hh haz hzb)

/-- A cover component is convex in the value order. -/
theorem cover_component_y_between (p : Realization α) (c : Bool) {a b z : α}
    (h : component (edge p c) a b) (haz : p.y a < p.y z) (hzb : p.y z < p.y b) :
    component (edge p c) a z := by
  let : LinearOrder α := LinearOrder.lift' p.y p.y_injective
  have h' := (component_cover_iff_comparable p c a b).1 h
  refine (component_cover_iff_comparable p c a z).2 ?_
  cases c
  · have heq : comparable p false = discord p.x := by
      funext u v
      apply propext
      change ((p.x u < p.x v ∧ -p.y u < -p.y v) ∨
        (p.x v < p.x u ∧ -p.y v < -p.y u)) ↔
        ((p.y u < p.y v ∧ p.x v < p.x u) ∨ (p.y v < p.y u ∧ p.x u < p.x v))
      simp [neg_lt_neg_iff, and_comm, or_comm]
    rw [heq] at h' ⊢
    exact discord_component_between p.x_injective h' haz hzb
  · have heq : comparable p true = concord p.x := by
      funext u v
      apply propext
      change ((p.x u < p.x v ∧ p.y u < p.y v) ∨ (p.x v < p.x u ∧ p.y v < p.y u)) ↔
        ((p.y u < p.y v ∧ p.x u < p.x v) ∨ (p.y v < p.y u ∧ p.x v < p.x u))
      simp [and_comm]
    rw [heq] at h' ⊢
    exact concord_component_between p.x_injective h' haz hzb

/-- A pair of points from different components of one color belongs to the opposite order. -/
theorem between_cover_components (p : Realization α) (c : Bool) {a b : α}
    (h : ¬ component (edge p c) a b) (hab : p.x a < p.x b) : before p (!c) a b := by
  rw [before_opp_iff]
  refine ⟨hab, ?_⟩
  rcases lt_trichotomy (height p c a) (height p c b) with hlt | heq | hgt
  · exact (h ((component_cover_iff_comparable p c a b).2 (.single (Or.inl ⟨hab,hlt⟩)))).elim
  · exact (hab.ne (congrArg p.x (height_injective p c heq))).elim
  · exact hgt

/-- If one cover color is disconnected, the other cover color is connected. -/
theorem opposite_connected_of_disconnected (p : Realization α) (c : Bool) {a b : α}
    (h : ¬ component (edge p c) a b) (u v : α) :
    component (edge p (!c)) u v := by
  have across {s t : α} (hd : ¬ component (edge p c) s t) :
      component (edge p (!c)) s t := by
    apply (component_cover_iff_comparable p (!c) s t).2
    rcases lt_trichotomy (p.x s) (p.x t) with hlt | heq | hgt
    · exact .single (Or.inl (between_cover_components p c hd hlt))
    · obtain rfl := p.x_injective heq
      exact (hd .refl).elim
    · have hd' : ¬ component (edge p c) t s := fun hc =>
        hd (component_symm (fun _ _ he => edge_symm he) hc)
      exact .single (Or.inr (between_cover_components p c hd' hgt))
  have reach (s : α) : component (edge p (!c)) a s := by
    by_cases hs : component (edge p c) a s
    · have hsb : ¬ component (edge p c) s b := fun hsb => h (hs.trans hsb)
      exact (across h).trans (component_symm (fun _ _ he => edge_symm he) (across hsb))
    · exact across hs
  exact (component_symm (fun _ _ he => edge_symm he) (reach u)).trans (reach v)

private theorem before_transfer (p q : Realization α) (c : Bool) (rev : α → Bool)
    (hconst : ∀ a b, edge p c a b → rev a = rev b)
    (hstep : ∀ a b, cover p c a b → if rev a then cover q c b a else cover q c a b)
    {a b : α} (h : before p c a b) :
    if rev a then before q c b a else before q c a b := by
  suffices haux : (if rev a then before q c b a else before q c a b) ∧ rev a = rev b by
    exact haux.1
  have hpath := before_path p c a b h
  clear h
  induction hpath with
  | @single v e =>
    have hq := hstep a v e
    refine ⟨?_, hconst _ _ (Or.inl e)⟩
    cases hr : rev a <;> simp only [hr, Bool.false_eq_true, if_true, if_false] at hq ⊢
    · exact hq.1
    · exact hq.1
  | @tail u v _ e ih =>
    have hs := hstep u v e
    have heq := hconst u v (Or.inl e)
    obtain ⟨ih, hu⟩ := ih
    rw [← hu] at hs
    refine ⟨?_, hu.trans heq⟩
    cases hr : rev a <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at ih hs ⊢
    · exact before_trans ih hs.1
    · exact before_trans hs.1 ih

/-- Reversing the covers of a monochromatic component reverses its entire order. -/
theorem before_switch_of_cover_switch (p q : Realization α) (c : Bool) (rev : α → Bool)
    (hgraph : ∀ a b, edge q c a b ↔ edge p c a b)
    (hconst : ∀ a b, edge p c a b → rev a = rev b)
    (hs : ∀ a b, cover q c a b ↔ if rev a then cover p c b a else cover p c a b)
    (a b : α) : before q c a b ↔ if rev a then before p c b a else before p c a b := by
  constructor
  · exact before_transfer q p c rev (fun u v h => hconst u v ((hgraph u v).1 h))
      (fun u v h => (hs u v).1 h)
  · intro h
    have step : ∀ u v, cover p c u v → if rev u then cover q c v u else cover q c u v := by
      intro u v huv
      have heq := hconst u v (Or.inl huv)
      cases hru : rev u
      · simpa [hru] using (hs u v).2 (by simpa [hru] using huv)
      · have hrv : rev v = true := heq.symm.trans hru
        simpa [hru] using (hs v u).2 (by simpa [hrv] using huv)
    cases hr : rev a
    · simp only [hr, Bool.false_eq_true, if_false] at h
      simpa [hr] using before_transfer p q c rev hconst step h
    · simp only [hr, if_true] at h
      have hc := (component_cover_iff_comparable p c b a).2 (.single (Or.inl h))
      have hcomponent (u v : α) (huv : component (edge p c) u v) : rev u = rev v := by
        induction huv with
        | refl => rfl
        | tail _ he ih => exact ih.trans (hconst _ _ he)
      have hrev := hcomponent b a hc
      simpa [hrev, hr] using before_transfer p q c rev hconst step h

theorem realizer_x (p : Realization α) (a b : α) :
    p.x a < p.x b ↔ before p true a b ∨ before p false a b := by
  simp only [before, height, if_true, Bool.false_eq_true, if_false, neg_lt_neg_iff]
  constructor
  · intro hx
    rcases lt_trichotomy (p.y a) (p.y b) with h | h | h
    · exact Or.inl ⟨hx,h⟩
    · exact (hx.ne (congrArg p.x (p.y_injective h))).elim
    · exact Or.inr ⟨hx,h⟩
  · exact fun h => h.elim And.left And.left

theorem realizer_y (p : Realization α) (a b : α) :
    p.y a < p.y b ↔ before p true a b ∨ before p false b a := by
  simp only [before, height, if_true, Bool.false_eq_true, if_false, neg_lt_neg_iff]
  constructor
  · intro hy
    rcases lt_trichotomy (p.x a) (p.x b) with h | h | h
    · exact Or.inl ⟨h,hy⟩
    · exact (hy.ne (congrArg p.y (p.x_injective h))).elim
    · exact Or.inr ⟨h,hy⟩
  · exact fun h => h.elim And.right And.right

/-- Each label belongs to its connected component in the chosen cover color. -/
def cover_component_setoid (p : Realization α) (c : Bool) : Setoid α where
  r := component (edge p c)
  iseqv := ⟨fun _ => .refl, fun h => component_symm (fun _ _ he => edge_symm he) h,
    fun h₁ h₂ => h₁.trans h₂⟩

open scoped Classical in
/-- Within selected inversion components, exchange the two rank orders.
Within selected ascent components, exchange and reverse both rank orders.
Every comparison outside a selected component stays unchanged. -/
theorem axis_switch_of_cover_switch (p q : Realization α) (flip : Bool) (rev : α → Bool)
    (hgraph : ∀ c a b, edge q c a b ↔ edge p c a b)
    (hconst : ∀ a b, component (edge p flip) a b → rev a = rev b)
    (hs : ∀ c a b, cover q c a b ↔
      if c = flip ∧ rev a = true then cover p c b a else cover p c a b)
    (a b : α) :
    (q.x a < q.x b ↔
      if rev a = true ∧ component (edge p flip) a b then
        (if flip then p.y b < p.y a else p.y a < p.y b)
      else p.x a < p.x b) ∧
    (q.y a < q.y b ↔
      if rev a = true ∧ component (edge p flip) a b then
        (if flip then p.x b < p.x a else p.x a < p.x b)
      else p.y a < p.y b) := by
  classical
  let selected (u v : α) := rev u = true ∧ component (edge p flip) u v
  have select_symm : selected b a ↔ selected a b := by
    have symm {u v : α} (h : selected u v) : selected v u :=
      ⟨(hconst u v h.2).symm.trans h.1, component_symm (fun _ _ e => edge_symm e) h.2⟩
    exact ⟨symm, symm⟩
  have opposite (u v : α) : before q (!flip) u v ↔ before p (!flip) u v := by
    apply (before_switch_of_cover_switch p q (!flip) (fun _ => false)
      (hgraph (!flip)) (fun _ _ _ => rfl) ?_ u v).trans
    · simp
    · intro s t
      have hst := hs (!flip) s t
      cases flip <;> simpa using hst
  have flipped (u v : α) : before q flip u v ↔
      if selected u v then before p flip v u else before p flip u v := by
    rw [before_switch_of_cover_switch p q flip rev (hgraph flip)
      (fun s t h => hconst s t (.single h)) (fun s t => by simpa using hs flip s t)]
    by_cases he : component (edge p flip) u v
    · simp [selected, he]
    · have hp : ¬ before p flip u v := fun h =>
        he ((component_cover_iff_comparable p flip u v).2 (.single (Or.inl h)))
      have hp' : ¬ before p flip v u := fun h =>
        he ((component_cover_iff_comparable p flip u v).2 (.single (Or.inr h)))
      simp [selected, he, hp, hp']
  change (q.x a < q.x b ↔ if selected a b then _ else _) ∧
    (q.y a < q.y b ↔ if selected a b then _ else _)
  by_cases hsel : selected a b
  · have hsel' := select_symm.mpr hsel
    cases flip <;> simp only [Bool.not_false, Bool.not_true] at opposite
    · simp only [hsel, if_true, Bool.false_eq_true, if_false, realizer_x q, realizer_y q,
        opposite, flipped, hsel', realizer_x p, realizer_y p, true_and]
    · simp only [hsel, if_true, realizer_x q, realizer_y q, opposite, flipped,
        realizer_x p, realizer_y p, or_comm, true_and]
  · have hsel' : ¬ selected b a := fun h => hsel (select_symm.mp h)
    cases flip <;> simp only [Bool.not_false, Bool.not_true] at opposite
    · simp only [hsel, if_false, realizer_x q, realizer_y q, opposite, flipped, hsel',
        realizer_x p, realizer_y p, true_and]
    · simp only [hsel, if_false, realizer_x q, realizer_y q, opposite, flipped,
        realizer_x p, realizer_y p, true_and]

end EnrichedModuleGluing

namespace EnrichedSigns

open EnrichedOrientationForcing

variable {α : Type*}

private theorem path_symm {p : Realization α} {c : Bool} {a b : α}
    (h : Relation.ReflTransGen (edge p c) a b) : Relation.ReflTransGen (edge p c) b a := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (edge_symm he)

/-- The sign of each oriented cover is constant on its monochromatic component. -/
theorem signs (p q : Realization α) (eqEdges : ∀ c a b, edge p c a b ↔ edge q c a b) :
    ∃ s : Bool → α → Bool,
      (∀ c a b, Relation.ReflTransGen (edge p c) a b → s c a = s c b) ∧
      ∀ c a b, cover q c a b ↔ if s c a then cover p c b a else cover p c a b := by
  classical
  have localPart (c : Bool) (v a b : α) (ha : edge p c v a) (hb : edge p c v b) :
      (cover p c v a ↔ cover p c v b) ↔ (cover q c v a ↔ cover q c v b) := by
    have hstep : fanStep p c v = fanStep q c v := by
      funext x y
      exact propext (by simp only [fanStep, eqEdges])
    rw [← fan_connected_iff p c v a b ha hb, ← fan_connected_iff q c v a b
      ((eqEdges _ _ _).mp ha) ((eqEdges _ _ _).mp hb), hstep]
  let block (c : Bool) : Setoid α := ⟨Relation.ReflTransGen (edge p c),
    ⟨fun _ => .refl, fun h => path_symm h, fun h k => h.trans k⟩⟩
  let cls (c : Bool) (a : α) := Quotient.mk (block c) a
  have prop (c : Bool) (v : α) := EnrichedPropagation.propagate
    (cover p c) (cover q c) (edge p c) (fun _ _ => cover_not_reverse)
    (fun _ _ => cover_not_reverse) (fun _ _ => Iff.rfl) (eqEdges c) (localPart c) v
  let s (c : Bool) (a : α) := (prop c (cls c a).out).choose
  refine ⟨s, ?_, ?_⟩
  · intro c a b hab
    have he : cls c a = cls c b := Quotient.sound hab
    simp only [s, he]
  · intro c a b
    by_cases he : edge p c a b
    · have ha : Relation.ReflTransGen (edge p c) (cls c a).out a :=
        Quotient.exact (Quotient.out_eq (cls c a))
      exact (prop c (cls c a).out).choose_spec a ha b he
    · have hn : ¬ cover q c a b := fun h => he ((eqEdges c a b).mpr (Or.inl h))
      have hn₁ : ¬ cover p c a b := fun h => he (Or.inl h)
      have hn₂ : ¬ cover p c b a := fun h => he (Or.inr h)
      simp [hn, hn₁, hn₂]

def turn (b : Bool) (q : Realization α) : Realization α := if b then reverse q else q

theorem normalized (p q : Realization α) (eqEdges : ∀ c a b, edge p c a b ↔ edge q c a b) :
    ∃ (h f : Bool) (rev : α → Bool),
      (∀ a b, Relation.ReflTransGen (edge p f) a b → rev a = rev b) ∧
      (∀ c a b, edge (turn h q) c a b ↔ edge p c a b) ∧
      ∀ c a b, cover (turn h q) c a b ↔
        if c = f ∧ rev a = true then cover p c b a else cover p c a b := by
  classical
  obtain ⟨s, hs, hcov⟩ := signs p q eqEdges
  obtain ⟨c₀, hall⟩ := exists_connected_color p
  by_cases hα : Nonempty α
  · let h := s c₀ hα.some
    have hglob (u : α) : s c₀ u = h := hs _ _ _ (hall u hα.some)
    let rev (a : α) := xor (s (!c₀) a) h
    refine ⟨h, !c₀, rev, fun a b hab => congrArg (fun t => xor t h) (hs _ _ _ hab), ?_, ?_⟩
    · intro c a b
      cases hb : h <;> simpa [turn, hb] using (eqEdges c a b).symm
    · intro c a b
      by_cases he : edge p c a b
      · have hsab := hs c a b (.single he)
        by_cases hc : c = c₀
        · subst c
          have ha := hglob a
          have hb := hglob b
          cases ht : h <;> rw [ht] at ha hb <;>
            cases c₀ <;> simp [turn, hcov, ha, hb]
        · have hf : c = !c₀ := by cases c <;> cases c₀ <;> first | rfl | exact (hc rfl).elim
          subst c
          cases hb : h <;> cases hx : s (!c₀) a <;>
            simp [turn, hb, hcov, rev, ← hsab, hx]
      · have no₁ : ¬ cover p c a b := fun v => he (Or.inl v)
        have no₂ : ¬ cover p c b a := fun v => he (Or.inr v)
        cases hb : h <;> simp [turn, hcov, no₁, no₂]
  · exact ⟨false, false, fun _ => false, fun a => (hα ⟨a⟩).elim,
      fun _ a => (hα ⟨a⟩).elim, fun _ a => (hα ⟨a⟩).elim⟩

end EnrichedSigns

namespace EnrichedPermutationTheorem

private def plot {n : ℕ} (p labels : Equiv.Perm (Fin n)) : EnrichedOrientationForcing.Realization (Fin n) where
  x a := (labels a).val
  y a := (p (labels a)).val
  x_injective := fun _ _ h => labels.injective (Fin.ext (Int.ofNat_inj.mp h))
  y_injective := fun _ _ h => labels.injective (p.injective (Fin.ext (Int.ofNat_inj.mp h)))

private theorem plot_x_lt {n : ℕ} (p labels : Equiv.Perm (Fin n)) (a b : Fin n) :
    (plot p labels).x a < (plot p labels).x b ↔ labels a < labels b := by
  simp [plot]

private theorem plot_y_lt {n : ℕ} (p labels : Equiv.Perm (Fin n)) (a b : Fin n) :
    (plot p labels).y a < (plot p labels).y b ↔ p (labels a) < p (labels b) := by
  simp [plot]

private theorem plot_before {n : ℕ} (p labels : Equiv.Perm (Fin n)) (c : Bool)
    (a b : Fin n) :
    EnrichedOrientationForcing.before (plot p labels) c a b ↔
      OMA.S_mo_434625.before p c (labels a) (labels b) := by
  cases c <;> simp [EnrichedOrientationForcing.before, EnrichedOrientationForcing.height,
    OMA.S_mo_434625.before, plot_x_lt, plot_y_lt]

private theorem plot_cover {n : ℕ} (p labels : Equiv.Perm (Fin n)) (c : Bool)
    (a b : Fin n) :
    EnrichedOrientationForcing.cover (plot p labels) c a b ↔
      OMA.S_mo_434625.cover p c (labels a) (labels b) := by
  simp only [EnrichedOrientationForcing.cover, OMA.S_mo_434625.cover, plot_before]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨t, hat, htb⟩
    exact ⟨labels t, hat, htb⟩
  · rintro ⟨t, hat, htb⟩
    exact ⟨labels.symm t, by simpa using hat, by simpa using htb⟩

private theorem plot_edge {n : ℕ} (p labels : Equiv.Perm (Fin n)) (c : Bool)
    (a b : Fin n) :
    EnrichedOrientationForcing.edge (plot p labels) c a b ↔
      OMA.S_mo_434625.visible p c (labels a) (labels b) := by
  simp only [EnrichedOrientationForcing.edge, OMA.S_mo_434625.visible, plot_cover]

private theorem turn_plot_x_lt {n : ℕ} (p labels : Equiv.Perm (Fin n)) (h : Bool)
    (a b : Fin n) :
    (EnrichedSigns.turn h (plot p labels)).x a < (EnrichedSigns.turn h (plot p labels)).x b
      ↔ OMA.S_mo_434625.orientedLT h (labels a) (labels b) := by
  cases h <;> simp [EnrichedSigns.turn, EnrichedOrientationForcing.reverse,
    OMA.S_mo_434625.orientedLT, plot_x_lt]

private theorem turn_plot_y_lt {n : ℕ} (p labels : Equiv.Perm (Fin n)) (h : Bool)
    (a b : Fin n) :
    (EnrichedSigns.turn h (plot p labels)).y a < (EnrichedSigns.turn h (plot p labels)).y b
      ↔ OMA.S_mo_434625.orientedLT h (p (labels a)) (p (labels b)) := by
  cases h <;> simp [EnrichedSigns.turn, EnrichedOrientationForcing.reverse,
    OMA.S_mo_434625.orientedLT, plot_y_lt]

theorem reconstruction : ∀ (n : ℕ) (p q labels : Equiv.Perm (Fin n)),
    (∀ red a b, OMA.S_mo_434625.visible p red a b ↔ OMA.S_mo_434625.visible q red (labels a) (labels b)) →
    OMA.S_mo_434625.relatedByReflections p q labels := by
  classical
  intro n p q labels hvisible
  let A := plot p (Equiv.refl (Fin n))
  let Z := plot q labels
  have hgraph (c : Bool) (a b : Fin n) :
      EnrichedOrientationForcing.edge A c a b ↔ EnrichedOrientationForcing.edge Z c a b := by
    simpa [A, Z, plot_edge] using hvisible c a b
  obtain ⟨h, f, rev, hconst, hgraph', hs⟩ := EnrichedSigns.normalized A Z hgraph
  let B := EnrichedModuleGluing.cover_component_setoid A f
  refine ⟨h, f, B, rev, ⟨?_, ?_⟩, hconst, ?_⟩
  · intro a t b hab hat htb
    exact EnrichedModuleGluing.cover_component_x_between A f hab
      ((plot_x_lt p (Equiv.refl _) a t).2 hat) ((plot_x_lt p (Equiv.refl _) t b).2 htb)
  · intro a b hne hab
    have cross := EnrichedModuleGluing.between_cover_components A f hne
      ((plot_x_lt p (Equiv.refl _) a b).2 hab)
    have cross' := ((plot_before p (Equiv.refl _) (!f) a b).1 cross).2
    cases f <;> simpa [OMA.S_mo_434625.orientedLT] using cross'
  · intro a b
    have H := EnrichedModuleGluing.axis_switch_of_cover_switch A
      (EnrichedSigns.turn h Z) f rev hgraph' hconst hs a b
    simp only [A, Z, turn_plot_x_lt, turn_plot_y_lt, plot_x_lt, plot_y_lt, Equiv.refl_apply] at H
    change (_ ↔ if rev a = true ∧ B.r a b then OMA.S_mo_434625.orientedLT f (p a) (p b) else a < b) ∧
      (_ ↔ if rev a = true ∧ B.r a b then OMA.S_mo_434625.orientedLT f a b else p a < p b) at H
    constructor
    · rintro ⟨hab, ha⟩
      simp only [hab, ha, and_self, if_true] at H
      exact H
    · intro hn
      have hn' : ¬ (rev a = true ∧ B.r a b) := fun ha => hn ha.symm
      simp only [hn', if_false] at H
      exact H

end EnrichedPermutationTheorem
