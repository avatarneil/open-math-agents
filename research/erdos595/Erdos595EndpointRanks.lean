import Mathlib
set_option linter.style.haveILetI false

/-!
# Endpoint ranks for `Erdos595.erdos_595.R3.H1.R1.H1`

Exact criterion for when an abstract triple system `T : X → X → X → Prop` admits the
endpoint data `lo hi : X → I` (into an infinite well-order `I`) required by the shape clause

  `T x y z → lo x < hi x ∧ hi x < hi z ∧ lo y = lo x ∧ hi y = hi z ∧ lo z = hi x`.

Endpoint symbols are `X ⊕ X` (`inl x` = `lo x`, `inr x` = `hi x`).  The three equalities
generate a quotient `Pt T`; the two strict comparisons give a relation `Below T` on it.
Endpoints exist iff `Below T` is well-founded.  (For finite `X` this is just acyclicity, and
then `I = ℕ` suffices; in general the ranks are ordinals of the size of `X`.)
-/

namespace Erdos595EndpointRanks

/-- The equalities forced by the shape clause. -/
inductive Same {X : Type} (T : X → X → X → Prop) : X ⊕ X → X ⊕ X → Prop
  | lo_yx {x y z} : T x y z → Same T (.inl y) (.inl x)
  | hi_yz {x y z} : T x y z → Same T (.inr y) (.inr z)
  | lo_z {x y z} : T x y z → Same T (.inl z) (.inr x)

/-- Endpoint quotient. -/
def Pt {X : Type} (T : X → X → X → Prop) : Type := Quot (Same T)

/-- Strict comparisons forced by the shape clause: `Below T p q` means `p < q`. -/
inductive Below {X : Type} (T : X → X → X → Prop) : Pt T → Pt T → Prop
  | lo_hi {x y z} : T x y z → Below T (Quot.mk _ (.inl x)) (Quot.mk _ (.inr x))
  | hi_hi {x y z} : T x y z → Below T (Quot.mk _ (.inr x)) (Quot.mk _ (.inr z))

/-- The shape clause of `H1`. -/
def Shape {X I : Type} [LinearOrder I] (T : X → X → X → Prop) (lo hi : X → I) : Prop :=
  ∀ x y z, T x y z → lo x < hi x ∧ hi x < hi z ∧ lo y = lo x ∧ hi y = hi z ∧ lo z = hi x

/-- Any endpoint assignment factors through the quotient, strictly monotonically. -/
theorem wellFounded_of_shape {X I : Type} [LinearOrder I] [WellFoundedLT I]
    (T : X → X → X → Prop) (lo hi : X → I) (h : Shape T lo hi) :
    WellFounded (Below T) := by
  let val : X ⊕ X → I := Sum.elim lo hi
  let f : Pt T → I := Quot.lift val (by
    intro a b s
    cases s with
    | lo_yx t => exact (h _ _ _ t).2.2.1
    | hi_yz t => exact (h _ _ _ t).2.2.2.1
    | lo_z t => exact (h _ _ _ t).2.2.2.2)
  refine Subrelation.wf (r := InvImage (· < ·) f) ?_ (InvImage.wf f wellFounded_lt)
  intro p q b
  cases b with
  | lo_hi t => exact (h _ _ _ t).1
  | hi_hi t => exact (h _ _ _ t).2.1

/-- Conversely, ordinal ranks of the quotient give endpoints in an infinite well-order. -/
theorem shape_of_wellFounded {X : Type} (T : X → X → X → Prop)
    (wf : WellFounded (Below T)) :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Infinite I)
      (lo hi : X → I), Shape T lo hi := by
  classical
  have : IsWellFounded (Pt T) (Below T) := ⟨wf⟩
  let r : Pt T → Ordinal.{0} := IsWellFounded.rank (Below T)
  let o : Ordinal.{0} := Ordinal.omega0 + ⨆ p, Order.succ (r p)
  have bound (p : Pt T) : r p < o := by
    have h1 : r p < Order.succ (r p) := Order.lt_succ (r p)
    have h2 : Order.succ (r p) ≤ ⨆ q, Order.succ (r q) :=
      Ordinal.le_iSup (fun q => Order.succ (r q)) p
    exact lt_of_lt_of_le (h1.trans_le h2) le_add_self
  have inf : Infinite o.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_toType]
    calc Cardinal.aleph0 = Ordinal.omega0.card := Ordinal.card_omega0.symm
      _ ≤ o.card := Ordinal.card_le_card (le_self_add)
  let e : Pt T → o.ToType := fun p => Ordinal.ToType.mk ⟨r p, bound p⟩
  have mono {p q : Pt T} (b : Below T p q) : e p < e q := by
    have : r p < r q := IsWellFounded.rank_lt_of_rel b
    exact (Ordinal.ToType.mk (o := o)).strictMono (show (⟨r p, bound p⟩ : Set.Iio o) < ⟨r q, bound q⟩ from this)
  refine ⟨o.ToType, inferInstance, inferInstance, inf,
    fun x => e (Quot.mk _ (.inl x)), fun x => e (Quot.mk _ (.inr x)), ?_⟩
  intro x y z t
  refine ⟨mono (.lo_hi t), mono (.hi_hi t), ?_, ?_, ?_⟩
  · exact congrArg e (Quot.sound (.lo_yx t))
  · exact congrArg e (Quot.sound (.hi_yz t))
  · exact congrArg e (Quot.sound (.lo_z t))

/-- **Exact criterion.** -/
theorem endpoints_iff {X : Type} (T : X → X → X → Prop) :
    (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Infinite I)
      (lo hi : X → I), Shape T lo hi) ↔ WellFounded (Below T) := by
  constructor
  · rintro ⟨I, _, _, _, lo, hi, h⟩
    exact wellFounded_of_shape T lo hi h
  · exact shape_of_wellFounded T

/-- Finite case: well-foundedness is acyclicity, i.e. irreflexivity of the transitive closure. -/
theorem endpoints_iff_finite {X : Type} [Finite X] (T : X → X → X → Prop) :
    (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Infinite I)
      (lo hi : X → I), Shape T lo hi) ↔ ∀ p, ¬ Relation.TransGen (Below T) p p := by
  rw [endpoints_iff]
  have : Finite (Pt T) := Quot.finite _
  constructor
  · intro wf p c
    exact (WellFounded.transGen wf).irrefl.irrefl p c
  · intro acyc
    have : IsTrans (Pt T) (Relation.TransGen (Below T)) := ⟨fun _ _ _ => .trans⟩
    have : IsIrrefl (Pt T) (Relation.TransGen (Below T)) := ⟨acyc⟩
    have : IsStrictOrder (Pt T) (Relation.TransGen (Below T)) := {}
    exact Subrelation.wf (fun h => Relation.TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl _)

/-- Colour obstruction (pure endpoint version of `small_horizon`): in any `H1` witness,
the graph `lo x — hi x` of decision endpoints admits no `(ℕ → Bool)`-colouring that is
proper on the decisions occurring as first coordinates of triples.  In particular the
endpoint set must have cardinality `> 𝔠`. -/
theorem no_binary_code {X I : Type} [LinearOrder I] (T : X → X → X → Prop) (lo hi : X → I)
    (hard : ∀ d : X → ℕ, ∃ x y z, T x y z ∧ d x = d y ∧ d x = d z)
    (h : Shape T lo hi) (code : I → ℕ → Bool) :
    ∃ x, (∃ y z, T x y z ∨ T y x z ∨ T y z x) ∧ code (lo x) = code (hi x) := by
  classical
  by_contra! good
  let d : X → ℕ := fun x =>
    if hx : ∃ n, code (lo x) n ≠ code (hi x) n then hx.choose else 0
  have sep {x} (hx : ∃ y z, T x y z ∨ T y x z ∨ T y z x) :
      code (lo x) (d x) ≠ code (hi x) (d x) := by
    have ex : ∃ n, code (lo x) n ≠ code (hi x) n := by
      by_contra! s; exact good x hx (funext s)
    simpa [d, ex] using ex.choose_spec
  obtain ⟨x, y, z, t, xy, xz⟩ := hard d
  obtain ⟨-, -, ly, hy, lz⟩ := h x y z t
  have a := sep ⟨y, z, .inl t⟩
  have b := sep ⟨x, z, .inr (.inl t)⟩
  have c := sep ⟨x, y, .inr (.inr t)⟩
  rw [ly, hy, ← xy] at b
  rw [lz, ← xz] at c
  generalize code (lo x) (d x) = p at a b
  generalize code (hi x) (d x) = q at a b c
  generalize code (hi z) (d x) = s at b c
  cases p <;> cases q <;> cases s <;> simp_all

end Erdos595EndpointRanks
