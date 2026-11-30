import Mathlib

/-! Connectivity of the three explicit affine-seed images in field coordinates. -/

namespace HelfgottTripleReach

open scoped CharTwo
variable {K : Type*} [Field K] [CharP K 2]
abbrev Layer (K : Type*) := K × K
abbrev Vertex (K : Type*) := ZMod 2 × Layer K

def rot (x : Layer K) : Layer K := (x.2,x.1+x.2)
def unrot (x : Layer K) : Layer K := (x.1+x.2,x.1)
def shear (a : K) (x : Layer K) : Layer K := (x.1+a*x.2,x.2)
def unitStep : Layer K := (1,0)

def next (a : K) (x : Layer K) : Layer K := unrot (shear a (rot (shear a x)))
def prev (a : K) (x : Layer K) : Layer K := shear a (unrot (shear a (rot x)))

@[simp] theorem rot_unrot (x : Layer K) : rot (unrot x) = x := by
  ext <;> simp [rot, unrot, add_right_comm]
@[simp] theorem unrot_rot (x : Layer K) : unrot (rot x) = x := by
  ext <;> simp [rot, unrot, add_left_comm]
@[simp] theorem shear_shear (a : K) (x : Layer K) : shear a (shear a x) = x := by
  ext <;> simp [shear]
@[simp] theorem next_prev (a : K) (x : Layer K) : next a (prev a x) = x := by simp [next,prev]
@[simp] theorem prev_next (a : K) (x : Layer K) : prev a (next a x) = x := by simp [next,prev]

omit [CharP K 2] in
private theorem next_add (a : K) (x y : Layer K) : next a (x+y) = next a x + next a y := by
  ext <;> simp [next,unrot,shear,rot] <;> ring
omit [CharP K 2] in
private theorem prev_add (a : K) (x y : Layer K) : prev a (x+y) = prev a x + prev a y := by
  ext <;> simp [prev,unrot,shear,rot] <;> ring
private theorem trace_sum (a : K) (x : Layer K) :
    next a x + prev a x = (a^2*x.1,a^2*x.2) := by
  ext <;> simp [next,prev,unrot,shear,rot] <;> ring_nf <;> simp

/-- Edges from layer zero to layer one in the three relabelings. -/
def Edge (a : K) (u v : Vertex K) : Prop :=
  ∃ x, u = (0,x) ∧ (v = (1,rot x) ∨ v = (1,shear a (rot (shear a x))) ∨
    v = (1,rot (x+unitStep)))

abbrev Reach (a : K) := Relation.EqvGen (Edge a)

omit [CharP K 2] in
private theorem base (a : K) (x : Layer K) : Reach a (0,x) (1,rot x) :=
  .rel _ _ ⟨x,rfl,Or.inl rfl⟩
private theorem next_reach (a : K) (x : Layer K) : Reach a (0,x) (0,next a x) := by
  have s : Reach a (0,x) (1,shear a (rot (shear a x))) := .rel _ _ ⟨x,rfl,Or.inr (Or.inl rfl)⟩
  apply s.trans _ _ _
  simpa [next] using (base a (next a x)).symm _ _
private theorem prev_reach (a : K) (x : Layer K) : Reach a (0,x) (0,prev a x) := by
  simpa using (next_reach a (prev a x)).symm _ _

def Movable (a : K) (v : Layer K) := ∀ x : Layer K, Reach a (0,x) (0,x+v)

omit [CharP K 2] in
private theorem step_movable (a : K) : Movable a unitStep := by
  intro x
  have s : Reach a (0,x) (1,rot (x+unitStep)) := .rel _ _ ⟨x,rfl,Or.inr (Or.inr rfl)⟩
  exact .trans _ _ _ s (.symm _ _ (base a (x+unitStep)))
omit [CharP K 2] in
private theorem add_movable {a : K} {u v : Layer K} (hu : Movable a u) (hv : Movable a v) :
    Movable a (u+v) := by
  intro x
  simpa [add_assoc] using Relation.EqvGen.trans _ _ _ (hu x) (hv (x+u))
private theorem next_movable {a : K} {v : Layer K} (h : Movable a v) : Movable a (next a v) := by
  intro x
  have s := Relation.EqvGen.trans _ _ _ (prev_reach a x) (h (prev a x))
  simpa [next_add] using Relation.EqvGen.trans _ _ _ s (next_reach a (prev a x+v))
private theorem prev_movable {a : K} {v : Layer K} (h : Movable a v) : Movable a (prev a v) := by
  intro x
  have s := Relation.EqvGen.trans _ _ _ (next_reach a x) (h (next a x))
  simpa [prev_add] using Relation.EqvGen.trans _ _ _ s (prev_reach a (next a x+v))
private theorem pow_movable {a : K} {v : Layer K} (h : Movable a v) (n : ℕ) :
    Movable a ((a^2)^n*v.1,(a^2)^n*v.2) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have s := add_movable (next_movable ih) (prev_movable ih)
    rw [trace_sum] at s
    simpa [pow_succ, mul_left_comm, mul_assoc, mul_comm] using s

theorem connected_of_generator {a : K} (ha : a ≠ 0)
    (gen : ∀ c : K, c ≠ 0 → ∃ n : ℕ, (a^2)^n = c) (u v : Vertex K) :
    Reach a u v := by
  have scale {x : Layer K} (hx : Movable a x) (c : K) :
      Movable a (c*x.1,c*x.2) := by
    by_cases hc : c = 0
    · subst c
      intro y
      rcases y with ⟨y,z⟩
      simpa [Prod.mk_add_mk] using (Relation.EqvGen.refl (r := Edge a) (0,(y,z)))
    · obtain ⟨n,rfl⟩ := gen c hc
      exact pow_movable hx n
  have axis (x : K) : Movable a (x,0) := by simpa [unitStep] using scale (step_movable a) x
  have other (y : K) : Movable a (0,y) := by
    have s := scale (next_movable (step_movable a)) (y/a)
    have k := add_movable (axis ((y/a)*(next a unitStep).1)) s
    simpa [next,unrot,shear,rot,unitStep,ha] using k
  have lower (x : Layer K) : Reach a (0,0) (0,x) := by
    simpa using add_movable (axis x.1) (other x.2) 0
  have allv (w : Vertex K) : Reach a (0,0) w := by
    obtain ⟨b,x⟩ := w
    rcases (show b = 0 ∨ b = 1 by decide +revert) with rfl | rfl
    · exact lower x
    · simpa using Relation.EqvGen.trans _ _ _ (lower (unrot x)) (base a (unrot x))
  exact .trans _ _ _ (.symm _ _ (allv u)) (allv v)

theorem exists_connected [Finite K] : ∃ a : K, ∀ u v : Vertex K, Reach a u v := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨a, ha⟩ := surjective_frobenius K 2 (g : K)
  change a^2 = (g : K) at ha
  refine ⟨a, connected_of_generator (fun h => g.ne_zero (by simpa [h] using ha.symm)) ?_⟩
  intro c hc
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 c hc))
  exact ⟨n, by simpa [ha] using congrArg (fun x : Kˣ => (x : K)) hn⟩

#print axioms exists_connected

end HelfgottTripleReach
