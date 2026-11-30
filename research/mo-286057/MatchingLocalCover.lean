import Mathlib

/-!
# Connected patterns in a long alternating cycle see only the universal cover

Reusable link for MathOverflow 286057(a) (`MatchingCycleSurgery`).

Colours are `Bool`.  A colour class of a perfect matching is an involution (the
partner map).  The bi-infinite alternating path is `ℤ` with partner maps `lineP c`;
the alternating cycle with `N = 2r` vertices is `ZMod N` with `cycP N c`.
(`c = true`: pairs `{2i, 2i+1}`; `c = false`: pairs `{2i+1, 2i+2}`.)

A pattern on `n` labels is an arbitrary finite set of directed coloured constraints
`(c, i, j)` (repeated labels, loops, parallel edges of both colours, closed walks
written on few labels, … are all allowed).  `f` is a homomorphism if `f j = σ c (f i)`
for each constraint; for an involutive partner map this is the same as
`MatchingPatternCounts.IsHom (fun c x y => y = σ c x)` (the relation is symmetric).

Main results, for a pattern `P` on `n` labels whose constraint graph is connected,
`N` even with `n < N`:

* `cycleCount_eq_lineCount`: the number of homs into the `N`-cycle sending the base
  label to `(a : ZMod N)` equals the number of homs into `ℤ` sending it to `a`.
  The right side does not mention `N`.
* `cycleCount_indep`: hence per-vertex counts agree for any two even `N, N' > n`.
* `lineCount_le_one`, `lineCount_eq_zero`: the common value is `0` or `1`, and it is
  the same for every base vertex.
* `homCount_cycle`: the total hom count into the `N`-cycle is `N * lineCount P i₀ 0`.

Proof: a hom is determined by its base value (colour classes are matchings, so walk
along the connected constraint graph).  A hom into the cycle has image of size
`≤ n < N`, so it misses some vertex `m`; the cycle minus `m` is an arc which lifts
isometrically to `ℤ`, giving the inverse of the projection `ℤ → ZMod N`.
No connectedness is needed for the lift, only for uniqueness.
-/

open Classical

namespace MatchingLocalCover

/-! ### Partner maps -/

/-- Step from `a` to its `c`-partner on the alternating line. -/
def step (c : Bool) (a : ℤ) : ℤ := if decide (a % 2 = 0) = c then 1 else -1

/-- `c`-partner on the bi-infinite alternating path `ℤ`. -/
def lineP (c : Bool) (a : ℤ) : ℤ := a + step c a

/-- `c`-partner on the alternating cycle `ZMod N`. -/
def cycP (N : ℕ) [NeZero N] (c : Bool) (x : ZMod N) : ZMod N :=
  x + ((step c (x.val : ℤ) : ℤ) : ZMod N)

lemma step_congr (c : Bool) {a b : ℤ} (h : a % 2 = b % 2) : step c a = step c b := by
  simp [step, h]

lemma step_cases (c : Bool) (a : ℤ) : step c a = 1 ∨ step c a = -1 := by
  unfold step; split_ifs <;> simp

lemma lineP_involutive (c : Bool) : Function.Involutive (lineP c) := by
  intro a
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> cases c <;>
    simp [lineP, step, h] <;> split_ifs <;> omega

lemma lineP_add_two_mul (c : Bool) (a t : ℤ) : lineP c (a + 2 * t) = lineP c a + 2 * t := by
  have : step c (a + 2 * t) = step c a := step_congr c (by omega)
  simp only [lineP, this]; ring

lemma lineP_one_sub (c : Bool) (a : ℤ) : lineP c (1 - a) = 1 - lineP c a := by
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> cases c <;>
    simp [lineP, step, h] <;> split_ifs <;> omega

lemma val_intCast_emod_two {N : ℕ} [NeZero N] (h2 : 2 ∣ N) (a : ℤ) :
    (((a : ZMod N).val : ℕ) : ℤ) % 2 = a % 2 := by
  rw [ZMod.val_intCast]
  exact Int.emod_emod_of_dvd a (by exact_mod_cast h2)

/-- The projection `ℤ → ZMod N` intertwines the partner maps. -/
lemma cycP_cast {N : ℕ} [NeZero N] (h2 : 2 ∣ N) (c : Bool) (a : ℤ) :
    cycP N c (a : ZMod N) = ((lineP c a : ℤ) : ZMod N) := by
  simp only [cycP, lineP, step_congr c (val_intCast_emod_two h2 a)]
  push_cast; rfl

lemma cast_val (N : ℕ) [NeZero N] (x : ZMod N) : (((x.val : ℕ) : ℤ) : ZMod N) = x := by
  simp

lemma cycP_involutive {N : ℕ} [NeZero N] (h2 : 2 ∣ N) (c : Bool) :
    Function.Involutive (cycP N c) := by
  intro x
  rw [← cast_val N x, cycP_cast h2, cycP_cast h2, lineP_involutive]

/-! ### Patterns and homomorphisms -/

/-- A pattern on `Fin n`: arbitrary directed coloured constraints. -/
abbrev Pattern (n : ℕ) := Finset (Bool × Fin n × Fin n)

/-- `f` is a homomorphism into the matchings given by the partner maps `σ`. -/
def IsHomP {V : Type*} (σ : Bool → V → V) {n : ℕ} (P : Pattern n) (f : Fin n → V) : Prop :=
  ∀ x ∈ P, f x.2.2 = σ x.1 (f x.2.1)

/-- Underlying (undirected) adjacency of the constraint graph. -/
def Adj {n : ℕ} (P : Pattern n) (i j : Fin n) : Prop := ∃ c, (c, i, j) ∈ P ∨ (c, j, i) ∈ P

/-- Every label is reachable from `i₀` in the constraint graph. -/
def ConnectedFrom {n : ℕ} (P : Pattern n) (i₀ : Fin n) : Prop :=
  ∀ j, Relation.ReflTransGen (Adj P) i₀ j

/-- Homomorphisms of a connected pattern into a union of matchings are determined by
the image of one label. -/
theorem hom_unique {V : Type*} (σ : Bool → V → V) (hσ : ∀ c, Function.Involutive (σ c))
    {n : ℕ} {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) {f g : Fin n → V}
    (hf : IsHomP σ P f) (hg : IsHomP σ P g) (h0 : f i₀ = g i₀) : f = g := by
  funext j
  induction hc j with
  | refl => exact h0
  | @tail i j _ hij ih =>
    obtain ⟨c, h | h⟩ := hij
    · rw [hf _ h, hg _ h, ih]
    · have e1 : f i = σ c (f j) := hf _ h
      have e2 : g i = σ c (g j) := hg _ h
      calc f j = σ c (σ c (f j)) := ((hσ c) _).symm
        _ = σ c (g i) := by rw [← e1, ih]
        _ = g j := by rw [e2, hσ c]

/-! ### Lifting along the arc avoiding a vertex -/

/-- Integer coordinate on the arc `ZMod N \ {m}`: `m.val + 1, …, m.val + N - 1`. -/
def arc {N : ℕ} [NeZero N] (m x : ZMod N) : ℤ := (m.val : ℤ) + ((x - m).val : ℤ)

lemma arc_cast {N : ℕ} [NeZero N] (m x : ZMod N) : ((arc m x : ℤ) : ZMod N) = x := by
  simp [arc]

lemma arc_step {N : ℕ} [NeZero N] (h2 : 2 ∣ N) (c : Bool) {m x : ZMod N}
    (hx : x ≠ m) (hy : cycP N c x ≠ m) : arc m (cycP N c x) = lineP c (arc m x) := by
  set s := step c (arc m x) with hs
  have hstep : step c (x.val : ℤ) = s := by
    rw [hs]; apply step_congr
    have := val_intCast_emod_two h2 (arc m x)
    rw [arc_cast] at this; exact this
  set u := x - m with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hx
  have hupos : 0 < u.val := by
    rcases Nat.eq_zero_or_pos u.val with h | h
    · exact absurd ((ZMod.val_eq_zero u).mp h) hu0
    · exact h
  have hult : u.val < N := ZMod.val_lt u
  have hdiff : cycP N c x - m = (((u.val : ℤ) + s : ℤ) : ZMod N) := by
    simp only [cycP, hstep, hu]; push_cast; simp; ring
  have hne : (((u.val : ℤ) + s : ℤ) : ZMod N) ≠ 0 := by
    rw [← hdiff]; exact sub_ne_zero.mpr hy
  have hval : (((cycP N c x - m).val : ℕ) : ℤ) = (u.val : ℤ) + s := by
    rw [hdiff, ZMod.val_intCast]
    have hs' := step_cases c (arc m x)
    rw [← hs] at hs'
    have hnd : ¬ (N : ℤ) ∣ ((u.val : ℤ) + s) := by
      intro hd; exact hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hd)
    have hlo : 0 < (u.val : ℤ) + s := by
      rcases hs' with h | h
      · omega
      · rcases (show (u.val : ℤ) + s = 0 ∨ 0 < (u.val : ℤ) + s by omega) with h0 | h0
        · exact absurd (by rw [h0]; exact dvd_zero _) hnd
        · exact h0
    have hhi : (u.val : ℤ) + s < N := by
      rcases hs' with h | h
      · rcases (show (u.val : ℤ) + s = N ∨ (u.val : ℤ) + s < N by omega) with h0 | h0
        · exact absurd (by rw [h0]) hnd
        · exact h0
      · omega
    exact Int.emod_eq_of_lt hlo.le hhi
  rw [show arc m (cycP N c x) = (m.val : ℤ) + (((cycP N c x - m).val : ℕ) : ℤ) from rfl,
    hval, lineP, ← hs]
  simp only [arc, ← hu]
  ring

/-! ### The bijection -/

/-- Homs into the line `ℤ` with base label sent to `a`. -/
abbrev LineHoms {n : ℕ} (P : Pattern n) (i₀ : Fin n) (a : ℤ) :=
  {g : Fin n → ℤ // IsHomP lineP P g ∧ g i₀ = a}

/-- Homs into the `N`-cycle with base label sent to `v`. -/
abbrev CycHoms (N : ℕ) [NeZero N] {n : ℕ} (P : Pattern n) (i₀ : Fin n) (v : ZMod N) :=
  {f : Fin n → ZMod N // IsHomP (cycP N) P f ∧ f i₀ = v}

/-- Per-vertex hom count into the universal cover (independent of `N`). -/
noncomputable def lineCount {n : ℕ} (P : Pattern n) (i₀ : Fin n) (a : ℤ) : ℕ :=
  Nat.card (LineHoms P i₀ a)

/-- Per-vertex hom count into the `N`-cycle. -/
noncomputable def cycleCount (N : ℕ) [NeZero N] {n : ℕ} (P : Pattern n) (i₀ : Fin n)
    (v : ZMod N) : ℕ :=
  (Finset.univ.filter fun f : Fin n → ZMod N => IsHomP (cycP N) P f ∧ f i₀ = v).card

/-- Projection of homs: no hypotheses beyond `2 ∣ N`. -/
def proj {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} (P : Pattern n) (i₀ : Fin n) (a : ℤ) :
    LineHoms P i₀ a → CycHoms N P i₀ (a : ZMod N) :=
  fun g => ⟨fun j => (g.1 j : ZMod N), fun x hx => by
    simp only; rw [g.2.1 x hx, cycP_cast h2], by simp only; rw [g.2.2]⟩

/-- Every hom into the `N`-cycle lifts, as soon as `n < N` (no connectedness needed). -/
theorem proj_surjective {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} (hn : n < N)
    (P : Pattern n) (i₀ : Fin n) (a : ℤ) : Function.Surjective (proj h2 P i₀ a) := by
  rintro ⟨f, hf, hf0⟩
  -- a vertex missed by `f`
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (ZMod N)).card := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_image_le
      _ = n := by simp
      _ < N := hn
      _ = _ := by simp [ZMod.card]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hmiss : ∀ j, f j ≠ m := fun j h => hm (by rw [← h]; simp)
  let g : Fin n → ℤ := fun j => a + (arc m (f j) - arc m (f i₀))
  have hdvd : (N : ℤ) ∣ a - arc m (f i₀) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [arc_cast, hf0]; simp
  have hg : IsHomP lineP P g := by
    intro x hx
    have e := hf x hx
    have hs := arc_step h2 x.1 (hmiss x.2.1) (by rw [← e]; exact hmiss x.2.2)
    rw [← e] at hs
    simp only [g, hs, lineP]
    have : step x.1 (a + (arc m (f x.2.1) - arc m (f i₀))) = step x.1 (arc m (f x.2.1)) := by
      apply step_congr
      obtain ⟨t, ht⟩ := hdvd
      obtain ⟨r, hr⟩ := h2
      have : a - arc m (f i₀) = 2 * ((r : ℤ) * t) := by rw [ht, hr]; push_cast; ring
      omega
    rw [this]; ring
  refine ⟨⟨g, hg, by simp [g]⟩, ?_⟩
  apply Subtype.ext
  funext j
  simp only [proj, g]
  push_cast
  rw [arc_cast, arc_cast, hf0]; ring

theorem proj_injective {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} {P : Pattern n} {i₀ : Fin n}
    (hc : ConnectedFrom P i₀) (a : ℤ) : Function.Injective (proj (N := N) h2 P i₀ a) := by
  intro g g' _
  apply Subtype.ext
  exact hom_unique lineP lineP_involutive hc g.2.1 g'.2.1 (by rw [g.2.2, g'.2.2])

/-- The universal-cover bijection. -/
noncomputable def coverEquiv {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} (hn : n < N)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) (a : ℤ) :
    LineHoms P i₀ a ≃ CycHoms N P i₀ (a : ZMod N) :=
  Equiv.ofBijective _ ⟨proj_injective h2 hc a, proj_surjective h2 hn P i₀ a⟩

lemma cycleCount_eq_card {N : ℕ} [NeZero N] {n : ℕ} (P : Pattern n) (i₀ : Fin n)
    (v : ZMod N) : cycleCount N P i₀ v = Nat.card (CycHoms N P i₀ v) := by
  rw [Nat.card_eq_fintype_card, cycleCount, Fintype.card_subtype]

/-- **Main lemma.** For a connected pattern on `n < N` labels (`N` even), the number of
homs into the alternating `N`-cycle with prescribed base image equals the number of homs
into the bi-infinite alternating path, which does not depend on `N`. -/
theorem cycleCount_eq_lineCount {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} (hn : n < N)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) (a : ℤ) :
    cycleCount N P i₀ (a : ZMod N) = lineCount P i₀ a := by
  rw [cycleCount_eq_card, lineCount]
  exact (Nat.card_congr (coverEquiv h2 hn hc a)).symm

/-- Independence of the cycle length. -/
theorem cycleCount_indep {N N' : ℕ} [NeZero N] [NeZero N'] (h2 : 2 ∣ N) (h2' : 2 ∣ N')
    {n : ℕ} (hn : n < N) (hn' : n < N') {P : Pattern n} {i₀ : Fin n}
    (hc : ConnectedFrom P i₀) (a : ℤ) :
    cycleCount N P i₀ (a : ZMod N) = cycleCount N' P i₀ (a : ZMod N') := by
  rw [cycleCount_eq_lineCount h2 hn hc, cycleCount_eq_lineCount h2' hn' hc]

/-! ### The common value is `0` or `1`, and the same at every base vertex -/

theorem lineCount_le_one {n : ℕ} {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀)
    (a : ℤ) : lineCount P i₀ a ≤ 1 := by
  have : Subsingleton (LineHoms P i₀ a) := ⟨fun g g' =>
    Subtype.ext (hom_unique lineP lineP_involutive hc g.2.1 g'.2.1 (by rw [g.2.2, g'.2.2]))⟩
  exact Finite.card_le_one_iff_subsingleton.mpr this

/-- Translation by an even integer is an automorphism of the coloured line. -/
noncomputable def shiftEquiv {n : ℕ} (P : Pattern n) (i₀ : Fin n) (a t : ℤ) :
    LineHoms P i₀ a ≃ LineHoms P i₀ (a + 2 * t) where
  toFun g := ⟨fun j => g.1 j + 2 * t, fun x hx => by
    simp only; rw [g.2.1 x hx, lineP_add_two_mul], by simp only; rw [g.2.2]⟩
  invFun g := ⟨fun j => g.1 j + 2 * (-t), fun x hx => by
    simp only; rw [g.2.1 x hx, lineP_add_two_mul], by simp only; rw [g.2.2]; ring⟩
  left_inv g := by apply Subtype.ext; funext j; simp only; ring
  right_inv g := by apply Subtype.ext; funext j; simp only; ring

/-- The reflection `a ↦ 1 - a` is an automorphism of the coloured line. -/
noncomputable def reflEquiv {n : ℕ} (P : Pattern n) (i₀ : Fin n) (a : ℤ) :
    LineHoms P i₀ a ≃ LineHoms P i₀ (1 - a) where
  toFun g := ⟨fun j => 1 - g.1 j, fun x hx => by
    simp only; rw [g.2.1 x hx, lineP_one_sub], by simp only; rw [g.2.2]⟩
  invFun g := ⟨fun j => 1 - g.1 j, fun x hx => by
    simp only; rw [g.2.1 x hx, lineP_one_sub], by simp only; rw [g.2.2]; ring⟩
  left_inv g := by apply Subtype.ext; funext j; simp only; ring
  right_inv g := by apply Subtype.ext; funext j; simp only; ring

/-- The per-vertex count on the line does not depend on the base vertex. -/
theorem lineCount_eq_zero {n : ℕ} (P : Pattern n) (i₀ : Fin n) (a : ℤ) :
    lineCount P i₀ a = lineCount P i₀ 0 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · have e : a = 0 + 2 * (a / 2) := by omega
    rw [lineCount, lineCount, e]
    exact (Nat.card_congr (shiftEquiv P i₀ 0 (a / 2))).symm
  · have e : a = 1 - (0 + 2 * (-(a / 2))) := by omega
    rw [lineCount, lineCount, e]
    exact ((Nat.card_congr (shiftEquiv P i₀ 0 (-(a / 2)))).trans
      (Nat.card_congr (reflEquiv P i₀ _))).symm

/-- Per-vertex counts into the cycle do not depend on the vertex or on `N`. -/
theorem cycleCount_eq_lineCount_zero {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} (hn : n < N)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) (v : ZMod N) :
    cycleCount N P i₀ v = lineCount P i₀ 0 := by
  have hv : (((v.val : ℕ) : ℤ) : ZMod N) = v := cast_val N v
  rw [← hv, cycleCount_eq_lineCount h2 hn hc, lineCount_eq_zero]

/-- Total hom count of a connected pattern into the alternating `N`-cycle,
`N = 2r > n`: it is `N` times a number in `{0,1}` independent of `N`. -/
theorem homCount_cycle {N : ℕ} [NeZero N] (h2 : 2 ∣ N) {n : ℕ} (hn : n < N)
    {P : Pattern n} {i₀ : Fin n} (hc : ConnectedFrom P i₀) :
    (Finset.univ.filter fun f : Fin n → ZMod N => IsHomP (cycP N) P f).card
      = N * lineCount P i₀ 0 := by
  have hsplit : (Finset.univ.filter fun f : Fin n → ZMod N => IsHomP (cycP N) P f).card
      = ∑ v : ZMod N, cycleCount N P i₀ v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f i₀) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [cycleCount, Finset.filter_filter]
  rw [hsplit, Finset.sum_congr rfl fun v _ => cycleCount_eq_lineCount_zero h2 hn hc v]
  simp [ZMod.card]

/-- Sanity check: on the 6-cycle, `true` pairs `{0,1},{2,3},{4,5}` and `false` pairs
`{1,2},{3,4},{5,0}`. -/
example : (List.range 6).map (fun i => (cycP 6 true (i : ZMod 6)).val) = [1, 0, 3, 2, 5, 4] ∧
    (List.range 6).map (fun i => (cycP 6 false (i : ZMod 6)).val) = [5, 2, 1, 4, 3, 0] := by
  decide

end MatchingLocalCover

#print axioms MatchingLocalCover.cycleCount_indep
#print axioms MatchingLocalCover.homCount_cycle
#print axioms MatchingLocalCover.lineCount_le_one
#print axioms MatchingLocalCover.cycleCount_eq_lineCount_zero
