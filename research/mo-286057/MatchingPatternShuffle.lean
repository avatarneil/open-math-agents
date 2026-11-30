import MatchingConfigurationLaw
import MatchingPatternCounts
import MatchingSymmetrization

/-!
# The matching shuffle preserves tuple-pattern probabilities

The numerator for a blue-pattern probability at a fixed tuple is a labelled
induced two-colour count. The denominator depends only on its red pattern.
-/

namespace MatchingPatternShuffle

open MatchingConfigurationLaw MatchingPatternCounts
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] {t : ℕ}
abbrev Stab (R : Matching V) := MulAction.stabilizer (Equiv.Perm V) R
abbrev RedOrbit (R : Matching V) (y : Marked V t) := MulAction.orbit (Stab R) y

def graph (R B : Matching V) (c : Bool) (v u : V) : Prop :=
  (if c then R.val v else B.val v) = u

noncomputable def probe (R : Matching V) (x y : Marked V t) : Pattern Bool t :=
  (offDiag Bool t).filter fun e =>
    if e.1 then R.val (y.embedding e.2.1) = y.embedding e.2.2
    else R.val (x.embedding e.2.1) = x.embedding e.2.2

theorem mem_redOrbit (R : Matching V) (y z : Marked V t) :
    z ∈ RedOrbit R y ↔ samePattern R R y z := by
  rw [← compatible_iff_pattern R R y z ⟨1, one_smul _ _⟩]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g.val, g.property, h⟩
  · rintro ⟨g, hg, hz⟩
    exact ⟨⟨g,hg⟩,hz⟩

omit [Fintype V] in
theorem induces_probe (R B : Matching V) (x y z : Marked V t) :
    IsInduced (graph R B) (probe R x y) z.embedding ↔
      samePattern R R y z ∧ samePattern R B x z := by
  constructor
  · intro h
    constructor
    · intro i j
      by_cases hij : i = j
      · subst j
        simp [R.property.2]
      · simpa [probe, offDiag, graph, hij] using h (true,i,j) hij
    · intro i j
      by_cases hij : i = j
      · subst j
        simp [R.property.2, B.property.2]
      · simpa [probe, offDiag, graph, hij] using h (false,i,j) hij
  · rintro ⟨hr,hb⟩ ⟨c,i,j⟩ hij
    cases c
    · simpa [probe, offDiag, graph, hij] using hb i j
    · simpa [probe, offDiag, graph, hij] using hr i j

private noncomputable def probeEquiv (R B : Matching V) (x y : Marked V t) :
    {z : RedOrbit R y // samePattern R B x z.val} ≃
      {f : Fin t → V // Function.Injective f ∧ IsInduced (graph R B) (probe R x y) f} where
  toFun z := ⟨z.val.val.embedding, z.val.val.embedding.injective,
    (induces_probe R B x y z.val.val).mpr ⟨(mem_redOrbit R y _).mp z.val.property,z.property⟩⟩
  invFun f := by
    let z : Marked V t := ⟨⟨f.val,f.property.1⟩⟩
    have h := (induces_probe R B x y z).mp f.property.2
    exact ⟨⟨z, (mem_redOrbit R y z).mpr h.1⟩,h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem orbit_count (R B : Matching V) (x y : Marked V t) :
    Nat.card {z : RedOrbit R y // samePattern R B x z.val} =
      indCount (graph R B) (probe R x y) := by
  classical
  rw [Nat.card_congr (probeEquiv R B x y)]
  simp [indCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Fintype V] in
theorem pattern_relabel (R B : Matching V) (g : Equiv.Perm V) (x z : Marked V t) :
    samePattern R (g • B) x (g • z) ↔ samePattern R B x z := by
  change (∀ i j, _ ↔ g (B.val (g.symm (g (z.embedding i)))) = g (z.embedding j)) ↔ _
  simp only [Equiv.symm_apply_apply, g.injective.eq_iff]
  rfl

theorem probability [DecidableEq V] (R B : Matching V) (x y : Marked V t) :
    (∑ g : Stab R, if samePattern R (g.val • B) x y then (1 : ℚ) else 0) /
      Nat.card (Stab R) =
    (indCount (graph R B) (probe R x y) : ℚ) / Nat.card (RedOrbit R y) := by
  classical
  let obs (D : Matching V) (z : RedOrbit R y) : ℚ :=
    if samePattern R D x z.val then 1 else 0
  have hi (g : Stab R) (D : Matching V) (z : RedOrbit R y) : obs (g • D) (g • z) = obs D z := by
    unfold obs
    change (if samePattern R (g.val • D) x (g.val • z.val) then _ else _) = _
    simp only [pattern_relabel]
  let y' : RedOrbit R y := ⟨y, MulAction.mem_orbit_self _⟩
  have hav := MatchingSymmetrization.orbit_average obs hi B y'
  have hcount : (∑ z : RedOrbit R y, obs B z) = (indCount (graph R B) (probe R x y) : ℚ) := by
    rw [← orbit_count]
    simp [obs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount] at hav
  simp only [Nat.card_eq_fintype_card]
  convert! hav using 1

theorem equal_shuffle [DecidableEq V] (R B D : Matching V) (x u : Marked V t)
    (he : indCount (graph R B) (probe R x u) = indCount (graph R D) (probe R x u)) :
    (∑ h : Stab R, if samePattern R (h.val • B) x u then (1 : ℚ) else 0) =
      ∑ h : Stab R, if samePattern R (h.val • D) x u then (1 : ℚ) else 0 := by
  have hn : (Nat.card (Stab R) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply (div_left_inj' hn).mp
  rw [probability, probability, he]

end MatchingPatternShuffle
