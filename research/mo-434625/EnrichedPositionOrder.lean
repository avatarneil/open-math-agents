import Mathlib

namespace EnrichedPositionOrder

/-- A red edge, oriented by the position order. -/
def red {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ p i < p j ∧ ¬ ∃ k, i < k ∧ k < j ∧ p i < p k ∧ p k < p j

private theorem path {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : i < j) (h' : p i < p j) : Relation.TransGen (red p) i j := by
  by_cases e : ∃ k, i < k ∧ k < j ∧ p i < p k ∧ p k < p j
  · obtain ⟨k, hik, hkj, hpk, hpk'⟩ := e
    exact (path p i k hik hpk).trans (path p k j hkj hpk')
  · exact .single ⟨h, h', e⟩
termination_by j.val-i.val
decreasing_by all_goals simp only [Fin.lt_def] at *; omega

theorem red_path_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    Relation.TransGen (red p) i j ↔ i < j ∧ p i < p j := by
  constructor
  · intro e
    induction e with
    | single e => exact ⟨e.1,e.2.1⟩
    | tail _ e ih => exact ⟨ih.1.trans e.1, ih.2.trans e.2.1⟩
  · rintro ⟨a,b⟩
    exact path p i j a b

/-- Once the position order is given, the red edges alone determine all values. -/
theorem recover_of_red {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : red p = red q) : p = q := by
  have cmp (i j : Fin n) : (i < j ∧ p i < p j) ↔ (i < j ∧ q i < q j) := by
    rw [← red_path_iff, ← red_path_iff, h]
  have order (i j : Fin n) (hij : p i < p j) : q i < q j := by
    rcases lt_trichotomy i j with e | e | e
    · exact ((cmp i j).mp ⟨e,hij⟩).2
    · exact False.elim (hij.ne (congrArg p e))
    · by_contra! rev
      have qne : q j ≠ q i := fun eq => e.ne (q.injective eq)
      exact hij.asymm ((cmp j i).mpr ⟨e,lt_of_le_of_ne rev qne⟩).2
  have strict : StrictMono (fun a => q (p.symm a)) := by
    intro a b hab
    exact order _ _ (by simpa)
  have hid := strict.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun hid (p i)).symm

end EnrichedPositionOrder
