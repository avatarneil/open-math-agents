import Mathlib

/-! Transposing a skew-sum block across its main diagonal can change even
the number of visible blue edges. The permutations in one-based notation
are 4231 and 4312, obtained by transposing the final block 231. -/
namespace EnrichedWrongDiagonal

def blueForward {n : ℕ} (p : Fin n → Fin n) (i j : Fin n) : Bool :=
  decide (i < j ∧ p j < p i ∧ ¬ ∃ k, i < k ∧ k < j ∧ p j < p k ∧ p k < p i)

def blue {n : ℕ} (p : Fin n → Fin n) (i j : Fin n) : Bool :=
  blueForward p i j || blueForward p j i

def p : Fin 4 → Fin 4 := ![3,1,2,0]
def q : Fin 4 → Fin 4 := ![3,2,0,1]

theorem edge_counts :
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun s => blueForward p s.1 s.2)).card = 4 ∧
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun s => blueForward q s.1 s.2)).card = 3 := by
  decide +kernel

theorem no_blue_isomorphism :
    ¬ ∃ f : Fin 4 → Fin 4, Function.Injective f ∧ ∀ i j, blue p i j = blue q (f i) (f j) := by
  decide +kernel

end EnrichedWrongDiagonal
