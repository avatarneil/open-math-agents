import MatchingPrescribedEdges
import MatchingEmbeddingMoment

/-! # The exact expectation of prescribed matching copies in central-binomial form -/

namespace MatchingUniformEmbeddingLaw

open MatchingActualProfile MatchingPrescribedEdges MatchingEmbeddingMoment
open scoped BigOperators Classical

noncomputable def copies {t m : ℕ} (C : Matching (Fin t × Bool)) (B : Matching (Fin m × Bool)) : ℕ :=
  (Finset.univ.filter fun e : RedEmb t m => ∀ x, B.1 (e.1 x) = e.1 (C.1 x)).card

theorem expected_copies {m t : ℕ} (ht : t ≤ m) (C : Matching (Fin t × Bool)) :
    (∑ B : Matching (Fin m × Bool), (copies C B : ℚ)) / Fintype.card (Matching (Fin m × Bool)) =
      MatchingProfileLaw.ratio m t := by
  classical
  unfold copies
  rw [← Nat.cast_sum, sum_card_compatible, card_matching_fin,
    ratio_eq_embedding_count m t ht]
  push_cast
  unfold matchings
  push_cast
  ring

end MatchingUniformEmbeddingLaw
