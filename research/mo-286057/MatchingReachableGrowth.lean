import Mathlib

/-!
# The two-wise independent-image bound for general graphs

Let a graph on N ≥ 2 vertices have no isolated vertices. Choose a permutation
τ which cyclically enumerates the vertices in each connected component. It
has no fixed points. Its arcs are paths in the graph, regardless of which
edges it has. For an exactly two-wise uniform permutation π and distinct
vertices v,u, put θ=πτπ⁻¹. The chance θ(v)=u is 1/(N−1), by summing
the ordered-pair probabilities over the N pairs (x,τ(x)). Independent
successive relabelings can have different laws.

Start at one vertex and grow its reachable set S. For one new image take
S ∪ θ⁻¹(S), which is still inside the enlarged graph component. If the
complement C has size m, the expected new missing count equals m(m−1)/(N−1):
a vertex v in C stays missing when θ(v) is another member of C. This mean
is at most m²/N. A supported next relabeling therefore achieves missing
fraction at most the square of the old one. Repeating, the missing fraction
after ℓ independent images can be at most (1−1/N)^(2^ℓ) with strictly
positive probability. As (1−1/N)^N < exp(−1), ℓ = ⌈log₂(N log 10)⌉
suffices for a component strictly larger than 90% of N.

For N=2^h and uniform affine permutations of the binary vector space, a
fixed translation matching has independent translation matchings as its
images. Their components are cosets of the span of ℓ directions, and have
size at most 2^ℓ. The affine law is exactly three-wise uniform. Thus, for
exact strength two or three, log₂ N + O(1) is the worst-case threshold
along powers of two, even for the positive-probability interpretation.
The original author states a log-log upper bound with higher bounded-wise
uniformity. The argument here concerns the lower-strength regime.

The Lean results below concern the exact mean identity and the arithmetic
of iteration. The graph reduction and affine lower bound are given in prose.
-/

namespace MatchingReachableGrowth

open Finset

theorem expected_missing {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    (w : A → ℚ) (θ : A → V → V) (C : Finset V)
    (hpair : ∀ v u : V, (∑ a, if θ a v = u then w a else 0) =
      if u = v then 0 else 1 / ((Fintype.card V : ℚ) - 1)) :
    (∑ a, w a * ((C.filter (fun v => θ a v ∈ C)).card : ℚ)) =
      C.card * ((C.card : ℚ) - 1) / ((Fintype.card V : ℚ) - 1) := by
  classical
  by_cases he : C = ∅
  · simp [he]
  have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  let d : ℚ := 1 / ((Fintype.card V : ℚ) - 1)
  have hrow (a : A) :
      w a * ((C.filter (fun v => θ a v ∈ C)).card : ℚ) =
        ∑ v ∈ C, ∑ u ∈ C, if θ a v = u then w a else 0 := by
    simp only [Finset.natCast_card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := C), hpair]
  change (∑ v ∈ C, ∑ u ∈ C, if u = v then 0 else d) = _
  have hone (v : V) (hv : v ∈ C) :
      (∑ u ∈ C, if u = v then 0 else d) = ((C.card : ℚ) - 1) * d := by
    calc
      (∑ u ∈ C, if u = v then 0 else d) = ∑ u ∈ C.filter (· ≠ v), d := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun u _ => by by_cases h : u = v <;> simp [h])
      _ = _ := by
        simp [Finset.filter_ne', Finset.card_erase_of_mem hv, Nat.cast_sub (by omega : 1 ≤ C.card)]
  rw [Finset.sum_congr rfl hone]
  simp [d, div_eq_mul_inv, mul_assoc]

theorem iterated_missing {q : ℕ → ℚ} (hpos : ∀ i, 0 ≤ q i)
    (hsq : ∀ i, q (i+1) ≤ (q i)^2) (n : ℕ) : q n ≤ (q 0)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      q (n+1) ≤ (q n)^2 := hsq n
      _ ≤ ((q 0)^(2^n))^2 := by gcongr; exact hpos n
      _ = (q 0)^(2^(n+1)) := by rw [← pow_mul, pow_succ 2 n]

end MatchingReachableGrowth
