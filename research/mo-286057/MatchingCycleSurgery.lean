import Mathlib

/-!
# An exactly k-wise uniform permutation with small matching components

Consider part (a) of MathOverflow 286057. Fix k ≥ 1 and an even number N
of vertices. For every fixed perfect matching R there is a distribution on
permutations with exactly uniform marginals on ordered tuples of up to k
distinct vertices such that every component of R ∪ π(R) has size at most
4⌊k/2⌋+2. Thus bounded-wise uniformity cannot guarantee even a single
component of positive linear size as N grows.

Here is the finite counting proof. Draw a uniform perfect matching B. The
two matchings form alternating even cycles; a common edge has length two,
with one edge of each color. Put d = ⌊k/2⌋+1. Keep every cycle of fewer than
d red edges. Partition the red edges of each other cycle into groups of
sizes d through 2d−1, and close each group into its own alternating cycle
using new blue edges. This is possible by ordering the red edges and
connecting the exit of one to the entrance of the next, cyclically. The
lemma bounded_parts below gives the required sizes. Call the result B₁.

For any edge-colored pattern on at most k labeled vertices, the number
of induced injective embeddings into (R,B) and (R,B₁) is equal.
To see this, first count unrestricted color-preserving homomorphisms
from any pattern F of that size. Identify any two vertices with a common
same-color neighbor: a homomorphism must identify them since each color
is a matching. This identification gives a bijection of homomorphism
sets. Loops force the count to zero. Remove duplicate edges of the same
color and repeat until each remaining connected component is an isolated
vertex, an alternating path, or an alternating even cycle (including a
red and a blue edge between the same two vertices). Components multiply.
Each isolated vertex or path gives N homomorphisms, since the starting
image determines the rest. A cycle of length 2j gives exactly the sum of
the sizes of the target cycles of lengths 2r with r dividing j. An
alternating walk advances around its target cycle, with no choice after
the first image. Since 2j ≤ k, only the preserved cycles contribute.
Thus all unrestricted homomorphism counts agree. Inclusion-exclusion over
equalities of pairs of labels and over the forbidden red and blue edges
gives the induced injective counts. Each term counts a homomorphism of
a pattern with possibly identified labels and with at most k vertices.

Now shuffle B₁ by a uniformly random automorphism of R to obtain D. Two
injective marked tuples with identical internal red-pair patterns are in
the same orbit under this group: match the touched red pairs, choosing
their orientations to fit the marked ends, then match and orient the unused
pairs arbitrarily. Consequently, for a fixed target tuple y with red
pattern A, the probability over the shuffle that y has blue pattern C is
the number of labeled induced embeddings of (A,C) divided by the number
of tuples with red pattern A. The equalities just proved and uniformity
of the original B imply that D has the same blue-pattern distribution on
each fixed tuple as a uniform perfect matching.

Finally, given D, choose π uniformly among the permutations carrying R
to D. For any fixed distinct source and target tuples x,y, the conditional
probability of π(x)=y is zero unless the red pattern on x equals the
D-pattern on y. If they agree it is the reciprocal of the number of tuples
with that pattern under D, by matching-automorphism transitivity. This
denominator depends only on N and the pattern. The unconditional probability
therefore agrees with the experiment using a uniform matching B, which
gives a uniform permutation (all transporters have the same size).
It is exactly 1/(N(N−1)⋯(N−t+1)) for tuple length t ≤ min(k,N).
All components have at most 2(2d−1) vertices by construction.

This argument concerns a fixed matching and one random image. In part (b)
two independent images give a relative permutation with an autocorrelation
law. No conclusion about that law follows from this construction alone.

The checked lemmas below cover the arithmetic of the surgery and the
closed-walk count on each alternating cycle. The counting and probabilistic
steps above are a mathematical proof in prose.
-/

namespace MatchingCycleSurgery

/-- A long cycle can be closed into cycles of any prescribed red-edge
counts in this list. For the last part use d plus the division remainder. -/
theorem bounded_parts (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    ∃ parts : List ℕ, parts.sum = n ∧ ∀ r ∈ parts, d ≤ r ∧ r ≤ 2*d-1 := by
  refine ⟨(d+n%d) :: List.replicate (n/d-1) d, ?_, ?_⟩
  · have hq : 0 < n / d := Nat.div_pos hn hd
    have split := Nat.mod_add_div n d
    have q : n / d = (n / d - 1) + 1 := by omega
    rw [q] at split
    simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul]
    rw [Nat.mul_add, Nat.mul_one] at split
    simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using split
  · intro r hr
    simp only [List.mem_cons] at hr
    have hm := Nat.mod_lt n hd
    rcases hr with rfl | hr
    · omega
    · have he := List.eq_of_mem_replicate hr
      omega

/-- After 2j steps around an alternating cycle of 2r vertices, a chosen
starting vertex is fixed precisely when the number of red steps is a
multiple of r. Each pair of steps advances one red edge. -/
theorem closed_iff_dvd (r j a : ℕ) (ha : a < r) :
    (a+j) % r = a ↔ r ∣ j := by
  constructor
  · intro h
    have hmod : a+j ≡ a [MOD r] := by
      change (a+j)%r = a%r
      simpa [Nat.mod_eq_of_lt ha] using h
    have e : j ≡ 0 [MOD r] := Nat.ModEq.add_left_cancel' a (by simpa using hmod)
    exact Nat.modEq_zero_iff_dvd.mp e
  · intro h
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.mod_eq_of_lt ha]

theorem long_cycle_has_no_short_closure {r j a k : ℕ}
    (h : k < 2*r) (hj : 2*j ≤ k) (hp : 0 < j) (ha : a < r) :
    (a+j)%r ≠ a := by
  intro e
  have d := (closed_iff_dvd r j a ha).mp e
  have := Nat.le_of_dvd hp d
  omega

end MatchingCycleSurgery
