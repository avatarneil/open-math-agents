import Mathlib

/-!
# Fixed cells: an explicit admissible bad law for every bounded `H` (MO 286057(b))

Research note. Sources read: the MathOverflow question 286057 (via the Stack Exchange API),
`HelfgottProjectionWalk` (Theorems 1–3, Proposition 5), `MatchingCycleSurgery`,
`MatchingSurgeryLaw`, the headers of `MatchingIndependentSupport` and `MatchingPartialTrace`,
and §1 of `HelfgottAlgebraicImages`. The prose gives written proofs. Lean checks the
arithmetic: completion room, witness scaling, the relative-error assembly, the bipartite edge
count and the common-edge mean. Numerical companion: `HelfgottFixedCells.py`. It runs in
about a minute, and every number quoted below comes from its output.

**The question.** `Γ` is a graph on `Ω` with no isolated vertex; take `Γ = M`, a perfect
matching. A "random permutation" is a law with
`P(π u = z) ∈ ((1−ε)/(N)_t, (1+ε)/(N)_t)` for all distinct `t`-tuples with `t ≤ k = 100`,
where `ε > 0` is small and fixed. Part (b) asks for the least `ℓ` such that, for independent
such `π_i`, the union `π₁M ∪ ⋯ ∪ π_ℓM` has a component with more than `0.9N` vertices with
positive probability.

**Answer to the question asked here.** Yes, for fixed `ε > 0` and large `N`, with relative
error `O_{s,k}(1/N)`. Exactness (`ε = 0`) is not obtained for `s ≥ 3`. The question has
`ε > 0`, so this is not needed there.

* **Theorem 4.** Fix `s ≥ 2`, `k ≥ 2` and `ε > 0`. There are `C(s,k) = O(k s^{k+2})` and
  `N₀(s,k,ε)` with the following property. For every `N ≥ N₀` and every graph `H` on `N`
  vertices whose components all have exactly `s` vertices, there is an explicit permutation law
  that satisfies the `k`-tuple hypothesis with error `ε`, and under which every component of
  `H ∪ πM` has at most `C(s,k)` vertices, almost surely. For `s = 2` this is the alternating
  cycle surgery of `MatchingCycleSurgery`, and there the law is exact.
* Through Proposition 5 of `HelfgottProjectionWalk`: for every fixed `ε > 0` and large `N`, no
  one-step certificate, signed or positive, certifies a component larger than `C(s,k)` from the
  state "all components of `H` have size `s`". The scale `log C ≍ k log s` is the scale
  `log S* = 3m log(s+t) + O(1)` of the positive Theorem 3. So signed certificates gain at most
  a constant factor in the exponent. This settles the open case that Proposition 5 left.
* **Corollary 7 (adaptive adversary, sketch).** Suppose the law of `π_{j+1}` may depend on
  `H_j = π₁M ∪ ⋯ ∪ π_jM`. Then components stay of size at most `S_j` with
  `log S_{j+1} = O(k) log S_j + O(log(1/ε))`. So `ℓ ≥ log_{O(k)} ln N − O_ε(1)`, the same order
  as the upper bound `log_{⌊k/4⌋+1} ln N + C`.
* **Proposition 6 (what independence forbids).** Suppose one image law has support invariant
  under the stabiliser `W(P) = S_s ≀ S_h` of some partition `P` into `s`-cells. For `s = 2`
  this is `Aut(R)` for a matching `R`, the shuffle used in part (a) and in Theorem 4. Then
  together with *any* second admissible image the union is a Hamiltonian cycle with positive
  probability. So `ℓ* = 2` for every family of laws that contains such a symmetrised law. Every
  construction that beats `ℓ = 2` must use unsymmetrised, design-type supports in all of its
  images.

So the fixed-adversary obstruction is complete. The independent-union question is untouched
by it: by Proposition 6 it is exactly a question about product supports of non-symmetric
designs. That is the territory of the independent-pair-design and algebraic-family efforts.

## 0. Setting and the reduction to the configuration model

`V` has `N = hs` points, split by `P` into `h` cells of size `s`. These are the components
of `H`; only the partition matters, because the components of `H ∪ B` are those of `P ∪ B`. A
perfect matching `B` of `V` is a pairing of the `N` *half-edges*. So `(P, B)` is a
configuration-model multigraph `G_B` of degree `s` on the cells, with loops and multiple
edges, and its components are the components of `H ∪ B`. `Γ(B)` is the incidence graph of
`HelfgottProjectionWalk` with `t = 1`: vertex nodes, cell nodes, membership edges and
`B`-edges. A *pattern* `F` is a finite graph of the same kind. Its vertex nodes each have one
membership edge and at most one `B`-edge, and its cell nodes have degree at most `s`. Write
`D = ⌊k/2⌋`.

**Lemma 1 (reduction).** Let `W = S_s ≀ S_h` be the stabiliser of `P`. Let `Q` be a
`W`-invariant law on matchings, and lift it to `π` as in Proposition 5 (`π = στ`, `σ` carrying
`M` to `B`, `τ` uniform in the centraliser of `M`). Then `π` satisfies the `k`-tuple
hypothesis with error `ε` iff, for every two-structure pattern `K = (σ, p)` on `t ≤ k`
labelled points, `E_Q ind_K ∈ [(1−ε) E_U ind_K, (1+ε) E_U ind_K]`. Here `σ` is a partition of
`[t]` into blocks of size at most `s`, `p` is a partial matching of `[t]`, `U` is the uniform
matching, and `ind_K(B)` counts the injective `t`-tuples whose same-cell relation is exactly
`σ` and on which `B` restricts to exactly `p`.

*Proof.* Proposition 5 turns `P(πu = z)` into `Q(B|_z = p(u))/c(p(u))`, and likewise for `U`.
`W` acts transitively on tuples with a given same-cell relation. So for a `W`-invariant `Q`,
`Q(B|_z = p)` is `E_Q ind_{(σ(z),p)}` divided by the size of that orbit, and the same holds
for `U`. ∎

The final law is therefore: build `B₁` from a uniform `B`, shuffle by a uniform `g ∈ W`, and
lift. Shuffling by `W` keeps the component sizes of `P ∪ B₁`.

## 1. Pattern counts are local to short cycles

Let `T` be the universal cover of any `Γ(B)`. It is the same tree for all `B`, because every
cell has size `s`. For a connected pattern `F` rooted at a vertex node, let `κ_F` be the number
of rooted homomorphisms into `T`.

**Lemma 2 (hom identity).** Let `F` be connected with at most `k` vertex nodes. For every
configuration `X` on `h` cells of size `s`,
`hom(F, X) = N κ_F + Σ_J β_{F,J} · sub(J, X)`. The sum is over isomorphism types `J` of
connected subgraphs of incidence graphs that contain a cycle and have at most `k` vertex
nodes. `β_{F,J}` is the number of surjective homomorphisms `F ↠ J` that do not lift to the
universal cover of `J`, and `sub(J, X)` is the number of subgraphs of `Γ(X)` isomorphic to `J`.

*Proof.* As in Theorem 1 of `HelfgottProjectionWalk`, composing with the covering map is a
bijection from rooted homomorphisms into `(T, x̃)` onto the *liftable* rooted homomorphisms
into `(Γ(X), x)`. So the liftable ones number `N κ_F` in total. A non-liftable homomorphism
maps some cycle of `F` to a closed walk that is not null-homotopic, so its image `J` contains
a cycle. Liftability depends only on `J`, because `π₁` of a subgraph injects into `π₁` of a
graph. So the non-liftable homomorphisms with image a fixed copy of `J` number `β_{F,J}`. ∎

**Corollary.** A cycle of `J` with `ℓ` cells uses `2ℓ ≤ k` vertex nodes, so `ℓ ≤ D`. Every
cell of `J` is within cell distance `D` of that cycle. Let `S*(X)` be the set of cells on a
cycle of length at most `D`, and let `R_D(X)` be the sub-configuration on the cells within
distance `D` of `S*(X)`: all their half-edges, and the pairs between two such cells. Then
`sub(J, X) = sub(J, R_D(X))`. Next, `ind_K` is a fixed polynomial in `N` and the `hom(F, ·)` of
connected `F` with at most `k` vertex nodes. To see this, use inclusion–exclusion over the
forbidden pairs and the cell merges, then Möbius inversion over vertex identifications, then
multiplicativity of `hom` over the components of a pattern. Hence:
**`ind_K(X)` depends only on `N` and on `R_D(X)` up to isomorphism, for every `K` with at
most `k` points.**

For `s = 2`, `R_D` is just the union of the cycles of length at most `D`. So Lemma 2 contains
the counting step of `MatchingCycleSurgery`.

**Lemma 2′ (ball version, used for unequal cells).** Rooted counts of connected `F` with at
most `k` vertex nodes depend only on the rooted cell ball of radius `D`, because the image of
`F` stays within distance `D` of the root. So `hom(F, X) = hom(F, X₁)` whenever some bijection
of half-edges preserves the isomorphism types of rooted `D`-balls. This needs no
homogeneity of cell sizes.

## 2. The surgery

**Lemma 3.** Let `X` be a configuration. Suppose every component `Q` of `R = R_D(X)` has at
most `b` cells, and that `Σ_Q (|Q| + d_Q + r₀ + 1) ≤ h/2`. Here `d_Q` is the number of dangling
half-edges of `Q` (half-edges whose partner is outside `R`), and `r₀ = 10 s^D`. Then there is
a configuration `X₁` such that

* `R_D(X₁) = R_D(X)` literally (same cells, same pairs, same short cycles), so
  `ind_K(X₁) = ind_K(X)` for every `K` with at most `k` points;
* every component of `X₁` has at most `b + sb + 2r₀ + 2` cells.

*Construction.* (i) Keep every pair of `X` between two `R`-cells. (ii) Give every dangling
half-edge of `R` its own fresh *buffer* cell, paired to one half-edge of that cell. (iii) For
each `Q`, form a chunk from `Q`, its buffer cells, and `r₀` (or `r₀ + 1`, for parity) further
fresh cells. Split the remaining fresh cells into chunks of `r₀` to `2r₀ + 1` cells, with an
even number of cells when `s` is odd. (iv) Complete each chunk, pairing its free half-edges, so
that *every cycle through a non-`R` pair has length greater than `D`*. Do this by the greedy
procedure of Theorem 2 of `HelfgottProjectionWalk`, with `g = D` and cell distances. (A) If two
unmatched half-edges are at distance at least `g`, pair them. (B) Otherwise all unmatched
half-edges lie in one ball of radius `g − 1`, so there are at most `2 s^g` of them. Pick
unmatched `u, v` and a pair `xy` that was added in step (iv), with `x, y` outside
`Ball(u, g) ∪ Ball(v, g)`. Replace it by `ux, vy`. The excluded half-edges number at most
`8 s^{g+1}`. The free matched ones number at least `s r₀ − 2s^g`. So `s r₀ = 10 s^{g+1}`
leaves room (`completion_room`). Only pairs added in (iv) are ever deleted, so `R` and the
buffer pairs survive. The cycle-length checks are those of Theorem 2, and they use only the
invariant for the deleted pair `xy`, which is a step-(iv) pair. `HelfgottFixedCells.py`
implements a randomised version: random pairing, then switchings.

*Verification.*
(1) A cycle through a buffer pair passes through a buffer cell. That cell's other pairs are
step-(iv) pairs, so the cycle has length greater than `D`. Hence the cycles of length at most
`D` in `X₁` are exactly the short cycles of `X`, all of which lie in `R`.
(2) Dangling half-edges sit on cells at distance exactly `D` from `S*`. So a path in `X₁` that
starts on `S*` needs `D` steps inside `R` before it can leave `R`. Hence the cells within
distance `D` of `S*` in `X₁` are exactly the cells of `R`.
(3) No step-(iv) pair joins two `R`-cells, because every dangling half-edge is taken by its
buffer. So the pairs among `R`-cells are those of `X`. ∎

The script checks the conclusion literally for `s = 2,3,4,5` and `k = 4,6,8`. It checks by
brute force that `hom(F, B) = hom(F, B₁)` for 65 random connected patterns with at most 6
vertex nodes. A cycle-free filler differs on all 32 cyclic ones, so the test has teeth. It
also checks that `tr A^j` agrees for `j ≤ D` and not beyond. For example, `s = 3, k = 8,
N = 120000` gives `[2, 120006, 26, 600070 | 242 vs 3442]`. The largest component stays flat
as `N` grows: 774, 594 and 864 vertices for `N = 3·10⁴, 1.2·10⁵, 4.8·10⁵`, with
`s = 3, k = 6`.

## 3. Theorem 4: relative error `O(1/N)`

Put `b = 2k s^{2D}` and `T_N = h/(2(b(1+s) + r₀ + 1))`. Call `B` *nice* if every component of
`R_D(B)` has at most `b` cells and `R_D(B)` has at most `T_N` components. Let `F₀` be a fixed
configuration made of chunks with no cycle of length at most `D` (Theorem 2 of
`HelfgottProjectionWalk`). **The law:** draw `B ~ U`. If `B` is nice, let `B₁` be the surgery
of Lemma 3; otherwise let `B₁ = F₀`. Then shuffle by `W` and lift. Every component has at most
`C = s(b + sb + 2r₀ + 2) = O(k s^{2D+2})` vertices.

**Error.** For each `K`,
`E_Q ind_K = E_U ind_K − E_U[ind_K(B); not nice] + ind_K(F₀) P(not nice)`.
This is exact, because nice `B` keep `ind_K` by Lemma 3. By `relative_assembly` it suffices to
prove two bounds:
(a) `E_U[ind_K; not nice] ≤ (A/N) E_U ind_K`;
(b) `ind_K(F₀) P(not nice) ≤ (A/N) E_U ind_K`.

*Witnesses.* Fix the pairs `E` that a copy of `K` prescribes (`|E| ≤ k/2`), and let `T_E` be
the set of cells it touches. Conditionally on `E ⊆ B`, the rest `B' = B ∖ E` is a uniform
matching of the other `N − 2|E|` half-edges. A *relative witness* is a connected set `W` of at
most `5k` pairs of `B'` with `|W| ≥ |cells(W) ∖ T_E| + 1`. The expected number of relative
witnesses is at most `A(s,k) N^{c'} N^{−|W|} ≤ A/N`, where `c' = |cells(W) ∖ T_E|`
(`witness_scaling`; each prescribed pair costs at most `2/N` by `pairs_prob_le`).

*Claim.* If there is no relative witness, then every component of `R_D(B)` has at most `b`
cells, and the number of components is at most `k/2` plus the number of short cycles of `B'`.
*Proof.* A short cycle `Z` of `B'` within distance `3D + 1` of `T_E` gives a witness: `Z`
together with a shortest path to `T_E`. A component containing two short cycles, or whose
`D`-region contains a second cycle, gives a witness of excess 2 with at most `5D + 2` pairs. So
the short cycles near `T_E` all use pairs of `E`. Their `D`-regions lie within `2D` of `T_E`,
and the regions of the other short cycles lie at distance at least `2D + 2` from `T_E`. A far
component therefore has one cycle and at most `2D s^D` cells. A near component lies within
`2D` of `T_E`, so it has at most `2k s^{2D} = b` cells. ∎

The expected number of short cycles is at most `A'(s,k)`. Markov gives
`P(more than T_N − k/2 of them | E) = O(1/N)`, since `T_N ≍ N`. So
`P(not nice | E ⊆ B) ≤ A/N`. The induced event has conditional probability at least
`1 − k²/N` given `E ⊆ B`, and this gives (a). For (b): if `K` has a cycle, then
`ind_K(F₀) = 0`. If `K` is a forest with `c` components, then `ind_K(X) ≤ s^k N^c` for every
`X`, while `E_U ind_K ≥ (2s)^{−2k} N^c / 2`. Combined with `P(not nice) ≤ A/N`, this gives (b).
So the relative error is at most `A(s,k)/N`, and `N₀ = A/ε`. ∎

*Exactness.* For `s = 2`, `R_D` is a union of short cycles and is always nice, so the law is
exact. That is part (a). For `s ≥ 3` the defect is the event of a large or multicyclic cluster,
of probability `Θ(1/N)`. The script measures the mean number of two-cycle clusters at
0.53, 0.10, 0.033 and 0 for `h = 2000, 8000, 32000, 128000`. An exact law would have to
reproduce, with bounded components, the rare clusters' contributions to the sub-counts. By
Proposition 5 this is the `ε = 0` signed-certificate question. It stays open here and is not
needed for the question as posed.

## 4. Unequal cells and the adaptive chain (Corollary 7, sketch)

For Corollary 7, run Lemma 3 with Lemma 2′ in place of Lemma 2. Seed `S*` with the cells on
cycles of length at most `2D + 1` and with a bounded set of *exceptional* cells of other
sizes. Take `R` to be the cells within `2D` of `S*`, and require new cycles of length at least
`2D + 2`. Near cells keep their `D`-balls literally, and all other balls are regular trees.
The script's "ball mode" checks this. The adversary can keep the state in this form, with all
components of the same size except at most `m_j` exceptional ones. To do so it makes every
fresh chunk connected (switchings between far edges of two components create no short cycle)
and adds `#clusters ≤ T(ε)` to niceness, which costs `ε/3`. All constants are polynomial in
the current scale, with exponent `O(k)`, and in `1/ε`. That gives the stated recursion. For
general `H` with components of size at most `C`, the cruder packing into cells of size
`lcm(1..C)` plus one exceptional cell also works, but with tower-type constants.

## 5. Proposition 6: symmetrised images give `ℓ = 2`

Let `P` partition `V` into cells of size `s`, and let `S₁ = supp(B₁)` be `W(P)`-invariant.
Suppose `S₁` and `S₂` contain `b₁` and `b₂` such that every component of `P ∪ b_i` contains
at least 2 cells. Admissible laws contain such elements: for `s = 2` the expected number of
closed cells is `(N/2)(1+ε)/(N−1) < 1` (`common_edge_mean_lt_one`). For even `s ≥ 4` it is
`O(N^{1−s/2})`, and for odd `s` no cell can close. Then some `g ∈ W(P)` makes `g b₁ ∪ b₂` a single cycle. So for independent images,
`P(B₁ ∪ B₂ connected) ≥ P(B₁ = g b₁) P(B₂ = b₂) > 0`.

*Proof.* The components of `P ∪ b₁` (`L` of them) and of `P ∪ b₂` (`R` of them) each contain
at least 2 of the `h` cells, so `L + R ≤ h ≤ h + 1` (`bipartite_room`). Choose a connected
bipartite multigraph with these cell counts as degrees. Pick a tree with degrees in
`[1, deg]`, then pair the leftover stubs arbitrarily; the script brute-forces 12100 cases.
Let `g` map the cells of the left components onto the cells of the right components along
its edges. Then `P ∪ g b₁ ∪ b₂` is connected. Now suppose `g b₁ ∪ b₂`, a union of two
matchings and hence of cycles, has two cycles. Some cell then meets both of them; otherwise
each cycle would be a union of cells and `P ∪ gb₁ ∪ b₂` would be disconnected. Let `x, y` be
points of that cell in different cycles. Swapping the `gb₁`-partners of `x` and `y`
(conjugating by the transposition `(x y) ∈ W(P)`) merges the two cycles and leaves the vertex
sets of the components of `P ∪ g b₁` unchanged. Iterate. ∎

For `s = 2` and `P = R` this covers every `Aut(R)`-shuffled law, including part (a) and
Theorem 4 for `s = 2`. The script makes `g(b₁) ∪ b₂` Hamiltonian with `N = 10⁴`, after 958
flips, while `R ∪ g(b₁)` keeps cycles of at most 18 vertices. This matches the observation in
`HelfgottAlgebraicImages` §1 that independent frames destroy small orbits.

*Simultaneous protection.* One law protects a whole family of states iff it protects their
union. If the union has bounded components, apply Theorem 4 after coarsening. Proposition 6
shows that no single matching is protected against a whole `W(P)`-orbit. So in the
independent problem the family `supp(B₁)` must be thin and non-symmetric. That is the
design question, and it is not addressed here.
-/

namespace HelfgottFixedCells

open scoped BigOperators

/-- Completion room in a chunk: with `r₀ = 10 s^g`, the free matched half-edges outnumber
the excluded ones. -/
theorem completion_room (s g : ℕ) (hs : 2 ≤ s) :
    2 * s ^ g + 8 * s ^ (g + 1) < s * (10 * s ^ g) := by
  have h1 : s ^ g < s ^ (g + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : s * (10 * s ^ g) = 10 * s ^ (g + 1) := by rw [pow_succ]; ring
  omega

/-- Ball sizes in a multigraph of maximum degree `s ≥ 2`. -/
theorem ball_bound (s g : ℕ) (hs : 2 ≤ s) :
    ∑ i ∈ Finset.range (g + 1), s ^ i ≤ 2 * s ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ]
    have : 2 * s ^ g ≤ s ^ (g + 1) := by
      rw [pow_succ]; nlinarith [Nat.zero_le (s ^ g)]
    omega

/-- Each prescribed pair costs at most `2/N`, once `4e ≤ N`. -/
theorem pairs_prob_le (N e : ℕ) (hN : 4 * e ≤ N) :
    ∏ i ∈ Finset.range e, (1 / ((N : ℝ) - 2 * i - 1)) ≤ (2 / N) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc ∏ i ∈ Finset.range e, (1 / ((N : ℝ) - 2 * i - 1))
      ≤ ∏ _i ∈ Finset.range e, (2 / (N : ℝ)) := ?_
    _ = (2 / N) ^ e := by rw [Finset.prod_const, Finset.card_range]
  apply Finset.prod_le_prod
  · intro i hi
    have hi' : (i : ℝ) + 1 ≤ e := by
      have := Finset.mem_range.mp hi; exact_mod_cast this
    have : (4 : ℝ) * e ≤ N := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N - 2 * i - 1 := by linarith
    positivity
  · intro i hi
    have hi' : (i : ℝ) + 1 ≤ e := by
      have := Finset.mem_range.mp hi; exact_mod_cast this
    have h4 : (4 : ℝ) * e ≤ N := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N - 2 * i - 1 := by linarith
    rw [div_le_div_iff₀ hpos hNpos]
    linarith

/-- Witness scaling: `c ≤ e − 1` new cells and `e` new pairs cost `h^c N^{-e} ≤ 1/N`. -/
theorem witness_scaling (h N : ℝ) (c e : ℕ) (hh : 0 ≤ h) (hhN : h ≤ N) (hN : 1 ≤ N)
    (hce : c + 1 ≤ e) : h ^ c / N ^ e ≤ 1 / N := by
  have hNpos : 0 < N := by linarith
  rw [div_le_div_iff₀ (pow_pos hNpos _) hNpos, one_mul]
  calc h ^ c * N ≤ N ^ c * N := by gcongr
    _ = N ^ (c + 1) := by rw [pow_succ]
    _ ≤ N ^ e := pow_le_pow_right₀ hN hce

/-- Relative-error assembly: `E_Q = E_U − (lost on the bad event) + (filler contribution)`. -/
theorem relative_assembly (u a b q α β : ℝ) (hq : q = u - a + b) (ha0 : 0 ≤ a)
    (ha : a ≤ α * u) (hb0 : 0 ≤ b) (hb : b ≤ β * u) :
    (1 - α) * u ≤ q ∧ q ≤ (1 + β) * u := by
  constructor <;> nlinarith

/-- Two families of components with at least two cells each: `L + R ≤ h + 1`. -/
theorem bipartite_room (L R h : ℕ) (hL : 2 * L ≤ h) (hR : 2 * R ≤ h) : L + R ≤ h + 1 := by
  omega

/-- The expected number of common edges with a fixed matching is below `1`. -/
theorem common_edge_mean_lt_one (N ε : ℝ) (hN : 1 < N) (h : 2 < N * (1 - ε)) :
    N / 2 * ((1 + ε) / (N - 1)) < 1 := by
  have hpos : 0 < N - 1 := by linarith
  rw [div_mul_div_comm, div_lt_one (by positivity)]
  nlinarith

/-- Scale recursion of Corollary 7: `y_{j+1} ≤ a y_j` gives `y_J ≤ a^J y_0`. -/
theorem chain_bound (a : ℝ) (ha : 0 ≤ a) (y : ℕ → ℝ) (J : ℕ)
    (hstep : ∀ j < J, y (j + 1) ≤ a * y j) : y J ≤ a ^ J * y 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ih' := ih fun j hj => hstep j (by omega)
    calc y (J + 1) ≤ a * y J := hstep J (by omega)
      _ ≤ a * (a ^ J * y 0) := mul_le_mul_of_nonneg_left ih' ha
      _ = a ^ (J + 1) * y 0 := by ring

end HelfgottFixedCells
