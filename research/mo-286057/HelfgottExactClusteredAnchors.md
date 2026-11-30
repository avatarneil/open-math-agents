# Exact designs for clustered anchors (MO 286057(b))

Checker: `HelfgottExactClusteredAnchors.py` (run `python3 HelfgottExactClusteredAnchors.py`; it needs
numpy and scipy, so it is not run with `-I`).

## Summary for the lead

* **Theorem 1 (proved, modulo one classical input).** Fix `k` and an even block size `d`. Let
  `A, B` be perfect matchings of `[N]` whose overlay `A ∪ B` is a disjoint union of alternating
  `d`-cycles. "All 4-cycles" is `d = 4`, and `d = 2` means `A = B`. For `N ≥ N₀(k, d)` there is a
  finitely supported, **exactly** `k`-wise uniform law on permutations `g`. For every `g` in its
  support, *every component of `A ∪ B ∪ gM` has at most `⌈h/2⌉·d ≤ N/2 + d` vertices*, where
  `h = N/d`. So the cap holds for the union of both anchors and the new matching, not only for
  each overlay separately. Any `εN` cap works in the same way.
* **Mechanism.** Two features are new relative to `HelfgottFixedCells`, where `d ≥ 3` was only
  approximate:
  1. *Core reduction (Lemma 2).* With the symmetry `S_d ≀ S_h`, every pattern statistic of at
     most `s = ⌊k/2⌋` edges is an exact affine combination of **core counts**. A core is a pattern
     whose block multigraph has minimum degree ≥ 2. The tree-like part, which is the only part
     that fluctuates at scale `√N` in general, is *deterministic* here, because each block has
     the same size and a transitive group.
  2. *Reweighting by the core type.* Take the split law: a random half of the blocks, with
     independent uniform configurations on each half. Reweight it by a function of the isomorphism
     type of `C(X)`, the union of all embedded cores with at most `s` edges. The target law of `C`
     is the uniform law of `C(X)` restricted to small `C`, plus an explicit correction of size
     `h^{-s-2}` on single-core atoms of mass `≳ h^{-s}`. The whole moment problem is therefore
     `O_k(1)`-dimensional, and its scales are polynomial. No `√N` scales or approximate designs are
     involved.
* **Extension (Theorem 6, proof sketch).** Suppose every component of `A ∪ B` has at most `d`
  vertices, with mixed sizes allowed. Coarsen the components into equal blocks of size
  `L = lcm(2, 4, …, d)`. The leftover is one exceptional block of bounded size. Lemma 2 still
  holds with "core" relaxed so that the exceptional block may have degree 1. The rest of the proof
  is unchanged.
* **Exact finite certificates (checker, all exact rational arithmetic).**
  * *Multiplicity formula.* The point-level weights of all `d`-regular block multigraphs sum to
    `(N−1)!!`.
  * *Pendant-removal identity (`s = 2`).* It holds on all multigraphs for `(d,h) = (4,4), (4,5)`
    and `(6,4)`.
  * *Core reduction (Lemma 2) as an exact rank identity.* `rank span(1, cores) = rank span(1, all
    patterns)` over all configurations. It holds for `d = 4`, `h ∈ {3,4,5,6}`, `s ≤ 3`; at
    `h = 6, s = 3` there are 30 patterns and 11 cores, rank 12. It also holds for `d = 2`,
    `h ≤ 16`, `s ≤ 4`.
  * *Exact capped designs, `d = 2`.* An exact rational LP vertex exists on block-cycle types with
    every component at most `N/2`. Every pattern expectation is then checked to equal the uniform
    one. This works at `h = 12, s = 3` (`k = 6`; 7 types) and at `h = 16, s = 4` (`k = 8`; 12 types).
  * *Exact capped design, `d = 4`, `h = 4`, `k = 2`.* Every component is 8 of the 16 points. The
    masses are 4/5 and 1/5. A point-level brute force over all 2,027,025 matchings confirms that
    every cylinder is exactly uniform.
  * *Infeasible at tiny sizes.* For `d = 4` with `h ≤ 6` and `s ≥ 2`, the capped LP is
    infeasible. At these sizes the cap forces short cycles, which are cores: a part with at most 3
    blocks cannot be a 4-regular graph of girth above 2. This is consistent with Theorem 1, which
    needs `h ≥ h₀(s, d)`, but it means **I have no finite `d = 4` certificate beyond `k = 2`.**
* **Not covered.** Overlays that mix `Θ(N)` vertices in bounded cycles with long cycles, or
  that have unboundedly many sizes. See Remark 8.

Notation: `[N]` is split into `h` blocks of size `d` (`N = hd`). A perfect matching `X` gives the
*block multigraph* `Γ(X)`. Its vertices are the blocks, with one edge per `X`-pair; a pair inside a
block is a loop. `Γ(X)` is `d`-regular, counting loops twice. Let `H = S_d ≀ S_h`, which permutes
points within blocks and permutes blocks. `U` is the uniform law on perfect matchings.

## 1. Reduction to pattern expectations

A *pattern* is a set `E` of disjoint pairs, and its *type* `τ` is its `H`-orbit. Because the points
inside a block are interchangeable, `τ` is the isomorphism class of the block multigraph of `E`. Let
`N_τ(X)` be the number of `E ⊆ X` of type `τ`.

**Lemma 1.** Let `ν` be an `H`-invariant law on matchings with `E_ν N_τ = E_U N_τ` for every type
with at most `s` edges. Then `P_ν(E ⊆ X) = 1/((N−1)(N−3)⋯(N−2|E|+1))` for every `E` with `|E| ≤ s`.
Draw `X ~ ν`, and then `g` uniformly from the coset `{g : gM = X}`. This gives an exactly
`2s`-wise uniform permutation law.

*Proof.* By invariance, `E_ν N_τ = |τ|·P_ν(E ⊆ X)` for any `E` of type `τ`, and likewise for `U`.
For the lift, fix distinct inputs `x_i` and outputs `y_i`. Split the inputs into `p` pairs that
are `M`-edges and `r` singletons. Given `X`, the conditional probability is
`1{pair images ∈ X, no two singleton images X-adjacent} / ((N/2)_{p+r} 2^{p+r})`. Expanding the
second indicator by inclusion–exclusion over matchings `F` of the singleton images writes it as
`Σ_F (−1)^{|F|} P(E_pairs ∪ F ⊆ X)`. Every term has at most `p + r/2 ≤ k/2` edges. ∎
(This is the same lift as in the lead's pages.)

For the union cap: the components of `A ∪ B ∪ X` are exactly the point sets of the components of
`Γ(X)`, because each block is connected in `A ∪ B`. Only the block partition matters, so `F` is
`H`-invariant even though `H` does not fix `A` or `B`.

## 2. Core reduction

Call a type a **core** if its block multigraph has minimum degree ≥ 2. The empty pattern is a core.

**Lemma 2 (core reduction).** For each type `τ` with `e(τ) ≤ s` there are coefficients
`a_{τ,Q}(N, d)` such that `N_τ(X) = Σ_Q a_{τ,Q} N_Q(X)` for **every** matching `X`. The sum runs
over cores `Q` with `e(Q) ≤ s`, and `N_∅ = 1`.

*Proof.* Work with labelled injective counts `inj(τ, X)`. These count maps sending pattern blocks
to distinct blocks and pattern edge-ends to distinct points of the image blocks, so that pattern
edges become `X`-pairs. Then `N_τ = inj(τ)/|Aut τ|`. Induct on `(e, v)` in lexicographic order.

*Pendant case.* Let `b` be a block of degree 1, joined to `b' ≠ b`. Put `τ' = τ − b`. Every
extension of an embedding `φ'` of `τ'` uses an unused point `y ∈ φ'(b')`, of which there are
`d − deg_{τ'} b'`. Its partner must lie outside the image blocks. The partner of an unused point is
itself unused, because the used points are paired among themselves. Hence
`inj(τ) = (d − deg_{τ'} b')·inj(τ') − Σ_{c ∈ V(τ')} inj(τ' + {b'c})`, where the added edge joins
free ends. The `c = b'` term is a loop. Here `τ'` has fewer edges. Each `τ' + {b'c}` has the same
number of edges and one fewer block.

*Isolated edge.* Write `τ = τ₀ ⊔ {edge}`. Counting ordered pairs `(y, X(y))` with both ends outside
the used blocks gives
`inj(τ) = (N − 2dv₀ + 2e₀)·inj(τ₀) + Σ_{c,c' ∈ V(τ₀)} inj(τ₀ + {cc'})`.

Both cases reduce to types that are smaller in the order. The patterns that cannot be reduced have
no degree-1 block, so they are cores. ∎ The checker verifies the pendant identity for `s = 2` on
every multigraph, and the full rank statement for `d ∈ {2, 4}` and `s ≤ 3`.

The proof uses only one property: given one point of a block, the other `d − 1` points are
equivalent, so counts do not depend on which point is used. With blocks of different sizes this
fails. The number of `X`-edges between a 4-block and a 6-block then fluctuates at `√N`, which is
why Theorem 6 needs equal blocks plus one exceptional block.

**Consequence.** Let `C(X)` be the union of the images of all embedded cores with at most `s`
edges, and write `[C]` for its `H`-isomorphism type. Then `N_Q(X) = N_Q(C(X))`, so every
`N_τ(X)` is a function of `[C(X)]`. Exactness therefore needs only one thing: the law of `[C(X)]`
must reproduce the vector `u_Q := E_U N_Q`, for `Q` in the finite set `𝒬_s` of cores with
`1 ≤ e ≤ s`.

## 3. Realising small core structures inside split configurations

**Lemma 3.** Let `d ≥ 2` be even and `M = ⌊√h⌋`. Suppose `C` is a type `[C(X)]` with at most `M`
blocks, for some matching `X`. For `h ≥ h₀(s, d)`, there is a configuration `X'` such that `[C(X')]
= [C]` and `Γ(X')` has no edge between `P` and `P^c`, for a block set `P` with `|P| = ⌊h/2⌋`.

*Proof.* Place `C` inside `P`. It has `f = d|C| − 2e(C)` free points, and `f` is even. Let `W` be
the remaining `n_W ≥ h/2 − M` blocks of `P`. Take a `d`-regular graph `G_W` of girth greater than
`2s + 2`; by Erdős–Sachs these exist for all large `n_W`. Choose `f/2` edges of `G_W` pairwise at
distance greater than `2s`. This is possible since `f ≤ d√h ≪ n_W / d^{2s+2}`. Delete each chosen
edge `u_i v_i`, and join `u_i` and `v_i` to two free points of `C`. Do the same on `P^c` with no
`C`. If a cycle in the new edges avoids `C`, it is a cycle of `G_W − e`, of length > `2s`. A path
between two `C`-blocks through new edges has length > `2s`, since `d_{G_W − e}(u_i, v_i) ≥ girth − 1`.

Now suppose a core `K` with at most `s` edges uses a new edge. Its new-edge part has no cycle of
length ≤ `s`, so it is a forest. Its leaves have `K`-degree ≥ 2, so they must be `C`-blocks. A
forest component with an edge therefore contains a path of length > `s` between two `C`-blocks,
which is a contradiction. So `C(X') = C`. ∎

## 4. Facts about the uniform configuration

**Lemma 4.** Fix `s` and `d ≥ 2`. As `h → ∞`:

(a) For every `r`, `E_U S^r = O_{r,s,d}(1)`, where `S = Σ_{Q connected core} v(Q)·N_Q ≥ |C(X)|`.
Indeed `(N_Q)^r` expands into counts of cores with at most `rs` edges. For a core,
`E_U N_{Q'} = (h)_{v} w / ((N−1)⋯(N−2e+1)) = O(h^{v−e}) = O(1)`, since `e ≥ v`.

(b) `P_U([C(X)] = [Q]) ≥ c_Q h^{−exc(Q)}`, with `exc = e − v ≥ 0`. This holds for every
`Q ∈ 𝒬_s`, and `P_U(C(X) = ∅) ≥ c > 0`.

For (b): the events "the copy `E` of `Q` is all of `C(X)`" are disjoint for distinct edge sets
`E`. There are `≍ h^{v}` copies, each present with probability `≍ N^{−e}`. Conditional on a copy
being present, the rest of the configuration is a uniform pairing with a bounded degree sequence.
By the forest argument of Lemma 3, `C(X)` equals the copy unless the rest has a cycle of length
≤ `s`, or a path of length ≤ `s` between two points of the copy. The expected number of such paths
is `O(1/h)`. By the classical Poisson theorem for short cycles in the configuration model
(Bender–Canfield 1978, Bollobás 1980, Wormald 1981; it holds for bounded degree sequences), the
probability of no short cycle tends to `exp(−Σ_{ℓ≤s} (d−1)^ℓ/(2ℓ)) > 0`. **This is the only cited
ingredient.** A weaker polynomial lower bound `P ≥ h^{−K(s)}` would also suffice in the proof
below, with `r` chosen larger.

## 5. The exact design

**Theorem 1.** Let `d ≥ 2` be even, fix `s`, and let `h ≥ h₀(s, d)`. There is an `H`-invariant law
`ν*` on matchings of `[hd]` that satisfies the hypothesis of Lemma 1. Every `X ∈ supp ν*` has
`Γ(X)` with no edge between `P` and `P^c`, for some block set `|P| = ⌊h/2⌋`. Consequently, for
anchors with `A ∪ B` equal to a union of alternating `d`-cycles, the lifted law on permutations is
exactly `2s`-wise uniform. Each of its matchings `X = gM` has every component of `A ∪ B ∪ X` of
size at most `⌈h/2⌉ d`.

*Proof.* Let `ν_split` choose `P` uniformly among `⌊h/2⌋`-sets of blocks, and then independent
uniform matchings inside `P` and inside `P^c`. It is `H`-invariant, and it gives positive mass to
every split configuration. By Lemma 3, every type `[C]` with at most `M` blocks has
`ν_split([C(X)] = [C]) > 0`.

Let `p₀` be the `U`-law of `[C(X)]` conditioned on `|C(X)| ≤ M`, and put
`m₀ = E_{p₀} N`. With `δ = u − m₀`, Lemma 4(a) and Cauchy–Schwarz give
`|δ_Q| ≤ 2(E N_Q² · P(S > M))^{1/2} + 2u_Q P(S > M) = O(h^{−r/4})` for every `r`. Take
`r = 4s + 8`, so `|δ| = O(h^{−s−2})`.

Let `𝐌` be the `𝒬_s × 𝒬_s` matrix with entries `𝐌_{Q',Q} = N_{Q'}(Q)`, the number of copies of
`Q'` in `Q`. It is unitriangular when ordered by edge count, and its entries are `O_s(1)`, so
`‖𝐌^{−1}‖ = O_s(1)`. Set `t = 𝐌^{−1}δ` and

  `p* = p₀ + Σ_{Q∈𝒬_s} t_Q δ_{[Q]} − (Σ_Q t_Q) δ_{[∅]}`.

The total mass is preserved. The mean is `m₀ + 𝐌t − 0 = u`. Positivity holds because
`|t_Q| = O(h^{−s−2}) ≤ ½ p₀([Q])` by Lemma 4(b), and `|Σ t| = o(1) ≤ ½ p₀([∅])`. Finally put

  `ν*(X) = ν_split(X) · p*([C(X)]) / ν_split([C(X)] = [C(X)])`.

The weight depends only on an `H`-invariant function, so `ν*` is `H`-invariant. The law of
`[C(X)]` under `ν*` is `p*`, so `E_{ν*} N_Q = u_Q` for all cores `Q`. By Lemma 2, `E_{ν*} N_τ =
E_U N_τ` for every `τ` with at most `s` edges, with the same coefficients on both sides because
`N` is the same. ∎

**Corollary 5.** The milestone case is `A ∪ B` = all 4-cycles. Take `k = 100` and `d = 4`. For
`N ≥ N₀` there is an exactly 100-wise uniform permutation law. Every supported matching `X` has all
components of `A ∪ B ∪ X` of size at most `N/2 + 4`. In particular `X ∪ A` and `X ∪ B` both satisfy
the `0.9N` cap. Replacing the halving with a split into `t` equal parts gives a cap of `N/t + d`,
for any fixed `t`.

## 6. Mixed bounded components (proof sketch)

**Theorem 6 (sketch).** Suppose every component of `A ∪ B` has at most `d` vertices. Let
`L = lcm(2, 4, …, d)`. For each size `2j`, group the `2j`-cycles into blocks of `L/(2j)` cycles.
This leaves fewer than `L/(2j)` cycles of each size, and their union is one *exceptional* block
`E₀` with `e₀ < dL/2` points. The conclusion of Theorem 1 then holds with the cap
`(h/2 + 1)L + e₀`.

*What changes.* Let `H' = S_L ≀ S_{h'} × S_{e₀}`. In Lemma 2 the pendant step must also subtract
extensions that land in `E₀`. Those give patterns with the same `(e, v)`. A pattern whose degree-1
block is `E₀` cannot be reduced, so the base set becomes "`E₀`-cores": minimum degree ≥ 2 at
normal blocks, and degree ≥ 1 allowed at `E₀`. Under `U` these structures (cycles through `E₀`,
or paths from `E₀` to a short cycle) have probability `O(h^{−1})`, which is still polynomial.

`E₀` is placed in `P` and treated as a `C`-block in Lemma 3. The forest argument goes through
unchanged, because a forest component still has two leaves in `C ∪ {E₀}`. Lemma 4 and §5 then
apply verbatim. I have checked the pendant bookkeeping by hand but not by script. Treat this as a
sketch until the checker covers an exceptional block.

## 7. Relation to the existing notes

* This is a different route from two-anchor random repair (approximate only), matrix-coefficient
  arguments, and sparse-spectrum arguments. It is also different from the lead's `W = k_R k_S`
  inversion, which needs profile mass `exp(−o(N))`. Here the mutual profile of the anchors
  (all widths 2 for 4-cycles) has mass `exp(−Θ(N))`. That is exactly where the product-density
  route fails, and exactness here comes from finite-dimensional, polynomial-scale convexity.
* `HelfgottDesignComposition` Theorem 4 reduced `S_𝔅`-invariant partners to the block-level
  problem. Its "fixed-block barrier" concerned large lifted blocks. For fixed `d`, Theorem 1 solves
  the block-level problem exactly, with blocks uniform within themselves.
* `HelfgottFixedCells` used surgery and got approximate designs at `d ≥ 3`. The two missing
  ingredients were exactness of the tree part (Lemma 2: it is deterministic) and an exact
  correction that lives only on `O(1)`-dimensional core statistics.

## 8. Remarks and limits

* The law depends on the anchors only through their block partition. It is the same for all pairs
  `(A, B)` with the same components, including pairs whose overlays with other matchings are
  Hamiltonian.
* The proof needs `h ≥ h₀(s, d)`, with `h₀` growing roughly like `d^{O(s)}` (Lemma 3 needs
  `√h · d^{2s+2} ≪ h`). For `k = 100` the threshold is astronomically large. That is harmless for
  the asymptotic question.
* Not covered: overlays where only a fraction of the vertices lie in bounded cycles, with long
  cycles elsewhere. The long cycles destroy the transitive equal-block structure that Lemma 2
  uses. A natural hybrid would protect the long-cycle part by the lead's product density and the
  clustered part by `C`-type reweighting. The two exact corrections would then have to be solved
  jointly. I have not done this.
* The checker's cases are far below `h₀`. They confirm that Lemma 2 is exact. Exact capped
  designs appear once the parts can avoid short cores: `d = 2` with `h ≥ 2s + 4`, and `d = 4`,
  `k = 2`. The infeasible `d = 4` cases at `h ≤ 6` show that the threshold `h₀` is real. Lemmas 3
  and 4 are not checked quantitatively.
