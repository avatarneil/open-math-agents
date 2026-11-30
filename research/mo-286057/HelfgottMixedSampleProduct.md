# Mixed-sample product inequality for Helfgott (b): polarization, universal partners, diagonal barrier

Checker: `HelfgottMixedSampleProduct.py` (`python3 -I HelfgottMixedSampleProduct.py`, about 2 s, exact
rational arithmetic where it matters). Builds on `HelfgottMarkedRestriction.md`. Checked against
`HelfgottRectangleCorruption`, `HelfgottFewPairComponents`, `HelfgottIndependentPartitionJoin` (IPJ),
`HelfgottProductRamsey`, `HelfgottHigherAnchorMoments`, `HelfgottTripleProduct` and
`HelfgottUnequalCutLayers`.

## Verdict for the lead

* **No proof of (b).** I did not get a constant-image theorem for arbitrary admissible laws.
* **New product inequality (Theorem 2).** For K independent laws, the probability of having no giant is at most
  `Π_i Col_K(μ_i)^{1/K}`. Here `Col_K(μ)` is the expected number of eligible cuts that are closed by
  **K iid copies of the same law μ** ("second independent copies"). The inequality really uses
  product structure. The coupled law ν of MarkedRestriction Theorem 2 violates it: at N = 20 it has
  `E Z = 2` against a bound of `4/252` (check 3). Support form (Corollary 3): K supports have a successful
  tuple whenever `Π γ_K(T_i) < 1`. For K = 2, `γ_2(T) = dist(0, conv{cut vectors of T})²`, and success
  is *equivalent* to `min_{x∈C₁, y∈C₂} ⟨x,y⟩ < 1`.
* **Theorem at fixed strength 100 and unbounded N (Theorem 4, universal partners).** Let a law ν on
  matchings satisfy `Col_2(ν) ≤ 2^{−m/51−242}`. Then for **every** permutation law μ whose ordered-tuple
  upper ratio through length 100 is at most 17/16, the union `M₀ ∪ ν-image ∪ μ-image` has a component of more than 0.9N
  with probability at least 0.28, for every N ≥ 5200.
* **A substantial class of actual admissible supports (Theorem 5).** Take any admissible law, for example a
  symmetrized cap-104 law of `MatchingSharpMoments`, where *every* outcome has at least m/52 cycles. Draw
  `t ≥ 2^{2m/51+488}` iid samples from its symmetrization. With positive probability the resulting empirical law is two-sided
  ε-admissible and its support is a universal partner. Its entropy deficit relative to the profile-shuffled reference
  is about `m ln m`, so the entropy criterion of IPJ §4, which tolerates only `O(m)`, does not reach these laws.
* **Sharp barrier for the method (Theorem 6).** Suppose every matching in a support T has all `M₀`-cycles of at most W
  `M₀`-edges, and therefore at least `b ≥ m/W` cycles. Then `γ_K(T) ≥ 2^{b−2}/|T|^{K−1}` once m ≥ 4.34W. Admissible
  cap-104 laws with *polynomial* support exist (empirical samples of size `N^{101+o(1)}`). Polarization therefore
  certifies no pair or fixed-size tuple of them. For universal partners, Theorems 5 and 6 match to within
  `b_max − b_min + 7` bits of support size.
* **About the marked sample (Lemma 0).** On every eligible cut, weighting by the probability that a uniform
  n-sample is split changes the first-moment certificate only by factors in `[1−0.9^n−0.1^n, 1−2^{1−n}]`. Marked
  restriction therefore neither adds nor removes power in this framework. All of the product gain comes
  from the polarization step, that is, from second iid copies conditioned on the same cut rather than on the same marks.

## Setting

`N = 2m`. `M₀` is a fixed perfect matching, and the images `M_i = π_i(G)` are perfect matchings, with `G` a perfect matching
and the `π_i` independent. *Admissible* (upper form, as in `HelfgottThreeImageWords`) means that every prescription of the
images of q ≤ 100 distinct labels has probability at most `(17/16)/(N)_q`. A `b`-count is the number of cycles of
`M₀ ∪ M`, with a doubled edge counting as a cycle. Sizes of `M₀`-closed sets are measured in `M₀`-edges `u`.

The **eligible family** `𝒮` consists of the `M₀`-closed sets `S` with `0.1m ≤ u(S) ≤ 0.5m`, that is, `|S| ∈ [0.1N, 0.5N]`.
For a matching `a`, the vector `v_a ∈ {0,1}^𝒮` records which `S ∈ 𝒮` are closed by `a` (no `a`-edge crosses S).
We write `Z(a₁,…,a_K) = Σ_S Π_i v_{a_i}(S)` and `p_μ(S) = P_μ(M closes S)`.

**Lemma 1 (exact cut certificate).** `M₀ ∪ a₁ ∪ ⋯ ∪ a_K` has a component on more than 0.9N labels iff `Z(a₁,…,a_K) = 0`.

*Proof.* With a giant C, every closed set either contains C or misses it, so it is not eligible. Without one,
take a component of size in `[0.1N,0.5N]`, or the complement of a component of size in `(0.5N,0.9N]`. If all components
are smaller than 0.1N, accumulate them until the total reaches 0.1N; the total is then below 0.2N. The set obtained is
a union of components, so it is `M₀`-closed and closed by every `a_i`. ∎ (Check 1: 1500 random tuples, K ≤ 3.)

## Theorem 2 (Hölder polarization)

For independent laws `μ₁,…,μ_K` on matchings,

`P(no giant) ≤ E Z = Σ_{S∈𝒮} Π_i p_{μ_i}(S) ≤ Π_i Col_K(μ_i)^{1/K}`, where `Col_K(μ) = Σ_S p_μ(S)^K = E_{a_1..a_K iid μ} Z(a_1,…,a_K)`.

*Proof.* The first inequality is Lemma 1 with Markov. The equality uses independence: the events "image i closes S"
are independent across i for each fixed S. The last inequality is the generalized Hölder inequality over `S`. Finally,
`p^K` expands as the expected joint closure under K iid copies. ∎

The same holds for any nonnegative weight `w(S)`, and for conditioning each law on an event of its own, since that
preserves the product structure: `P(fail) ≤ Σ_i μ_i(E_i^c) + Π_i Col_K(μ_i|E_i)^{1/K}`.

**Why this is product-level.** The middle equality is false for couplings. In the K₅ law ν of
MarkedRestriction (N = 20), every outcome has components `{10, 10}`, so `E_ν Z = 2`. Both marginals are
`Z(M₀)`-orbit laws with `Col_2 = 4/252`, so `√(Col·Col) = 0.0159 < 2` (check 3). The inequality cannot be derived from
cylinder bounds of any fixed order k, whether upper or two-sided, because ν shares those bounds once its girth exceeds k
(RectangleCorruption gives the exact-moment version).

**Corollary 3 (supports).** Let `γ_K(T) = inf_{ν ∈ P(T)} Col_K(ν)`. If `Π_i γ_K(T_i) < 1`, then some
`(a_i ∈ T_i)` has a giant: apply Theorem 2 to near-optimal laws. For K = 2, `Col_2(ν) = |Σ_a ν(a)v_a|²`, so
`γ_2(T) = dist(0, C_T)²` with `C_T = conv{v_a : a ∈ T}`. The bilinear form attains its minimum over
`C_{T₁} × C_{T₂}` at vertices, where its values are the nonnegative integers `Z(a,b)`. Hence

`(T₁,T₂) has a successful pair ⇔ min_{x∈C_{T₁}, y∈C_{T₂}} ⟨x,y⟩ < 1 ⇐ γ_2(T₁)γ_2(T₂) < 1`.

So any two-image counterexample to (b) must have `γ_2(T₁)γ_2(T₂) ≥ 1`. In particular, one of its supports carries no
law whose two iid copies have fewer than one common eligible cut in expectation.

## Theorem 4 (universal partners, fixed strength 100, all N ≥ 5200)

Let ν be any law on perfect matchings with `Col_2(ν) ≤ 2^{−m/51−242}`. Let μ be any admissible law. Then
`P_{ν⊗μ}(no component > 0.9N) ≤ 0.01 + 2^{−1/2} < 0.72`.

*Proof.* Let `X` be the number of cycles of `M₀ ∪ M_μ` with at most 50 `M₀`-edges. A given such cycle prescribes
`j ≤ 50` disjoint image edges. Summing the tuple bound over ordered preimages gives at most 17/16 times the uniform value.
The uniform value is `2^{j−1}(m)_j / (j Π_{i≤j}(2m−2i+1)) ≤ e^{j/(2m−2j+1)}/(2j)`, so
`E X ≤ (17/16)·2.2544 ≤ 2.42` at m ≥ 2600 (check 5, brute force for m ≤ 5).

Let `E = {X ≤ 241}`. Then `μ(E^c) ≤ 0.01`. On E, `b ≤ 241 + m/51`, since each longer cycle uses at least 51 of the
m edges. So `Z(M) ≤ 2^b`, which gives `Σ_S p_{μ|E}(S)² ≤ max p · Σ p ≤ E_{μ|E} Z ≤ 2^{241+m/51}`. Condition on E and apply
Cauchy–Schwarz as in Theorem 2:
`P(fail) ≤ μ(E^c) + (Col_2(ν)·2^{241+m/51})^{1/2} ≤ 0.01 + 2^{−1/2}`. ∎

Using `max_S p ≤ c₀ ≈ (17/16)0.82^{50} = 5.2·10^{−5}`, for a single eligible cut and 50 disjoint source pairs, relaxes the
requirement by about 14 bits. Exact laws, where `max p = O(N^{−25})` by `HelfgottTripleProduct`, relax it by another
`25 log₂ N` bits. ν needs **no** tuple hypothesis.

**Symmetric partners (known, recovered).** If ν is `Z(M₀)`-invariant, then `p_ν(S)` depends only on `u`. Hence
`Col_2(ν) = Σ_u (E Z_u)²/C(m,u) ≤ (m+1)e^{−mH(0.1)}(E Z)²`, with `H(0.1) = 0.325083` nats (check 4 verifies the orbit
formula exactly). This is essentially IPJ §4 with a zero entropy deficit. What is new below is that symmetry, and even
low entropy deficit, are unnecessary.

## Theorem 5 (sparse empirical supports are admissible universal partners)

Let μ̄ be `Z(M₀)`-invariant with two-sided tuple ratios in `[1−ε/2, 1+ε/2]`, for q ≤ 100 and ε ≤ 1/16. Any
admissible law can be symmetrized this way: replacing π by gπ for uniform `g ∈ Z(M₀)` preserves every ratio and every
component size. Let m ≥ 2600, and let

`t ≥ max(2^{2m/51+488}, 54 N^{100}(202 ln N + 6)/ε²)`.

Let `T = (π_1,…,π_t)` be iid from μ̄, and let `ν_T` be uniform on T. With probability at least `3/4 − e^{−t/16} − 1/N`,
both of the following hold:

1. `ν_T` has two-sided tuple ratios in `[1−ε, 1+ε]` for all q ≤ 100.
2. For every admissible μ, some pair in `T × supp μ` has a giant, and `P_{ν_T⊗μ}(giant) ≥ 0.28/4 = 0.07`.

*Proof.* (1) Each tuple event has μ̄-probability `p ≥ (1/2)N^{−100}`. A Chernoff bound gives relative error at most ε/3
except with probability `2e^{−ε²tp/27}`. A union bound over at most `101 N^{200}` tuple events finishes, and
`(1±ε/2)(1±ε/3) ⊂ [1−ε, 1+ε]`.

(2) Let `T' = {π_i : X(π_i) ≤ 241}`. Conditional on `|T'| = t'`, T' is iid from μ̄|E. This law is still invariant,
because E is, and its `b`-counts are at most `βm := m/51 + 241`. Since `μ̄(E) ≥ 0.99`, we have `P(t' < t/4) ≤ e^{−t/16}`.

The empirical identity `E_T Col_2(ν_T) = (1−1/t)Col_2 + E Z/t` comes from `E p_T(S)² = p̄² + (p̄−p̄²)/t` (check 4, exact).
With Markov's inequality it gives, with probability at least 3/4,
`Col_2(ν_{T'}) ≤ 4(m+1)e^{−0.325083m}2^{2βm} + 16·2^{βm}/t`.
At m ≥ 2600 each term is at most `2^{−m/51−243}`. The first needs `4(m+1)2^{725} ≤ e^{0.28431m}`; the second needs
the bound on t. Theorem 4 then applies to `ν_{T'}`, and `ν_T ≥ (t'/t)ν_{T'}`. ∎

*Scope.* Take μ̄ to be a symmetrized exact cap-104 law. Then every supported image has all components of at most 104
labels, hence at least m/52 cycles and at least `2^{m/52−2}` closed eligible cuts. This is exactly the regime that
defeats single-colour contraction (MarkedRestriction Theorem 1) and the few-component tests (FewPairComponents).

The support size `t = 2^{Θ(m)}` is tiny compared with any `Z(M₀)`-orbit of capped images, which has size
`e^{m ln m − O(m)}`. So `D(ν_T ‖ profile-shuffled) ≈ m ln m`. The IPJ §4 entropy criterion, which needs a deficit below
`log(1/q) = O(m)`, does not apply to these laws. With `μ̄ = U`, `E_U 2^b = 4^m/C(2m,m) ≈ √(πm)` (check 5), and no
truncation is needed.

## Theorem 6 (diagonal barrier: polarization needs exponentially large supports)

Suppose every `a ∈ T` has all cycles of `M₀ ∪ a` with at most W `M₀`-edges, and `b(a) ≥ b`. If `m ≥ (ln 4/0.32)W ≈ 4.34W`,
then `γ_K(T) ≥ 2^{b−2}/|T|^{K−1}`.

*Proof.* `Col_K(ν) ≥ Σ_a ν(a)^K Z(a)` (the diagonal tuples, where all copies coincide), and `Σ_a ν(a)^K ≥ |T|^{1−K}`.

For the count, let `ξ` be fair coins on the cycles. Complement symmetry puts at least half of the `2^b` unions at total
at most m/2. Hoeffding's inequality gives `P(Σ w_iξ_i < 0.1m) ≤ exp(−0.32m²/Σw_i²) ≤ exp(−0.32m/W) ≤ 1/4`. So
`Z(a) ≥ 2^{b−2}` (check 6, exact DP on random capped profiles). ∎

**Consequences.**

* *Existence.* Run Theorem 5(1) with a symmetrized exact cap-104 law and `t = ⌈54N^{100}(202 ln N+6)/ε²⌉`. This gives,
  for every m ≥ 2600, two-sided ε-admissible laws with polynomial support and all components of at most 104 labels.
  For any K of them, `Π_i γ_K(T_i) ≥ (2^{m/52−2}t^{1−K})^K → ∞`, so Theorem 2 and Corollary 3 certify nothing. Whether such
  pairs actually succeed is open. For them, (b) is exactly the off-diagonal question `min_{a,b} Z(a,b) = 0`.
* *Sharpness for universal partners.* Theorem 4 needs `γ_2(T) ≤ 2^{−m/51−242}`, and Theorem 6 then forces
  `|T| ≥ 2^{b_min+m/51+240}`. Theorem 5 achieves `|T| = 2^{b_max+m/51+247}`, since `βm` is the truncated `b_max`. The two
  agree up to `b_max − b_min + 7` bits.
* Compare `HelfgottThreeAnchorDesign`. A single exact law defeats about `c log₂ N` fixed anchors in two-matching
  overlays. Universal partnership against all admissible laws needs exponentially many anchors under polarization. The
  range between `log N` and `2^{m/51}` anchors is not settled for the actual (non-polarized) question.

## Lemma 0 and the marked sample, revisited

Let X be a uniform n-set. An eligible S with `u = σm` splits X with probability `w_n(S) = 1 − σ_*^n − (1−σ_*)^n + O(n²/N)`,
where `σ_* = |S|/N ∈ [0.1, 0.5]`. Then `P(X disconnected) ≤ Σ_S w_n(S) Π_i p_i(S)`, which polarizes exactly as in
Theorem 2, with "second copies conditional on the same root sample" given by `Col^X_K = Σ_S 1[S splits X] p^K`.

Since `w_n ∈ [1 − 0.9^n − 0.1^n, 1 − 2^{1−n}]`, reaching the Lemma 0 target `P(X connected) > 0.9^{n−1}` by this route
needs `Σ_S Π p_i < (1−0.9^{n−1})/(1−0.9^n−0.1^n)`, and is implied by `Σ_S Π p_i < (1−0.9^{n−1})/(1−2^{1−n})`. Both
thresholds are below 1 for every n ≥ 2, because `0.1·0.9^{n−1} > 0.1^n`. So this route is never easier than the direct
certificate `Σ_S Π p_i < 1`. So with first-moment certificates, slowly growing n buys nothing. The independence across
draws enters only through the polarization, which conditions iid copies on a common *cut*, not on common marks.

## What remains

1. The off-diagonal problem for small capped supports. For polynomial-size admissible cap-104 supports `T₁, T₂`, show
   `min_{a∈T₁, b∈T₂} Z(a,b) = 0`. Polarization is provably blind here (Theorem 6). A proof must bound
   `⟨x,y⟩` for `x ∈ C_{T₁}`, `y ∈ C_{T₂}` without passing through `|x||y|`. One option is a decorrelation statement for cut
   vectors of *different* admissible supports. Another is a design-theoretic lower bound on `|supp|` for capped laws, which
   Theorem 5(1) shows cannot exceed `N^{101+o(1)}` in general.
2. Combine Theorem 4 with the existing range `6·10²²` and the `log₂₆ ln N` bound. One universal partner reduces any
   K-image instance to finding a single low-collision law among the K. No such law is guaranteed: Theorem 6's examples
   are admissible and have huge collision.
