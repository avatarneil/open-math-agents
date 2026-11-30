# Independent subhistories at the square-root barrier (MO 286057(b))

Checker: `HelfgottIndependentSubhistories.py` (standard library only; `python3 -I` is fine).
Modes: `exponents`, `pairings m reps`, `firstmoment m`, `translation d r reps`, `sumrelation n`.

Inputs used: `HelfgottDisjointMassFailures.html` (the 49/2 rate), `HelfgottExactGiantTail.html` and its audit
(fixed-cut cost `q = AN^{-25}`, lower bound `(cN^{-25})^r`), `HelfgottMacroscopicCountDriftAudit.html`
(per-colour centred moment `E_0|Z−μ|^{50} = O((1+λ)^{25})`), `HelfgottIndependentCutAlgebras.html`,
`HelfgottCoordinateResampling.md`.

## Answer for the lead

**No counterexample, and no proof of 25.** The analysis pins down exactly what is missing and shows that
independence alone, used as a predictor, cannot supply it. It also gives two explicit families that fail in
opposite ways.

1. **The entire 1/2 is column entropy (Theorem 1, rigorous).** At stage scale `s = N^a`, both audited
   one-round exponents equal a *pinned* value minus `log_N(#candidate columns)`. The collision exponent is
   `49(1−a)` and the centred-row exponent is `24+a`. The pinned values are `50(1−a)` for `a ≤ 1/2` and
   `25` for `a ≥ 1/2`. The candidate count is `N/s = N^{1−a}`. Suppose the block receiving a bad row's
   collisions lies in a list of `L = N^ℓ` blocks, measurable with respect to *any* σ-algebra independent of
   the fresh image. Then one failed attempt costs `O(L N^{−25+O(δ)})` at every scale `a ∈ [a_0, 1)`. At
   `a = 1/2` the gap `25 − 49/2 = 1/2` is exactly `1 − a`, the entropy of the unknown column.
2. **Verifiable inverse form (Corollary 2, rigorous).** Classify each failed stage attempt as *pinned* or
   *free* according to a past-measurable list of size `N^{o(1)}`. Suppose that on final failure at most `θr`
   attempts are free. Then the normalized limsup for `r ≫ ln ln N` is at most `−(25 − θ/2)`. Equivalently, a
   rate strictly above `−25` forces a positive fraction of free-column failures, that is, *unpredictable
   collision chains*.
3. **An independent subhistory predicts nothing (Lemma 3, rigorous).** For a single round, lists built from
   any history independent of that round's image (another subhistory, the future, a stopped partition of the
   other half) do no better than past-measurable lists. Leave-one-out predictability *on the failure event*
   does not multiply across rounds (Lemma 4, sum relation: all fibres `p`, joint probability `p`). The
   two-stopped-partition decomposition reduces by Fubini to sequential conditioning, so it only re-proves 49/2.
4. **Explicit obstruction to column prediction (Proposition 5).** Block-translation chains have every
   collision column unpredictable from the whole past in every processing order. The capture probability is
   `≤ L/(m−1)`. Any past-preselected balanced cut survives a round with probability `≤ 1/2`, which is attained.
   So neither prediction nor preselected cuts force the bad partitions. These chains are nevertheless
   certified by `m−1` *fixed* cuts, so they cost `≤ (m−1)(AN^{−25})^r` under any independent exact laws.
5. **Explicit obstruction to fixed-family certificates (Proposition 6).** Uniform (label-blind) pairing
   chains are certified by no small fixed family. Two rounds stay consistent with constant probability. Three
   rounds produce a block giant with probability `1 − m·binom(m/2,⌈m/20⌉)^{−1}`.
6. **Conjecture 7 (dichotomy).** A consistent free-column chain of length `≥ 3` at the window is certified by
   a fixed cut family of size `N^{o(r)}`. With Theorem 1 this would give the rate 25. Both families above
   satisfy the dichotomy, and a mixed family shows an exact cancellation (§6).

What is settled about the method: **no one-round argument can close the gap.** It needs either column
prediction or a fixed-family certificate, and §5 exhibits all-fail chains defeating each separately.

## 1. Setting

The notation follows `HelfgottDisjointMassFailures.html`. Condition on the past. Old partition `P`. Stage
`s = ⌈N^a⌉`, `t = min(⌊N^b⌋, ⌊s^{1+δ}⌋)`. In every fresh source component use the cyclic successor, with its
arcs in three colours, each colour a matching on source endpoints. A row `A ∈ P` of size `u ∈ [s,t)` is
**bad** if three things hold:
- its new component has size `< t`;
- at least `u/2` successor arcs leave `A` into old blocks of size `≥ s`;
- those blocks lie in the new component, so there are at most `t/s` of them, each of size `< t`.

For a bad row, pigeonhole gives a colour `c` and a block `B` with `Z^c_{AB} ≥ us/(6t)`. Here `Z^c_{AB}` is the
number of fresh colour-`c` arcs with origin image in `A` and destination image in `B`. Call such `(c,B)`
*collision cells* of `A`. `B = A` (diagonal) is allowed. The stage fails when the bad mass exceeds `ηN`.
Otherwise the new mass below `t` is at most `3M + ηN`, as in the source.

## 2. Theorem 1 (pinned-list bound)

Let `𝒢` contain the past and be independent of the fresh image `σ`, which has an exact 100-tuple law. Give
each row a `𝒢`-measurable set of old blocks `Λ_A` with `|Λ_A| ≤ L`. A bad row is *captured* if some
collision cell has `B ∈ Λ_A`. Let `K` denote absolute constants and take `N ≥ N_0`.

**(i)** If `s²/(6t) ≥ 100`, then `P(captured bad mass > ηN | 𝒢) ≤ K L η^{−1} (t²/(sN))^{50}`.

**(ii)** If `sN ≥ 24t²`, then `P(captured bad mass > ηN | 𝒢) ≤ K L η^{−1} (1+2st/N)^{25} (12t/s²)^{50}`.

Exponents with `s = N^a`, `t ≤ N^{a(1+δ)}` and `L = N^ℓ`:

- (i) gives `50(1 − a(1+2δ)) − ℓ = 50(1−a) − ℓ − 100aδ`;
- (ii) gives `25 − ℓ − 75aδ` for `a ≥ 1/2`, and requires `a(1+2δ) < 1`.

**Free column.** Take `Λ_A` to be all old blocks of size in `[s,t)`, so `L ≤ N/s` and `ℓ = 1−a`. Then (i)
gives `49(1−a)` and (ii) gives `24+a`, up to `O(δ)`. These are exactly the exponent of
`HelfgottDisjointMassFailures.html` (`k = 50`, `h = 1`) and the audited `g(a) = 49a − 24(2a−1)` for
`a ≥ 1/2`. (`exponents` checks the identity in rational arithmetic.)

*Proof of (i).* Put `x_A = us/(6t)`. Define

    Y = Σ_A u x_A^{−50} Σ_c Σ_{B∈Λ_A} (Z^c_{AB})_{50}.

For a captured bad row some term has `Z ≥ x_A ≥ s²/(6t) ≥ 100`. Then `(Z)_{50} ≥ (x_A/2)^{50}`, so
`Y ≥ 2^{−50}·(captured bad mass)`.

Fix `𝒢`. Then `A`, `B` and `Λ_A` are fixed and `σ` keeps its law. The falling factorial is a sum over ordered
50-tuples of distinct colour-`c` arcs, at most `(N/2)^{50}` of them. Each term is a product of 50 arc events.
They involve 100 distinct source labels, because a colour is a matching. Hence the exact law gives the uniform
value, at most `u^{50}|B|^{50}/(N)_{100}`. In the diagonal case it is `(u)_{100}/(N)_{100}`, which is no larger.
So `E[(Z^c_{AB})_{50} | 𝒢] ≤ (ut/N)^{50}` for large `N`. Summing gives

    E[Y|𝒢] ≤ 3L·6^{50} Σ_A u (t²/(sN))^{50} = 3·6^{50} L N (t²/(sN))^{50}.

Since `Y ≥ 2^{−50}·(captured bad mass)`, Markov's inequality at level `2^{−50}ηN` gives (i) with
`K = 3·12^{50}`; the factor `N` cancels against `ηN`. □

*Proof of (ii).* Under the uniform law the colour-`c` mean is `μ^c_{AB} ≤ 2ut/N`. Because `sN ≥ 24t²`, a
collision cell deviates by at least `us/(12t)`. The per-colour centred bound from the drift audit is
`E_0|Z^c−μ^c|^{50} ≤ K_0(1+λ)^{25}` with `λ ≤ ut/N`. This is a polynomial of arc degree 50, so it transfers
exactly. Markov's inequality, applied to each of the `3L` cells, gives

    P(A captured bad | 𝒢) ≤ 3L K_0 (1+ut/N)^{25} (12t/(us))^{50}.

The right side decreases in `u`, since `(1+cu)^{25}u^{−50}` has a negative logarithmic derivative, so set
`u = s`. Weighting by `u` gives `E[captured bad mass | 𝒢] ≤ N·3LK_0(1+2st/N)^{25}(12t/s²)^{50}`, and Markov at
level `ηN` gives (ii). For `st ≥ N` the right side is `O(L η^{−1} N^{−25+75aδ})`. □

At `a = 1/2` both parts give `25 − ℓ − O(δ)`. For `a < 1/2`, part (i) gives more than 25. For `a ≥ 1/2`, part
(ii) gives 25. So **with pinned lists every mass stage costs `N^{−25+ℓ+O(δ)}`**. The remaining stages are
the count stages (`≥ 50·`), the early collision stages (`49(1−a) ≥ 25` for `a ≤ 24/49`), and the final
zero-cell test (`25(2b_end−1) → 25`). These already reach any exponent below 25.

## 3. Corollary 2 (mixed accounting, a verifiable inverse form)

Run the retry scheme of `HelfgottDisjointMassFailures.html` with Theorem 1 at every mass stage, using
past-measurable lists. A failed attempt is *pinned* if its captured bad mass exceeds `ηN/2`, and *free*
otherwise. A free attempt then has uncaptured bad mass above `ηN/2`, which costs `p_free = O(N^{−24.5+O(δ)})`
by the source bound with `η/2`. Pinned attempts cost `p_pin = O(L N^{−25+O(δ)})`. Types are decided by the
fresh image given the past, so sequential conditioning bounds each prescribed set of attempts with prescribed
types by the product of their costs. A union over at most `3^r` choices then gives

    P(final failure, ≤ θr free attempts) ≤ 3^r p_free^{θr} p_pin^{r−M_N+1−θr}.

With `L = N^{o(1)}` and `r ≫ ln ln N`, the normalized limsup on this event is at most `−(25 − θ/2)`.
**Inverse statement:** any sequence of exact laws whose failure rate exceeds `N^{−(25−γ)r}` must, on most of
the failure mass, have more than `2γr` free attempts at stages `a ∈ (24/49, 1)`. These are rounds in which
most bad rows' collision columns lie outside every `N^{o(1)}`-list computable from the past. The hypothesis is
checkable stage by stage on a candidate construction.

## 4. What independence can and cannot do

**Lemma 3 (independent histories do not predict).** Let `𝒪` be independent of `(past, σ)`. Use lists that are
measurable with respect to `past ∨ 𝒪`. Then the conditional capture probability given the past is an average
over `𝒪`, each value being a past-measurable list. So it is at most the supremum over past-measurable lists of
the same size. *Proof:* Fubini. □ In particular the following do not improve Theorem 1 for a single round:
another subhistory, the future rounds, a Cartesian copy, and the stopped partition of the other half.

**Lemma 4 (fibre bounds do not multiply).** Let `x_1, x_2, x_3` be independent uniform elements of `Z_n`, and
`E = {x_1+x_2+x_3 = 0}`. Then `P(E | x_{−i}) = 1/n` for every `i`, but `P(E) = 1/n`, not `n^{−3}`
(`sumrelation`). Leave-one-out in our problem means conditioning round `i` on all other rounds and using
`Λ_A ⊆ K_{−i}(A)`. It gives `P(round i pinned-bad | rest) ≤ LN^{−25}` for each `i` separately. By this lemma
such bounds yield one factor, not `r`. The product needs the nested (past-only) filtration of Corollary 2.

**Two stopped partitions.** Let `P_O` and `P_E` be the partitions of two independent halves of the rounds. By
Fubini, `P(P_O ∨ P_E fails) ≤ P(P_O fails) · sup_Q P(P_E ∨ Q fails)`, where `Q` ranges over fixed partitions.
The second factor is a fixed-partition problem for the `E` rounds and pays 49/2 per round by the same
argument. The relative alignment of two independent partitions is therefore exactly as hard as sequential
conditioning. A gain must come from the *joint* failure event, through structure shared by many rounds, not
from one history predicting another.

## 5. Explicit obstructions (model chains at the window)

Take `P` with `m = 2^d` equal blocks of size `s`, `N = ms`, with `s ≍ m` at the window. The chain describes the
bad part of each round's image. Proposition 5 holds for every chain realised by independent rounds.

**Proposition 5 (block-translation chains).** Identify the blocks with `F_2^d`. In round `i`, draw `ū_i`
uniformly from `F_2^d∖0`, independently, and join block `x` to block `x+ū_i` by arbitrary bijections. Then:
(a) every component of the union of rounds lies in a coset of `span(ū)`. The union fails whenever this span
is proper, in particular whenever `r ≤ d−1`, with probability at least `1−2^{r−d}`;
(b) in every processing order, the column of every block in the next round is `x+ū_i`. Its capture
probability by any past-measurable list of `L` blocks is at most `L/(m−1)`. This also holds on the failure
event when `r ≤ d−2`, which is then automatic;
(c) a past-preselected balanced union `T` of current components is closed iff `ū_i ∈ Stab(T)`. This is a
proper subgroup, so the probability is at most `(m/2−1)/(m−1)`, with equality for a hyperplane;
(d) every failure is certified by one of the `m−1` fixed hyperplane cuts. For *any* independent exact laws the
probability of such a failure is at most `(m−1)(AN^{−25})^r`, by the fixed-cut bound of
`HelfgottExactGiantTail.html`.

So column prediction (Theorem 1) and preselected cuts (the entropy method) both fail on these chains. Only
the union bound over a small fixed family handles them. (`translation 14 5 3000`: capture 0.0157 against
predicted 0.0146 for lists of size `(d+1)2^{r−1}`. Hyperplane closure frequency 0.49.)

**Proposition 6 (label-blind pairing chains).** Suppose a block-pairing law is invariant under permutations
of the blocks. Then it is the uniform perfect matching of the `m` blocks. Two independent uniform pairings
have no `0.9m` block giant with probability bounded below; the Monte Carlo gives 0.685 at `m = 1000` and 0.654
at `m = 4000`. For three, `P(no 0.9m giant) ≤ m·binom(m/2,⌈m/20⌉)^{−1}`.

*Proof.* A matching preserves a fixed `k`-set with probability `ρ_k = binom(m/2,k/2)/binom(m,k)`. A union
bound over sets of size `k ∈ [0.1m, 0.5m]` gives the sum of `binom(m,k)ρ_k³`. Since
`binom(m/2,k/2)² ≤ binom(m,k)`, each term is at most `binom(m/2,k/2)^{−1}`. □ (`firstmoment` gives the exact
sum `e^{−0.164m}`. `pairings`: 0/2000 failures at `r = 3`.) With `m ≍ √N` this is `e^{−Ω(√N)}`. No fixed
family of size `N^{O(1)}` certifies these chains, but they cannot be continued past two rounds. That costs an
additive `O(1)` in the exponent, not a rate.

## 6. Conjecture 7 and the cancellation

**Conjecture 7.** At the window, consider independent exact laws on final failure in which at least `3` free
attempts are consistent, that is, their union stays below the stage threshold. Then, outside probability
`N^{−25r(1−o(1))}`, the failure is certified by a cut family fixed in advance of size `N^{o(r)}`. Together
with Corollary 2 and the fixed-family union bound, this would give `F_N(r) = N^{−25r(1+o(1))}` for
`r ≫ ln ln N`, and the 1/2 gap would close.

**The cancellation (heuristic interpolation).** Mix `K` fixed identifications of the blocks with `F_2^d`, and
let each round use translations under one of them. A fixed cut is then closed by a round's bad part with
probability `q ≈ 1/(2K)`. The fixed-cut test allows the mixture weight `p ≲ N^{−25}/q`. Consistency of `r`
rounds needs a common identification, with probability `≈ K^{−(r−1)}`, and a proper span. The total is

    ≈ (N^{−25}·2K)^r K^{−(r−1)} m 2^{−r} = K m N^{−25r}.

The per-cut unpredictability that cheapens each round is paid back exactly by the cost of consistency. The
two extremes, `K = 1` (Proposition 5) and `K → ∞` (Proposition 6), are the two obstructions above.

## Not claimed

The note proves no rate better than 49/2 and no counterexample to 25. Conjecture 7 is open. It is not
shown that the single-round value `N^{−49/2}` for a block pairing at a known partition is attained by an exact
law. The collision test bounds it above, and a naive orthogonal tilt gives only `N^{−50}`. Propositions 5 and 6
are statements about the model chains. Part (d) and Lemmas 3 and 4 are general. Theorem 1 uses the audited
per-colour centred moment as an input. Monte Carlo figures are seeded floating-point summaries.
