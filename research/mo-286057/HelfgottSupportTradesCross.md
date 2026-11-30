# Support trades and bounded-width rectangles (MO 286057(b))

Checker: `HelfgottSupportTradesCross.py`. Run `python3 HelfgottSupportTradesCross.py`. It needs numpy and scipy
from the user site, so do not use `-I`. It takes about 25 s and all checks pass. The proofs below are written
mathematics. Nothing is kernel-checked. Theorem 2 cites the CFSG classification of 3-transitive groups.

Read first: `HelfgottProductMeanGrowth.html`, `HelfgottNeutralReference.html`, `HelfgottNonlinearTradeSeeds.md`,
`HelfgottMatchingExtensionOperators.html`. Also used: `HelfgottRectangleCorruption.html` (coupled obstruction),
`HelfgottMixedSampleProduct.md` (polarization), `HelfgottIndependentCutAlgebras.html` (the bounded-cycle gap),
`HelfgottLongRelationActions.md` and `HelfgottCubicSeeds.py` (group and certificate routes, parallel count π).

## Verdict for the lead

* **No proof of (b), and no all-bad pair at strength six.** I did not get growing mean component size for a
  supported pair of arbitrary exact 100-tuple laws. I did not find an explicit all-bad product at strength six.
* **Small N is uninformative.** I ran alternating-LP minimization of the cross giant probability over pairs of
  exact laws at N = 10, using all 945 matchings. It stalls at 0.37–0.40 for strength 4 and strength 6, close to the
  uniform 384/945 = 0.406. Below N = 20, "giant" means connected, so this says nothing asymptotic. Nothing from
  this search is recorded as a result.
* **What I do have: three exact results about the genuine supports.** Each uses both supports, or the support's
  full group, rather than moments.
  1. **Theorem 1 (width-2 rectangles are only translations).** Suppose both laws have exact one-edge
     marginals and every supported overlay has all components of width ≤ 2. Then N = 2^m and
     S = T = the N−1 translations of one regular elementary abelian 2-group. So such a rectangle dies as soon
     as **either** side has two-edge exactness. This is a genuine rank-one statement: it fails for coupled laws,
     which can keep all low moments with any component structure. Exhaustively confirmed at N = 8 (30
     rectangles, one per translation group).
  2. **Theorem 2 (strength-six supports generate the alternating group).** If every 3-edge prescription has
     positive probability and the 2-edge upper bound holds, the support generates a 3-transitive group. For
     even N ≥ 26 it is A_N (4 | N) or S_N (N ≡ 2 mod 4). The affine and PΓL(2,q) cases are excluded by a
     parallel-pair count and a third-partner count. So no all-bad construction at strength six can live inside
     a proper geometric group. It must be "non-group-closed" on both sides.
  3. **Proposition 3 (pin determination at the first uncontrolled width).** For exact 2k-wise μ and ν,
     E c_{k+1} ≤ (m/(k+1))·∏_{i=1}^{k}(1 − 1/(2m−2i+1)), where c_w counts overlay cycles of width w. If the bound
     is attained within a factor (1−δ), **both** laws are (1−δ)²-pin-determined: k random edges of a draw predict
     each further edge with average probability ≥ (1−δ)². A product with almost all mass at width k+1 is therefore
     a near-Steiner system of matchings on each side. Theorem 1 is the exact k = 1 case.
* **What this says about the "uniformize inside support-induced fibres" plan.** The fibres of a k-pin redraw
  are T ∩ C(E) with |E| = k. In exactly the regime the plan must handle, Proposition 3 makes these fibres
  essentially single points, so there is nothing to uniformize. This matches the point-mass posteriors of
  MatchingExtensionOperators. The plan cannot be the step that forces growth.
* **The barrier is the same one.** The same Cauchy–Schwarz gives no constraint at width k+2: the bound is of
  order N²/(k+2) cycles, far above m (§4). So any argument built from cycle counts, pin ratios or self-overlaps
  stops at width k+2. That is exactly the one-anchor optimum 2(r+2) vertices of `MatchingSharpMoments`. Product
  structure that beats a fixed anchor has to be used non-locally.

## Setting

N = 2m labels. μ and ν are independent laws on perfect matchings, with supports S and T. *Exact 2k-wise* means that
every partial matching E with |E| ≤ k has μ(E ⊆ A) = 1/D_{|E|}, where D_j = (N−1)(N−3)···(N−2j+1). The
exact 100-tuple laws give k = 50. The width of an overlay component is its number of A-edges. A doubled edge has
width 1. The product AB acts on the A-edges of each component as a rotation, so

  all components of A ∪ B have width ≤ K  ⇔  (AB)^L = 1 with L = lcm(1,…,K)  ⇔  ⟨A,B⟩ has orbits of size ≤ 2K.

A *bounded rectangle* is a pair (S,T) with this property for every A ∈ S and B ∈ T. Widths ≤ k are controlled by
one side alone: for any fixed A, exact 2k-wise ν gives every width-≤ k cycle its uniform probability. So the
expected number of vertices in such components is O(√(km)). All difficulty sits in widths in (k, K]. There,
`RectangleCorruption` shows that bounded-degree joint moments cannot distinguish a product from a coupling.

## Theorem 1 (width-2 rectangles)

*Suppose μ and ν have exact one-edge marginals, P(xy ∈ A) = 1/(N−1) for all x ≠ y. Suppose also that every
A ∈ S, B ∈ T has all overlay components of width ≤ 2. Then N = 2^m, and there is a regular elementary abelian
2-group C ≤ Sym(X) with S = T = C∖{1}. The laws are uniform on C∖{1}.*

*Proof.*
* Width ≤ 2 for every component means (AB)² = 1. Since A and B are involutions, this says AB = BA. So
  S ⊆ C(⟨T⟩), the centralizer.
* One-edge exactness gives every pair xy positive probability under ν, so ⟨T⟩ is transitive. The centralizer of a
  transitive group is semiregular: an element fixing one point fixes the whole orbit, which is X.
* One-edge exactness for μ gives, for a fixed x and every y ≠ x, some A_y ∈ S with A_y(x) = y. These lie in the
  semiregular group C = C(⟨T⟩), whose elements are determined by the image of x. So |C| ≥ N, C is regular, and
  every nonidentity element of C is one of the involutions A_y.
* A group in which every nonidentity element is an involution is elementary abelian. So C ≅ F_2^m acting by
  translations, and S = C∖{1}.
* By symmetry T ⊆ C(⟨S⟩) = C(C) = C, because a regular abelian group is its own centralizer. With the one-edge
  covering, T = C∖{1}. Each pair is an edge of exactly one translation, so both laws are uniform. ∎

*Corollary.* Two translations by a and b with a + b ≠ c + d cannot both contain disjoint edges with differences
a, b and c, d. Every non-parallel 2-edge prescription has probability zero. So a bounded rectangle of width 2
is impossible as soon as either side has exact (or even positive) 2-edge marginals, for N ≥ 6.

*Why it is product-level.* The `RectangleCorruption` coupling keeps every joint edge moment of degree ≤ h while
imposing a balanced cut, and the fixed-anchor laws keep exact one-side moments. Neither gives two supports with
S × T commuting, because the proof uses the full centralizer of the whole support. This is the simplest instance
of a global relation between the genuine supports.

*Check 1.* At N = 8 the checker enumerates every choice of members B_1,…,B_7 ∈ T through the edges 0y (2,491
search nodes). For each choice it takes the maximal S = C({B_y}) and tests one-edge feasibility by LP. Every
feasible S is a translation set with C(S) = S. There are exactly 30 of them, which is 8!/|AGL(3,2)|. This covers
every admissible rectangle, not only Galois-closed ones: a feasible S₀ inside a translation 1-factorization must
equal it, and then T₀ ⊆ C(S₀).

## Theorem 2 (the group generated by a strength-six support)

*Lemma 2a.* Suppose every j-edge prescription has positive ν-probability and N ≥ 3j. Then ⟨T⟩ is j-transitive.

*Proof.* Take ordered j-tuples x and y of distinct labels. If they are disjoint, a member of T containing the
edges x_i y_i maps x to y. Otherwise choose z disjoint from both, which N ≥ 3j allows, and compose two such
members. ∎

*Lemma 2b (parallel pairs).* Suppose N = 2^d with d ≥ 4. Then no law supported on affine fixed-point-free
involutions has a two-edge upper bound with factor < 2(2^{d/2−1} − 1)(N−3)/(N−2).

*Proof.* Let x ↦ Mx + c be such an involution, so M² = I. Its edge differences (M+I)x + c take at most 2^ρ values,
where ρ = rank(M+I) ≤ d/2 because (M+I)² = 0. Distinct parallel edges are automatically disjoint. Counting gives
π = (N/4)(2^{d−ρ−1} − 1) ≥ (N/4)(2^{d/2−1} − 1) parallel pairs, which is exact at every rank (check 2). π is a sum
of 2-edge cylinders, with uniform mean N(N−2)/(8(N−3)). ∎

This is the strength-4 remark of `HelfgottCubicSeeds.py`. It is re-proved here with the exact constant.

*Lemma 2c (PΓL).* Let q be odd, q ≥ 7, and N = q+1. Then no support inside PΓL(2,q) has all 3-edge prescriptions
positive.

*Proof.* Fix distinct x₁, y₁, x₂, y₂, x₃. Write g = h∘φ with φ in the Galois group of order e = log_p q and
h ∈ PGL(2,q). For each φ, h is determined by the images of x₁, y₁, x₂, because PGL(2,q) is sharply
3-transitive. So at most e members can contain x₁y₁ and x₂y₂, and they give at most e third partners y₃.
Positivity needs all N − 5 = q − 4 values of y₃. ∎ (Check 3: brute force over PGL(2,29) and PGL(2,31) gives at
most one third partner.)

**Theorem 2.** *Let N ≥ 26 be even. Suppose ν gives every 3-edge prescription positive probability and has
2-edge upper factor below 2. Then ⟨T⟩ = A_N if 4 | N, and ⟨T⟩ = S_N if N ≡ 2 mod 4.*

*Proof.* By Lemma 2a and the CFSG list of 3-transitive groups, ⟨T⟩ is one of three kinds:
* A_N or S_N;
* AGL(d,2), with N = 2^d (2⁴:A₇ only occurs at N = 16);
* a group between PSL(2,q) and PΓL(2,q), with N = q+1. Mathieu degrees are ≤ 24.

Lemmas 2b and 2c remove the second and third kinds. Fixed-point-free involutions are even exactly when N/2 is
even. ∎

*Consequences.* This applies to every exact strength-6 law, so in particular to both factors of any putative
all-bad product at strength six or more. Such a product cannot be built inside one of the geometric groups that
carry the five-wise and rank-certificate seeds. Nor can bounded order of all products AB be inherited from a
bounded-exponent ambient group, since A_N has unbounded exponent. At strength 4 the same argument leaves only
almost-simple 2-transitive groups for ⟨T⟩; the affine ones are removed by Lemma 2b. `LongRelationActions` treats
these group-orbit certificates in detail.

## Proposition 3 (pin determination at width k+1)

Let μ be exact 2k-wise. For a (k+1)-edge partial matching P, put θ_μ(P) = D_k μ(P). Exactness gives
μ(P∖e) = 1/D_k for each e ∈ P. Therefore

  θ_μ(P) = P_μ(e ⊆ A | P∖e ⊆ A)  for **every** e ∈ P,   0 ≤ θ_μ ≤ 1,

and summing over the C(N−2k,2) possible extensions of a fixed k-set gives mean 1/(N−2k−1). (Check 4 verifies the
identity μ(P∖e) = 1/D_k on a random exact 2-edge law at N = 10.)

Each (k+1)-edge P on 2k+2 labels has exactly M = 2^k k! partners Q forming a single alternating cycle with it, and
conversely. Hence

  E_{μ×ν} c_{k+1} = D_k^{−2} Σ_{(P,Q)} θ_μ(P)θ_ν(Q)
                  ≤ D_k^{−2} M (Σ_P θ_μ²)^{1/2}(Σ_Q θ_ν²)^{1/2}
                  ≤ D_k^{−2} M Σ_P θ_μ = M C(m,k+1)/D_k = (m/(k+1)) ∏_{i=1}^{k} (2m−2i)/(2m−2i+1).

The first inequality is Cauchy–Schwarz over the cycle pairs. The second uses θ² ≤ θ and Σ_P θ_μ = D_k C(m,k+1).
The value m/(k+1) is the largest number of width-(k+1) cycles an overlay can have, so the bound by itself
constrains nothing. Its equality cases are what carry information.

**Proposition 3.** *Suppose E c_{k+1} ≥ (1−δ)·m/(k+1). Then for each of μ and ν,*

  E_{A∼μ, P uniform (k+1)-subset of A} θ_μ(P) ≥ (1−δ)².

*That is, given k uniformly chosen edges of a draw, each further edge of the draw is reproduced by an independent
draw conditioned on those k edges with average probability at least (1−δ)².*

*Proof.* Write R_μ = Σ θ_μ²/Σ θ_μ ≤ 1 and R_ν likewise. The display gives (1−δ) ≤ (R_μR_ν)^{1/2}, so
R_μ ≥ (1−δ)². Moreover Σ_P θ_μ(P)² / Σ_P θ_μ(P) = Σ_P μ(P)θ_μ(P)/Σ_P μ(P), which is the stated average. ∎

*Interpretation.* At δ = 0 every θ is 0 or 1, so each k edges of a support matching determine it. μ is then uniform
on a *k-Steiner system of matchings*: |S| = D_k, and every k-edge partial matching lies in exactly one member. The
cycle pairs must also be aligned, θ_μ(P) = θ_ν(Q). For k = 1 a Steiner system is a 1-factorization, and alignment
of all pairs is Theorem 1, so only the affine 1-factorization survives. For 2 ≤ k < 20 a bounded rectangle with
all widths ≤ k+1 has δ = O(√(k/m)), so it needs two aligned near-Steiner systems. (For k ≥ 20 the one-anchor sharp
optimum already excludes width k+1.) I could not decide whether 2-Steiner systems of perfect matchings exist.
These are (N−1)(N−3) matchings with every pair of disjoint edges covered exactly once.

*Relation to support trades.* For such laws the k-pin redraw kernel ν_E is within O(δ) of the identity on the
unpinned edges. The "conditional support trade" is then trivial in exactly the near-extremal regime. A fibre
uniformization argument therefore has to work with pins that do *not* determine the draw. Those are the
non-extremal laws, which already have mass at widths ≥ k+2.

## §4 The barrier at width k+2

Repeat the computation for (k+2)-edge P with θ^{(2)}_μ(P) = D_k μ(P). This is the conditional probability of the
two extra edges, with mean ≈ 1/N² and maximum 1. Cauchy–Schwarz now gives E c_{k+2} ≲ N²/(2(k+2)), against the
trivial cap m/(k+2). Width k+2 is unconstrained by any count of this type. Hölder with more copies (Col_K of
`MixedSampleProduct`) and self-overlap moments E C(|A∩A′|, w) have the same defect. The diagonal A = A′ alone
contributes μ(A)·C(m,w) ≥ C(m,w)/|S|, and exactness caps μ(A) only at 1/D_k. So these counts certify nothing beyond
width about log|S|/log N, and exact laws can have |S| as small as about N^{2k}.

The fixed-anchor construction of `MatchingSharpMoments` puts all mass at widths k+1 and k+2 against one red
matching. So the honest summary is this: everything in the moment/count/pin family is consistent with a product
that does as well as the best fixed anchor. To force growth one must show that **two exact supports cannot both
be one-anchor-optimal against each other at width k+2**. That is the precise intermediate target I recommend. Its
k = 1 analogue at width 2 is Theorem 1, and it is true there.

## Status against the brief

* **Fibre uniformization by conditional support trades.** Analysed. It is vacuous in the near-extremal regime
  (Proposition 3) and cannot by itself push past width k+2 (§4).
* **Quantitative inverse theorem for bounded rectangles.** Complete at width 2 (Theorem 1). At width k+1 it
  reduces to aligned near-Steiner systems (Proposition 3). Open from k+2 on, which is where the problem lives.
* **Growing mean component size for an arbitrary sparse exact pair.** Not obtained.
* **Explicit all-bad pair at strength ≥ 6.** Not found. Theorem 2 shows both of its supports must generate A_N or
  S_N, so no construction inside a geometric group can work.
