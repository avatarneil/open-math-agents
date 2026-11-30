# Design-carrying supports and the H(0.1) exponent (MO 286057(b), two images)

Checker: `HelfgottWeakEntropy.py` (needs numpy/scipy, so do not run it with `-I`).
Modes: `closure`, `types N`, `anchors N trials`, `common N trials`, `galois N`.

## Answer for the lead

**Not achieved.** I have no strictly stronger exponent, no superexponential bound, and no
giant theorem for sparse supports. What follows explains why the routes suggested in the brief
cannot work as stated. Each barrier below is rigorous. The positive direction is conjecture only.

1. **The Fourier/Specht route sees only two-row components, and designs pin only j ≤ s of
   them** (Prop. 1). The cut-pair count behind the lead's bound splits exactly over the two-row
   isotypic components `(N−2j, 2j)`. Strength-s designs remove `1 ≤ j ≤ s` and leave
   `s < j ≤ t/2` free. The surviving dimensions are `exp(NH(.1) − O(log N))`, as noted.
   Separately, **any** weighted cut-counting function is at least `0.37√N` under the uniform
   law (Prop. 2). So no linear cut-witness argument can certify a giant, even for uniform
   images. The lead's bound gets around this only through support sizes, which designs do not
   control.
2. **Near-extremal shapes are *not* forced onto a fixed cut or a low-order junta. Design weights
   forbid that** (Prop. 3). Under any strength-2r design, a fixed cut of size t is closed with
   probability at most `E_U[(Z−a)^{2r}]/a^{2r}`. Exact values at t = N/10 are N^−13.3 for
   N = 4000 and 2r = 50, and the bound tends to `(O(r)/N)^r`. Any family of witness cuts covering
   a δ-fraction of the pairs therefore has `≥ δ(N/O(s))^s` members. In particular a witness cut
   chosen as a function of the X- and Y-edges at k fixed vertices needs `k ≳ s/2`. This is the
   opposite of the cut extremizer, which puts mass 1 on one cut.
3. **Multilinear moment certificates: completeness and the first blind levels** (Props. 4–5).
   Level (p,q) means p copies of X, q copies of Y, and test polynomials of degree ≤ s in each
   copy. The levels are *complete*: at fixed N, (b) holds iff some finite level (p,q) has a
   certificate. Levels (p,1) and (1,q) are provably blind, because Y uniform with X_i ~ iid
   fixed-anchor law given Y matches every moment. Level (p,q) is blind for all q as soon as
   "p-anchor designs" exist, meaning one design avoiding a giant with each of p given matchings,
   for the p-tuples produced by a 1-anchor law. **A proof of (b) must therefore exhibit a
   p-anchor obstruction with p ≥ 2.**
4. **Small-N data at strength s = 2 (4-wise tuples)** (§5). At N = 12, 2-anchor designs exist
   for exactly 6 of the 11 orbit types of (X1, X2). 3-anchor designs failed in all 8 random
   trials. At N = 14, p-anchor designs exist for p ≤ 5 and fail at p = 6, and 14 of the 15 2-anchor
   types are feasible (§5). Type (2,1⁵) is unresolved because its LP timed out. If it is feasible,
   the sufficient condition of Prop. 5(b) holds at p = 2 for N = 14.

The brief asked whether a strictly stronger exponent can be proved for design-carrying supports.
The design hypothesis is upward closed: adding matchings to a support keeps it design-carrying.
So the question is really about the partner sets `P(S) = {X : X ∪ Y non-giant ∀ Y ∈ S}`. The only
exact statement I have is Prop. 6, which excludes the exact extremizer. A strict exponent gain
remains a conjecture (C2).

## Setting

`V = [N]`, `N = 2m`, `M` = perfect matchings, `U` = uniform. An s-design is a law on M that gives
every set of ≤ s disjoint pairs its uniform inclusion probability. A t-wise uniform permutation
image gives s = ⌊t/2⌋, so k = 100 means s = 50. A *giant* is a component of X ∪ Y with > 0.9N
vertices. "Fail" means no giant. Equivalently, X and Y close a common set C with
`0.1N ≤ |C| ≤ 0.9N`. For a set C, `Cl(C)` is the set of matchings with no edge crossing C, and
`Z_C(X)` is the number of X-edges crossing C.

Standard facts used below. `L²(M) = ⊕_{λ⊢m} V_{2λ}` is multiplicity free, since
`(S_N, S_2≀S_m)` is a Gelfand pair. The functions of degree ≤ s (spans of indicators of
≤ s edges) are exactly `⊕_{λ_1 ≥ m−s} V_{2λ}`. Hence μ is an s-design iff `P_{2λ} μ = 0` for every
`λ ≠ (m)` with `λ_1 ≥ m−s`. Also `L²(binom([N],t)) = ⊕_{i≤min(t,N−t)} V_{(N−i,i)}`, again
multiplicity free.

## Rigorous results

**Prop. 1 (two-row identity).** Let `t ≤ N/2`, and write `P_j` for the projection onto
`V_{(N−2j,2j)}` in `L²(M)`. There are constants `κ_{t,j} ≥ 0` such that, for all signed
measures μ, ν on M,

    Σ_{|C|=t} μ(Cl C) ν(Cl C) = Σ_{j=0}^{⌊t/2⌋} κ_{t,j} ⟨P_j μ, P_j ν⟩.

If μ and ν are s-designs, the terms `1 ≤ j ≤ s` vanish. The j = 0 term equals the uniform value
`binom(N,t) U(Cl C)²`.

*Proof.* `T μ(C) = μ(Cl C)` is an S_N-equivariant map `L²(M) → L²(binom([N],t))`. By Schur's
lemma it maps `V_{2λ}` to zero unless `2λ` is a two-row shape `(N−i, i)`, which forces i = 2j.
On `V_{(N−2j,2j)}` it is a scalar multiple of an isometry, because both sides are multiplicity
free. Then expand `⟨Tμ, Tν⟩`. □

So the deviation of the cut-pair count from its uniform value lives entirely in
`s < j ≤ t/2`. Each such component has dimension
`binom(N,2j) − binom(N,2j−1) ≥ exp(NH(.1) − O(log N))` near j = N/20. Dimension counting gives
nothing.

**Prop. 2 (weighted cut counting cannot certify).** Let `Φ_c(X,Y) = Σ_t c_t · #{|C| = t : X, Y close C}`
with `c_t ≥ 0`, and suppose `Φ_c ≥ 1` on every failing pair. Then
`E_{U×U} Φ_c ≥ Σ_{k even, N/10 ≤ k ≤ N/2} binom(m,k/2)² / binom(N,k) ~ 0.37√N`.
The constant was computed for N = 200, 1000, 4000. Stirling gives the order √N.

*Proof.* For each even k in the range, a two-component pair of sizes k and N − k fails, so
`c_k + c_{N−k} ≥ 1`. A fixed t-set is closed by both images with probability `U(Cl C)²`, and
`binom(N,t) U(Cl C)² = binom(m,t/2)²/binom(N,t)` is symmetric under t ↔ N − t. □

By Prop. 1 the same lower bound holds for `E_{μ×ν} Φ_c` up to the terms `j > s`. Those terms
have no sign. Any cut-union argument must therefore choose witnesses *canonically*, which is
nonlinear in (X, Y). The lead's support bound does exactly this, and it does not survive passing
to weights.

**Prop. 3 (anti-concentration on a fixed cut).** For any strength-2r design μ, any t-set C and
any a > 0,

    μ(Cl C) = μ(Z_C = 0) ≤ E_U[(Z_C − a)^{2r}] / a^{2r}.

*Proof.* `p(z) = ((z−a)/a)^{2r}` is nonnegative with p(0) = 1. Also `Z_C` is a sum of edge
indicators, so `E_μ p(Z_C) = E_U p(Z_C)` when the degree is at most 2r ≤ s. □

The exact law of Z_C under U is `binom(t,z) binom(N−t,z) z! (t−z−1)!! (N−t−z−1)!! / (N−1)!!`.
The code evaluates the bound in exact rationals at t ≈ N/10:

| N | 2r = 2 | 2r = 10 | 2r = 50 | uniform `U(Cl C)` |
|---|---|---|---|---|
| 200 | N^−0.88 | N^−2.80 | N^−5.68 | N^−6.07 |
| 1000 | N^−0.90 | N^−3.43 | N^−10.45 | N^−23.5 |
| 4000 | N^−0.92 | N^−3.74 | N^−13.34 | N^−78.4 |

Asymptotically the bound is `(O(r)/N)^r`. This follows from sub-Gaussian concentration of Z_C
under U: switching two edges changes Z_C by at most 2. That step is standard, but I have not
written it out here. The table is exact.

*Corollary (no fixed-cut or junta witnesses).* Suppose a family F of cuts contains a common
closed cut for a μ × ν-fraction δ of pairs. Then `δ ≤ Σ_{C∈F} μ(Cl C) ν(Cl C) ≤ |F| · b²`. With
s = 50 and N = 4000 the table gives |F| ≥ δ N^{26}. A witness rule that reads the X- and Y-edges at k fixed
vertices has at most `N^{2k}` outputs. For a failing rectangle (δ = 1) this needs
`k ≥ r(1 − o(1))`, that is about s/2. A design rectangle never correlates with one fixed cut at
weight above b, unlike the density extremizer `Cl(C0) × Cl(C0)`.

**Prop. 4 (blind levels).** For every p there is a law on `(X_1, …, X_p, Y)` with the following
properties. Every product of indicator monomials of degree ≤ s in each coordinate has its
`U^{⊗(p+1)}` expectation. Every pair `(X_i, Y)` has all components of size ≤ 2h, with
2s < h ≤ 0.45N. Consequently no f of multidegree ≤ s that is ≤ 0 on `{∀i: (X_i, Y) fails}` has
`E_U f > 0`, and symmetrically for one X and q copies of Y.

*Proof.* Take Y uniform and X_i iid from the exact fixed-anchor law with anchor Y. This law
exists for any anchor; see `HelfgottExtremalPair.html`, "Exact laws with a fixed anchor". Every
conditional marginal is exactly uniform, so the expectations factor. □

This covers every second-moment, Cauchy–Schwarz-in-X or "condition on one image" argument
(compare BranchingPaths, Corollary 3).

**Prop. 5 (completeness, and reduction of level (p,q) to p-anchor designs).**
(a) Fix N. If every level (p,q) admits a law with product moments of multidegree ≤ s that is
supported on all-pairs-failing tuples, then (b) fails at N. In that case there are designs μ, ν
with `supp μ × supp ν` failing.
(b) Suppose some 1-anchor design for an anchor R has support G such that every p-tuple from G
admits a *p-anchor design*, meaning an s-design Y with `X_i ∪ Y` failing for all i. Then level
(p,q) is blind for every q.

*Proof sketch.* (a) Symmetrize over permutations of the X-indices and of the Y-indices. Apply finite
de Finetti on the finite set M and pass to a limit. The mixing measure on (μ, ν) satisfies
`E[μ(α)μ(α')] = U(α)U(α') = E[μ(α)]²`, so μ(α) = U(α) almost surely, and likewise for ν. Almost
every component is then a product of designs with failing rectangle. (b) Take Y_1 = R uniform,
X_1, …, X_p iid from the 1-anchor law given Y_1, and Y_2, …, Y_q iid p-anchor designs given the
X's. All conditional marginals are exact, so every multilinear moment factors. □

So a proof of (b) at large N must find, inside every design support, p-tuples (p ≥ 2) with no
p-anchor design. Conversely, a failing rectangle is the same thing as ν being an
`|S_A|`-anchor design.

**Prop. 6 (exact extremizer excluded).** Let `t = |C0|` be even, and suppose S_B carries a
1-design. Then `Cl(C0) × S_B` is not failing.

*Proof.* We have `E Z_{C0} = t(N−t)/(N−1) > 0`, so some Y ∈ S_B has Z ≥ 1, and Z ≥ 2 by parity.
Choose X on each side so that `X ∪ Y` restricted to that side is a set of paths through all
vertices, ending at the crossing stubs. Pair the stubs so that the crossing edges close the paths
into one Hamiltonian cycle. □

This is only qualitative. For a fixed typical Y, the failing fraction of Cl(C0) is a constant,
by Poisson–Dirichlet heuristics. Any exponential gain must come from failing against *all* of
S_B simultaneously.

## 5. Small-N data (strength s = 2; giant = Hamiltonian for N ≤ 18)

These are floating-point HiGHS LPs. Feasible points are re-checked for residual and positivity.
Infeasibility is the solver's verdict and is not certified.

**N = 12, exact orbit classification for p = 2.** Feasibility of F(X1, X2) depends only on the
cycle type of X1 ∪ X2 (in pairs).

| type | (6) | (5,1) | (4,2) | (4,1,1) | (3,3) | (3,2,1) | (3,1³) | (2,2,2) | (2,2,1,1) | (2,1⁴) | (1⁶) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2-anchor design | yes | yes | yes | **no** | yes | yes | **no** | **no** | **no** | **no** | yes |

Three facts about N = 12. Random anchor triples gave 0/4 feasible, both for random triples and
for triples with pairwise-Hamiltonian unions. About 90% of random pairs inside a 1-anchor
support F(R) admit 2-anchor designs (36/40, 36/40, 37/40, 36/40). The partner set of the
support of an LP vertex of a 1-anchor design (946 matchings) is the singleton {R}.

Pairs sharing 2–4 edges are obstructed, and so is type (2,2,2). So at N = 12 the sufficient
condition of Prop. 5(b) at p = 2 becomes this question: does F(R) contain a 2-design support in which no two members
share 2–4 edges or have type (2,2,2)? Members sharing ≤ 1 edge cover disjoint sets of
2-matchings. Such a support is forced to be a uniform family of 99 matchings covering every
2-matching exactly once, inside F(R). I did not settle this.

**N = 14.** Random anchors gave p-anchor designs for p = 1..5 (3/3 each) and none at p = 6
(0/3). Anchors chosen so that every pair of them has a giant union gave the same result.
Mean failing densities for p = 1..6 were 0.659, 0.436, 0.286, 0.187, 0.124, 0.088. Exact orbit
classification for p = 2: all 13 types tested are feasible, namely (7), (6,1), (5,2), (5,1,1),
(4,3), (4,2,1), (4,1³), (3,3,1), (3,2,2), (3,2,1,1), (3,1⁴), (2,2,2,1) and (2,2,1³). Type (1⁷) is
the 1-anchor case and is feasible. Type (2,1⁵) is **unresolved**: its HiGHS run hit the 2-hour limit without a verdict.
The N = 12 obstructions (4,1,1), (2,2,2) and (2,2,1,1) disappear at N = 14. They were small-N
effects. The anchor threshold rose from about 2 at N = 12 to 5 at N = 14, which supports C1.

## Conjectures and open points (not proved)

- **C1 (anchor threshold).** For fixed s and N → ∞, p-anchor designs exist for every p-tuple of
  "spread" anchors as long as p ≤ p*(N,s), with p* growing (at least polynomially) in N. If so,
  Prop. 5(b) blinds every level (p,q) with p ≤ p*. A proof of (b) must then work at multiplicity
  comparable to the size of a design support, which is at least about (N/2s)^s. This is
  consistent with Prop. 3.
- **C2 (strict exponent).** Failing rectangles whose sides both carry s-designs, s ≥ 2, have
  density product ≤ exp(−(H(.1) + c_s)N) with c_s > 0. Heuristic: X ∈ Cl(C0) must fail
  simultaneously against ≥ N^s spread Y's, and by Prop. 3 no single second cut can serve as a
  common witness. This is unproved. The obstacle is the positive correlation of failure events
  across different Y.
- **Near-equality structure.** Props. 3 and 6 show that the weight of a design-carrying near
  extremizer cannot sit on a fixed cut or on a witness rule of order below s/2. Whether the
  *support* can still be dominated by Cl(C0) up to e^{o(N)}, while the design lives on a sparse
  remainder, is exactly C2.
