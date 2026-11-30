# Width k+1 and k+2 for sparse exact products: one-anchor exclusions and two-anchor certificates

Checker: `HelfgottNextWidthRigidity.py` (with `HelfgottNextWidthRigidity.c`, compiled into a temp directory).
Run `python3 HelfgottNextWidthRigidity.py`. It needs numpy, scipy (user site, so no `-I`) and `cc`. The default run takes
about 1 minute. `--n18` adds the N = 18 table with certificates (about 6.5 minutes, verified passing). `--n20` adds
two N = 20 controls. The full N = 20 rows were run with the same LP code outside the checker, and the flag was not
rerun. Theorem 1 is
written mathematics with exact rational checks. The finite tables are LP computations. Every claimed **infeasibility**
carries an exact rational Farkas certificate that the checker verifies in integer arithmetic. The exceptions are the
k = 4, 5 width-(k+1) LPs, which are floating point and labelled as such. Feasibility claims use floating-point HiGHS
only. Nothing is kernel-checked.

Builds on `HelfgottSupportTradesCross.md` (notation, Theorem 1 = width-2 classification, Proposition 3 = pin
determination, §4 = the width-(k+2) barrier).

## Verdict for the lead

* **Width k+1 is impossible even against a single anchor, for k = 2 and k = 3 at every N (Theorem 1).** Exact
  4-wise (resp. 6-wise) laws cannot keep all widths ≤ 3 (resp. ≤ 4) against one fixed matching once N ≥ 8
  (resp. N ≥ 10). The proof is a residue argument with one explicit low-degree polynomial per residue class. The
  profile LP shows the same for k = 4, 5 at every N tested (floating point). So the "aligned near-Steiner"
  rectangles of Proposition 3, with all widths ≤ k+1, do not exist for k = 2, 3. They exist for k = 1 (translations).
  The `SupportTradesCross` remark that one anchor rules out width k+1 only for k ≥ 20 is therefore not sharp.
* **Width k+2, k = 2 (all widths ≤ 4): no bounded rectangle for 10 ≤ N ≤ 14, by product-level certificates.** The
  certificate is a **two-anchor** obstruction. In a product, ν must be bounded against *every* A ∈ S, so in particular
  against two distinct support points at once. The one-anchor model never faces this. At N = 12 no exact 4-wise ν is
  width-≤ 4 against *any* two distinct matchings, although one anchor is feasible. At N = 14 only anchor pairs with
  no common edge survive, and then a code lemma (Lemma 3) contradicts the 2-edge exactness of μ. All infeasible
  cases have exact Farkas certificates.
* **N = 16 and 18 give structure, not a contradiction.** At N = 18 every anchor pair sharing ≥ 2 edges is
  infeasible. A rectangle there would force **both μ and ν to be uniform on 2-Steiner systems of perfect matchings**
  (255 matchings, each pair of disjoint edges covered exactly once), with restricted pair types (Corollary 5). I could
  not decide whether such a pair exists.
* **The two-anchor obstruction does not persist.** At N = 20 anchor pairs sharing two edges are feasible again
  ([8,1,1], [6,2,1,1], [5,3,1,1], [4,4,1,1]). A counting identity (§5) shows that two-anchor partner sets are
  typically huge for large N. An asymptotic certificate must test at least K+1 = k+3 support points of one side
  jointly. That is the precise sense in which the product has to be used "non-locally".
* **Width k+2, k = 3 (all widths ≤ 5).** One anchor is already infeasible at N = 12, 14, 16 and 22, so rectangles are
  excluded there trivially. The first product-level size is N = 18. That two-anchor run did not finish in this
  session (see Status).
* **2-Steiner systems of perfect matchings exist** on 6 and 10 points and do not exist on 8 points (exact cover). This
  settles the existence question left open in `SupportTradesCross` Proposition 3, at least in small cases. N = 12 is
  undecided here.

## Setting

As in `SupportTradesCross`: N = 2m labels, μ and ν independent laws on perfect matchings with supports S and T,
*exact 2k-wise* meaning that every j-partial (j disjoint edges, j ≤ k) is contained with probability 1/D_j, where
D_j = (N−1)(N−3)···(N−2j+1). The width of an overlay component is its number of A-edges. A *K-bounded rectangle*
is a pair with every A ∈ S, B ∈ T having all widths ≤ K. Write Ω_R(K) for the matchings B with R ∪ B K-bounded, and
c_j(R,B) for the number of width-j components.

**Moment identity.** For every exact 2k-wise ν, every fixed R and every exponent vector a with weighted degree
w = Σ j a_j ≤ k,

  E_ν ∏_j (c_j)_{a_j} = (m)_w ∏_j (2^{j−1}/j)^{a_j} / D_w,

the uniform value. The left side counts ordered tuples of distinct cycles, each a w-partial with
∏(2^{j−1}(j−1)!)^{a_j} completions on (m)_w/∏(j!)^{a_j} choices of R-edges. Each has probability 1/D_w. No symmetry
is needed. Write a = E c_1 = m/(2m−1), b = E c_2 = E(c_1)_2 = m(m−1)/((2m−1)(2m−3)) and
t = E(c_1)_3 = E c_1c_2 = (3/4)E c_3 = (m)_3/D_3. All three decrease to 1/2, 1/4, 1/8 as m grows.

## Theorem 1 (width k+1 against one anchor, k = 2, 3)

*Let R be any perfect matching on N labels. No exact 4-wise ν has all widths of R ∪ B at most 3 when N ≥ 8. No exact
6-wise ν has all widths at most 4 when N ≥ 10.*

*Proof for k = 2.* All widths ≤ 3 means c_1 + 2c_2 ≡ m (mod 3) for every B. In each residue class there is a
polynomial of weighted degree ≤ 2 that is nonnegative on every admissible (c_1, c_2) but has negative uniform mean.
By the moment identity it has the same negative mean under ν, a contradiction.
* m ≡ 2: (0,0) is excluded, and c_1 = 1 forces c_2 ≡ 2, so c_2 + (c_1)_2 ≥ 1. The mean is 2b < 1, since
  2m² − 6m + 3 > 0.
* m ≡ 1: c_1 = 0 forces c_2 ≥ 2, so c_2/2 + c_1 ≥ 1. The mean is b/2 + a, and b/2 + a < 1 ⟺ 3(m−1)(m−2) > 0.
* m ≡ 0: c_1 = 1 forces c_2 ≥ 1 and c_1 = 2 forces c_2 ≥ 2, so 2c_2 + c_1(c_1 − 3) ≥ 0. The mean is
  3b − 2a < 0 ⟺ m > 3. ∎

*Proof for k = 3.* Now c_1 + 2c_2 + 3c_3 ≡ m (mod 4). The four certificates, found by LP and verified exactly, are:

| m mod 4 | f ≥ 0 on admissible profiles | E f |
|---|---|---|
| 0 | c_3 − c_1 + c_1c_2 + C(c_1,3) | (5/2)t − a < 0 ⟺ (3m−5)(m−4) > 0 |
| 1 | 15c_3 + 15c_1 − 6(c_1)_2 + (c_1)_3 − 15 | 21t + 15a − 6b − 15 < 0 |
| 2 | c_3 + 2c_2 + (c_1)_2 − 2 | (4/3)t + 3b − 2 < 0 |
| 3 | c_3 + c_1c_2 + C(c_1,3) − 1 | (5/2)t − 1 < 0 |

Nonnegativity is a finite case check on c_1 ≤ 6, where the residue forces c_3 ≥ 1 or c_2 ≥ 1 exactly where a term
would go negative. For larger c_1 the leading falling factorial dominates. The c_2 and c_3 terms have nonnegative
coefficients. The mean bounds follow from monotonicity of a, b, t: for
row 1, 21·(4/21) + 15·(5/9) − 6/4 − 15 < 0 at m = 5. The checker verifies the lattice inequalities on a box and the
means exactly for m ≤ 2000. ∎

*What this changes.* Proposition 3 of `SupportTradesCross` reduced width-(k+1) rectangles to aligned near-Steiner
systems for 2 ≤ k < 20. For k = 2, 3 even one side is impossible. The profile LP gives the same for k = 4, 5 at
m ≤ 21 (floating point, check 1c). So the first width where a sparse exact product can live is genuinely k+2. The
k = 1 analogue fails: translation 1-factorizations give width-2 rectangles (Theorem 1 of `SupportTradesCross`). The
argument is one-sided, because a residue constraint with low-degree moments is all it uses. Such moments cannot
exclude width k+2 for one anchor, since the one-anchor construction exists (table 2). The width-(k+2) one-anchor
LP is feasible for k = 2 at every 12 ≤ N ≤ 80. For k = 3 it fails at N ∈ {12, 14, 16, 22} and holds at every
other N ≤ 70 with N ≥ 18.

## Lemma 2 (two-anchor reduction)

*If (S, T) is a K-bounded rectangle and ν is exact 2k-wise, then for every pair A ≠ A′ in S there is an exact
2k-wise law on Ω_A(K) ∩ Ω_{A′}(K), namely ν itself. Feasibility depends only on the overlay type of A ∪ A′.*

Two pairs with the same overlay profile are simultaneously conjugate. The LP is symmetrized over Aut(R, R′),
which is legitimate because averaging an exact law over symmetries of the constraint set keeps it exact. The one-anchor
model is the case A = A′ (profile 1^m). The roles of S and T are symmetric.

## Lemma 3 (code lemma)

*Let μ be exact 2k-wise and suppose distinct support points share at most s edges. Then s ≥ k−1. If s = k−1, μ is
uniform on a k-Steiner system of perfect matchings: |S| = D_k, and every k-partial lies in exactly one member.*

*Proof.* If s+1 ≤ k, each (s+1)-partial P lies in at most one member A_P, and exactness gives μ(A_P) = 1/D_{s+1}.
So every member has weight 1/D_{s+1}, and every (s+1)-partial is covered exactly once. If s+1 < k, a k-partial then has
probability 0 or 1/D_{s+1} ≠ 1/D_k. ∎

## Theorem 4 (finite certificates, k = 2, K = 4)

Orbit-reduced two-anchor LPs over all overlay types R ≠ R′ (table 3; exact Farkas certificates for every infeasible
type at N = 12, 14, 16, 18):

| N | feasible types for (R, R′), R ≠ R′ | consequence for a 4-bounded rectangle with exact 4-wise μ, ν |
|---|---|---|
| 10 | none (one anchor already infeasible) | none exists |
| 12 | none (one anchor feasible) | \|S\| = 1, contradiction. Needs only ν exact and \|S\| ≥ 2 |
| 14 | [7], [4,3], [3,2,2] (no common edge) | S edge-disjoint ⇒ \|S\| ≤ 13 < D_2 = 143 (Lemma 3, s = 0) |
| 16 | all types with ≤ 1 common edge, plus [6,1,1] | S, T codes: ≤ 2 common edges, and 2 only as [6,1,1] |
| 18 | [9],[8,1],[7,2],[6,3],[6,2,1],[5,4],[5,3,1],[5,2,2],[4,4,1],[4,3,2],[3,3,3] | Corollary 5 |
| 20 | [10], [9,1], [8,1,1], [6,2,1,1], [5,3,1,1], [4,4,1,1], [4,3,2,1], [3,3,3,1]: all feasible (8 of 42 types tested) | no Steiner forcing |

For N ≤ 8 every pair is 4-bounded (m ≤ 4), so rectangles exist trivially there. **So for k = 2 a width-(k+2)
rectangle is impossible for 10 ≤ N ≤ 14, and the obstruction is product-level at N = 12 and 14.** The one-anchor
model is feasible at both sizes.

**Corollary 5 (N = 18).** A 4-bounded rectangle on 18 labels with exact 4-wise μ and ν has both laws uniform on
2-Steiner systems of perfect matchings (Lemma 3 with s = 1). Each system has 255 members and 15 through each edge.
Within each system, pairs have one of the overlay types [8,1], [6,2,1], [5,3,1], [4,4,1]. Removing a common edge e,
the 15 members through e form a 1-factorization F_e of K_16 whose pairwise unions are of type [8], [6,2], [5,3] or
[4,4]. Cross pairs F_e(S) × F_e(T) form a 1-edge-exact rectangle of width ≤ 4 on 16 points. This leaves a clean
finite question: do two such Steiner systems exist? Its two-anchor relaxation at k = 1 is feasible, so it does not
decide the question.

## §5 Why two anchors cannot be the asymptotic certificate

For fixed R, write p_K(m) = |Ω_R(K)|/(2m−1)!! = [z^m] exp(Σ_{j≤K} z^j/(2j)) / (4^{−m}C(2m,m)), which is
m^{−m/K}e^{O(m)}. For a uniform second anchor R′, exactly,

  E_{R′} |Ω_R(K) ∩ Ω_{R′}(K)| = (2m−1)!! p_K(m)² = m^{(1−2/K)m}e^{O(m)} → ∞ for K ≥ 3,

so two-anchor partner sets are typically enormous. The N = 20 data, where common edges are feasible again, agree.
For r independent uniform anchors the same identity gives (2m−1)!! p_K(m)^r → 0 as soon as r ≥ K+1. So K+1 = k+3
*generic* anchors have no common bounded partner, while exact laws only make their support points look
low-degree-generic one at a time. Any certificate that beats the one-anchor optimum must therefore test about k+3
support points of one side **jointly**. That event has unbounded degree, and it is exactly where the
moment/count/pin family of `SupportTradesCross` §4 is blind. The finite certificates above work only at small N, where two anchors
already constrain a configuration of 12–18 labels.

## Relation to Steiner systems and sharply transitive sets

* 2-Steiner systems of perfect matchings exist on 6 points (all 15 matchings) and on 10 points (63 matchings, found
  and verified by exact cover). They do not exist on 8 points (MILP infeasible). N = 12 timed out at 400 s here.
* A uniform law on a k-Steiner system is exact 2k-wise. Group-generated systems (sharply transitive sets of
  involutions) cannot give bounded rectangles at strength six, because Theorem 2 of `SupportTradesCross` forces
  ⟨S⟩ ⊇ A_N. Lemma 3 is the only place where Steiner systems enter a product result here: they are the extremal codes
  forced at N = 18.

## Checker contents

1. Theorem 1: lattice nonnegativity on a box and exact means for 8 ≤ N ≤ 6000 (k = 2) and 10 ≤ N ≤ 4000 (k = 3).
   Plus the float profile LP for k = 4, 5.
2. One-anchor width-(k+2) tables, with exact Farkas certificates at the infeasible sizes (k = 2: N = 10;
   k = 3: N = 12, 14, 16, 22).
3. Two-anchor LPs for k = 2, K = 4 at N = 12, 14, 16 (and 18 with `--n18`), with feasible-type lists and exact
   certificates for every infeasible type. One-anchor controls are feasible.
4. Code-lemma arithmetic.
5. 2-Steiner existence at N = 6, 8, 10.

## Status against the brief

* **Construct or rule out, k = 2, width ≤ 4.** Ruled out for 10 ≤ N ≤ 14 by product-level two-anchor certificates.
  At N = 18 it is reduced to a pair of 2-Steiner systems of matchings with restricted pair types. N = 16 and N ≥ 20
  remain open.
* **k = 3, width ≤ 5.** Ruled out at N = 12, 14, 16, 22 (one-anchor infeasibility). Open from N = 18. The N = 18
  two-anchor computation did not complete in this session: it needs about 15 GB and more than 10 minutes per type.
* **Width-2 classification and pin determination.** Theorem 1 here supersedes the width-(k+1) part of Proposition 3
  for k = 2, 3: no aligned near-Steiner pair is needed because one side alone is impossible.
* **Asymptotic restriction beyond one anchor.** No theorem. §5 shows that the two-anchor mechanism behind the finite
  certificates cannot persist, and that a genuine certificate must couple at least k+3 draws of one side.
