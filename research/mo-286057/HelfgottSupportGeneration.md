# Support generation for fixed-image Helfgott(b) (MO 286057(b), Γ = a perfect matching R)

Checker: `HelfgottSupportGeneration.py`. Run `python3 -I HelfgottSupportGeneration.py`. It is pure Python, takes
about 10 s, and all checks pass. The proofs are written mathematics. Nothing here is kernel-checked. Theorem 3(c)
cites the CFSG list of 3-transitive groups.

Read first: `HelfgottSupportTradesCross.md` (Theorem 2: strength-6 supports generate A_N or S_N),
`HelfgottPrimeCycleProducts.html`, `MatchingInvariantPair.lean` (one orbit-closed support suffices),
`HelfgottFixedCutExtremum.html` (sharp fixed-cut closure probability), `HelfgottIndependentPartitionJoin.html`.

## Verdict for the lead

The question was whether boundedly many involutions, each taken from its own exact support, can be shown to
generate a group with an orbit larger than 0.9N, using group generation, spread, uniform domination or fixed-point
ratios. **No.** There is no positive theorem for unrestricted sparse supports. There are three sharp results that
show where group theory stops.

1. **Theorem 1 (support positivity is worthless: ℓ* = Θ(N/t)).** Suppose a hypothesis only asks that every
   ordered t-tuple map have positive probability. Then it needs at least 2(0.9m−1)/(3t+1) images, and
   ⌈0.9m/⌊t/2⌋⌉ images always suffice. So it needs linearly many images, not boundedly many. The extremal "lazy" supports
   still have the group properties: every member is a fixed-point-free involution, the support is t-transitive
   and generates A_N or S_N, and every prescribed partner exists inside the support. So no argument can reach
   bounded ℓ if it uses only qualitative facts about the supports: generation, transitivity, Theorem 2 of
   SupportTradesCross, or "a partner exists in the support". The upper tuple bound has to be used quantitatively.
2. **Proposition 2 (spread and fixed-point ratios reduce exactly to cut covers).** Fix the earlier involutions and
   draw the last one from ν. It fails to produce a giant orbit exactly when it lies in an intransitive subgroup
   S_Δ × S_{Δᶜ} for some balanced Δ that the fixed part preserves. Primitive and imprimitive maximal subgroups,
   and base-size bounds, play no role. Under exactness the relevant fixed-point ratio is the closure
   probability. It equals the uniform value for |Δ| ≤ t, and its sharp maximum at a balanced Δ is
   (25!+o(1))/m²⁵ (FixedCutExtremum). The uniform value is ≤ C(N,|Δ|)^{−1/2}. Every
   spread / uniform-spread / domination argument is a union bound of this kind. So, with the partner restricted to
   the support, it proves exactly the known cut-cover statement, namely success once the fixed part has ≤ (25−η)log₂m
   components. Nothing more is available on this route.
3. **Theorem 3 (closure groups: which symmetry of one support suffices).** `MatchingInvariantPair` assumes the
   second support is closed under the whole red stabilizer Aut(R). Write K̄ ≤ S_m for the action of the closing
   group on R-edges.
   (a) The theorem holds verbatim for any K̄ ⊇ A_m.
   (b) It fails, in the strongest sense, for K̄ = AGL(d,2) with d ≥ 3. There are pairings P, Q such that every
       P ∨ gQ has all blocks of size 4.
   (c) So, for m > 24, a 4-transitive closure group works iff K̄ ⊇ A_m. Among 3-transitive groups the affine
       family fails. PGL(2,11) also fails connectivity (exhaustive), but its best join still reaches 10 of 12
       points, so the giant version is undecided for the PΓL family.
   These are obstructions to the closure lemma only, not to (b).

**Net.** Group generation from supports can only be a bookkeeping device. Theorem 1 shows that the engine has to
be the quantitative upper bound. Proposition 2 shows that, once group theory is translated, the upper bound enters
only through fixed-cut closure probabilities, and these cap the method at O(log m) components of the fixed part.
The open step is unchanged. Two supported images must bring the components of R ∪ A₁ ∪ A₂ down to O(log m). Equivalently,
the anchor-optimal Θ(m) components of one image must not survive a second independent image.

## 0. Setting and reformulation

N = 2m labels, R a fixed perfect matching. The images M_i = R^{π_i} are independent. Write S_i for the
support of the law of M_i, a set of fixed-point-free involutions. The components of R ∪ M_1 ∪ … ∪ M_ℓ are the
orbits of ⟨R, M_1, …, M_ℓ⟩. Every vertex lies on an R-edge. If Π_i is the partition of the m R-edges into the
components of R ∪ M_i, then the components of the full union correspond to the blocks of Π_1 ∨ … ∨ Π_ℓ, with
vertex size equal to twice the block size. By independence,

  P(giant) > 0  ⇔  some (M_1,…,M_ℓ) ∈ S_1 × … × S_ℓ has Π_1 ∨ … ∨ Π_ℓ with a block of > 0.9m R-edges.

So (b) is purely a statement about supports. The question is which properties of supports of admissible laws
force a good choice.

## 1. Theorem 1 (positivity only)

*Hypothesis P_t:* each π_i gives every map of an ordered t-tuple of distinct labels to another one positive
probability. This is the lower half of Helfgott's condition with ε < 1 and no upper bound. Let ℓ*_pos(N,t) be the least ℓ such
that P_t for all ℓ laws forces a component > 0.9N with positive probability.

**Theorem 1.** *For 3t+1 ≤ N:*  2(0.9m − 1)/(3t+1) ≤ ℓ*_pos(N,t) ≤ ⌈0.9m/⌊t/2⌋⌉.

*Upper bound.* Under P_t every partial matching of ≤ ⌊t/2⌋ edges lies in the image with positive probability, by
summing over source tuples. Grow one component C. Image i prescribes s = ⌊t/2⌋ disjoint edges. They form a path
that leaves C at a vertex of C, which does not need to be free in R ∪ earlier images, because it is only a vertex of M_i.
The path then threads s fresh R-edges outside C. Adding edges never splits components, so each image adds ≥ s R-edges to C. ∎

*Lower bound (lazy laws).* Given target labels Y (|Y| ≤ t) and a partial matching P on Y, let
W = Y ∪ R(Y) ∪ (⌈t/2⌉ further R-edges), so |W| ≤ 3t+1. Define M_{Y,P} = R off W. On W, it contains P,
matches the unprescribed Y-labels to W∖Y, and pairs up the rest of W. Let L be the set of all M_{Y,P}. Let
π be uniform on {π : R^π ∈ L}.

* *P_t holds.* For source x and target y, take P = the image of the R-pairs inside x, and M = M_{y,P}. Set π(x_i)=y_i.
  For x_i with R(x_i) ∉ x set π(R(x_i)) = M(y_i), which is outside y by construction. Map the remaining R-edges
  bijectively onto the remaining M-edges. Then R^π = M. (Check 1 constructs π for 4,000 random tuple pairs.)
* *Few new edges.* Each member has ≤ (3t+1)/2 edges outside R. A component with > 0.9N vertices contains > 0.9m
  R-edges, and joining them needs ≥ 0.9m − 1 non-R edges. So ℓ(3t+1)/2 ≥ 0.9m − 1. ∎

*The group-level properties of L.* Every member of L is fixed-point-free. ⟨L⟩ is t-transitive by P_t, and it
contains a 3-cycle: Check 1 finds a word in three members with a power that is a 3-cycle. So ⟨L⟩ ∈ {A_N, S_N} by
Jordan's theorem, without CFSG. For every member M the dihedral group ⟨R, M⟩ has orbits of size ≤ 3t+1. So
"spread with the partner taken from the support" fails as badly as possible against R. **Consequence (sharp
product-only obstruction):** consider any implication whose hypotheses are qualitative closure or generation
properties of the supports S_i. Examples are positivity of prescriptions, ⟨S_i⟩ ⊇ A_N, k-transitivity, or
"each prescribed partner exists in the support". Any such implication needs ℓ = Ω(N/t) images. This includes every
conclusion that Theorem 2 of SupportTradesCross extracts from exactness.

## 2. Proposition 2 (spread / fixed-point ratios = cut covers)

Fix involutions H = (R, A_1, …, A_{ℓ−1}) and draw B ∼ ν. Call Δ *H-closed* if it is a union of orbits of ⟨H⟩. Call it
*balanced* if N/10 ≤ |Δ| ≤ N/2.

**Proposition 2.** *⟨H, B⟩ has no orbit > 0.9N iff B ∈ Stab(Δ) = S_Δ × S_{Δᶜ} for some balanced H-closed Δ.
Hence P_ν(no giant) ≤ Σ_Δ fpr_ν(Δ), where fpr_ν(Δ) = P_ν(B preserves Δ).*

* The equivalence is the cut criterion of `LeaveOneColor` §1. Only *intransitive* subgroups appear. Containment of
  ⟨H,B⟩ in a primitive or imprimitive maximal subgroup does not bound orbit sizes. So the CFSG fixed-point-ratio
  and base-size estimates for primitive actions, which drive uniform spread and uniform domination results for
  A_N and S_N (Guralnick–Kantor, Breuer–Guralnick–Kantor, Burness–Harper), have nothing to act on here.
* For |Δ| = 2j ≤ t, B preserves Δ iff B|_Δ is one of (2j−1)!! perfect matchings of Δ. Each of these is a
  j-edge cylinder, so under an exact law fpr_ν(Δ) = (2j−1)!!/D_j, the uniform value.
* For uniform B, fpr(Δ) = C(m,|Δ|/2)/C(N,|Δ|) ≤ C(N,|Δ|)^{−1/2}, which is exponentially small at balanced Δ.
  This is why uniform-partner spread arguments work. For exact strength-100 laws the sharp maximum over a single
  balanced Δ is (25!+o(1))/m²⁵ (FixedCutExtremum). So the union bound needs the number of balanced H-closed sets to be
  o(m²⁵), which means ≤ (25−η)log₂ m components of ⟨H⟩.

So every spread-type certificate with the partner restricted to the support is the cut-cover bound, and it is sharp
as a single-cut bound. The anchor law (`MatchingSharpMoments`) gives ⟨R, A⟩ at least m/52 orbits for every
supported A. The certificate therefore cannot start after one image, and it says nothing about whether two images
reach O(log m) orbits.

## 3. Theorem 3 (which closure group suffices)

`MatchingInvariantPair.connectedMass_pos_of_supported` uses three things: some supported B with no edge in
common with R; some supported C with the same property; and closure of the second support under conjugation by
Aut(R). Conjugating C by a ∈ Aut(R) replaces Π_C by ā·Π_C, where ā ∈ S_m is the action on R-edges. Flips of R-edges
act trivially on Π_C. No common edge means all blocks have size ≥ 2. So the lemma needed is:

*(J_K̄)* for all partitions P, Q of [m] with blocks of size ≥ 2, there is g ∈ K̄ with P ∨ gQ = 1̂.

**Theorem 3.** (a) *J_K̄ holds whenever K̄ ⊇ A_m (m ≥ 2).* (b) *For K̄ = AGL(d,2) on m = 2^d points with d ≥ 3, take P = Q
= the pairs {x, x+e₁}. Then every block of P ∨ gQ has size 4 for every g ∈ K̄, which is far from both connectivity and a
giant.* (c) *By CFSG, for m > 24 every 4-transitive K̄ contains A_m. So among 4-transitive closure groups, J holds
exactly when K̄ ⊇ A_m.*

*Proof.* (a) J_{S_m} holds. The `one_representative` argument builds a connected bipartite incidence using the
degree sequences. If the g it gives is odd, take a transposition τ inside a block of Q. Then gτ is even and
gτQ = gQ. (b) If g(x) = Ax + c, then gQ pairs x with x + Ae₁, so the blocks of P ∨ gQ are the cosets of
span(e₁, Ae₁), which have size ≤ 4. Check 3 confirms the value 4 exhaustively for d = 3, 4. (c) This is the classical list. ∎

*Data (Check 2, exhaustive over block sizes 2 and 3, which suffices because refining P or Q only refines the join).*
J holds for S₆, A₆, A₈, PGL(2,5) and PGL(2,7). It fails for AGL(3,2), where the best join has a block of 4 out of 8,
and for PGL(2,11), with 4 bad pair-orbits whose best join reaches 10 out of 12. A sparse (polynomial-size) closure
group therefore gives no closure lemma in the affine case, and gives at best a giant one in the PΓL case, which is
untested beyond m = 12. These obstructions concern the lemma only. A real exact law with an AGL-closed support also
has many other members.

## 4. What remains and a recommendation

* The group-theoretic programme in the brief cannot produce bounded ℓ. Theorem 1 kills every qualitative support
  hypothesis. Proposition 2 shows that the quantitative input enters only through fixed-cut closure probabilities,
  and these are sharply N^{−Θ(t)}, not exponentially small.
* The only symmetry-based positive theorem is the Aut(R)-closed one, and it extends only to K̄ ⊇ A_m. Sparse
  3-transitive closure groups do not suffice for the closure lemma.
* The precise target is still a **two-image orbit reduction**: show that for exact laws μ₁, μ₂ some supported
  (A₁, A₂) has ⟨R, A₁, A₂⟩ with O(log m) orbits, or at least with balanced H-closed sets numbering o(m²⁵).
  Proposition 2 then finishes the proof with a third image.

## Checks (`HelfgottSupportGeneration.py`)

1. Lazy laws at N = 20, t = 4: 4,000 random tuple maps realized with R^π ∈ L, window ≤ 3t+1, at most 6 non-R
   edges per member, and a 3-cycle in ⟨L⟩.
2. Closure lemma J_K̄, exhaustive over pair-orbits of 2/3-block partitions: S₆, A₆, A₈, PGL(2,5), PGL(2,7)
   pass. AGL(3,2) and PGL(2,11) fail, with best blocks 4/8 and 10/12.
3. AGL(d,2), d = 3, 4 (|G| = 1,344 and 322,560): max block of P ∨ gP is exactly 4.
