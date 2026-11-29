import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lower bounds on matching component caps

The component count `cycles a j` records components containing exactly `j`
edges of the original matching in outcome `a`. The lemmas use weights on
finite outcome spaces and record which consequences require only first
moments of the short component counts.

## Mathematical proof in prose

Fix a perfect matching R on 2m vertices. Let Cⱼ be the number of alternating
components with j red edges in R ∪ B, where B is the blue matching.
The two colors may share an edge, in which case the component has j = 1.
Fix a tuple strength k and set r = ⌊k/2⌋ and d = r + 1.

For a multi-index a = (a₁, …, aᵣ) with t = Σ j aⱼ ≤ r, write
`Fₐ(C) = ∏ (Cⱼ)_{aⱼ}` for the product of falling factorials. This counts
choices of ordered lists of distinct components of each indicated length.
Each such choice specifies disjoint cycles on 2t vertices. Whether these
cycles appear is determined by the blue pairs on those vertices. If
B = π(R), these blue pairs are determined by the ordered tuple of inverse
images under π. Exactly k-wise uniformity of π also gives uniform inverse
images, since π⁻¹(y) = x if and only if π(x) = y. Therefore all the Fₐ
moments must match the moments of a uniform blue matching.

Conversely, it suffices to match these moments and randomize B by the
stabilizer of R. For a pattern on at most k labeled vertices, any two
same-color neighbors of one vertex must have the same image under a
homomorphism into the colored matchings. Merge those labels, discard
duplicate edges, and repeat. Loops give zero homomorphisms. Otherwise
the remaining components are alternating paths, even alternating cycles
(including digons), and isolated vertices. The paths and isolated vertices
have 2m choices each. A 2s-cycle contributes Σ_{j∣s} 2j Cⱼ, since a
red/blue step pair advances by one red edge in either cyclic direction,
depending on the starting vertex. The homomorphism count is therefore a
polynomial in C₁, …, Cᵣ of weighted degree at most r, where Cⱼ has weight j.
Inclusion-exclusion over label equalities and forbidden edges gives the
same degree bound for induced injective pattern counts. The Fₐ of
weighted degree at most r span all these polynomials. Matching their
expectations matches every induced pattern count on average.

Given a fixed target tuple y and two internal pair patterns, shuffling B by
the stabilizer of R makes the probability of the blue pattern equal to the
expected joint induced count divided by the number of tuples with the same
red pattern as y. Indeed, that stabilizer acts transitively on tuples with
the same red pattern by extending the matching of their touched pairs.
After drawing this shuffled matching B, draw π uniformly from the
permutations taking R to B. For an ordered source tuple x and target tuple
y, the conditional probability of π(x) = y is zero unless the R-pattern
of x and B-pattern of y agree. When they agree it equals the reciprocal
of the number of tuples of their pattern, again by stabilizer
transitivity. The denominator depends only on the pattern and 2m.
Thus matching the moments yields the same tuple probabilities as drawing
B uniformly. Uniform B followed by a uniform transporter gives a uniform
permutation, since all single transporters have the same cardinality.

For a uniform B, the number of matchings with component counts cⱼ is
2^m m! ∏ [(1/(2j))^{cⱼ}/cⱼ!], where Σ j cⱼ = m. To count them, partition
the m labeled red edges into the cycle groups, and for a group of j edges
form one alternating component in 2^{j−1}(j−1)! ways. This last count
chooses the order and orientations of the other red edges after choosing
one distinguished starting red edge and fixing its traversal orientation.
The total number of matchings is (2m−1)!! = 2^m (1/2)^{overline m}, where
the overline denotes the rising factorial. Shifting the cⱼ by the specified
aⱼ and summing the same weights at size m−t gives

    E[Fₐ(C)] = (∏ (1/(2j))^{aⱼ}) ∏_{i=0}^{t−1} (m−i)/(m−i−1/2).

For fixed k, these moments converge as m grows to those of independent
Poisson variables of means 1/(2j).

**Exact construction with cap 2(d+1) for m≥d²−1.**
Write λⱼ=1/(2j), w(a)=Σ j aⱼ, and R_t(m)=∏_{i=0}^{t−1}(m−i)/(m−i−1/2).
The binomial moment Mₐ=E[∏ binom(Cⱼ,aⱼ)] of a uniform matching is
`R_{w(a)}(m) ∏ λⱼ^{aⱼ}/aⱼ!`. When m>r, consider the polynomial

    Q(z₁,…,zᵣ) = Σ_{w(a)≤r} Mₐ ∏ (zⱼ−1)^{aⱼ}.

It satisfies Q(1,…,1)=1. If its coefficients are nonnegative, they give
a probability law supported on profiles of mass at most r. Its
expansion about (1,…,1) shows directly that this law has binomial
moments Mₐ for w(a)≤r.

In fact every coefficient indexed by i with s=w(i)≤r is positive.
Extracting the coefficient of ∏ zⱼ^{iⱼ}, write a=i+b. The factors from
binomial expansion reduce to
`(∏ λⱼ^{iⱼ}/iⱼ!) · (∏ (−λⱼ)^{bⱼ}/bⱼ!)`. Also
`R_{s+w(b)}(m)=R_s(m)R_{w(b)}(m−s)`. Grouping by u=w(b) gives

    [z^i] Q = (∏ λⱼ^{iⱼ}/iⱼ!) R_s(m) Σ_{u=0}^{r−s} b_u R_u(m−s),
    where b_u = [z^u] (1−z)^{1/2}.

Indeed, through degree r, the generating function for the grouped
coefficients is exp(−Σ_{j=1}^r z^j/(2j))=(1−z)^{1/2}.
Put n=m−s and h_n=[z^n](1−z)^{−1/2}=(1/2)^{overline n}/n!.
Then R_u(n)=h_{n−u}/h_n for 0≤u≤n, and
`Σ_{u=0}^{n} b_u R_u(n)=0` since n>0 and the two series multiply
to 1. Every term omitted from the partial sum above is strictly
negative, because r−s<n, b_u<0 for u≥1, and R_u(n)>0.
Thus the coefficients of Q are positive on all profiles of mass at
most r. The remaining red mass is at least m−r, so cycles of red
lengths d and d+1 can fill it whenever m−r≥d(d−1). Indeed, write
L=ad+b with 0≤b<d, so a≥d−1≥b and L=(a−b)d+b(d+1). This proves the
cap 2(d+1) for m≥d²−1.

**A second proof of eventual existence.**
Let F be the finite vector of all nonconstant Fₐ for t ≤ r, and let μ be
its expectation for the independent Poisson variables. For every nonzero
linear functional u on the vector space of coordinates of F, the
polynomial u·(F(s)−μ) is nonconstant. The distinct falling-factorial
monomials, together with 1, are linearly independent, and a polynomial
vanishing on all nonnegative integer profiles vanishes identically.
The Poisson law assigns positive probability to every profile and the
polynomial has expectation zero, so some profile gives strictly positive
value and some gives strictly negative value. For each profile s the
directions u with u·(F(s)−μ)>0 form an open set on the unit sphere.
These sets cover the sphere, hence finitely many profiles suffice.
Their vectors have μ in the interior of their convex hull. Otherwise
a separating or supporting hyperplane would give a unit direction with
u·(F(s)−μ)≤0 for every chosen profile.

Fix those finitely many profiles. The uniform matching moment vector
converges to μ, so it lies in that finite convex hull for all large m.
For each chosen profile s, form its indicated short cycles, and fill
the remaining L = m−Σ j sⱼ red edges with cycles of red lengths d and d+1.
For all large m, L≥d(d−1) for every chosen profile. Write L=ad+b with
0≤b<d, so a≥d−1≥b and L=(a−b)d+b(d+1). The profiles are therefore
realizable by blue matchings with component sizes at most 2(d+1).
Use convex weights representing the uniform moment vector to mix those
matchings. These weights may be chosen rational, since all moment vectors
involved are rational and one may remove affine dependencies from a
convex representation until the remaining weights are uniquely determined
by a rational system. Applying the shuffle and transporter argument above
gives exact k-wise uniformity with the stated cap.

**Sharpness along infinitely many m.**
For the lower bound put S=Σ_{j=1}^{d−1} j Cⱼ. Exact tuple uniformity
forces the uniform value of E[S]. If m>r, then E[S]<m, since a single
alternating cycle of length 2m has positive reference probability.
Thus some positive-weight outcome must have a component with at least
2d vertices. If the cap were 2d, every outcome would satisfy
S+d C_d=m and therefore S≥m mod d. But along m≡d−1 mod d and
m≥2(d−1), the formula above gives

    E[S] = (1/2) Σ_{j=1}^{d−1} ∏_{i=0}^{j−1} (m−i)/(m−i−1/2) < d−1.

Indeed, each product for 1≤j≤d−1 is strictly below the telescoping
product ∏ (m−i)/(m−i−1) = m/(m−j) ≤ 2. So every such m rules out
the cap 2d. All component sizes are even, so this proves sharpness of
2(d+1) as a cap valid for all sufficiently large m, at fixed k≥2.
Individual residues and small m can have different optimal caps.

For k=1, a uniform automorphism of R is transitive on the vertices and
leaves R fixed, so the exact optimal cap for m>0 is 2. For k=2 or 3
there is just the moment E[C₁]=m/(2m−1). If m≥2 is even, mixing the
profiles C₁=0 and C₁=2 realizes this mean with other cycles of red length
2, so the minimum cap is 4. If m≥3 is odd, the residue obstruction
forces cap at least 6. Mixing C₁=0 and C₁=1 realizes the mean with
remaining red lengths 2 and 3, because m and m−1 are both at least 2.
For m=1 the unique matching gives cap 2.

For k=4 or 5, write μ₁=E[C₁] and μ₂=E[C₂]=E[(C₁)₂] for the uniform
values. When m>3, the moment formula gives μ₁>3μ₂/2 and μ₁+μ₂<1.
A cap of 6 is impossible for all three residues modulo 3. Residue 0
forces C₁≤C₂+(C₁)₂/2: for C₁=1 or 2 it forces C₂≥C₁, while
for C₁≥3 the factorial term alone suffices. Residue 1 forces
C₁+C₂≥1. Residue 2 forces C₁+2C₂≥2, whose mean is strictly below 2
by the reference-mean bound. The explicit construction above gives
cap 8 when m≥8, so it is optimal there.

## Kernel-checked statements below

The Lean theorems establish the first-moment transfer and residue lower
bound for a finite cycle-profile law. The cycle enumeration and the
finite convex hull upper-bound argument above are proofs in prose.
-/

namespace MatchingCapLower

open scoped BigOperators

/-- Number of original matching edges in components of size at most `2 * r`. -/
def shortMass (r : ℕ) (cycles : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 r, j * cycles j

theorem weighted_shortMass_eq_of_moments {A B : Type*} [Fintype A] [Fintype B]
    (r : ℕ) (p : A → ℚ) (q : B → ℚ) (cycles : A → ℕ → ℕ) (reference : B → ℕ → ℕ)
    (hm : ∀ j ∈ Finset.Icc 1 r,
      (∑ a, p a * (cycles a j : ℚ)) = ∑ b, q b * (reference b j : ℚ)) :
    (∑ a, p a * (shortMass r (cycles a) : ℚ)) =
      ∑ b, q b * (shortMass r (reference b) : ℚ) := by
  simp only [shortMass, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [← mul_assoc, mul_comm _ (j : ℚ), mul_assoc, ← Finset.mul_sum]
  rw [hm j hj]

/-- If the mean short mass is below a bound, so is some supported outcome. -/
theorem exists_shortMass_lt_of_mean_lt {A : Type*} [Fintype A]
    (r bound : ℕ) (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hnonneg : ∀ a, 0 ≤ p a) (htotal : ∑ a, p a = 1)
    (hmean : (∑ a, p a * (shortMass r (cycles a) : ℚ)) < bound) :
    ∃ a, 0 < p a ∧ shortMass r (cycles a) < bound := by
  by_contra! h
  have hterm (a : A) : p a * (bound : ℚ) ≤ p a * (shortMass r (cycles a) : ℚ) := by
    by_cases hp : 0 < p a
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h a hp) (hnonneg a)
    · have hpzero : p a = 0 := le_antisymm (le_of_not_gt hp) (hnonneg a)
      simp [hpzero]
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
  rw [← Finset.sum_mul, htotal, one_mul] at hle
  exact (not_le_of_gt hmean) hle

/-- A reference law bounded by `m` with one lighter supported outcome has mean below `m`. -/
theorem mean_shortMass_lt_of_reference_witness {B : Type*} [Fintype B]
    (r m : ℕ) (q : B → ℚ) (reference : B → ℕ → ℕ)
    (hnonneg : ∀ b, 0 ≤ q b) (htotal : ∑ b, q b = 1)
    (hle : ∀ b, shortMass r (reference b) ≤ m)
    (witness : B) (hpos : 0 < q witness) (hlo : shortMass r (reference witness) < m) :
    (∑ b, q b * (shortMass r (reference b) : ℚ)) < m := by
  have hsum : (∑ b, q b * (shortMass r (reference b) : ℚ)) < ∑ b, q b * (m : ℚ) := by
    apply Finset.sum_lt_sum
    · intro b _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle b) (hnonneg b)
    · exact ⟨witness, Finset.mem_univ _, mul_lt_mul_of_pos_left (by exact_mod_cast hlo) hpos⟩
  simpa only [← Finset.sum_mul, htotal, one_mul] using hsum

/-- A deficit in short mass means some component is longer than the cutoff. -/
theorem exists_long_cycle_of_shortMass_lt (r m : ℕ) (cycles : ℕ → ℕ)
    (hr : r ≤ m) (htotal : shortMass m cycles = m)
    (hshort : shortMass r cycles < m) :
    ∃ j, r < j ∧ j ≤ m ∧ 0 < cycles j := by
  by_contra! h
  have hsub : Finset.Icc 1 r ⊆ Finset.Icc 1 m := by
    intro j hj
    exact Finset.mem_Icc.mpr ((Finset.mem_Icc.mp hj).imp_right (fun hjr => hjr.trans hr))
  have hEq : shortMass r cycles = shortMass m cycles := by
    apply Finset.sum_subset hsub
    intro j hjm hjr
    have hj := Finset.mem_Icc.mp hjm
    have hlo : r < j := lt_of_not_ge (fun hle => hjr (Finset.mem_Icc.mpr ⟨hj.1, hle⟩))
    simp [Nat.eq_zero_of_le_zero (h j hlo hj.2)]
  rw [hEq, htotal] at hshort
  exact (lt_irrefl m) hshort

/-- A cap at `2 * d` leaves the total short mass in a prescribed residue class. -/
theorem shortMass_ge_mod_of_cap (d m : ℕ) (cycles : ℕ → ℕ)
    (hcap : shortMass (d - 1) cycles + d * cycles d = m) :
    m % d ≤ shortMass (d - 1) cycles := by
  rw [← hcap, Nat.add_mul_mod_self_left]
  exact Nat.mod_le _ _

/-- A mean below the residue obstruction rules out a cap at `2 * d`. -/
theorem exists_cap_failure_of_mean_lt_mod {A : Type*} [Fintype A]
    (d m : ℕ) (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hnonneg : ∀ a, 0 ≤ p a) (htotal : ∑ a, p a = 1)
    (hmean : (∑ a, p a * (shortMass (d - 1) (cycles a) : ℚ)) < m % d) :
    ∃ a, 0 < p a ∧ shortMass (d - 1) (cycles a) + d * cycles a d ≠ m := by
  obtain ⟨a, hp, hlt⟩ :=
    exists_shortMass_lt_of_mean_lt (d - 1) (m % d) p cycles hnonneg htotal hmean
  exact ⟨a, hp, fun hcap => (not_le_of_gt hlt) (shortMass_ge_mod_of_cap d m (cycles a) hcap)⟩

/-- Equal first moments transfer the unavoidable long component from a reference law. -/
theorem exists_long_cycle_of_short_moments {A B : Type*} [Fintype A] [Fintype B]
    (r m : ℕ) (hr : r ≤ m) (p : A → ℚ) (q : B → ℚ)
    (cycles : A → ℕ → ℕ) (reference : B → ℕ → ℕ)
    (hp : ∀ a, 0 ≤ p a) (htp : ∑ a, p a = 1)
    (hq : ∀ b, 0 ≤ q b) (htq : ∑ b, q b = 1)
    (hcycle : ∀ a, shortMass m (cycles a) = m)
    (href : ∀ b, shortMass r (reference b) ≤ m)
    (witness : B) (hw : 0 < q witness) (hshort : shortMass r (reference witness) < m)
    (hm : ∀ j ∈ Finset.Icc 1 r,
      (∑ a, p a * (cycles a j : ℚ)) = ∑ b, q b * (reference b j : ℚ)) :
    ∃ a, 0 < p a ∧ ∃ j, r < j ∧ j ≤ m ∧ 0 < cycles a j := by
  have hmean :=
    mean_shortMass_lt_of_reference_witness r m q reference hq htq href witness hw hshort
  rw [← weighted_shortMass_eq_of_moments r p q cycles reference hm] at hmean
  obtain ⟨a, ha, hlight⟩ := exists_shortMass_lt_of_mean_lt r m p cycles hp htp hmean
  exact ⟨a, ha, exists_long_cycle_of_shortMass_lt r m (cycles a) hr (hcycle a) hlight⟩

/-- The common ratio of matching factorial moments to the corresponding Poisson moments. -/
def momentRatio (m j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, ((m : ℚ) - i) / ((m : ℚ) - i - 1 / 2)

private theorem momentRatio_step (m j : ℕ) (hjm : j + 1 < m)
    (hprev : momentRatio m j ≤ (m : ℚ) / ((m : ℚ) - j)) :
    momentRatio m (j + 1) < (m : ℚ) / ((m : ℚ) - (j + 1 : ℕ)) := by
  set a : ℚ := (m : ℚ) - j with ha
  have hm : 0 < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hjm' : (j : ℚ) + 1 < m := by exact_mod_cast hjm
  have ha₁ : 0 < a - 1 := by rw [ha]; linarith
  have ha₀ : 0 < a := by linarith
  have haHalf : 0 < a - 1 / 2 := by linarith
  have hdiv : a / (a - 1 / 2) < a / (a - 1) :=
    div_lt_div_of_pos_left ha₀ ha₁ (by linarith)
  calc
    momentRatio m (j + 1) = momentRatio m j * (a / (a - 1 / 2)) := by
      simp only [momentRatio, Finset.prod_range_succ, ha]
    _ ≤ ((m : ℚ) / a) * (a / (a - 1 / 2)) :=
      mul_le_mul_of_nonneg_right hprev (div_nonneg ha₀.le haHalf.le)
    _ < ((m : ℚ) / a) * (a / (a - 1)) :=
      mul_lt_mul_of_pos_left hdiv (div_pos hm ha₀)
    _ = (m : ℚ) / ((m : ℚ) - (j + 1 : ℕ)) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ ha₀.ne', ha, Nat.cast_add, Nat.cast_one, sub_sub]

/-- The strict bound follows by comparing each factor with its telescoping counterpart. -/
theorem momentRatio_lt_telescope (m j : ℕ) (hj : 0 < j) (hjm : j < m) :
    momentRatio m j < (m : ℚ) / ((m : ℚ) - j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply momentRatio_step m j hjm
    by_cases hj' : j = 0
    · subst j
      have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [momentRatio, hm]
    · exact (ih (Nat.pos_of_ne_zero hj') (by omega)).le

/-- The stated uniform reference mean is strictly below the worst residue. -/
theorem referenceMean_lt_worstResidue (r m : ℕ) (hr : 0 < r) (hm : 2 * r ≤ m) :
    (∑ j ∈ Finset.Icc 1 r, momentRatio m j / 2) < (r : ℚ) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 r) : momentRatio m j / 2 < 1 := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    have hjm : j < m := by omega
    have hpos : 0 < (m : ℚ) - j := sub_pos.mpr (by exact_mod_cast hjm)
    have hbound : (m : ℚ) / ((m : ℚ) - j) ≤ 2 := by
      apply (div_le_iff₀ hpos).mpr
      have hjm' : 2 * (j : ℚ) ≤ m := by
        exact_mod_cast (show 2 * j ≤ m by omega)
      linarith
    have := (momentRatio_lt_telescope m j hlo hjm).trans_le hbound
    linarith
  calc
    (∑ j ∈ Finset.Icc 1 r, momentRatio m j / 2) < ∑ _j ∈ Finset.Icc 1 r, (1 : ℚ) :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩ hterm
    _ = (r : ℚ) := by simp

theorem meanShortMass_eq_sum_momentRatio {A : Type*} [Fintype A]
    (r m : ℕ) (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hmom : ∀ j ∈ Finset.Icc 1 r,
      (∑ a, p a * (cycles a j : ℚ)) = momentRatio m j / (2 * j)) :
    (∑ a, p a * (shortMass r (cycles a) : ℚ)) =
      ∑ j ∈ Finset.Icc 1 r, momentRatio m j / 2 := by
  simp only [shortMass, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj₀ : (j : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  simp_rw [← mul_assoc, mul_comm _ (j : ℚ), mul_assoc, ← Finset.mul_sum]
  rw [hmom j hj]
  calc
    (j : ℚ) * (momentRatio m j / (2 * j)) =
      (j : ℚ) * (momentRatio m j / j / 2) := by rw [div_div, mul_comm (j : ℚ) 2]
    _ = _ := by rw [← mul_div_assoc, mul_comm (j : ℚ), div_mul_cancel₀ _ hj₀]

private theorem shortMass_succ (r : ℕ) (cycles : ℕ → ℕ) :
    shortMass (r + 1) cycles = shortMass r cycles + (r + 1) * cycles (r + 1) := by
  have hs : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [shortMass, hs, Finset.sum_insert]
  · rw [add_comm]
    rfl
  · simp

/-- The prescribed first moments force a cycle longer than `r+1` on the worst residue. -/
theorem exists_long_cycle_of_worst_residue {A : Type*} [Fintype A] (r m : ℕ)
    (hr : 0 < r) (hm : 2 * r ≤ m) (hres : m % (r + 1) = r)
    (p : A → ℚ) (cycles : A → ℕ → ℕ)
    (hnonneg : ∀ a, 0 ≤ p a) (htotal : ∑ a, p a = 1)
    (hcycle : ∀ a, shortMass m (cycles a) = m)
    (hmom : ∀ j ∈ Finset.Icc 1 r,
      (∑ a, p a * (cycles a j : ℚ)) = momentRatio m j / (2 * j)) :
    ∃ a, 0 < p a ∧ ∃ j, r + 1 < j ∧ j ≤ m ∧ 0 < cycles a j := by
  have hmean : (∑ a, p a * (shortMass ((r + 1) - 1) (cycles a) : ℚ)) < m % (r + 1) := by
    rw [Nat.add_sub_cancel, hres, meanShortMass_eq_sum_momentRatio r m p cycles hmom]
    exact referenceMean_lt_worstResidue r m hr hm
  obtain ⟨a, ha, hcap⟩ :=
    exists_cap_failure_of_mean_lt_mod (r + 1) m p cycles hnonneg htotal hmean
  rw [Nat.add_sub_cancel, ← shortMass_succ] at hcap
  have hs : r + 1 ≤ m := by omega
  have hsMass : shortMass (r + 1) (cycles a) ≤ m := by
    rw [← hcycle a]
    apply Finset.sum_le_sum_of_subset
    intro j hj
    exact Finset.mem_Icc.mpr ((Finset.mem_Icc.mp hj).imp_right (fun h => h.trans hs))
  exact ⟨a, ha, exists_long_cycle_of_shortMass_lt (r + 1) m (cycles a) hs (hcycle a)
    (lt_of_le_of_ne hsMass hcap)⟩

end MatchingCapLower
