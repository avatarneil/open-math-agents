import MatchingPatternCounts

/-!
# Weighted homomorphism and induced pattern tests

The pattern-count inversion is linear in the underlying finite graph law.
These statements prove that equality of expected homomorphism counts up to
the tuple cutoff implies equality of expected labeled induced counts.
The weights are rational, and the linear identities also hold for signed
weights and unnormalized sums.

For a family of alternating-cycle profiles on a fixed number of vertices,
the polynomial representation used by the final theorem comes from
reducing the source constraints against the two matching colors. The target
relations are symmetric, so orientations can be ignored. Identifying
two same-color neighbors and merging duplicate constraints preserves the
hom count, and a loop gives count zero. After all identifications each
remaining component is an isolated vertex, an alternating path, or an
alternating even cycle. Paths and
isolated vertices give the total vertex count. A source cycle of length
`2s` contributes the linear form `Σ_{j ∣ s} 2j C_j` in the number `C_j`
of target cycles of length `2j`. Its cost in labels is `2s`, and the
weight of the variable `C_j` is `j`. Multiplying these linear forms
therefore gives a polynomial of weighted degree at most `⌊k/2⌋` for a
pattern using at most `k` labels. This representation argument is in
prose. The basis change and all weighted inversions below are kernel checked.
-/

open scoped BigOperators Classical
open Finset MatchingPatternCounts

namespace MatchingMomentTests

section FiniteSums

variable {A B : Type*} [Fintype A]

/-- Sum a rational-valued statistic with rational weights. -/
def weightedSum (weight : A → ℚ) (stat : A → ℚ) : ℚ :=
  ∑ a, weight a * stat a

/-- Weighted count of a finite statistic, viewed in the rationals. -/
def weightedCount (weight : A → ℚ) (stat : A → ℕ) : ℚ :=
  weightedSum weight (fun a => stat a)

theorem weightedSum_finset_sum (weight : A → ℚ) (s : Finset B) (stat : A → B → ℚ) :
    weightedSum weight (fun a => ∑ b ∈ s, stat a b) =
      ∑ b ∈ s, weightedSum weight (fun a => stat a b) := by
  simp only [weightedSum, Finset.mul_sum]
  exact Finset.sum_comm

theorem weightedSum_mul_left (weight : A → ℚ) (scale : ℚ) (stat : A → ℚ) :
    weightedSum weight (fun a => scale * stat a) = scale * weightedSum weight stat := by
  simp only [weightedSum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

theorem weightedCount_finset_sum (weight : A → ℚ) (s : Finset B) (stat : A → B → ℕ) :
    weightedCount weight (fun a => ∑ b ∈ s, stat a b) =
      ∑ b ∈ s, weightedCount weight (fun a => stat a b) := by
  simpa only [weightedCount, Nat.cast_sum] using
    weightedSum_finset_sum weight s (fun a b => (stat a b : ℚ))

theorem weightedCount_mul_left (weight : A → ℚ) (scale : ℕ) (stat : A → ℕ) :
    weightedCount weight (fun a => scale * stat a) = scale * weightedCount weight stat := by
  simpa only [weightedCount, Nat.cast_mul] using
    weightedSum_mul_left weight (scale : ℚ) (fun a => stat a)

end FiniteSums

section CountInversion

variable {A B C V W : Type*} [Fintype A] [Fintype B] [Fintype V] [Fintype W]

theorem weighted_factorial_mul_rangeCount (weight : A → ℚ)
    (G : A → C → V → V → Prop) {n m : ℕ} (P : Pattern C n) :
    (m.factorial : ℚ) * weightedCount weight (fun a => rangeCount (G a) P m) =
      ∑ q ∈ univ.filter (fun q : Fin n → Fin m => Function.Surjective q),
        weightedCount weight (fun a => injCount (G a) (push q P)) := by
  rw [← weightedCount_mul_left, ← weightedCount_finset_sum]
  congr 1
  funext a
  exact factorial_mul_rangeCount (G a) P

theorem weighted_homCount_eq_sum_rangeCount (weight : A → ℚ)
    (G : A → C → V → V → Prop) {n : ℕ} (P : Pattern C n) :
    weightedCount weight (fun a => homCount (G a) P) =
      ∑ m ∈ range (n + 1), weightedCount weight (fun a => rangeCount (G a) P m) := by
  rw [← weightedCount_finset_sum]
  congr 1
  funext a
  exact homCount_eq_sum_rangeCount (G a) P

/-- The weighted homomorphism statistics determine weighted injective counts. -/
theorem weighted_injCount_eq_of_homCount_eq (p : A → ℚ) (q : B → ℚ)
    (G : A → C → V → V → Prop) (H : B → C → W → W → Prop) (k : ℕ)
    (hhom : ∀ n ≤ k, ∀ P : Pattern C n,
      weightedCount p (fun a => homCount (G a) P) =
        weightedCount q (fun b => homCount (H b) P)) :
    ∀ n ≤ k, ∀ P : Pattern C n,
      weightedCount p (fun a => injCount (G a) P) =
        weightedCount q (fun b => injCount (H b) P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn P
    have hsmall (m : ℕ) (hm : m < n) :
        weightedCount p (fun a => rangeCount (G a) P m) =
          weightedCount q (fun b => rangeCount (H b) P m) := by
      apply mul_left_cancel₀ (a := (m.factorial : ℚ)) (by positivity)
      rw [weighted_factorial_mul_rangeCount, weighted_factorial_mul_rangeCount]
      exact sum_congr rfl (fun f _ => ih m hm (hm.le.trans hn) (push f P))
    have hsum := hhom n hn P
    rw [weighted_homCount_eq_sum_rangeCount, weighted_homCount_eq_sum_rangeCount,
      sum_range_succ, sum_range_succ] at hsum
    have hs : (∑ m ∈ range n, weightedCount p (fun a => rangeCount (G a) P m)) =
        ∑ m ∈ range n, weightedCount q (fun b => rangeCount (H b) P m) :=
      sum_congr rfl (fun m hm => hsmall m (mem_range.mp hm))
    rw [hs] at hsum
    simp only [injCount_eq_rangeCount]
    exact add_left_cancel hsum

variable [Fintype C]

theorem weighted_injCount_eq_sum_indCount (weight : A → ℚ)
    (G : A → C → V → V → Prop) {n : ℕ} (P : Pattern C n) (hP : P ⊆ offDiag C n) :
    weightedCount weight (fun a => injCount (G a) P) =
      ∑ Q ∈ (offDiag C n).powerset.filter (P ⊆ ·),
        weightedCount weight (fun a => indCount (G a) Q) := by
  rw [← weightedCount_finset_sum]
  congr 1
  funext a
  exact injCount_eq_sum_indCount (G a) P hP

/-- The weighted injective statistics determine weighted induced counts. -/
theorem weighted_indCount_eq_of_injCount_eq (p : A → ℚ) (q : B → ℚ)
    (G : A → C → V → V → Prop) (H : B → C → W → W → Prop) (n : ℕ)
    (hinj : ∀ P ⊆ offDiag C n,
      weightedCount p (fun a => injCount (G a) P) =
        weightedCount q (fun b => injCount (H b) P)) :
    ∀ P ⊆ offDiag C n,
      weightedCount p (fun a => indCount (G a) P) =
        weightedCount q (fun b => indCount (H b) P) := by
  suffices ∀ d, ∀ P ⊆ offDiag C n, (offDiag C n).card - P.card = d →
      weightedCount p (fun a => indCount (G a) P) =
        weightedCount q (fun b => indCount (H b) P) from fun P hP => this _ P hP rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hP hd
    let S := (offDiag C n).powerset.filter (P ⊆ ·)
    have hm : P ∈ S := by simp [S, hP]
    have he := hinj P hP
    rw [weighted_injCount_eq_sum_indCount p G P hP,
      weighted_injCount_eq_sum_indCount q H P hP] at he
    change (∑ Q ∈ S, weightedCount p (fun a => indCount (G a) Q)) =
      ∑ Q ∈ S, weightedCount q (fun b => indCount (H b) Q) at he
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm] at he
    have hs : (∑ Q ∈ S.erase P, weightedCount p (fun a => indCount (G a) Q)) =
        ∑ Q ∈ S.erase P, weightedCount q (fun b => indCount (H b) Q) := by
      apply sum_congr rfl
      intro Q hQ
      have hne := (mem_erase.mp hQ).1
      have hfin := mem_filter.mp (mem_erase.mp hQ).2
      have hsub := mem_powerset.mp hfin.1
      have hlt : P.card < Q.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfin.2, hne.symm⟩)
      have hle := card_le_card hsub
      exact ih _ (by omega) Q hsub rfl
    rw [hs] at he
    exact add_right_cancel he

/-- Equality of expected homomorphism counts below the cutoff implies
equality of expected induced counts below the same cutoff. -/
theorem weighted_indCount_eq_of_homCount_eq (p : A → ℚ) (q : B → ℚ)
    (G : A → C → V → V → Prop) (H : B → C → W → W → Prop) (k : ℕ)
    (hhom : ∀ n ≤ k, ∀ P : Pattern C n,
      weightedCount p (fun a => homCount (G a) P) =
        weightedCount q (fun b => homCount (H b) P)) :
    ∀ n ≤ k, ∀ P ⊆ offDiag C n,
      weightedCount p (fun a => indCount (G a) P) =
        weightedCount q (fun b => indCount (H b) P) := by
  intro n hn
  exact weighted_indCount_eq_of_injCount_eq p q G H n
    (fun P _ => weighted_injCount_eq_of_homCount_eq p q G H k hhom n hn P)

end CountInversion

section BinomialMoments

private theorem mul_choose_step (x i : ℕ) :
    (x : ℚ) * x.choose i =
      (i : ℚ) * x.choose i + ((i : ℚ) + 1) * x.choose (i + 1) := by
  by_cases hix : i ≤ x
  · have hnat : x * x.choose i = i * x.choose i + (i + 1) * x.choose (i + 1) := by
      calc
        x * x.choose i = (i + (x - i)) * x.choose i := by
          rw [Nat.add_sub_of_le hix]
        _ = _ := by
          rw [Nat.add_mul, Nat.mul_comm (x - i), ← Nat.choose_succ_right_eq,
            Nat.mul_comm (x.choose (i + 1))]
    exact_mod_cast hnat
  · have hlt : x < i := Nat.lt_of_not_ge hix
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (hlt.trans (Nat.lt_succ_self i))]

/-- Each univariate power is a linear combination of binomial polynomials
of degree at most that power. -/
theorem exists_pow_choose_expansion (n : ℕ) :
    ∃ c : ℕ → ℚ, (∀ i, n < i → c i = 0) ∧
      ∀ x : ℕ, (x : ℚ) ^ n = ∑ i ∈ range (n + 1), c i * x.choose i := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · intro i hi
      simp [Nat.ne_of_gt hi]
    · intro x
      simp
  | succ n ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    let next (i : ℕ) : ℚ := c i * i + c (i - 1) * i
    refine ⟨next, ?_, ?_⟩
    · intro i hi
      simp [next, hc0 i (by omega), hc0 (i - 1) (by omega)]
    · intro x
      have htruncate :
          (∑ i ∈ range (n + 1 + 1), c i * (i : ℚ) * x.choose i) =
            ∑ i ∈ range (n + 1), c i * (i : ℚ) * x.choose i := by
        rw [sum_range_succ, hc0 (n + 1) (by omega), zero_mul, zero_mul, add_zero]
      have hshift :
          (∑ i ∈ range (n + 1 + 1), c (i - 1) * (i : ℚ) * x.choose i) =
            ∑ i ∈ range (n + 1), c i * ((i : ℚ) + 1) * x.choose (i + 1) := by
        rw [sum_range_succ']
        simp [Nat.cast_add]
      calc
        (x : ℚ) ^ (n + 1) = (x : ℚ) * (∑ i ∈ range (n + 1), c i * x.choose i) := by
          rw [pow_succ', hc x]
        _ = ∑ i ∈ range (n + 1),
            (c i * (i : ℚ) * x.choose i + c i * ((i : ℚ) + 1) * x.choose (i + 1)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          calc
            _ = c i * ((x : ℚ) * x.choose i) := by ring
            _ = _ := by rw [mul_choose_step]; ring
        _ = ∑ i ∈ range (n + 1 + 1), next i * x.choose i := by
          simp only [next, add_mul, sum_add_distrib, htruncate, hshift]

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

/-- The degree counts how many red edges a monomial probes. -/
def weightedDegree (length : I → ℕ) (power : I → ℕ) : ℕ :=
  ∑ j, length j * power j

theorem weightedDegree_mono (length : I → ℕ) {a b : I → ℕ} (hab : ∀ j, a j ≤ b j) :
    weightedDegree length a ≤ weightedDegree length b :=
  sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (hab j))

/-- Matching binomial moments through weighted degree `r` also matches
the expectations of all ordinary power monomials through that degree. -/
theorem weighted_powerProduct_eq_of_binomialMoments (p : A → ℚ) (q : B → ℚ)
    (x : A → I → ℕ) (y : B → I → ℕ) (length : I → ℕ) (r : ℕ)
    (hchoose : ∀ d, weightedDegree length d ≤ r →
      weightedSum p (fun a => ∏ j, ((x a j).choose (d j) : ℚ)) =
        weightedSum q (fun b => ∏ j, ((y b j).choose (d j) : ℚ)))
    (e : I → ℕ) (he : weightedDegree length e ≤ r) :
    weightedSum p (fun a => ∏ j, (x a j : ℚ) ^ e j) =
      weightedSum q (fun b => ∏ j, (y b j : ℚ) ^ e j) := by
  classical
  choose c _ hc using fun j : I => exists_pow_choose_expansion (e j)
  let box : Finset (I → ℕ) := Fintype.piFinset (fun j => range (e j + 1))
  have hstat (value : I → ℕ) :
      (∏ j, (value j : ℚ) ^ e j) =
        ∑ d ∈ box, (∏ j, c j (d j)) * ∏ j, ((value j).choose (d j) : ℚ) := by
    calc
      _ = ∏ j, ∑ i ∈ range (e j + 1), c j i * ((value j).choose i : ℚ) :=
        prod_congr rfl (fun j _ => hc j (value j))
      _ = ∑ d ∈ box, ∏ j, c j (d j) * ((value j).choose (d j) : ℚ) :=
        prod_univ_sum _ _
      _ = _ := sum_congr rfl (fun d _ => prod_mul_distrib)
  simp_rw [hstat, weightedSum_finset_sum, weightedSum_mul_left]
  apply sum_congr rfl
  intro d hd
  have hd' : ∀ j, d j ≤ e j := fun j =>
    Nat.le_of_lt_succ (mem_range.mp ((Fintype.mem_piFinset.mp hd) j))
  rw [hchoose d ((weightedDegree_mono length hd').trans he)]

end BinomialMoments

section MomentTests

variable {A B C V W I : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype V] [Fintype W] [Fintype I]

/-- Matching binomial moments suffice for induced tests whenever the
pointwise hom count has a common low-weight polynomial representation. -/
theorem weighted_indCount_eq_of_binomialMoments (p : A → ℚ) (q : B → ℚ)
    (G : A → C → V → V → Prop) (H : B → C → W → W → Prop)
    (x : A → I → ℕ) (y : B → I → ℕ) (length : I → ℕ) (k r : ℕ)
    (hchoose : ∀ d, weightedDegree length d ≤ r →
      weightedSum p (fun a => ∏ j, ((x a j).choose (d j) : ℚ)) =
        weightedSum q (fun b => ∏ j, ((y b j).choose (d j) : ℚ)))
    (hpoly : ∀ n ≤ k, ∀ P : Pattern C n,
      ∃ (terms : Finset (I → ℕ)) (coeff : (I → ℕ) → ℚ),
        (∀ e ∈ terms, weightedDegree length e ≤ r) ∧
        (∀ a, (homCount (G a) P : ℚ) =
          ∑ e ∈ terms, coeff e * ∏ j, (x a j : ℚ) ^ e j) ∧
        (∀ b, (homCount (H b) P : ℚ) =
          ∑ e ∈ terms, coeff e * ∏ j, (y b j : ℚ) ^ e j)) :
    ∀ n ≤ k, ∀ P ⊆ offDiag C n,
      weightedCount p (fun a => indCount (G a) P) =
        weightedCount q (fun b => indCount (H b) P) := by
  apply weighted_indCount_eq_of_homCount_eq p q G H k
  intro n hn P
  obtain ⟨terms, coeff, hbound, hG, hH⟩ := hpoly n hn P
  simp only [weightedCount]
  simp_rw [hG, hH, weightedSum_finset_sum, weightedSum_mul_left]
  apply sum_congr rfl
  intro e he
  rw [weighted_powerProduct_eq_of_binomialMoments p q x y length r hchoose e (hbound e he)]

end MomentTests

end MatchingMomentTests
