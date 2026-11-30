import MatchingMomentTests
import MatchingSurgeryCounts
import MatchingSourceComponents
import MatchingConcreteInduced

/-!
# Weighted-degree homomorphism polynomials for alternating cycles
-/

open scoped BigOperators Pointwise
open Finset MvPolynomial
open MatchingMomentTests MatchingLocalCover MatchingSurgeryCounts MatchingSourceComponents
open MatchingPatternCounts (homCount)

namespace MatchingHomPolynomial

abbrev Poly (r : ℕ) := MvPolynomial (Fin r) ℚ

def cycleLength {r : ℕ} (j : Fin r) : ℕ := j.val + 1

/-- Twice the weighted degree fits within the number of source labels. -/
def Fits {r : ℕ} (n : ℕ) (p : Poly r) : Prop :=
  ∀ e ∈ p.support, 2 * weightedDegree cycleLength (fun j => e j) ≤ n

private lemma degree_add {r : ℕ} (e f : Fin r →₀ ℕ) :
    weightedDegree cycleLength (fun j => (e + f) j) =
      weightedDegree cycleLength (fun j => e j) + weightedDegree cycleLength (fun j => f j) := by
  simp [weightedDegree, Nat.mul_add, sum_add_distrib]

private lemma fits_C {r : ℕ} (n : ℕ) (c : ℚ) : Fits n (C c : Poly r) := by
  classical
  intro e he
  have h : e = 0 := mem_singleton.mp (support_monomial_subset he)
  subst e
  simp [weightedDegree]

private lemma fits_X {r n : ℕ} (j : Fin r) (hj : 2 * cycleLength j ≤ n) :
    Fits n (X j : Poly r) := by
  classical
  intro e he
  rw [support_X, mem_singleton] at he
  rw [he]
  simpa [weightedDegree, Finsupp.single_apply, mul_ite] using hj

private lemma fits_add {r n : ℕ} {p q : Poly r} (hp : Fits n p) (hq : Fits n q) :
    Fits n (p + q) := by
  classical
  intro e he
  exact (mem_union.mp (support_add he)).elim (hp e) (hq e)

private lemma fits_sum {r n : ℕ} {A : Type*} (s : Finset A) (p : A → Poly r)
    (hp : ∀ a ∈ s, Fits n (p a)) :
    Fits n (∑ a ∈ s, p a) := by
  classical
  intro e he
  obtain ⟨a, ha, hae⟩ := mem_biUnion.mp (support_sum he)
  exact hp a ha e hae

private lemma fits_mul {r n m : ℕ} {p q : Poly r} (hp : Fits n p) (hq : Fits m q) :
    Fits (n + m) (p * q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q he)
  rw [degree_add, Nat.mul_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

section Connected

variable {ι : Type*} [Fintype ι] (N : ι → ℕ)

/-- The `j` coordinate counts cycles of vertex length `2(j+1)`. -/
noncomputable def shortCount {r : ℕ} (j : Fin r) : ℕ := by
  classical
  exact (univ.filter fun i => N i = 2 * cycleLength j).card

theorem shortCount_eq_lengths_count {r : ℕ} (j : Fin r) :
    shortCount N j = (MatchingSurgeryCounts.lengths N).count (2 * cycleLength j) := by
  classical
  rw [MatchingSurgeryCounts.lengths, Multiset.count_map, ← Finset.filter_val]
  exact congrArg Finset.card (filter_congr (fun _ _ => eq_comm))

private theorem short_sum {r n : ℕ} (hn : n / 2 ≤ r) (hpos : ∀ i, 0 < N i)
    (heven : ∀ i, 2 ∣ N i) (f : ℕ → ℚ) :
    (∑ j ∈ univ.filter (fun j : Fin r => 2 * cycleLength j ≤ n),
      (shortCount N j : ℚ) * f (2 * cycleLength j)) =
      ∑ i, if N i ≤ n then f (N i) else 0 := by
  classical
  let S := univ.filter (fun j : Fin r => 2 * cycleLength j ≤ n)
  have hterm (j : Fin r) :
      (shortCount N j : ℚ) * f (2 * cycleLength j) =
        ∑ i, if N i = 2 * cycleLength j then f (N i) else 0 := by
    unfold shortCount
    rw [← sum_filter]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : N i ≤ n
  · obtain ⟨t, ht⟩ := heven i
    have htp : 0 < t := by have := hpos i; omega
    have htr : t - 1 < r := by omega
    let j : Fin r := ⟨t - 1, htr⟩
    have hj : N i = 2 * cycleLength j := by
      simp only [j, cycleLength]
      omega
    have hjS : j ∈ S := by simp [S, ← hj, hi]
    change (∑ j' ∈ S, if N i = 2 * cycleLength j' then f (N i) else 0) = _
    rw [sum_eq_single_of_mem j hjS, if_pos hj, if_pos hi]
    intro j' _ hne
    apply if_neg
    intro e
    apply hne
    apply Fin.ext
    simp only [cycleLength] at hj e
    omega
  · rw [if_neg hi]
    apply sum_eq_zero
    intro j hj
    have hjn := (mem_filter.mp hj).2
    apply if_neg
    intro he
    exact hi (by simpa only [he] using hjn)

variable [∀ i, NeZero (N i)]

private noncomputable def connectedPoly {r n : ℕ} (total : ℕ)
    (P : MatchingLocalCover.Pattern n) (root : Fin n) : Poly r :=
  C ((total : ℚ) * lineCount P root 0) +
    ∑ j ∈ univ.filter (fun j : Fin r => 2 * cycleLength j ≤ n),
      C ((cycHom' P (2 * cycleLength j) : ℚ) -
        (2 * cycleLength j : ℕ) * (lineCount P root 0 : ℚ)) * X j

private theorem connectedPoly_fits {r n : ℕ} (total : ℕ)
    (P : MatchingLocalCover.Pattern n) (root : Fin n) :
    Fits n (connectedPoly (r := r) total P root) := by
  classical
  apply fits_add (fits_C n _)
  apply fits_sum
  intro j hj
  simpa only [Nat.zero_add] using fits_mul (fits_C (r := r) 0 _)
    (fits_X j (mem_filter.mp hj).2)

/-- The connected-source count is an affine polynomial in its short cycle counts. -/
theorem connected_formula {r n total : ℕ} (hn : n / 2 ≤ r)
    (heven : ∀ i, 2 ∣ N i) (htotal : ∑ i, N i = total)
    (P : MatchingLocalCover.Pattern n) (root : Fin n) (hc : ConnectedFrom P root) :
    eval (fun j : Fin r => (shortCount N j : ℚ)) (connectedPoly total P root) =
      (homCount (rel (sigP N)) P : ℚ) := by
  classical
  let line : ℕ := lineCount P root 0
  let correction (length : ℕ) : ℚ := (cycHom' P length : ℚ) - (length : ℚ) * line
  have hpos (i : ι) : 0 < N i := Nat.pos_of_ne_zero (NeZero.ne (N i))
  have hcast : (∑ i, (N i : ℚ)) = total := by exact_mod_cast htotal
  simp only [connectedPoly, map_add, map_sum, map_mul, eval_C, eval_X]
  change (total : ℚ) * line + (∑ j ∈ univ.filter (fun j : Fin r => 2 * cycleLength j ≤ n),
    correction (2 * cycleLength j) * (shortCount N j : ℚ)) = _
  simp_rw [mul_comm (correction _) (shortCount N _ : ℚ)]
  rw [short_sum N hn hpos heven correction, ← hcast, sum_mul, ← sum_add_distrib]
  rw [homCount_rel_eq, homCount_sigma hc, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : N i ≤ n
  · simp only [if_pos hi, correction, cycHom'_eq]
    ring
  · rw [if_neg hi, add_zero, cycHom, homCount_cycle (heven i) (Nat.lt_of_not_ge hi) hc,
      Nat.cast_mul]

end Connected

/-- A single polynomial works simultaneously for every alternating-cycle target
of a fixed total size, with twice its weighted degree bounded by the source size. -/
theorem sourcePolynomial (r total n : ℕ) (hn : n / 2 ≤ r) :
    ∀ (α : Type) [Fintype α], Fintype.card α = n → ∀ P : GPat α,
      ∃ p : Poly r, Fits n p ∧
        ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)],
          (∀ i, 2 ∣ N i) → (∑ i, N i) = total →
          eval (fun j => (shortCount N j : ℚ)) p =
            (cnt (rel (sigP N)) P : ℚ) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ hcard P
    by_cases hne : Nonempty α
    · obtain ⟨a₀⟩ := hne
      let reach := fun a : α => Relation.ReflTransGen (GAdj P) a₀ a
      by_cases hall : ∀ a, reach a
      · let e := Fintype.equivFinOfCardEq hcard
        let Q : MatchingLocalCover.Pattern n := mapPat e P
        have hc : ConnectedFrom Q (e a₀) := connectedFrom_mapPat e P a₀ hall
        refine ⟨connectedPoly total Q (e a₀), connectedPoly_fits total Q (e a₀), ?_⟩
        intro ι _ N _ heven htotal
        rw [connected_formula N hn heven htotal Q (e a₀) hc, homCount_eq_cnt,
          cnt_mapPat (rel (sigP N)) e P]
      · push Not at hall
        obtain ⟨b, hb⟩ := hall
        have hclosed := reach_closed P a₀
        have h₁ : Fintype.card {a // reach a} < n := hcard ▸ Fintype.card_subtype_lt hb
        have h₂ : Fintype.card {a // ¬ reach a} < n :=
          hcard ▸ Fintype.card_subtype_lt (p := fun a => ¬ reach a) (x := a₀)
            (not_not.2 Relation.ReflTransGen.refl)
        have htotalSize : Fintype.card {a // reach a} +
            Fintype.card {a // ¬ reach a} = n := by
          rw [Fintype.card_subtype_compl reach, ← hcard,
            Nat.add_sub_of_le (Fintype.card_subtype_le reach)]
        obtain ⟨p, hp, hevalP⟩ := ih _ h₁ (by omega) {a // reach a} rfl (restr P reach)
        obtain ⟨q, hq, hevalQ⟩ :=
          ih _ h₂ (by omega) {a // ¬ reach a} rfl (restr P fun a => ¬ reach a)
        refine ⟨p * q, htotalSize ▸ fits_mul hp hq, ?_⟩
        intro ι _ N _ heven htotal
        rw [map_mul, hevalP ι N heven htotal, hevalQ ι N heven htotal,
          cnt_split (rel (sigP N)) P reach hclosed, Nat.cast_mul]
    · have : IsEmpty α := not_nonempty_iff.mp hne
      refine ⟨C 1, fits_C n 1, ?_⟩
      intro ι _ N _ _ _
      simp [cnt_of_isEmpty]

/-- Export the polynomial into the exact finite support/exponent form used
by `MatchingMomentTests.weighted_indCount_eq_of_binomialMoments`. -/
theorem homPolynomial (r total n : ℕ) (hn : n / 2 ≤ r)
    (P : MatchingPatternCounts.Pattern Bool n) :
    ∃ (terms : Finset (Fin r → ℕ)) (coeff : (Fin r → ℕ) → ℚ),
      (∀ e ∈ terms, weightedDegree cycleLength e ≤ n / 2) ∧
      ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)],
        (∀ i, 2 ∣ N i) → (∑ i, N i) = total →
        (homCount (rel (sigP N)) P : ℚ) =
          ∑ e ∈ terms, coeff e * ∏ j, (shortCount N j : ℚ) ^ e j := by
  classical
  obtain ⟨p, hp, heval⟩ :=
    sourcePolynomial r total n hn (Fin n) (Fintype.card_fin n) P
  let F : (Fin r →₀ ℕ) ≃ (Fin r → ℕ) := Finsupp.equivFunOnFinite
  refine ⟨p.support.map F.toEmbedding, fun e => MvPolynomial.coeff (F.symm e) p, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    have h := hp a ha
    change weightedDegree cycleLength (fun j => a j) ≤ n / 2
    omega
  · intro ι _ N _ heven htotal
    rw [homCount_eq_cnt, ← heval ι N heven htotal, sum_map]
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, eval_monomial, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    apply sum_congr rfl
    intro a _
    rw [a.prod_fintype _ (fun _ => pow_zero _)]
    rfl

section Concrete

open MatchingConcreteSurgery

theorem homPolynomial_for_models (r m n : ℕ) (hn : n / 2 ≤ r)
    (P : MatchingPatternCounts.Pattern Bool n) :
    ∃ (terms : Finset (Fin r → ℕ)) (coeff : (Fin r → ℕ) → ℚ),
      (∀ e ∈ terms, weightedDegree cycleLength e ≤ n / 2) ∧
      ∀ (b : Vertices m → Vertices m) (model : Model b),
        (homCount (fun c x y => partner b c x = y) P : ℚ) =
          ∑ e ∈ terms, coeff e * ∏ j, (shortCount model.evenLength j : ℚ) ^ e j := by
  obtain ⟨terms, coeff, hfit, heval⟩ := homPolynomial r (2 * m) n hn P
  refine ⟨terms, coeff, hfit, ?_⟩
  intro b model
  let := model.evenLength_neZero
  rw [MatchingConcreteInduced.homCount_model model.evenLength _ model.modEquiv
    model.modEquiv_partner]
  exact heval (Fin model.widths.length) model.evenLength (fun _ => dvd_mul_right 2 _)
    model.lengths_sum

/-- For finite mixtures of concrete red/blue overlays, all short binomial
moments through weighted degree `k/2` determine every induced test on at most `k` labels. -/
theorem weighted_indCount_eq_of_cycleMoments {A B : Type*} [Fintype A] [Fintype B]
    {m : ℕ} (k : ℕ) (p : A → ℚ) (q : B → ℚ)
    (b₁ : A → Vertices m → Vertices m) (b₂ : B → Vertices m → Vertices m)
    (M₁ : ∀ a, Model (b₁ a)) (M₂ : ∀ b, Model (b₂ b))
    (hchoose : ∀ d : Fin (k / 2) → ℕ, weightedDegree cycleLength d ≤ k / 2 →
      weightedSum p (fun a => ∏ j, ((shortCount (M₁ a).evenLength j).choose (d j) : ℚ)) =
        weightedSum q (fun b => ∏ j, ((shortCount (M₂ b).evenLength j).choose (d j) : ℚ))) :
    ∀ n ≤ k, ∀ P ⊆ MatchingPatternCounts.offDiag Bool n,
      weightedCount p (fun a => MatchingPatternCounts.indCount (fun c x y => partner (b₁ a) c x = y) P) =
        weightedCount q (fun b => MatchingPatternCounts.indCount (fun c x y => partner (b₂ b) c x = y) P) := by
  apply weighted_indCount_eq_of_binomialMoments p q
    (fun a c x y => partner (b₁ a) c x = y)
    (fun b c x y => partner (b₂ b) c x = y)
    (fun a j => shortCount (M₁ a).evenLength j)
    (fun b j => shortCount (M₂ b).evenLength j) cycleLength k (k / 2) hchoose
  intro n hn P
  have hdiv : n / 2 ≤ k / 2 := by omega
  obtain ⟨terms, coeff, hfit, heval⟩ := homPolynomial_for_models (k / 2) m n hdiv P
  exact ⟨terms, coeff, fun e he => (hfit e he).trans hdiv,
    fun a => heval (b₁ a) (M₁ a), fun b => heval (b₂ b) (M₂ b)⟩

end Concrete

end MatchingHomPolynomial
