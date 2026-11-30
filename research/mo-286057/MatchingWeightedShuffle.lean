import MatchingSampleLaw
import MatchingPatternShuffle

/-!
# A weighted matching surgery law

A finite sample space `A` carries normalized nonnegative rational weights `w`,
and each sample `a` gives a blue matching `F a` in the orbit of red `R`.
Suppose that for every probe of strength at most `k` the `w`-expected labelled
induced two-colour count equals the expected count for a uniform relabelling
`g • R`. Shuffling each sample by a uniform symmetry of `R` and lifting along
actual transporters gives one normalized rational law on permutations that is
exactly uniform on every marked tuple of length at most `k`, and is supported
on shuffles of `F a` with `w a ≠ 0`.
-/

namespace MatchingWeightedShuffle

open MatchingConfigurationLaw MatchingPatternShuffle MatchingPatternCounts
open scoped BigOperators Classical

section Push

variable {C X : Type*} [Fintype C] [Fintype X]

/-- Pushforward of a weighted sample space. -/
noncomputable def push (f : C → X) (q : C → ℚ) (B : X) : ℚ :=
  ∑ c : C, if f c = B then q c else 0

theorem push_event (f : C → X) (q : C → ℚ) (P : X → Prop) [DecidablePred P] :
    (∑ B : X, if P B then push f q B else 0) = ∑ c : C, if P (f c) then q c else 0 := by
  classical
  unfold push
  calc
    _ = ∑ B : X, ∑ c : C, if f c = B then (if P B then q c else 0) else 0 := by
      apply Finset.sum_congr rfl; intro B _
      by_cases h : P B <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      simp

theorem push_total (f : C → X) (q : C → ℚ) : (∑ B : X, push f q B) = ∑ c, q c := by
  simpa using push_event f q (fun _ => True)

omit [Fintype X] in
theorem push_supported (f : C → X) (q : C → ℚ) (B : X) (h : push f q B ≠ 0) :
    ∃ c, f c = B ∧ q c ≠ 0 := by
  by_contra! hc
  apply h
  unfold push
  apply Finset.sum_eq_zero
  intro c _
  by_cases hf : f c = B
  · simp [hf, hc c hf]
  · simp [hf]

omit [Fintype C] [Fintype X] in
theorem push_nonneg [Fintype C] (f : C → X) (q : C → ℚ) (hq : ∀ c, 0 ≤ q c) (B : X) :
    0 ≤ push f q B := by
  unfold push
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact hq c
  · exact le_refl 0

end Push

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem marked_trans {t : ℕ} (y z : Marked V t) :
    ∃ g : Equiv.Perm V, g • y = z := by
  obtain ⟨g,h⟩ := Equiv.Perm.exists_extending_pair _ _ y.embedding.injective z.embedding.injective
  refine ⟨g, ?_⟩
  cases y with | mk yf =>
    cases z with | mk zf =>
      exact congrArg Marked.mk (Function.Embedding.ext h : yf.trans g.toEmbedding = zf)

/-- **Weighted surgery law.** `F a` are blue matchings in the orbit of `R`, `w` is a
normalized nonnegative rational weight on the finite sample type `A`, and for each
probe of strength `t ≤ k` the `w`-expected induced count equals its average over all
relabellings `g • R`. Then one normalized law on `Equiv.Perm V` is exact for all
marked tuples of length `t ≤ k`, and each permutation in its support carries `R`
to a red-symmetry shuffle of some `F a` with `w a ≠ 0`. -/
theorem exists_law {A : Type*} [Fintype A] (R : Matching V) (F : A → Matching V)
    (w : A → ℚ) (k : ℕ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hF : ∀ a, ∃ g : Equiv.Perm V, g • R = F a)
    (hind : ∀ t ≤ k, ∀ x y : Marked V t,
      (∑ a, w a * (indCount (graph R (F a)) (probe R x y) : ℚ)) =
        (∑ g : Equiv.Perm V, (indCount (graph R (g • R)) (probe R x y) : ℚ)) /
          Fintype.card (Equiv.Perm V)) :
    ∃ law : Equiv.Perm V → ℚ, (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧
      (∀ g, law g ≠ 0 → ∃ (a : A) (h : Stab R), w a ≠ 0 ∧ h.val • F a = g • R) ∧
      ∀ t ≤ k, ∀ x y : Marked V t,
        (∑ g : Equiv.Perm V, if g • x = y then law g else 0) =
          1 / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  let n : ℚ := Nat.card (Stab R)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcardS : (Fintype.card (Stab R) : ℚ) = n := by simp [n, Nat.card_eq_fintype_card]
  let f (c : A × Stab R) : Matching V := c.2.val • F c.1
  let q (c : A × Stab R) : ℚ := w c.1 / n
  let wB := push f q
  have hs (B : Matching V) (hb : wB B ≠ 0) : ∃ g : Equiv.Perm V, g • R = B := by
    obtain ⟨c,rfl,-⟩ := push_supported f q B hb
    obtain ⟨p,hp⟩ := hF c.1
    exact ⟨c.2.val * p, by simp [f, mul_smul, hp]⟩
  have htot : ∑ B, wB B = 1 := by
    rw [push_total, Fintype.sum_prod_type]
    simp only [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardS]
    simp_rw [mul_div_cancel₀ _ hn]
    exact hw1
  refine ⟨MatchingPermutationLaw.lift R wB,
    MatchingPermutationLaw.nonneg R wB (push_nonneg f q fun c => div_nonneg (hw0 _)
      (Nat.cast_nonneg _)),
    MatchingPermutationLaw.total R wB hs htot, ?_, ?_⟩
  · intro g hg
    have hne : wB (g • R) ≠ 0 := by
      intro hz; exact hg (by simp [MatchingPermutationLaw.lift, hz])
    obtain ⟨c,hc,hq⟩ := push_supported f q _ hne
    refine ⟨c.1, c.2, fun h => hq (by simp [q, h]), hc⟩
  · intro t ht x y
    apply exact_tuple R wB hs htot x y
    -- The weighted pattern mass at `u` is the uniform-relabelling pattern mass.
    let T (u : Marked V t) : ℚ := ∑ g : Equiv.Perm V, if samePattern R (g • R) x u then 1 else 0
    have hshuf (D : Matching V) (u : Marked V t) :
        (∑ h : Stab R, if samePattern R (h.val • D) x u then (1 : ℚ) else 0) / n =
          (indCount (graph R D) (probe R x u) : ℚ) / Nat.card (RedOrbit R u) :=
      probability R D x u
    have hbase (u : Marked V t) :
        (∑ g : Equiv.Perm V, (∑ h : Stab R,
            if samePattern R (h.val • (g • R)) x u then (1 : ℚ) else 0)) = n * T u := by
      rw [Finset.sum_comm]
      have hh (h : Stab R) : (∑ g : Equiv.Perm V,
          if samePattern R (h.val • (g • R)) x u then (1 : ℚ) else 0) = T u := by
        simp_rw [← mul_smul]
        exact (Group.mulLeft_bijective h.val).sum_comp
          (fun g : Equiv.Perm V => if samePattern R (g • R) x u then (1 : ℚ) else 0)
      simp_rw [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardS]
    have hmass (u : Marked V t) :
        (∑ B : Matching V, if samePattern R B x u then wB B else 0) =
          T u / Fintype.card (Equiv.Perm V) := by
      rw [push_event, Fintype.sum_prod_type]
      calc
        _ = ∑ a : A, w a * ((∑ h : Stab R,
              if samePattern R (h.val • F a) x u then (1 : ℚ) else 0) / n) := by
          apply Finset.sum_congr rfl; intro a _
          rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro h _
          by_cases hp : samePattern R (h.val • F a) x u <;> simp [f, q, hp]
        _ = (∑ a : A, w a * (indCount (graph R (F a)) (probe R x u) : ℚ)) /
              Nat.card (RedOrbit R u) := by
          simp_rw [hshuf, Finset.sum_div, mul_div_assoc]
        _ = (∑ g : Equiv.Perm V, (∑ h : Stab R,
              if samePattern R (h.val • (g • R)) x u then (1 : ℚ) else 0) / n) /
                Fintype.card (Equiv.Perm V) := by
          rw [hind t ht x u]
          simp_rw [hshuf, ← Finset.sum_div]
          ring
        _ = _ := by rw [← Finset.sum_div, hbase, mul_div_cancel_left₀ _ hn]
    intro u v
    obtain ⟨p,hp⟩ := marked_trans u v
    have hT : T u = T v := by
      calc
        T u = ∑ g : Equiv.Perm V, if samePattern R ((p * g) • R) x v then 1 else 0 := by
          apply Finset.sum_congr rfl; intro g _
          rw [← hp, mul_smul, pattern_relabel]
        _ = T v := (Group.mulLeft_bijective p).sum_comp
          (fun g : Equiv.Perm V => if samePattern R (g • R) x v then (1 : ℚ) else 0)
    rw [hmass, hmass, hT]

/-- Fallback-shaped support statement: every permutation in the law's support carries
`R` to a red-symmetry shuffle of some sample. -/
theorem exists_law_support {A : Type*} [Fintype A] (R : Matching V) (F : A → Matching V)
    (w : A → ℚ) (k : ℕ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hF : ∀ a, ∃ g : Equiv.Perm V, g • R = F a)
    (hind : ∀ t ≤ k, ∀ x y : Marked V t,
      (∑ a, w a * (indCount (graph R (F a)) (probe R x y) : ℚ)) =
        (∑ g : Equiv.Perm V, (indCount (graph R (g • R)) (probe R x y) : ℚ)) /
          Fintype.card (Equiv.Perm V)) :
    ∃ law : Equiv.Perm V → ℚ, (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧
      (∀ g, law g ≠ 0 → ∃ (a : A) (h : Stab R), h.val • F a = g • R) ∧
      ∀ t ≤ k, ∀ x y : Marked V t,
        (∑ g : Equiv.Perm V, if g • x = y then law g else 0) =
          1 / ((Fintype.card V).descFactorial t : ℚ) := by
  obtain ⟨law,h0,h1,hs,hm⟩ := exists_law R F w k hw0 hw1 hF hind
  exact ⟨law,h0,h1,fun g hg => by obtain ⟨a,h,-,e⟩ := hs g hg; exact ⟨a,h,e⟩,hm⟩

end MatchingWeightedShuffle
