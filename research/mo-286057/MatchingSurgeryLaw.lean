import MatchingSampleLaw
import MatchingPatternShuffle

/-!
# A single exactly k-wise uniform law from a pattern-preserving matching surgery

Given a transformation of blue matchings, the hypotheses ask for preservation
of labelled two-colour induced counts and a permutation carrying red to each
transformed blue matching. Sampling one uniform input permutation and one
uniform symmetry of red supplies the matching law to lift. The resulting
permutation law has exact marginals simultaneously at every strength up to k.
-/

namespace MatchingSurgeryLaw

open MatchingConfigurationLaw MatchingPatternShuffle
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem marked_trans {t : ℕ} (y z : Marked V t) :
    ∃ g : Equiv.Perm V, g • y = z := by
  obtain ⟨g,h⟩ := Equiv.Perm.exists_extending_pair _ _ y.embedding.injective z.embedding.injective
  refine ⟨g, ?_⟩
  cases y with | mk yf =>
    cases z with | mk zf =>
      exact congrArg Marked.mk (Function.Embedding.ext h : yf.trans g.toEmbedding = zf)

theorem exists_law (R : Matching V) (S : Matching V → Matching V) (k : ℕ)
    (hrel : ∀ g : Equiv.Perm V, ∃ p : Equiv.Perm V, p • R = S (g • R))
    (hind : ∀ g : Equiv.Perm V, ∀ t ≤ k, ∀ x y : Marked V t,
      MatchingPatternCounts.indCount (graph R (S (g • R))) (probe R x y) =
      MatchingPatternCounts.indCount (graph R (g • R)) (probe R x y)) :
    ∃ law : Equiv.Perm V → ℚ, (∀ g, 0 ≤ law g) ∧ (∑ g, law g = 1) ∧
      (∀ g, law g ≠ 0 → ∃ (p : Equiv.Perm V) (h : Stab R), h.val • S (p • R) = g • R) ∧
      ∀ t ≤ k, ∀ x y : Marked V t,
        (∑ g : Equiv.Perm V, if g • x = y then law g else 0) =
          1 / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  let f (a : Equiv.Perm V × Stab R) := a.2.val • S (a.1 • R)
  have hf (a : Equiv.Perm V × Stab R) : ∃ g : Equiv.Perm V, g • R = f a := by
    obtain ⟨p,hp⟩ := hrel a.1
    exact ⟨a.2.val * p, by simp [f, mul_smul, hp]⟩
  suffices hcond : ∀ t ≤ k, ∀ x y z : Marked V t,
      (∑ a, if samePattern R (f a) x y then (1 : ℚ) else 0) =
      (∑ a, if samePattern R (f a) x z then (1 : ℚ) else 0) by
    obtain ⟨law,hp,h1,hSupp,hmarg⟩ := MatchingSampleLaw.exists_exact_law R f k hf hcond
    refine ⟨law,hp,h1,?_,hmarg⟩
    intro g hg
    obtain ⟨a,ha⟩ := hSupp g hg
    exact ⟨a.1,a.2,ha⟩
  intro t ht x y z
  let obs (B : Matching V) (u : Marked V t) : ℚ := if samePattern R B x u then 1 else 0
  have hsym (p : Equiv.Perm V) (D : Matching V) (u : Marked V t) :
      obs (p • D) (p • u) = obs D u := by simp only [obs, pattern_relabel]
  have hsur (g : Equiv.Perm V) (u : Marked V t) :
      (∑ h : Stab R, obs (h.val • S (g • R)) u) =
        ∑ h : Stab R, obs (h.val • (g • R)) u :=
    equal_shuffle R (S (g • R)) (g • R) x u (hind g t ht x u)
  have hbase (h : Stab R) (u : Marked V t) :
      (∑ g : Equiv.Perm V, obs (h.val • (g • R)) u) = ∑ g : Equiv.Perm V, obs (g • R) u := by
    simp_rw [← mul_smul]
    exact (Group.mulLeft_bijective h.val).sum_comp (fun g : Equiv.Perm V => obs (g • R) u)
  have hsum (u : Marked V t) : (∑ a, obs (f a) u) =
      ∑ _h : Stab R, ∑ g : Equiv.Perm V, obs (g • R) u := by
    rw [Fintype.sum_prod_type]
    change (∑ g : Equiv.Perm V, ∑ h : Stab R, obs (h.val • S (g • R)) u) = _
    simp_rw [hsur, Finset.sum_comm (s := Finset.univ (α := Equiv.Perm V)), hbase]
  obtain ⟨p,hp⟩ := marked_trans y z
  have hb : (∑ g : Equiv.Perm V, obs (g • R) y) = ∑ g : Equiv.Perm V, obs (g • R) z := by
    calc
      _ = ∑ g : Equiv.Perm V, obs ((p*g) • R) z := by simp only [← hp, mul_smul, hsym]
      _ = _ := (Group.mulLeft_bijective p).sum_comp (fun g : Equiv.Perm V => obs (g • R) z)
  change (∑ a, obs (f a) y) = ∑ a, obs (f a) z
  rw [hsum, hsum, hb]

end MatchingSurgeryLaw
