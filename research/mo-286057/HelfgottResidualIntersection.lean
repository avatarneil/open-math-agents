import HelfgottRelativeCylinder
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The first two unnormalized moments of residual hits on a transcript cylinder. -/

namespace HelfgottResidualIntersection

open scoped BigOperators Classical
open MatchingConfigurationLaw (Marked)
open MatchingApproximateCopies (RelativeUpTo tupleMass)
open MatchingExactEmbeddings (uniformWeight uniformWeight_exact)

variable {V : Type*} [Fintype V] [DecidableEq V] {l : ℕ}

private def snoc (x : Marked V l) {u : V} (hu : u ∉ Set.range x.embedding) :
    Marked V (l + 1) :=
  ⟨Fin.Embedding.snoc x.embedding hu⟩

omit [Fintype V] [DecidableEq V] in
private theorem snoc_unused (x : Marked V l) {u v : V}
    (hu : u ∉ Set.range x.embedding) (hv : v ∉ Set.range x.embedding) (hne : u ≠ v) :
    v ∉ Set.range (snoc x hu).embedding := by
  rintro ⟨i, hi⟩
  refine Fin.lastCases ?_ (fun j => ?_) i hi
  · change Fin.Embedding.snoc x.embedding hu (Fin.last l) = v → False
    rw [Fin.Embedding.snoc_last]
    exact hne
  · change Fin.Embedding.snoc x.embedding hu j.castSucc = v → False
    rw [Fin.Embedding.snoc_castSucc]
    exact fun h => hv ⟨j, h⟩

omit [Fintype V] [DecidableEq V] in
private theorem cylinder_iff (g : Equiv.Perm V) (x y : Marked V l) :
    g • x = y ↔ ∀ i, g (x.embedding i) = y.embedding i := by
  constructor
  · intro h i
    exact congrArg (fun z : Marked V l => z.embedding i) h
  · cases x with
    | mk x =>
      cases y with
      | mk y =>
        intro h
        change Marked.mk (x.trans g.toEmbedding) = Marked.mk y
        congr 1
        exact Function.Embedding.ext h

omit [Fintype V] [DecidableEq V] in
private theorem snoc_cylinder (g : Equiv.Perm V) (x y : Marked V l) {u a : V}
    (hu : u ∉ Set.range x.embedding) (ha : a ∉ Set.range y.embedding) :
    g • snoc x hu = snoc y ha ↔ g • x = y ∧ g u = a := by
  rw [cylinder_iff, cylinder_iff]
  change (∀ i, g (Fin.Embedding.snoc x.embedding hu i) = Fin.Embedding.snoc y.embedding ha i) ↔ _
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.Embedding.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.Embedding.snoc_last] using h (Fin.last l)⟩
  · rintro ⟨h, he⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.Embedding.snoc_last] using he
    · simpa only [Fin.Embedding.snoc_castSucc] using h j

/-- The uniform mass of the injective transcript. -/
noncomputable def transcriptMass (V : Type*) [Fintype V] (l : ℕ) : ℚ :=
  1 / ((Fintype.card V).descFactorial l : ℚ)

theorem uniform_transcriptMass (x y : Marked V l) :
    tupleMass (uniformWeight V) x y = transcriptMass V l :=
  uniformWeight_exact l l le_rfl x y

omit [Fintype V] in
private theorem offDiag_hits (g : Equiv.Perm V) (U A : Finset V) :
    (U.offDiag.filter fun u => (g u.1, g u.2) ∈ A.offDiag) =
      (U.filter fun u => g u ∈ A).offDiag := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_offDiag, ne_eq, g.injective.eq_iff]
  tauto

private theorem count_graph {W : Type*} [DecidableEq W] (s t : Finset W) (f : W → W) :
    (∑ i ∈ s, ∑ j ∈ t, (if f i = j then (1 : ℚ) else 0)) =
      ((s.filter fun i => f i ∈ t).card : ℚ) := by
  simp [Finset.sum_ite_eq, Finset.sum_boole]

private theorem cylinder_sum {I W : Type*} [DecidableEq W] (s : Finset I) {k : ℕ}
    (x y : Marked V l) (a b : I → Marked V k) (w : Equiv.Perm V → ℚ)
    (f : Equiv.Perm V → I → W) (target : I → W)
    (h : ∀ i ∈ s, ∀ g : Equiv.Perm V, g • a i = b i ↔ g • x = y ∧ f g i = target i) :
    (∑ i ∈ s, tupleMass w (a i) (b i)) =
      ∑ g, if g • x = y then w g * ∑ i ∈ s, (if f g i = target i then 1 else 0) else 0 := by
  simp only [tupleMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g • x = y
  · simp only [hg, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i hi g]
    simp [hg, mul_ite]
  · simp only [hg, if_false]
    exact Finset.sum_eq_zero fun i hi => by simp [h i hi g, hg]

private theorem constant_bounds {I : Type*} (s : Finset I) (f : I → ℚ) (a b : ℚ)
    (h : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b) :
    (s.card : ℚ) * a ≤ ∑ i ∈ s, f i ∧ (∑ i ∈ s, f i) ≤ (s.card : ℚ) * b := by
  constructor
  · simpa using Finset.sum_le_sum (fun i hi => (h i hi).1)
  · simpa using Finset.sum_le_sum (fun i hi => (h i hi).2)

private noncomputable def graphMoment {W : Type*} [DecidableEq W]
    (w : Equiv.Perm V → ℚ) (x y : Marked V l) (s t : Finset W)
    (f : Equiv.Perm V → W → W) : ℚ :=
  ∑ g, if g • x = y then w g * ((s.filter fun i => f g i ∈ t).card : ℚ) else 0

private theorem graphMoment_bounds {W : Type*} [DecidableEq W] {k : ℕ}
    {w : Equiv.Perm V → ℚ} {δ : ℚ} (hw : MatchingApproximateCopies.RelativeAt k δ w)
    (x y : Marked V l) (s t : Finset W) (f : Equiv.Perm V → W → W)
    (a b : {i // i ∈ s ×ˢ t} → Marked V k)
    (h : ∀ i g, g • a i = b i ↔ g • x = y ∧ f g i.val.1 = i.val.2) :
    let c := (s.card : ℚ) * t.card
    let d := ((Fintype.card V).descFactorial k : ℚ)
    c * ((1 - δ) / d) ≤ graphMoment w x y s t f ∧
      graphMoment w x y s t f ≤ c * ((1 + δ) / d) := by
  have he := cylinder_sum (s ×ˢ t).attach x y a b w
    (fun g i => f g i.val.1) (fun i => i.val.2) (fun i _ g => h i g)
  have hc (g : Equiv.Perm V) :
      (∑ i ∈ (s ×ˢ t).attach, if f g i.val.1 = i.val.2 then (1 : ℚ) else 0) =
        ((s.filter fun i => f g i ∈ t).card : ℚ) := by
    rw [Finset.sum_attach (s ×ˢ t) (fun i => if f g i.1 = i.2 then (1 : ℚ) else 0),
      Finset.sum_product]
    exact count_graph s t (f g)
  simp only [hc] at he
  have hb := constant_bounds (s ×ˢ t).attach (fun i => tupleMass w (a i) (b i))
    _ _ (fun i _ => hw (a i) (b i))
  simpa only [he, graphMoment, Finset.card_attach, Finset.card_product, Nat.cast_mul] using hb

variable (x y : Marked V l) (U A : Finset V)

/-- The number of residual labels in `U` whose images lie in `A`. -/
noncomputable def hits (g : Equiv.Perm V) : ℚ :=
  ((U.filter fun u => g u ∈ A).card : ℚ)

private theorem moments {w : Equiv.Perm V → ℚ} {δ : ℚ}
    (hw : RelativeUpTo (l + 2) δ w)
    (hU : ∀ u ∈ U, u ∉ Set.range x.embedding)
    (hA : ∀ a ∈ A, a ∉ Set.range y.embedding) :
    let N := Fintype.card V
    let M₁ := ∑ g, if g • x = y then w g * hits U A g else 0
    let M₂ := ∑ g, if g • x = y then w g * hits U A g ^ 2 else 0
    let b := (U.card : ℚ) * A.card
    let c := (U.offDiag.card : ℚ) * A.offDiag.card
    b * ((1 - δ) / (N.descFactorial (l + 1) : ℚ)) ≤ M₁ ∧
    M₁ ≤ b * ((1 + δ) / (N.descFactorial (l + 1) : ℚ)) ∧
    M₂ ≤ b * ((1 + δ) / (N.descFactorial (l + 1) : ℚ)) +
      c * ((1 + δ) / (N.descFactorial (l + 2) : ℚ)) := by
  have h₁ := graphMoment_bounds (hw (l + 1) (by omega)) x y U A (fun g u => g u)
    (fun i => snoc x (hU i.val.1 (Finset.mem_product.mp i.property).1))
    (fun i => snoc y (hA i.val.2 (Finset.mem_product.mp i.property).2))
    (fun _ g => snoc_cylinder g x y _ _)
  let extendPair (z : Marked V l) (B : Finset V)
      (hB : ∀ u ∈ B, u ∉ Set.range z.embedding)
      (i : V × V) (hi : i ∈ B.offDiag) : Marked V (l + 2) :=
    let h := Finset.mem_offDiag.mp hi
    let hu := hB i.1 h.1
    snoc (snoc z hu) (snoc_unused z hu (hB i.2 h.2.1) h.2.2)
  have h₂ := graphMoment_bounds (hw (l + 2) le_rfl) x y U.offDiag A.offDiag
    (fun g u => (g u.1, g u.2))
    (fun i => extendPair x U hU i.val.1 (Finset.mem_product.mp i.property).1)
    (fun i => extendPair y A hA i.val.2 (Finset.mem_product.mp i.property).2)
    (by
      intro ⟨⟨⟨u, v⟩, ⟨a, b⟩⟩, hi⟩ g
      simp only [extendPair, snoc_cylinder, Prod.mk.injEq, and_assoc])
  dsimp only at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2, ?_⟩
  have hdecomp (g : Equiv.Perm V) : hits U A g ^ 2 =
      hits U A g + (((U.filter fun u => g u ∈ A).offDiag).card : ℚ) := by
    let n := (U.filter fun u => g u ∈ A).card
    have hn : n ≤ n * n := by cases n <;> simp [Nat.succ_mul]
    rw [Finset.offDiag_card, Nat.cast_sub hn, Nat.cast_mul]
    simp only [hits]
    ring
  simp_rw [hdecomp, mul_add, ite_add_zero, Finset.sum_add_distrib]
  exact add_le_add h₁.2 (by simpa only [graphMoment, offDiag_hits] using h₂.2)

private theorem unused_card (x : Marked V l) (U : Finset V)
    (hU : ∀ u ∈ U, u ∉ Set.range x.embedding) : U.card ≤ Fintype.card V - l := by
  let used := Finset.univ.image x.embedding
  have hc : used.card = l := by
    simp [used, Finset.card_image_of_injective, x.embedding.injective]
  rw [← hc, ← Finset.card_compl]
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_compl, used, Finset.mem_image, Finset.mem_univ, true_and]
  exact hU u hu

private theorem offDiag_le_mul {W : Type*} [DecidableEq W] (s : Finset W) (r : ℕ)
    (hs : s.card ≤ r) :
    (s.offDiag.card : ℚ) * r ≤ (s.card : ℚ)^2 * ((r : ℚ) - 1) := by
  let b := s.card
  have hb : (b : ℚ) ≤ r := by exact_mod_cast hs
  by_cases h : b = 0
  · simp [Finset.offDiag_card, show s.card = 0 from h]
  have hb' : 1 ≤ b := by omega
  rw [Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul, Nat.cast_sub hb']
  change (b : ℚ) * ((b : ℚ) - 1) * r ≤ (b : ℚ)^2 * ((r : ℚ) - 1)
  nlinarith [mul_nonneg (show 0 ≤ (b : ℚ) by positivity) (sub_nonneg.mpr hb)]

private theorem offDiag_le_sq {W : Type*} [DecidableEq W] (s : Finset W) :
    (s.offDiag.card : ℚ) ≤ (s.card : ℚ)^2 := by
  have h : s.offDiag.card ≤ s.card ^ 2 := by
    rw [Finset.offDiag_card, pow_two]
    exact Nat.sub_le _ _
  exact_mod_cast h

set_option maxHeartbeats 600000 in
/-- The residual first moment and second-moment bound, with transcript mass left
unnormalized. Setting `δ = 0` gives the counted uniform moments. -/
theorem residual_moment_bounds {w : Equiv.Perm V → ℚ} {δ : ℚ}
    (hw : RelativeUpTo (l + 2) δ w) (hδ : 0 ≤ 1 + δ)
    (hr : 2 ≤ Fintype.card V - l)
    (hU : ∀ u ∈ U, u ∉ Set.range x.embedding)
    (hA : ∀ a ∈ A, a ∉ Set.range y.embedding) :
    let p := transcriptMass V l
    let lam := (U.card : ℚ) * A.card / ((Fintype.card V - l : ℕ) : ℚ)
    let M₁ := ∑ g, if g • x = y then w g * hits U A g else 0
    let M₂ := ∑ g, if g • x = y then w g * hits U A g ^ 2 else 0
    (1 - δ) * p * lam ≤ M₁ ∧ M₁ ≤ (1 + δ) * p * lam ∧
      M₂ ≤ (1 + δ) * p * (lam + lam ^ 2) := by
  let N := Fintype.card V
  let r := N - l
  let d := (N.descFactorial l : ℚ)
  let b := (U.card : ℚ)
  let m := (A.card : ℚ)
  let c := (U.offDiag.card : ℚ) * A.offDiag.card
  have hd : 0 < d := by
    have hn : 0 < N.descFactorial l := by
      apply Nat.pos_of_ne_zero
      intro h
      have := Nat.descFactorial_eq_zero_iff_lt.mp h
      omega
    change (0 : ℚ) < (N.descFactorial l : ℚ)
    exact_mod_cast hn
  have hr' : (1 : ℚ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (0 : ℚ) < r := by linarith
  have hr1 : 0 < (r : ℚ) - 1 := sub_pos.mpr hr'
  have hsub : N - (l + 1) = r - 1 := by omega
  have he₁ : (N.descFactorial (l + 1) : ℚ) = r * d := by
    rw [Nat.descFactorial_succ, Nat.cast_mul]
  have he₂ : (N.descFactorial (l + 2) : ℚ) = ((r : ℚ) - 1) * (r * d) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, he₁, hsub, Nat.cast_sub (show 1 ≤ r by omega)]
    norm_num
  have hc : c * r ≤ (b * m)^2 * ((r : ℚ) - 1) := by
    calc
      _ = ((U.offDiag.card : ℚ) * r) * A.offDiag.card := by dsimp [c]; ring
      _ ≤ (b^2 * ((r : ℚ) - 1)) * m^2 :=
        mul_le_mul (offDiag_le_mul U r (unused_card x U hU))
          (offDiag_le_sq A) (by positivity) (by positivity)
      _ = _ := by ring
  have hc' : c / (((r : ℚ) - 1) * (r * d)) ≤ (1 / d) * (b * m / r)^2 := by
    calc
      c / (((r : ℚ) - 1) * (r * d)) ≤ (b * m)^2 / ((r : ℚ) * r * d) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        calc
          _ = (c * r) * (r * d) := by ring
          _ ≤ ((b * m)^2 * ((r : ℚ) - 1)) * (r * d) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring
      _ = _ := by field_simp
  obtain ⟨h₁, h₁', h₂⟩ := moments x y U A hw hU hA
  dsimp only at h₁ h₁' h₂ ⊢
  change b * m * ((1 - δ) / (N.descFactorial (l + 1) : ℚ)) ≤ _ at h₁
  change _ ≤ b * m * ((1 + δ) / (N.descFactorial (l + 1) : ℚ)) at h₁'
  change _ ≤ b * m * ((1 + δ) / (N.descFactorial (l + 1) : ℚ)) +
    c * ((1 + δ) / (N.descFactorial (l + 2) : ℚ)) at h₂
  rw [he₁] at h₁ h₁'
  rw [he₁, he₂] at h₂
  change (1 - δ) * (1 / d) * (b * m / r) ≤ _ ∧
    _ ≤ (1 + δ) * (1 / d) * (b * m / r) ∧
    _ ≤ (1 + δ) * (1 / d) * (b * m / r + (b * m / r)^2)
  have hlin (e : ℚ) : b * m * (e / (r * d)) = e * (1 / d) * (b * m / r) := by
    field_simp
  rw [hlin] at h₁ h₁' h₂
  refine ⟨h₁, h₁', h₂.trans ?_⟩
  calc
    _ = (1 + δ) * (1 / d) * (b * m / r) +
        (1 + δ) * (c / (((r : ℚ) - 1) * (r * d))) := by ring
    _ ≤ (1 + δ) * (1 / d) * (b * m / r) +
        (1 + δ) * ((1 / d) * (b * m / r)^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hc' hδ) _
    _ = _ := by ring

/-- The joint mass of the transcript and at least one residual hit. -/
noncomputable def hitMass (w : Equiv.Perm V → ℚ) : ℚ :=
  ∑ g, if g • x = y ∧ (∃ u ∈ U, g u ∈ A) then w g else 0

/-- Finite rational second-moment bound on an actual transcript cylinder. -/
theorem residual_intersection {w : Equiv.Perm V → ℚ} {δ : ℚ}
    (hw : RelativeUpTo (l + 2) δ w) (hw₀ : ∀ g, 0 ≤ w g) (hδ : δ < 1)
    (hr : 2 ≤ Fintype.card V - l)
    (hU : ∀ u ∈ U, u ∉ Set.range x.embedding)
    (hA : ∀ a ∈ A, a ∉ Set.range y.embedding) :
    let p := transcriptMass V l
    let lam := (U.card : ℚ) * A.card / ((Fintype.card V - l : ℕ) : ℚ)
    p * ((1 - δ)^2 / (1 + δ)) * (lam / (1 + lam)) ≤ hitMass x y U A w := by
  let p := transcriptMass V l
  let lam := (U.card : ℚ) * A.card / ((Fintype.card V - l : ℕ) : ℚ)
  let E := hitMass x y U A w
  let f (g : Equiv.Perm V) := if g • x = y ∧ (∃ u ∈ U, g u ∈ A) then w g else 0
  let r (g : Equiv.Perm V) := if g • x = y then w g * hits U A g else 0
  let s (g : Equiv.Perm V) := if g • x = y then w g * hits U A g ^ 2 else 0
  have hp : 0 < p := by
    have hd : 0 < (Fintype.card V).descFactorial l := by
      apply Nat.pos_of_ne_zero
      intro he
      have := Nat.descFactorial_eq_zero_iff_lt.mp he
      omega
    exact one_div_pos.mpr (by exact_mod_cast hd)
  obtain ⟨ht₁, ht₂⟩ := hw l (by omega) x y
  rw [← mul_one_div] at ht₁ ht₂
  change (1 - δ) * p ≤ _ at ht₁
  change _ ≤ (1 + δ) * p at ht₂
  have hδ' : 0 < 1 + δ := by
    have he := le_of_mul_le_mul_right (ht₁.trans ht₂) hp
    linarith
  obtain ⟨h₁, _, h₂⟩ := residual_moment_bounds x y U A hw hδ'.le hr hU hA
  change (1 - δ) * p * lam ≤ ∑ g, r g at h₁
  change (∑ g, s g) ≤ (1 + δ) * p * (lam + lam^2) at h₂
  have hE : 0 ≤ E := Finset.sum_nonneg fun g _ => ite_nonneg (hw₀ g) le_rfl
  have hcs : (∑ g, r g)^2 ≤ E * ∑ g, s g := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (f := f) (g := s)
    · exact fun g _ => ite_nonneg (hw₀ g) le_rfl
    · exact fun g _ => ite_nonneg (mul_nonneg (hw₀ g) (sq_nonneg _)) le_rfl
    · intro g _
      by_cases ht : g • x = y
      · by_cases hh : ∃ u ∈ U, g u ∈ A
        · simp only [r, f, s, ht, hh, and_self, if_true]
          rw [mul_pow]
          exact le_of_eq (by ring)
        · have hz : hits U A g = 0 := by
            have he : U.filter (fun u => g u ∈ A) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro u hu
              exact hh ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
            simp [hits, he]
          simp [r, f, s, ht, hh, hz]
      · simp [r, f, s, ht]
  have hLam : 0 ≤ lam := by dsimp [lam]; positivity
  change p * ((1 - δ)^2 / (1 + δ)) * (lam / (1 + lam)) ≤ E
  rcases hLam.eq_or_lt' with hzero | hpos
  · simpa [hzero] using hE
  have hbound : ((1 - δ) * p * lam)^2 ≤ E * ((1 + δ) * p * (lam + lam^2)) :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ (1 - δ) * p * lam) h₁ 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left h₂ hE))
  apply le_of_mul_le_mul_right _ (show 0 < (1 + δ) * p * (lam + lam^2) by positivity)
  have hLam' : 0 < 1 + lam := by linarith
  calc
    _ = ((1 - δ) * p * lam)^2 := by field_simp
    _ ≤ _ := hbound

/-- Specialization of the moment bounds to the literally uniform permutation law. -/
theorem uniform_residual_moments
    (hr : 2 ≤ Fintype.card V - l)
    (hU : ∀ u ∈ U, u ∉ Set.range x.embedding)
    (hA : ∀ a ∈ A, a ∉ Set.range y.embedding) :
    let p := transcriptMass V l
    let lam := (U.card : ℚ) * A.card / ((Fintype.card V - l : ℕ) : ℚ)
    (∑ g, if g • x = y then uniformWeight V g * hits U A g else 0) = p * lam ∧
    (∑ g, if g • x = y then uniformWeight V g * hits U A g ^ 2 else 0) ≤
      p * (lam + lam ^ 2) := by
  have hu : RelativeUpTo (l + 2) 0 (uniformWeight V) := by
    intro k _ a b
    rw [uniform_transcriptMass a b]
    simp [transcriptMass]
  obtain ⟨h₁, h₁', h₂⟩ := residual_moment_bounds x y U A hu (by norm_num) hr hU hA
  simp only [sub_zero, add_zero, one_mul] at h₁ h₁' h₂
  exact ⟨le_antisymm h₁' h₁, h₂⟩

/-- The mass of the transcript and no residual hit. -/
noncomputable def missMass (w : Equiv.Perm V → ℚ) : ℚ :=
  ∑ g, if g • x = y ∧ ¬ (∃ u ∈ U, g u ∈ A) then w g else 0

theorem residual_miss {w : Equiv.Perm V → ℚ} {δ : ℚ}
    (hw : RelativeUpTo (l + 2) δ w) (hw₀ : ∀ g, 0 ≤ w g) (hδ : δ < 1)
    (hr : 2 ≤ Fintype.card V - l)
    (hU : ∀ u ∈ U, u ∉ Set.range x.embedding)
    (hA : ∀ a ∈ A, a ∉ Set.range y.embedding) :
    let p := transcriptMass V l
    let lam := (U.card : ℚ) * A.card / ((Fintype.card V - l : ℕ) : ℚ)
    missMass x y U A w ≤ p * ((1 + δ) - ((1 - δ)^2 / (1 + δ)) * (lam / (1 + lam))) := by
  have hpart : hitMass x y U A w + missMass x y U A w = tupleMass w x y := by
    rw [hitMass, missMass, tupleMass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases ht : g • x = y <;> by_cases hh : ∃ u ∈ U, g u ∈ A <;> simp [ht, hh]
  have ht := (hw l (by omega) x y).2
  rw [← mul_one_div] at ht
  change tupleMass w x y ≤ (1 + δ) * transcriptMass V l at ht
  have hh := residual_intersection x y U A hw hw₀ hδ hr hU hA
  dsimp only at hh ⊢
  rw [mul_sub, ← mul_assoc]
  linarith only [hpart, ht, hh]

end HelfgottResidualIntersection
