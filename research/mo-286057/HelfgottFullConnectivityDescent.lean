import HelfgottAlternatingGiant

/-! Grow a fixed component by overlaying a permuted graph. The walk alternates
between source and target coordinates. Only the target side has a good set. -/

namespace HelfgottFullConnectivityDescent

open scoped Classical BigOperators
open HelfgottAlternatingWalk HelfgottExplorationTree HelfgottAlternatingGiant
open MatchingApproximateCopies (tupleMass)

variable {V : Type*} [Fintype V]

private noncomputable def eventFilter {A : Type*} (s : Finset A) (E : A → Prop) : Finset A :=
  @Finset.filter A E (fun a => Classical.propDecidable (E a)) s

private theorem chance_mono {L R : Finset V} (e : L ≃ R)
    {A B : Equiv.Perm V → Prop} (h : ∀ p, A p → B p) :
    chance e A ≤ chance e B := by
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_le]
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h p (Finset.mem_filter.mp hp).2⟩

private theorem chance_or {L R : Finset V} (e : L ≃ R)
    (A B : Equiv.Perm V → Prop) :
    chance e (fun p => A p ∨ B p) ≤ chance e A + chance e B := by
  unfold chance
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  calc
    _ = ((completions e).filter A ∪ (completions e).filter B).card := by
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    _ ≤ _ := Finset.card_union_le _ _

private theorem chance_not {L R : Finset V} (e : L ≃ R) (A : Equiv.Perm V → Prop) :
    chance e (fun p => ¬ A p) = 1 - chance e A := by
  have hn : (0 : ℚ) < (completions e).card := by
    exact_mod_cast (completions_nonempty e).card_pos
  have h : (eventFilter (completions e) A).card +
      (eventFilter (completions e) (fun p => ¬ A p)).card = (completions e).card := by
    exact @Finset.card_filter_add_card_filter_not _ (completions e) A
      (fun p => Classical.propDecidable (A p)) (fun p => Classical.propDecidable (¬ A p))
  have h' := congrArg (fun n : ℕ => (n : ℚ) / (completions e).card) h
  push_cast at h'
  rw [add_div, div_self hn.ne'] at h'
  change ((eventFilter (completions e) (fun p => ¬ A p)).card : ℚ) / _ =
    1 - ((eventFilter (completions e) A).card : ℚ) / _
  change ((eventFilter (completions e) A).card : ℚ) / _ +
    ((eventFilter (completions e) (fun p => ¬ A p)).card : ℚ) / _ = 1 at h'
  linarith only [h']

private def budget (D k j : ℕ) : ℚ :=
  ((k : ℚ) * j + (k : ℚ) * (k - 1) / 2) / D

private theorem budget_nonneg (D k j : ℕ) : 0 ≤ budget D k j := by
  unfold budget
  cases k with
  | zero => simp
  | succ k =>
    push_cast
    have hh : (0 : ℚ) ≤ (↑k + 1 - 1) := by simp
    positivity

private theorem budget_step (D k j : ℕ) :
    (j : ℚ) / D + budget D k (j + 1) = budget D (k + 1) j := by
  unfold budget
  rw [← add_div]
  push_cast
  congr 1
  ring

omit [Fintype V] in
private theorem disjoint_insert {G L : Finset V} {x : V}
    (hx : x ∉ G) (h : Disjoint G L) : Disjoint G (insert x L) := by
  rw [Finset.disjoint_left] at *
  intro y hy hy'
  rcases Finset.mem_insert.mp hy' with rfl | hy'
  · exact hx hy
  · exact h hy hy'

private def rates : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | k + 1, a, b => b * rates k b a

private theorem rates_nonneg (k : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ rates k a b := by
  induction k generalizing a b with
  | zero => simp [rates]
  | succ k ih => exact mul_nonneg hb (ih hb ha)

private theorem uniform_miss_aux (m : ℕ) (hm : m < Fintype.card V)
    (k : ℕ) {L R G H : Finset V} (e : L ≃ R) (s t : Equiv.Perm V)
    (sFixed : ∀ y, s y ≠ y) (tFixed : ∀ y, t y ≠ y)
    (sGood : ∀ y, s y ∈ G ↔ y ∈ G) (tGood : ∀ y, t y ∈ H ↔ y ∈ H)
    (gL : Disjoint G L) (gR : Disjoint H R)
    (x : V) (hx : x ∉ L) (hxG : x ∉ G) (room : R.card + k ≤ m) :
    chance e (fun p => ¬ Hits G H s t k L R x p) ≤
      rates k (1 - (G.card : ℚ) / Fintype.card V) (1 - (H.card : ℚ) / Fintype.card V)
        + budget (Fintype.card V - m) k R.card := by
  have nonneg (A : Finset V) : 0 ≤ 1 - (A.card : ℚ) / Fintype.card V := by
    apply sub_nonneg.mpr
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ A) (by positivity)
  induction k generalizing L R G H s t x with
  | zero =>
    rw [chance_not]
    simp [Hits, hxG, chance, rates, budget]
  | succ k ih =>
    let D := Fintype.card V - m
    let a := 1 - (G.card : ℚ) / Fintype.card V
    let b := 1 - (H.card : ℚ) / Fintype.card V
    let E (p : Equiv.Perm V) := ¬ Hits H G t s k
      (insert (p x) R) (insert x L) (t (p x)) p.symm
    let A (y : V) := y ∉ H ∧ t y ∉ R
    let c := rates k b a + budget D k (R.card + 1)
    have hc : 0 ≤ c := add_nonneg (rates_nonneg k (nonneg H) (nonneg G)) (budget_nonneg ..)
    have hL : L.card = R.card := by simpa using Fintype.card_congr e
    have havg : chance e (fun p => A (p x) ∧ E p) ≤ c * chance e (fun p => A (p x)) := by
      apply chance_by_answer e x A E
      intro p hp ha
      obtain ⟨hy, ht⟩ := ha
      obtain ⟨hLc, _, _, _, hfresh⟩ :=
        continuation_invariants hp hx (G := ∅) (by simp) (by simp) t (tFixed _) ht
      let F (q : Equiv.Perm V) := ¬ Hits H G t s k
        (insert (p x) R) (insert x L) (t (p x)) q
      have heq : chance (reveal hp x) E = chance (reveal hp x) (fun q => F q.symm) := by
        unfold chance
        apply congrArg (fun S : Finset (Equiv.Perm V) => (S.card : ℚ) / _)
        ext q
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro hq
        dsimp [E, F]
        rw [((mem_reveal hp x q).mp hq).2]
      rw [heq, chance_reverse]
      have hlocal := ih (reveal hp x).symm t s tFixed sFixed tGood sGood
        (disjoint_insert hy gR) (disjoint_insert hxG gL)
        (t (p x)) hfresh (fun hh => hy ((tGood _).mp hh)) (by rw [hLc, hL]; omega)
      simpa [F, c, D, a, b, hLc, hL] using hlocal
    have hbad : chance e (fun p => p x ∉ H) ≤ b := by
      rw [chance_not, chance_image e hx, Finset.sdiff_eq_self_iff_disjoint.mpr gR]
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_left (by positivity)
      · exact_mod_cast Nat.sub_pos_of_lt (show R.card < Fintype.card V by omega)
      · exact_mod_cast Nat.sub_le (Fintype.card V) R.card
    have hsplit : chance e (fun p => ¬ Hits G H s t (k + 1) L R x p) ≤
        chance e (fun p => t (p x) ∈ R) + chance e (fun p => A (p x) ∧ E p) := by
      refine (chance_mono e (B := fun p => t (p x) ∈ R ∨ (A (p x) ∧ E p)) ?_).trans
        (chance_or e _ _)
      intro p hp
      by_cases ht : t (p x) ∈ R
      · exact Or.inl ht
      · right
        simpa [Hits, hxG, hx, ht, tFixed, A, E] using hp
    have hcrash : chance e (fun p => t (p x) ∈ R) ≤ (R.card : ℚ) / D := by
      have hh := (image_step e hx (∅ : Finset V) t rfl (by omega) (by simp)).2
      refine hh.trans (div_le_div_of_nonneg_left (by positivity) ?_ ?_)
      · exact_mod_cast Nat.sub_pos_of_lt hm
      · exact_mod_cast Nat.sub_le_sub_left (show R.card ≤ m by omega) (Fintype.card V)
    have hA : chance e (fun p => A (p x)) ≤ b :=
      (chance_mono e (fun _ hp => hp.1)).trans hbad
    have hb : b ≤ 1 := sub_le_self _ (by positivity)
    calc
      _ ≤ (R.card : ℚ) / D + c * b :=
        hsplit.trans (add_le_add hcrash (havg.trans (mul_le_mul_of_nonneg_left hA hc)))
      _ ≤ rates (k + 1) a b + ((R.card : ℚ) / D + budget D k (R.card + 1)) := by
        have hcost := mul_le_mul_of_nonneg_left hb (budget_nonneg D k (R.card + 1))
        rw [mul_one] at hcost
        dsimp only [c, rates]
        rw [add_mul, mul_comm (rates k b a) b]
        linarith only [hcost]
      _ = _ := by rw [budget_step]


noncomputable def mass {K : Type*} [AddCommMonoid K]
    (w : Equiv.Perm V → K) (A : Finset (Equiv.Perm V)) : K :=
  ∑ p ∈ A, w p

private theorem mem_reverse {L R : Finset V} (e : L ≃ R) (p : Equiv.Perm V) :
    p.symm ∈ completions e.symm ↔ p ∈ completions e := by
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a
    exact ((p.symm_apply_eq).mp ((h (e a)).trans (congrArg Subtype.val
      (e.symm_apply_apply a)))).symm
  · intro h b
    exact (p.symm_apply_eq).mpr ((h (e.symm b)).trans (congrArg Subtype.val
      (e.apply_symm_apply b))).symm

private theorem mass_reverse {K : Type*} [AddCommMonoid K]
    (w : Equiv.Perm V → K) {L R : Finset V} (e : L ≃ R) (A : Equiv.Perm V → Prop) :
    mass w (eventFilter (completions e) (fun p => A p.symm)) =
      mass (fun p => w p.symm) (eventFilter (completions e.symm) A) := by
  unfold mass
  apply Finset.sum_bij (fun p _ => p.symm)
  · intro p hp
    obtain ⟨hpe, hpa⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(mem_reverse e p).mpr hpe, hpa⟩
  · intro p _ q _ h
    simpa using congrArg Equiv.symm h
  · intro q hq
    obtain ⟨hqe, hqa⟩ := Finset.mem_filter.mp hq
    refine ⟨q.symm, Finset.mem_filter.mpr ⟨(mem_reverse e q.symm).mp (by simpa using hqe), ?_⟩,
      by simp⟩
    simpa using hqa
  · simp

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def CylinderUpper (m : ℕ) (w u : Equiv.Perm V → K) (C : K) : Prop :=
  ∀ {L R : Finset V} (e : L ≃ R), L.card ≤ m →
    mass w (completions e) ≤ C * mass u (completions e)

omit [IsStrictOrderedRing K] in
private theorem cylinder_reverse {m : ℕ} {w u : Equiv.Perm V → K} {C : K}
    (h : CylinderUpper m w u C) :
    CylinderUpper m (fun p => w p.symm) (fun p => u p.symm) C := by
  intro L R e he
  have hLR : L.card = R.card := by simpa using Fintype.card_congr e
  have hw := mass_reverse w e.symm (fun _ => True)
  have hu := mass_reverse u e.symm (fun _ => True)
  simp only [eventFilter, Finset.filter_true, Equiv.symm_symm] at hw hu
  rw [← hw, ← hu]
  exact h e.symm (hLR ▸ he)

private theorem miss_transfer (m k : ℕ) {L R : Finset V} (e : L ≃ R)
    (G H : Finset V) (s t : Equiv.Perm V) (x : V)
    {w u : Equiv.Perm V → K} {C : K} (h : CylinderUpper m w u C)
    (room : L.card + k ≤ m) :
    mass w (eventFilter (completions e) (fun p => ¬ Hits G H s t k L R x p)) ≤
      C * mass u (eventFilter (completions e) (fun p => ¬ Hits G H s t k L R x p)) := by
  induction k generalizing L R G H s t x w u with
  | zero =>
    by_cases hg : x ∈ G
    · simp [eventFilter, Hits, hg, mass]
    · simpa [eventFilter, Hits, hg] using h e (by omega)
  | succ k ih =>
    by_cases hg : x ∈ G
    · simp [eventFilter, Hits, hg, mass]
    by_cases hx : x ∈ L
    · simpa [eventFilter, Hits, hg, hx] using h e (by omega)
    let miss (p : Equiv.Perm V) := ¬ Hits G H s t (k + 1) L R x p
    let M := eventFilter (completions e) miss
    change mass w M ≤ C * mass u M
    let f (p : Equiv.Perm V) := p x
    have split (v : Equiv.Perm V → K) :
        mass v M = ∑ y ∈ M.image f, mass v (M.filter (fun p => f p = y)) := by
      unfold mass
      exact (Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem f hp) v).symm
    rw [split w, split u, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨p, hpM, heq⟩ := Finset.mem_image.mp hy
    simp only [M, eventFilter, Finset.mem_filter] at hpM
    obtain ⟨hp, hmiss⟩ := hpM
    have hyH : p x ∉ H := by
      intro hpH
      exact hmiss (Or.inr ⟨hx, Or.inl hpH⟩)
    let e' := reveal hp x
    have hcard : (insert x L).card ≤ m := by
      rw [Finset.card_insert_of_notMem hx]
      omega
    have hLR : (insert (p x) R).card = (insert x L).card := by
      simpa only [Fintype.card_coe] using (Fintype.card_congr e').symm
    let E (q : Equiv.Perm V) := ¬ Hits H G t s k
      (insert (p x) R) (insert x L) (t (p x)) q
    have hfiber :
        M.filter (fun q => f q = y) =
          (completions e').filter (fun q => t (p x) ∈ insert (p x) R ∨ E q.symm) := by
      ext q
      simp only [M, eventFilter, Finset.mem_filter, e', mem_reveal]
      have hqeq : f q = y ↔ q x = p x := by simp [f, ← heq]
      rw [hqeq]
      constructor
      · rintro ⟨⟨hq, hmq⟩, hr⟩
        refine ⟨⟨hq, hr⟩, ?_⟩
        simp [miss, Hits, hg, hx, hr, hyH, E] at hmq ⊢
        tauto
      · rintro ⟨⟨hq, hr⟩, hmq⟩
        refine ⟨⟨hq, ?_⟩, hr⟩
        simp [miss, Hits, hg, hx, hr, hyH, E] at hmq ⊢
        tauto
    rw [hfiber]
    by_cases hcollision : t (p x) ∈ insert (p x) R
    · simpa [hcollision] using h e' hcard
    · simp only [hcollision, false_or]
      have hfilter : ((completions e').filter (fun q => E q.symm)) =
          eventFilter (completions e') (fun q => E q.symm) := by
        ext q
        simp only [eventFilter, Finset.mem_filter]
      rw [hfilter]
      rw [mass_reverse w e' E, mass_reverse u e' E]
      apply ih e'.symm H G t s (t (p x)) (cylinder_reverse h)
      rw [hLR, Finset.card_insert_of_notMem hx]
      omega

/-- Upper tuple law at a single specified width. -/
def TupleUpper (m : ℕ) (C : K) (w : Equiv.Perm V → K) : Prop :=
  ∀ x y : MatchingConfigurationLaw.Marked V m,
    tupleMass w x y ≤ C / (Fintype.card V).descFactorial m

private theorem cylinder_at {C : K} {w : Equiv.Perm V → K} {L R : Finset V}
    (e : L ≃ R) (h : TupleUpper L.card C w) :
    mass w (completions e) ≤ C * mass (MatchingApproximateCopies.uniform V K) (completions e) := by
  let T : Transcript V := ⟨L, R, e⟩
  have hm (v : Equiv.Perm V → K) : mass v (completions e) = tupleMass v T.source T.target := by
    unfold mass tupleMass
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using T.mem_cylinder p
  rw [hm, hm]
  have hu : tupleMass (MatchingApproximateCopies.uniform V K) T.source T.target =
      (1 : K) / (Fintype.card V).descFactorial L.card := by
    have hq := HelfgottResidualIntersection.uniform_transcriptMass T.source T.target
    unfold HelfgottResidualIntersection.transcriptMass at hq
    have hc := congrArg (Rat.castHom K) hq
    change ((tupleMass (MatchingExactEmbeddings.uniformWeight V) T.source T.target : ℚ) : K) =
      ((1 / ((Fintype.card V).descFactorial L.card : ℚ) : ℚ) : K) at hc
    simp only [tupleMass, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hc
    rw [tupleMass, ← hc]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p • T.source = T.target <;> simp [MatchingApproximateCopies.uniform, hp]
  rw [hu, mul_one_div]
  exact h T.source T.target

/-- Refine a short cylinder by revealing a fixed, larger domain.
The observed restrictions index disjoint full-width cylinders. -/
private theorem cylinder_upper {m : ℕ} {C : K} {w : Equiv.Perm V → K}
    (hm : m ≤ Fintype.card V) (h : TupleUpper m C w) :
    CylinderUpper m w (MatchingApproximateCopies.uniform V K) C := by
  intro L R e he
  obtain ⟨D, hLD, _, hD⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ L) he (by simpa using hm)
  let f (p : Equiv.Perm V) : D → V := fun x => p x
  let P := completions e
  let u := MatchingApproximateCopies.uniform V K
  have split (v : Equiv.Perm V → K) :
      mass v P = ∑ a ∈ P.image f, mass v (P.filter (fun p => f p = a)) := by
    unfold mass
    exact (Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem f hp) v).symm
  change mass w P ≤ C * mass u P
  rw [split w, split u, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  let e' : D ≃ D.map p.toEmbedding := p.subtypeEquiv (by simp)
  have hfiber : P.filter (fun q => f q = f p) = completions e' := by
    ext q
    simp only [P, completions, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((∀ z : L, q z = e z) ∧ f q = f p) ↔ ∀ z : D, q z = p z
    constructor
    · intro h z
      exact congrFun h.2 z
    · intro h
      exact ⟨fun z => (h ⟨z, hLD z.property⟩).trans ((Finset.mem_filter.mp hp).2 z), funext h⟩
  rw [hfiber]
  exact cylinder_at e' (hD.symm ▸ h)

private noncomputable def emptyTranscript (V : Type*) : (∅ : Finset V) ≃ (∅ : Finset V) :=
  Equiv.refl _

private theorem empty_completions : completions (emptyTranscript V) = Finset.univ := by
  ext p
  simp [completions]

private theorem mass_uniform_chance (A : Equiv.Perm V → Prop) :
    mass (MatchingApproximateCopies.uniform V K) (eventFilter Finset.univ A) =
      (chance (emptyTranscript V) A : K) := by
  simp [mass, eventFilter, MatchingApproximateCopies.uniform, MatchingExactEmbeddings.uniformWeight,
    chance, empty_completions, div_eq_mul_inv]

private theorem rates_even (k : ℕ) (q : ℚ) : rates (2 * k) q 1 = q ^ k := by
  induction k with
  | zero => simp [rates]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, rates, rates, ih]
    simp [pow_succ, mul_comm]

/-- A successful walk gives reachability in the actual overlay. -/
theorem hits_component (red blue : SimpleGraph V)
    (s t : Equiv.Perm V) (hs : ∀ y, red.Reachable y (s y))
    (ht : ∀ y, blue.Reachable y (t y)) (r x : V) (p : Equiv.Perm V) (k : ℕ)
    (h : Hits (component red r) ∅ s t k ∅ ∅ x p.symm) :
    (overlay red blue p).Reachable r x := by
  have hp : p.symm ∈ completions (emptyTranscript V) := by simp [empty_completions]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    ((trace_success (component red r) ∅ s t k (emptyTranscript V) x p.symm hp).mpr h)
  have hreach := trace_reaches (component red r) ∅ s t k (emptyTranscript V) x p.symm hp a ha
    (overlay red blue p).Reachable (fun _ => SimpleGraph.Reachable.rfl)
    (fun {_ _ _} h₁ h₂ => h₁.trans h₂) id p (by simp)
    (fun y => (hs y).mono le_sup_left)
    (fun y => ((ht y).map (SimpleGraph.Embedding.map p.toEmbedding blue).toHom).mono le_sup_right)
  cases he : a.target with
  | inl y =>
    rw [he] at hreach
    exact ((Finset.mem_filter.mp hreach.1).2.mono le_sup_left).trans hreach.2.symm
  | inr y =>
    rw [he] at hreach
    simp at hreach

private theorem uniform_miss (red : SimpleGraph V) (s t : Equiv.Perm V)
    (sf : ∀ y, s y ≠ y) (tf : ∀ y, t y ≠ y) (hs : ∀ y, red.Reachable y (s y))
    (r x : V) (k : ℕ) (hk : 2 * k < Fintype.card V) :
    chance (emptyTranscript V)
        (fun p => ¬ Hits (component red r) ∅ s t (2 * k) ∅ ∅ x p) ≤
      (1 - ((component red r).card : ℚ) / Fintype.card V) ^ k +
        ((2 * k : ℕ) : ℚ) * (((2 * k : ℕ) : ℚ) - 1) /
          (2 * ((Fintype.card V - 2 * k : ℕ) : ℚ)) := by
  let S := component red r
  have hq : 0 ≤ 1 - (S.card : ℚ) / Fintype.card V :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ S) (by positivity))
  have hbudget : budget (Fintype.card V - 2 * k) (2 * k) 0 =
        ((2 * k : ℕ) : ℚ) * (((2 * k : ℕ) : ℚ) - 1) /
          (2 * ((Fintype.card V - 2 * k : ℕ) : ℚ)) := by
    simp only [budget, Nat.cast_zero, mul_zero, zero_add]
    rw [div_div]
  change chance (emptyTranscript V) (fun p => ¬ Hits S ∅ s t (2 * k) ∅ ∅ x p) ≤ _
  rw [← hbudget]
  by_cases hx : x ∈ S
  · have he : (fun p => ¬ Hits S ∅ s t (2 * k) ∅ ∅ x p) = fun _ => False := by
      funext p
      exact propext (iff_false_intro (fun hn => hn (hits_of_good_start S ∅ s t (2 * k) ∅ ∅ x p hx)))
    rw [he]
    simp only [chance, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
    exact add_nonneg (pow_nonneg hq _) (budget_nonneg ..)
  · have hpres : ∀ y, s y ∈ S ↔ y ∈ S := by
      intro y
      simp only [S, component, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hy => hy.trans (hs y).symm, fun hy => hy.trans (hs y)⟩
    have h := uniform_miss_aux (2 * k) hk (2 * k) (G := S) (H := ∅)
      (emptyTranscript V) s t sf tf hpres
      (by simp) (by simp) (by simp) x (by simp) hx (by simp)
    simpa only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, rates_even] using h

/-- The pointwise probability bound for a vertex to remain outside the enlarged
component. The two graphs may be arbitrary graphs without isolated vertices. -/
theorem outside_vertex_le (red blue : SimpleGraph V)
    (redNonisolated : ∀ x, ∃ y, red.Adj x y)
    (blueNonisolated : ∀ x, ∃ y, blue.Adj x y) (r x : V)
    (k : ℕ) (hk : 2 * k < Fintype.card V)
    (w : Equiv.Perm V → K) (C : K) (hw : ∀ p, 0 ≤ w p) (hC : 0 ≤ C)
    (hLaw : TupleUpper (2 * k) C w) :
    mass w (Finset.univ.filter (fun p => ¬ (overlay red blue p).Reachable r x)) ≤
      C * ((1 - ((component red r).card : K) / Fintype.card V) ^ k +
        ((2 * k : ℕ) : K) * (((2 * k : ℕ) : K) - 1) /
          (2 * ((Fintype.card V - 2 * k : ℕ) : K))) := by
  obtain ⟨s, sf, hs⟩ := exists_component_successor red redNonisolated
  obtain ⟨t, tf, ht⟩ := exists_component_successor blue blueNonisolated
  let E (p : Equiv.Perm V) := ¬ Hits (component red r) ∅ s t (2 * k) ∅ ∅ x p
  have hsub : Finset.univ.filter (fun p => ¬ (overlay red blue p).Reachable r x) ⊆
      eventFilter Finset.univ (fun p => E p.symm) := by
    intro p hp
    simp only [eventFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact fun h => hp (hits_component red blue s t hs ht r x p _ h)
  have hle : mass w _ ≤ mass w _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => hw p)
  refine hle.trans ?_
  have hrev := mass_reverse w (emptyTranscript V) E
  have he : (emptyTranscript V).symm = emptyTranscript V := rfl
  have hrev' :
      mass w (eventFilter Finset.univ (fun p => E p.symm)) =
        mass (fun p => w p.symm) (eventFilter (completions (emptyTranscript V)) E) := by
    calc
      _ = mass w (eventFilter (completions (emptyTranscript V)) (fun p => E p.symm)) := by
        rw [empty_completions]
      _ = _ := by simpa only [he] using hrev
  rw [hrev']
  have htrans := miss_transfer (2 * k) (2 * k) (emptyTranscript V)
    (component red r) ∅ s t x (cylinder_reverse (cylinder_upper hk.le hLaw)) (by simp)
  refine htrans.trans (mul_le_mul_of_nonneg_left ?_ hC)
  change mass (MatchingApproximateCopies.uniform V K) (eventFilter (completions (emptyTranscript V)) E)
    ≤ _
  rw [empty_completions, mass_uniform_chance]
  have hq := uniform_miss red s t sf tf hs r x k hk
  have hc := (Rat.cast_le (K := K)).mpr hq
  simpa only [E, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using hc

/-- Expected number of vertices outside the enlarged component.
Only vertices outside the original component contribute to the estimate. -/
theorem expected_outside_le (red blue : SimpleGraph V)
    (redNonisolated : ∀ x, ∃ y, red.Adj x y)
    (blueNonisolated : ∀ x, ∃ y, blue.Adj x y) (r : V)
    (k : ℕ) (hk : 2 * k < Fintype.card V)
    (w : Equiv.Perm V → K) (C : K) (hw : ∀ p, 0 ≤ w p) (hC : 0 ≤ C)
    (hLaw : TupleUpper (2 * k) C w) :
    (∑ p, w p * (Fintype.card V - (component (overlay red blue p) r).card : ℕ)) ≤
      ((Fintype.card V - (component red r).card : ℕ) : K) *
        (C * ((1 - ((component red r).card : K) / Fintype.card V) ^ k +
          ((2 * k : ℕ) : K) * (((2 * k : ℕ) : K) - 1) /
            (2 * ((Fintype.card V - 2 * k : ℕ) : K)))) := by
  let U := (component red r)ᶜ
  have hsplit (p : Equiv.Perm V) :
      (Finset.filter (fun x => ¬ (overlay red blue p).Reachable r x) U).card =
        Fintype.card V - (component (overlay red blue p) r).card := by
    rw [← Finset.card_compl]
    congr 1
    ext x
    simp only [U, component, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hx => h (hx.mono le_sup_left), h⟩⟩
  calc
    _ = ∑ p, ∑ x ∈ U, if ¬ (overlay red blue p).Reachable r x then w p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsplit, mul_comm]
    _ = ∑ x ∈ U, mass w (Finset.univ.filter (fun p => ¬ (overlay red blue p).Reachable r x)) := by
      rw [Finset.sum_comm]
      simp only [mass, Finset.sum_filter]
    _ ≤ _ := by
      rw [← Finset.card_compl (component red r), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ =>
        outside_vertex_le red blue redNonisolated blueNonisolated r x k hk w C hw hC hLaw

/-- Fifty alternating rounds with a 100-tuple upper law. -/
theorem expected_outside_fifty (red blue : SimpleGraph V)
    (redNonisolated : ∀ x, ∃ y, red.Adj x y)
    (blueNonisolated : ∀ x, ∃ y, blue.Adj x y) (r : V)
    (hN : 100 < Fintype.card V)
    (w : Equiv.Perm V → K) (C : K) (hw : ∀ p, 0 ≤ w p) (hC : 0 ≤ C)
    (hLaw : TupleUpper 100 C w) :
    (∑ p, w p * (Fintype.card V - (component (overlay red blue p) r).card : ℕ)) ≤
      ((Fintype.card V - (component red r).card : ℕ) : K) *
        (C * ((1 - ((component red r).card : K) / Fintype.card V) ^ 50 +
          4950 / ((Fintype.card V - 100 : ℕ) : K))) := by
  have h := expected_outside_le red blue redNonisolated blueNonisolated r 50 hN w C hw hC hLaw
  norm_num at h
  simpa only [← div_div, show (9900 : K) / 2 = 4950 by norm_num] using h

#print axioms expected_outside_fifty

end Ordered

end HelfgottFullConnectivityDescent
