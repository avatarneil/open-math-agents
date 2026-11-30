import HelfgottAlternatingWalk

/-! Recursive discovery under the uniform law on actual bijections. -/

namespace HelfgottExplorationTree

open scoped Classical BigOperators
open HelfgottAlternatingWalk

variable {V : Type*} [Fintype V]

/-- The current orientation has query side `L` and answer side `R`. After
a bad answer, cross to its successor and invert the orientation. -/
def Hits (G H : Finset V) (s t : Equiv.Perm V) :
    ℕ → Finset V → Finset V → V → Equiv.Perm V → Prop
  | 0, _, _, x, _ => x ∈ G
  | k + 1, L, R, x, p =>
      x ∈ G ∨ (x ∉ L ∧
        (p x ∈ H ∨ (t (p x) ∉ insert (p x) R ∧
          Hits H G t s k (insert (p x) R) (insert x L) (t (p x)) p.symm)))

private noncomputable def eventFilter {P : Type*} (s : Finset P) (E : P → Prop) : Finset P :=
  @Finset.filter P E (fun p => Classical.propDecidable (E p)) s

private theorem chance_nonneg {L R : Finset V} (e : L ≃ R) (A : Equiv.Perm V → Prop) :
    0 ≤ chance e A := by unfold chance; positivity

private theorem chance_mono {L R : Finset V} (e : L ≃ R)
    {A D : Equiv.Perm V → Prop} (h : ∀ p, A p → D p) :
    chance e A ≤ chance e D := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_le]
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h p (Finset.mem_filter.mp hp).2⟩

private theorem chance_compl {L R : Finset V} (e : L ≃ R) (A : Equiv.Perm V → Prop) :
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
  linarith only [h']

private theorem chance_or_le {L R : Finset V} (e : L ≃ R) (A D : Equiv.Perm V → Prop) :
    chance e (fun p => A p ∨ D p) ≤ chance e A + chance e D := by
  unfold chance
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  have hu : eventFilter (completions e) (fun p => A p ∨ D p) =
      eventFilter (completions e) A ∪ eventFilter (completions e) D := by
    ext p
    simp [eventFilter]
    tauto
  change (eventFilter (completions e) (fun p => A p ∨ D p)).card ≤
    (eventFilter (completions e) A).card + (eventFilter (completions e) D).card
  rw [hu]
  exact Finset.card_union_le _ _

/-- For a fresh query, all unused answer labels have equal-size fibers.
The fiber itself is the cylinder given by `mem_reveal`. -/
theorem answer_fiber_card_eq {L R : Finset V} (e : L ≃ R) {x : V} (hx : x ∉ L)
    {a b : V} (ha : a ∉ R) (hb : b ∉ R) :
    ((completions e).filter fun p => p x = a).card =
      ((completions e).filter fun p => p x = b).card := by
  have uniform (a : V) (ha : a ∉ R) :
      chance e (fun p => p x = a) = 1 / (Fintype.card V - R.card : ℕ) := by
    have heq : ({a} : Finset V) \ R = {a} := by ext y; simp +contextual [ha]
    simpa [heq] using chance_image e hx ({a} : Finset V)
  have h := (uniform a ha).trans (uniform b hb).symm
  unfold chance at h
  have hn : (0 : ℚ) < (completions e).card := by
    exact_mod_cast (completions_nonempty e).card_pos
  have hh := congrArg (fun q : ℚ => q * (completions e).card) h
  simp only [div_mul_cancel₀ _ hn.ne'] at hh
  exact_mod_cast hh

/-- The unused labels index a disjoint partition of the parent cylinder:
each parent completion belongs to exactly one answer fiber. -/
theorem answer_fibers_partition {L R : Finset V} (e : L ≃ R) {x : V} (hx : x ∉ L)
    (p : Equiv.Perm V) :
    p ∈ completions e ↔
      ∃! a, a ∉ R ∧ p ∈ (completions e).filter (fun q => q x = a) := by
  constructor
  · intro hp
    have fresh : p x ∉ R := by
      intro hR
      obtain ⟨l, hl⟩ := e.surjective ⟨p x, hR⟩
      have hp' := (Finset.mem_filter.mp hp).2 l
      have heq : p (l : V) = p x := hp'.trans (congrArg Subtype.val hl)
      exact hx (p.injective heq ▸ l.property)
    refine ⟨p x, ⟨fresh, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩, ?_⟩
    intro a ha
    exact (Finset.mem_filter.mp ha.2).2.symm
  · rintro ⟨a, ha, _⟩
    exact (Finset.mem_filter.mp ha.2).1

/-- Bound the mass of an event by conditioning on the answer. Only fibers
of the specified answer set enter the sum. Every such fiber with a
realization is a transcript obtained by adding that answer. -/
theorem chance_by_answer {L R : Finset V} (e : L ≃ R) (x : V)
    (A : V → Prop) (E : Equiv.Perm V → Prop)
    {c : ℚ}
    (localBound : ∀ p (hp : p ∈ completions e), A (p x) →
      chance (reveal hp x) E ≤ c) :
    chance e (fun p => A (p x) ∧ E p) ≤ c * chance e (fun p => A (p x)) := by
  let live := eventFilter (completions e) (fun p => A (p x))
  let event := eventFilter (completions e) (fun p => A (p x) ∧ E p)
  have hsub : event ⊆ live := by simp [event, live, eventFilter, Finset.subset_iff]; tauto
  have hcount := count_by_history live event hsub (fun p => p x) c (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    change p ∈ @Finset.filter _ _ _ (completions e) at hp
    have hp' : p ∈ completions e := (Finset.mem_filter.mp hp).1
    have hpa : A (p x) := (Finset.mem_filter.mp hp).2
    have hl : live.filter (fun q => q x = p x) = completions (reveal hp' x) := by
      ext q
      simp only [live, eventFilter, Finset.mem_filter, mem_reveal]
      constructor
      · tauto
      · rintro ⟨hq, heq⟩
        exact ⟨⟨hq, heq ▸ hpa⟩, heq⟩
    have he : event.filter (fun q => q x = p x) =
        (completions (reveal hp' x)).filter E := by
      ext q
      simp only [event, eventFilter, Finset.mem_filter, mem_reveal]
      constructor
      · tauto
      · rintro ⟨⟨hq, heq⟩, hEq⟩
        exact ⟨⟨hq, heq ▸ hpa, hEq⟩, heq⟩
    rw [hl, he]
    have hpos : (0 : ℚ) < (completions (reveal hp' x)).card := by
      exact_mod_cast (completions_nonempty (reveal hp' x)).card_pos
    exact (div_le_iff₀ hpos).mp (localBound p hp' hpa))
  change (event.card : ℚ) / _ ≤ c * ((live.card : ℚ) / _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcount (by positivity)

private def missRate (V : Type*) [Fintype V] (B : ℕ) : ℚ :=
  1 - ((B - 1 : ℕ) : ℚ) / Fintype.card V

private theorem missRate_nonneg (B : ℕ) (hB : B ≤ Fintype.card V) :
    0 ≤ missRate V B := by
  unfold missRate
  apply sub_nonneg.mpr
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (Nat.sub_le B 1 |>.trans hB)

private def collisionBudget (D k j : ℕ) : ℚ :=
  ((k : ℚ) * j + (k : ℚ) * (k - 1) / 2) / D

private theorem collisionBudget_nonneg {D k j : ℕ} :
    0 ≤ collisionBudget D k j := by
  unfold collisionBudget
  have hb : (0 : ℚ) ≤ (k : ℚ) * (k - 1) := by
    cases k with
    | zero => simp
    | succ k =>
      push_cast
      have hk : (0 : ℚ) ≤ k := by positivity
      nlinarith
  positivity

private theorem collisionBudget_succ (D k j : ℕ) :
    collisionBudget D k (j + 1) + (j : ℚ) / D = collisionBudget D (k + 1) j := by
  unfold collisionBudget
  rw [← add_div]
  push_cast
  congr 1
  ring

omit [Fintype V] in
private theorem bad_inter_insert {G L : Finset V} {x : V} (hx : x ∉ G) :
    G ∩ insert x L = G ∩ L := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨hy, rfl | hl⟩
    · exact (hx hy).elim
    · exact ⟨hy, hl⟩
  · exact fun ⟨hy, hl⟩ => ⟨hy, Or.inr hl⟩

private theorem miss_bound (B h : ℕ) (hh : h < Fintype.card V)
    (k : ℕ) {L R G H : Finset V} (e : L ≃ R) (s t : Equiv.Perm V)
    (sFixed : ∀ y, s y ≠ y) (tFixed : ∀ y, t y ≠ y)
    (sGood : ∀ y, s y ∈ G ↔ y ∈ G) (tGood : ∀ y, t y ∈ H ↔ y ∈ H)
    (bG : B ≤ G.card) (bH : B ≤ H.card)
    (gL : (G ∩ L).card ≤ 1) (gR : (H ∩ R).card ≤ 1)
    (x : V) (hx : x ∉ L) (hxG : x ∉ G) (room : R.card + k ≤ h + 1) :
    chance e (fun p => ¬ Hits G H s t k L R x p) ≤
      missRate V B ^ k + collisionBudget (Fintype.card V - h) k R.card := by
  have rate_le : missRate V B ≤ 1 := by unfold missRate; exact sub_le_self _ (by positivity)
  have rate_nn := missRate_nonneg B (bH.trans (Finset.card_le_univ H))
  induction k generalizing L R G H s t x with
  | zero =>
    simp only [pow_zero, collisionBudget, Nat.cast_zero, zero_mul, zero_div, add_zero]
    rw [chance_compl]
    linarith only [chance_nonneg e (Hits G H s t 0 L R x)]
  | succ k ih =>
    -- The current node has one pin plus the queries already made.
    let D := Fintype.card V - h
    let E (p : Equiv.Perm V) := ¬ Hits H G t s k
      (insert (p x) R) (insert x L) (t (p x)) p.symm
    let A (y : V) := y ∉ H ∧ t y ∉ R
    let c := missRate V B ^ k + collisionBudget D k (R.card + 1)
    have hc : 0 ≤ c := add_nonneg (pow_nonneg rate_nn _) collisionBudget_nonneg
    have hL : L.card = R.card := by simpa using Fintype.card_congr e
    have havg : chance e (fun p => A (p x) ∧ E p) ≤
        c * chance e (fun p => A (p x)) := by
      apply chance_by_answer e x A E
      intro p hp ha
      obtain ⟨hy, ht⟩ := ha
      obtain ⟨hLc, _, _, _, hfresh⟩ :=
        continuation_invariants hp hx (G := ∅) (by simp) (by simp) t (tFixed _) ht
      have hkeep := bad_inter_insert (L := R) hy
      have hkeepG := bad_inter_insert (L := L) hxG
      have hlocal := ih (reveal hp x).symm t s
        tFixed sFixed tGood sGood bH bG (by rwa [hkeep]) (by rwa [hkeepG])
        (t (p x)) hfresh (fun hgood => hy ((tGood _).mp hgood)) (by rw [hLc, hL]; omega)
      -- The answer is constant throughout this cylinder.
      let F (q : Equiv.Perm V) := ¬ Hits H G t s k
        (insert (p x) R) (insert x L) (t (p x)) q
      have hEq : chance (reveal hp x) E = chance (reveal hp x) (fun q => F q.symm) := by
        have heq : eventFilter (completions (reveal hp x)) E =
            eventFilter (completions (reveal hp x)) (fun q => F q.symm) := by
          ext q
          simp only [eventFilter, Finset.mem_filter]
          exact and_congr_right fun hq => by
            dsimp [E, F]
            rw [((mem_reveal hp x q).mp hq).2]
        unfold chance
        exact congrArg (fun S : Finset (Equiv.Perm V) =>
          (S.card : ℚ) / (completions (reveal hp x)).card) heq
      rw [hEq, chance_reverse (reveal hp x) F]
      simpa [c, D, hLc, hL] using hlocal
    have hs := image_step e hx H t rfl (show R.card < Fintype.card V by omega) gR
    have hbad : chance e (fun p => p x ∉ H) ≤ missRate V B := by
      rw [chance_compl]
      have hb : ((B - 1 : ℕ) : ℚ) / Fintype.card V ≤
          ((H.card - 1 : ℕ) : ℚ) / Fintype.card V := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le_sub_right bH 1
      unfold missRate
      linarith only [hb, hs.1]
    have hsplit : chance e (fun p => ¬ Hits G H s t (k + 1) L R x p) ≤
        chance e (fun p => t (p x) ∈ R) + chance e (fun p => A (p x) ∧ E p) := by
      refine (chance_mono e (D := fun p => t (p x) ∈ R ∨ (A (p x) ∧ E p)) ?_).trans
        (chance_or_le e _ _)
      intro p hp
      by_cases ht : t (p x) ∈ R
      · exact Or.inl ht
      · right
        simpa [Hits, hxG, hx, ht, tFixed, A, E] using hp
    have hD : (0 : ℚ) < D := by exact_mod_cast Nat.sub_pos_of_lt hh
    have hden : (D : ℚ) ≤ ((Fintype.card V - R.card : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_le_sub_left (show R.card ≤ h by omega) (Fintype.card V)
    have hcrash : chance e (fun p => t (p x) ∈ R) ≤ (R.card : ℚ) / D :=
      hs.2.trans (div_le_div_of_nonneg_left (by positivity) hD hden)
    have hA : chance e (fun p => A (p x)) ≤ missRate V B :=
      (chance_mono e (fun _ hp => hp.1)).trans hbad
    calc
      _ ≤ (R.card : ℚ) / D + c * missRate V B :=
        hsplit.trans (add_le_add hcrash (havg.trans (mul_le_mul_of_nonneg_left hA hc)))
      _ ≤ missRate V B ^ (k + 1) +
          (collisionBudget D k (R.card + 1) + (R.card : ℚ) / D) := by
        have hcost := mul_le_mul_of_nonneg_left rate_le
          (collisionBudget_nonneg (D := D) (k := k) (j := R.card + 1))
        rw [mul_one] at hcost
        dsimp only [c]
        rw [add_mul, pow_succ]
        linarith only [hcost]
      _ = _ := by rw [collisionBudget_succ]

omit [Fintype V] in
/-- A good starting stub succeeds before the first query, even with budget zero. -/
theorem hits_of_good_start (G H : Finset V) (s t : Equiv.Perm V)
    (h : ℕ) (L R : Finset V) (x : V) (p : Equiv.Perm V) (hx : x ∈ G) :
    Hits G H s t h L R x p := by
  cases h with
  | zero => exact hx
  | succ h => exact Or.inl hx

/-- Explore from a fixed red vertex under the uniform law conditioned on
`p bluePin = redPin`. The first query, if needed, is `p.symm x`. The
query budget excludes the pin and includes the successful query. -/
theorem chance_hits_from_red (blueGood redGood : Finset V)
    (blueNext redNext : Equiv.Perm V)
    (blueFixed : ∀ y, blueNext y ≠ y) (redFixed : ∀ y, redNext y ≠ y)
    (bluePreserves : ∀ y, blueNext y ∈ blueGood ↔ y ∈ blueGood)
    (redPreserves : ∀ y, redNext y ∈ redGood ↔ y ∈ redGood)
    (B h : ℕ) (blueLarge : B ≤ blueGood.card) (redLarge : B ≤ redGood.card)
    (hh : h < Fintype.card V)
    (bluePin redPin x : V) (bluePinned : bluePin ∈ blueGood) (redPinned : redPin ∈ redGood) :
    1 - (1 - ((B - 1 : ℕ) : ℚ) / Fintype.card V)^h -
        (h : ℚ) * (h + 1) / (2 * (Fintype.card V - h : ℕ)) ≤
      chance (pin bluePin redPin)
        (fun p => Hits redGood blueGood redNext blueNext h {redPin} {bluePin} x p.symm) := by
  let P := Hits redGood blueGood redNext blueNext h {redPin} {bluePin} x
  rw [show (fun p : Equiv.Perm V => Hits redGood blueGood redNext blueNext h
      {redPin} {bluePin} x p.symm) = (fun p => P p.symm) from rfl, chance_reverse]
  have hm : chance (pin bluePin redPin).symm (fun p => ¬ P p) ≤
      missRate V B ^ h + collisionBudget (Fintype.card V - h) h 1 := by
    by_cases hx : x ∈ redGood
    · have hf : (fun p => ¬ P p) = (fun _ => False) := by
        funext p
        have hp := hits_of_good_start redGood blueGood redNext blueNext h
          {redPin} {bluePin} x p hx
        simp [P, hp]
      rw [hf]
      simp only [chance, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      apply add_nonneg _ collisionBudget_nonneg
      exact pow_nonneg (missRate_nonneg B (redLarge.trans (Finset.card_le_univ redGood))) _
    · have single (G : Finset V) (y : V) (hy : y ∈ G) : (G ∩ {y}).card ≤ 1 := by
        have heq : G ∩ {y} = ({y} : Finset V) := by ext z; simp +contextual [hy]
        simp [heq]
      simpa [P] using miss_bound B h hh h (pin bluePin redPin).symm redNext blueNext
        redFixed blueFixed redPreserves bluePreserves redLarge blueLarge
        (single redGood redPin redPinned) (single blueGood bluePin bluePinned) x (by
          intro hmem
          exact hx (Finset.mem_singleton.mp hmem ▸ redPinned)) hx
        (by simp [Nat.add_comm])
  rw [chance_compl] at hm
  have hbudget : collisionBudget (Fintype.card V - h) h 1 =
      (h : ℚ) * (h + 1) / (2 * (Fintype.card V - h : ℕ)) := by
    unfold collisionBudget
    rw [← div_div ((h : ℚ) * (h + 1)) 2 ((Fintype.card V - h : ℕ) : ℚ)]
    congr 1
    push_cast
    ring
  rw [hbudget] at hm
  unfold missRate at hm
  linarith only [hm]

end HelfgottExplorationTree
