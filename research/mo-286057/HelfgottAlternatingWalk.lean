import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform conditional discovery in the two-image exploration for MO 286057(b).
A transcript is a bijection between the used labels on the two sides. -/

namespace HelfgottAlternatingWalk

open scoped Classical BigOperators

variable {V : Type*} [Fintype V]

/-- All full permutations satisfying the prescribed equations. -/
noncomputable def completions {L R : Finset V} (e : L ≃ R) : Finset (Equiv.Perm V) :=
  Finset.univ.filter fun p => ∀ a : L, p a = e a

theorem completions_nonempty {L R : Finset V} (e : L ≃ R) :
    (completions e).Nonempty := by
  let e' : (↑L : Set V) ≃ (↑R : Set V) := e
  let C : ((↑L : Set V)ᶜ : Set V) ≃ ((↑R : Set V)ᶜ : Set V) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_compl_set, Fintype.card_compl_set]
      have h := Fintype.card_congr e'
      rw [h])
  let p := (Equiv.Set.compl e').symm C
  exact ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩⟩

/-- The initial one-equation transcript pins the image of a single label. -/
noncomputable def pin (x y : V) : ({x} : Finset V) ≃ ({y} : Finset V) :=
  (Equiv.swap x y).subtypeEquiv fun a => by simp [Equiv.swap_apply_eq_iff]

theorem mem_pin (p : Equiv.Perm V) (x y : V) :
    p ∈ completions (pin x y) ↔ p x = y := by
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ a : ({x} : Finset V), p a = Equiv.swap x y a) ↔ p x = y
  constructor
  · intro h
    simpa using h ⟨x, Finset.mem_singleton_self x⟩
  · intro h a
    have ha : (a : V) = x := Finset.mem_singleton.mp a.property
    simpa [ha] using h

private theorem apply_unused {L R : Finset V} {e : L ≃ R}
    {p : Equiv.Perm V} (hp : p ∈ completions e) {x : V} (hx : x ∉ L) :
    p x ∉ R := by
  intro hy
  obtain ⟨a, ha⟩ := e.surjective ⟨p x, hy⟩
  have hpa := (Finset.mem_filter.mp hp).2 a
  have he := congrArg Subtype.val ha
  exact hx (p.injective (hpa.trans he) ▸ a.property)

private theorem fiber_card_eq {L R : Finset V} (e : L ≃ R) (x : V)
    {a b : V} (ha : a ∉ R) (hb : b ∉ R) :
    ((completions e).filter fun p => p x = a).card =
      ((completions e).filter fun p => p x = b).card := by
  let swap (p : Equiv.Perm V) := p.trans (Equiv.swap a b)
  have invol (p : Equiv.Perm V) : swap (swap p) = p := by
    ext y
    exact Equiv.swap_apply_self a b (p y)
  have preserve (p : Equiv.Perm V) (hp : p ∈ completions e) : swap p ∈ completions e := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun y => ?_⟩
    change Equiv.swap a b (p y) = e y
    rw [(Finset.mem_filter.mp hp).2 y]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => ha (h ▸ (e y).property)) (fun h => hb (h ▸ (e y).property))
  apply Finset.card_bij (fun p _ => swap p)
  · intro p hp
    obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨preserve p hp, by
      change Equiv.swap a b (p x) = b
      rw [h, Equiv.swap_apply_left]⟩
  · intro p _ q _ h
    simpa only [invol] using congrArg swap h
  · intro p hp
    obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
    refine ⟨swap p, Finset.mem_filter.mpr ⟨preserve p hp, ?_⟩, invol p⟩
    change Equiv.swap a b (p x) = a
    rw [h, Equiv.swap_apply_right]

/-- Uniform mass of an event among the full permutations satisfying the equations. -/
noncomputable def chance {L R : Finset V} (e : L ≃ R) (event : Equiv.Perm V → Prop) : ℚ :=
  (((completions e).filter event).card : ℚ) / (completions e).card

/-- A fresh forward query is uniform over all unused labels on the answer side. -/
theorem chance_image {L R : Finset V} (e : L ≃ R) {x : V} (hx : x ∉ L)
    (A : Finset V) :
    chance e (fun p => p x ∈ A) = ((A \ R).card : ℚ) / (Fintype.card V - R.card : ℕ) := by
  let S := completions e
  let U : Finset V := Rᶜ
  obtain ⟨p, hp⟩ := completions_nonempty e
  let k := (S.filter fun q => q x = p x).card
  have hpx := apply_unused hp hx
  have hf (a : V) (ha : a ∉ R) : (S.filter fun q => q x = a).card = k :=
    fiber_card_eq e x ha hpx
  have htotal : S.card = U.card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Equiv.Perm V => q x)
      (t := U) (fun q hq => Finset.mem_compl.mpr (apply_unused hq hx))]
    exact (Finset.sum_congr rfl fun a ha => hf a (Finset.mem_compl.mp ha)).trans (by simp [U])
  let T := @Finset.filter _ (fun q : Equiv.Perm V => q x ∈ A)
    (fun q => Classical.propDecidable (q x ∈ A)) S
  have htMem (q : Equiv.Perm V) : q ∈ T ↔ q ∈ S ∧ q x ∈ A := by
    simp only [T, Finset.mem_filter]
  have hevent : T.card = (A \ R).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Equiv.Perm V => q x)
      (t := A \ R) (fun q hq => by
        obtain ⟨hq, hA⟩ := (htMem q).mp hq
        exact Finset.mem_sdiff.mpr ⟨hA, apply_unused hq hx⟩)]
    calc
      _ = ∑ _a ∈ A \ R, k := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← hf a (Finset.mem_sdiff.mp ha).2]
        congr 1
        ext q
        have ha' := (Finset.mem_sdiff.mp ha).1
        simp only [Finset.mem_filter, htMem]
        constructor
        · tauto
        · rintro ⟨hq, h⟩
          exact ⟨⟨hq, h ▸ ha'⟩, h⟩
      _ = _ := by simp
  have hk : k ≠ 0 := by
    apply (Finset.card_pos.mpr _).ne'
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  change (T.card : ℚ) / S.card = _
  rw [hevent, htotal, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hk', Finset.card_compl]


private theorem mem_reverse {L R : Finset V} (e : L ≃ R) (p : Equiv.Perm V) :
    p.symm ∈ completions e.symm ↔ p ∈ completions e := by
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a
    have he := congrArg Subtype.val (e.symm_apply_apply a)
    exact ((p.symm_apply_eq).mp ((h (e a)).trans he)).symm
  · intro h b
    have he := congrArg Subtype.val (e.apply_symm_apply b)
    exact (p.symm_apply_eq).mpr ((h (e.symm b)).trans he).symm

/-- Reversing every exposed equation transports the conditional uniform law by inversion. -/
theorem chance_reverse {L R : Finset V} (e : L ≃ R) (E : Equiv.Perm V → Prop) :
    chance e (fun p => E p.symm) = chance e.symm E := by
  have hcard (P : Equiv.Perm V → Prop) :
      ((completions e).filter (fun p => P p.symm)).card =
        ((completions e.symm).filter P).card := by
    apply Finset.card_bij (fun p _ => p.symm)
    · intro p hp
      obtain ⟨hp, hP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(mem_reverse e p).mpr hp, hP⟩
    · intro p _ q _ h
      simpa using congrArg Equiv.symm h
    · intro p hp
      obtain ⟨hp, hP⟩ := Finset.mem_filter.mp hp
      have hp' : p.symm ∈ completions e := (mem_reverse e p.symm).mp (by simpa using hp)
      exact ⟨p.symm, Finset.mem_filter.mpr ⟨hp', by simpa using hP⟩, by simp⟩
  have hall := hcard (fun _ => True)
  simp at hall
  simp only [chance, hcard, hall]

/-- A fresh backward query is uniform over the unused labels on its answer side. -/
theorem chance_preimage {L R : Finset V} (e : L ≃ R) {x : V} (hx : x ∉ R)
    (A : Finset V) :
    chance e (fun p => p.symm x ∈ A) = ((A \ L).card : ℚ) / (Fintype.card V - L.card : ℕ) := by
  rw [chance_reverse e (fun p => p x ∈ A), chance_image e.symm hx]

/-- A fresh forward query hits good labels with probability at least (B - 1)/N.
The probability that the successor of the answer is already used is at most j/(N - j). -/
theorem image_step {L R : Finset V} (e : L ≃ R) {x : V} (hx : x ∉ L)
    (G : Finset V) (s : Equiv.Perm V) {j : ℕ}
    (hR : R.card = j) (hj : j < Fintype.card V) (hG : (G ∩ R).card ≤ 1) :
    ((G.card - 1 : ℕ) : ℚ) / Fintype.card V ≤ chance e (fun p => p x ∈ G) ∧
    chance e (fun p => s (p x) ∈ R) ≤ (j : ℚ) / (Fintype.card V - j : ℕ) := by
  have hcollision : (fun p : Equiv.Perm V => s (p x) ∈ R) =
      (fun p => p x ∈ R.image s.symm) := by
    funext p
    apply propext
    constructor
    · intro hp
      exact Finset.mem_image.mpr ⟨s (p x), hp, s.symm_apply_apply _⟩
    · intro hp
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hp
      have h : y = s (p x) := s.symm_apply_eq.mp he
      exact h ▸ hy
  rw [hcollision, chance_image e hx, chance_image e hx, hR]
  have hg : G.card - 1 ≤ (G \ R).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
    omega
  have hd : (0 : ℚ) < ((Fintype.card V - j : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hj
  constructor
  · calc
      _ ≤ ((G.card - 1 : ℕ) : ℚ) / ((Fintype.card V - j : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hd (by exact_mod_cast Nat.sub_le _ _)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hg) hd.le
  · apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast (calc
      _ ≤ (R.image s.symm).card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ R.card := Finset.card_image_le
      _ = j := hR)

/-- The same bounds apply in the inverse direction. -/
theorem preimage_step {L R : Finset V} (e : L ≃ R) {x : V} (hx : x ∉ R)
    (G : Finset V) (s : Equiv.Perm V) {j : ℕ}
    (hL : L.card = j) (hj : j < Fintype.card V) (hG : (G ∩ L).card ≤ 1) :
    ((G.card - 1 : ℕ) : ℚ) / Fintype.card V ≤ chance e (fun p => p.symm x ∈ G) ∧
    chance e (fun p => s (p.symm x) ∈ L) ≤ (j : ℚ) / (Fintype.card V - j : ℕ) := by
  rw [chance_reverse e (fun p => p x ∈ G), chance_reverse e (fun p => s (p x) ∈ L)]
  exact image_step e.symm hx G s hL hj hG


/-- Appending the observed equation to the transcript. The entire new
transcript is represented by the restriction of any realizing permutation. -/
noncomputable def reveal {L R : Finset V} {e : L ≃ R}
    {p : Equiv.Perm V} (hp : p ∈ completions e) (x : V) :
    (insert x L : Finset V) ≃ (insert (p x) R : Finset V) :=
  p.subtypeEquiv fun a => by
    change a ∈ insert x L ↔ p a ∈ insert (p x) R
    simp only [Finset.mem_insert, p.injective.eq_iff]
    have h : a ∈ L ↔ p a ∈ R := by
      constructor
      · intro ha
        have hh := (Finset.mem_filter.mp hp).2 ⟨a, ha⟩
        exact hh.symm ▸ (e ⟨a, ha⟩).property
      · exact fun ha => by_contra fun hn => apply_unused hp hn ha
    rw [h]

/-- A successor step determined by the answer adds exactly one exposed
equation. Its fiber is itself a transcript cylinder. -/
theorem mem_reveal {L R : Finset V} {e : L ≃ R}
    {p : Equiv.Perm V} (hp : p ∈ completions e) (x : V) (q : Equiv.Perm V) :
    q ∈ completions (reveal hp x) ↔ q ∈ completions e ∧ q x = p x := by
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ a : (insert x L : Finset V), q a = p a) ↔
    (∀ a : L, q a = e a) ∧ q x = p x
  have agree := (Finset.mem_filter.mp hp).2
  constructor
  · intro h
    exact ⟨fun a => (h ⟨a, Finset.mem_insert_of_mem a.property⟩).trans (agree a),
      h ⟨x, Finset.mem_insert_self _ _⟩⟩
  · rintro ⟨h, hx⟩ ⟨a, ha⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hx
    · exact (h ⟨a, ha⟩).trans (agree ⟨a, ha⟩).symm

/-- A backward answer extends the reversed transcript by the observed equation. -/
theorem mem_reveal_preimage {L R : Finset V} {e : L ≃ R}
    {p : Equiv.Perm V} (hp : p ∈ completions e) (x : V) (q : Equiv.Perm V) :
    q.symm ∈ completions (reveal ((mem_reverse e p).mpr hp) x) ↔
      q ∈ completions e ∧ q.symm x = p.symm x := by
  rw [mem_reveal, mem_reverse]

/-- On a continuing branch, revealing the bad answer increases both used
counts by one and preserves both sets of used good labels. The fixed-point-free
successor is fresh also with respect to the newly exposed answer itself. -/
theorem continuation_invariants {L R G : Finset V} {e : L ≃ R}
    {p : Equiv.Perm V} (hp : p ∈ completions e) {x : V}
    (hx : x ∉ L) (hxG : x ∉ G) (hyG : p x ∉ G) (s : Equiv.Perm V)
    (hs : s (p x) ≠ p x) (hsR : s (p x) ∉ R) :
    (insert x L).card = L.card + 1 ∧
    (insert (p x) R).card = R.card + 1 ∧
    G ∩ insert x L = G ∩ L ∧
    G ∩ insert (p x) R = G ∩ R ∧
    s (p x) ∉ insert (p x) R := by
  have hkeep (A : Finset V) (z : V) (hz : z ∉ G) :
      G ∩ insert z A = G ∩ A := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨ha, rfl | ha'⟩
      · exact (hz ha).elim
      · exact ⟨ha, ha'⟩
    · rintro ⟨ha, ha'⟩
      exact ⟨ha, Or.inr ha'⟩
  exact ⟨Finset.card_insert_of_notMem hx,
    Finset.card_insert_of_notMem (apply_unused hp hx), hkeep L x hxG,
    hkeep R (p x) hyG, by simp [hs, hsR]⟩

/-- A uniform probability bound on each history fiber gives a bound on
the total number of realizations in the event at a given exploration depth. -/
theorem count_by_history {P I : Type*} [DecidableEq I] (live E : Finset P)
    (hsub : E ⊆ live) (history : P → I) (c : ℚ)
    (hlocal : ∀ i ∈ live.image history,
      ((E.filter fun p => history p = i).card : ℚ) ≤
        c * (live.filter fun p => history p = i).card) :
    (E.card : ℚ) ≤ c * live.card := by
  have hE := Finset.card_eq_sum_card_fiberwise (f := history) (s := E)
    (t := live.image history)
    (fun p hp => Finset.mem_image_of_mem history (hsub hp))
  have hl := Finset.card_eq_sum_card_fiberwise (f := history) (s := live)
    (t := live.image history) (fun p hp => Finset.mem_image_of_mem history hp)
  rw [hE, hl, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hlocal

/-- Accumulation of discovery and collision hazards. The functions give total
mass still exploring, and cumulative mass stopped by a collision, respectively.
The recurrence uses unnormalized masses, so a step with no continuing histories
requires no conditioning on an event of probability zero. -/
theorem discovery_from_hazards (N h : ℕ) (hh : h < N) (a : ℚ) (ha : a ≤ 1)
    (live crash : ℕ → ℚ) (hlive : live 0 = 1) (hcrash : crash 0 = 0)
    (hm : ∀ i < h, live i ≤ 1)
    (hst : ∀ i < h, live (i + 1) ≤ (1 - a) * live i)
    (hcol : ∀ i < h, crash (i + 1) ≤ crash i +
      ((i + 1 : ℕ) : ℚ) / (N - (i + 1) : ℕ) * live i) :
    1 - (1 - a)^h - (h : ℚ) * (h + 1) / (2 * (N - h : ℕ)) ≤
      1 - live h - crash h := by
  let d : ℚ := (N - h : ℕ)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.sub_pos_of_lt hh
  have hs : ∀ i ≤ h, live i ≤ (1 - a)^i := by
    intro i
    induction i with
    | zero => simp [hlive]
    | succ i ih =>
      intro hi
      rw [pow_succ']
      exact (hst i (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr ha))
  have hc : ∀ i ≤ h, crash i ≤ (i : ℚ) * (i + 1) / (2 * d) := by
    intro i
    induction i with
    | zero => simp [hcrash]
    | succ i ih =>
      intro hi
      have hi' : i < h := by omega
      have hden : d ≤ ((N - (i + 1) : ℕ) : ℚ) := by
        dsimp [d]
        exact_mod_cast (Nat.sub_le_sub_left hi N)
      have hz : 0 ≤ ((i + 1 : ℕ) : ℚ) / (N - (i + 1) : ℕ) := by positivity
      calc
        _ ≤ crash i + ((i + 1 : ℕ) : ℚ) / (N - (i + 1) : ℕ) * live i := hcol i hi'
        _ ≤ (i : ℚ) * (i + 1) / (2 * d) + ((i + 1 : ℕ) : ℚ) / d := by
          apply add_le_add (ih (by omega))
          calc
            _ ≤ ((i + 1 : ℕ) : ℚ) / (N - (i + 1) : ℕ) * 1 :=
              mul_le_mul_of_nonneg_left (hm i hi') hz
            _ ≤ _ := by
              rw [mul_one]
              exact div_le_div_of_nonneg_left (by positivity) hd hden
        _ = _ := by push_cast; ring
  linarith only [hs h le_rfl, hc h le_rfl]

end HelfgottAlternatingWalk
