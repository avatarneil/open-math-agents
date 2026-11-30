import MatchingGraphComponents

/-! # Support-only alternating path forcing

A pin pattern is an ordered list of distinct vertices, paired consecutively.
The ordering is a presentation of a partial matching, so covering all these
patterns expresses extension of every partial matching of size `k`.
-/

namespace HelfgottMatchingPathForcing

open MatchingConfigurationLaw MatchingGraphComponents

variable {V : Type*}

/-- An injective enumeration of the vertices in a prescription of `k` edges. -/
abbrev Pins (V : Type*) (k : ℕ) := Fin (2 * k) ↪ V

def Extends {k : ℕ} (M : Matching V) (p : Pins V k) : Prop :=
  ∀ j : ℕ, ∀ h : j + 1 < 2 * k, j % 2 = 0 →
    M.val (p ⟨j, by omega⟩) = p ⟨j + 1, h⟩

def Covers (S : Set (Matching V)) (k : ℕ) : Prop :=
  ∀ p : Pins V k, ∃ M ∈ S, Extends M p

def CrossCap (S T : Set (Matching V)) (k : ℕ) : Prop :=
  ∀ R ∈ S, ∀ B ∈ T, ∀ c : (unionGraph R B).ConnectedComponent,
    c.supp.ncard ≤ 2 * k + 2

/-- An injective path with red edges at even indices and blue edges at odd indices. -/
def Alternates {n : ℕ} (R B : Matching V) (p : Fin (n + 1) ↪ V) : Prop :=
  ∀ j : ℕ, ∀ h : j < n,
    (if j % 2 = 0 then R else B).val (p ⟨j, by omega⟩) = p ⟨j + 1, by omega⟩

private theorem path_reachable {n : ℕ} {R B : Matching V} {p : Fin (n + 1) ↪ V}
    (hp : Alternates R B p) (i : Fin (n + 1)) :
    (unionGraph R B).Reachable (p 0) (p i) := by
  rw [reachable_union_iff]
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact .refl
  | succ j ih =>
    refine (ih (by omega)).tail ?_
    have he := hp j (by omega)
    split at he
    · exact Or.inl he
    · exact Or.inr he

private theorem red_occupied {k : ℕ} {R B : Matching V} {p : Fin (2 * k + 1) ↪ V}
    (hp : Alternates R B p) (i : Fin (2 * k + 1)) (hi : i.val < 2 * k) :
    ∃ j : Fin (2 * k + 1), R.val (p i) = p j ∧ j.val < 2 * k := by
  obtain ⟨i, hi'⟩ := i
  change i < 2 * k at hi
  by_cases he : i % 2 = 0
  · refine ⟨⟨i + 1, by omega⟩, ?_, by dsimp; omega⟩
    simpa only [if_pos he] using hp i hi
  · have he' : (i - 1) % 2 = 0 := by omega
    have h := hp (i - 1) (by omega)
    simp only [if_pos he'] at h
    have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨i, hi'⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h
    refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
    rw [← h, R.property.1]

private theorem blue_occupied {n : ℕ} {R B : Matching V} {p : Fin (n + 1) ↪ V}
    (hp : Alternates R B p) (i : Fin (n + 1)) (hi : 0 < i.val)
    (hend : i.val < n ∨ i.val % 2 = 0) :
    ∃ j : Fin (n + 1), B.val (p i) = p j ∧ 0 < j.val := by
  obtain ⟨i, hi'⟩ := i
  change 0 < i at hi
  change i < n ∨ i % 2 = 0 at hend
  by_cases he : i % 2 = 0
  · have he' : (i - 1) % 2 ≠ 0 := by omega
    have h := hp (i - 1) (by omega)
    simp only [if_neg he'] at h
    have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨i, hi'⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h
    refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
    rw [← h, B.property.1]
  · refine ⟨⟨i + 1, by omega⟩, ?_, by dsimp; omega⟩
    simpa only [if_neg he] using hp i (by omega)

private theorem path_mem {n : ℕ} {R B : Matching V} {p : Fin (n + 1) ↪ V}
    (hp : Alternates R B p) :
    Set.range p ⊆ ((unionGraph R B).connectedComponentMk (p 0)).supp := by
  rintro _ ⟨i, rfl⟩
  rw [supp_eq]
  exact (reachable_union_iff _ _ _ _).mp (path_reachable hp i)

/-- Distinct outside endpoint partners force at least four more vertices than
twice the pin count in a single cross component. -/
theorem path_witness [Finite V] {k : ℕ} {R B : Matching V} (p : Fin (2 * k + 1) ↪ V)
    (hp : Alternates R B p) (hne : R.val (p (Fin.last (2 * k))) ≠ B.val (p 0)) :
    ∃ c : (unionGraph R B).ConnectedComponent, 2 * k + 4 ≤ c.supp.ncard := by
  let x := p (Fin.last (2 * k))
  let y := p 0
  let u := R.val x
  let v := B.val y
  let w := B.val u
  have hu : u ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases he : i = Fin.last (2 * k)
    · exact R.property.2 x (by rw [he] at hi; exact hi.symm)
    · have hil : i.val < 2 * k := by
        have := i.isLt
        have hn : i.val ≠ 2 * k := fun h => he (Fin.ext h)
        omega
      obtain ⟨j, hj, hjl⟩ := red_occupied hp i hil
      have h := p.injective ((calc
        p j = R.val (p i) := hj.symm
        _ = x := by rw [hi]; exact R.property.1 x) : p j = p (Fin.last (2 * k)))
      exact (Nat.ne_of_lt hjl) (congrArg Fin.val h)
  have blueAt : ∀ i : Fin (2 * k + 1), i ≠ 0 →
      ∃ j : Fin (2 * k + 1), B.val (p i) = p j ∧ 0 < j.val := by
    intro i hi
    have hpos : 0 < i.val := by
      exact Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    apply blue_occupied hp i hpos
    have := i.isLt
    omega
  have hv : v ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases he : i = 0
    · exact B.property.2 y (by rw [he] at hi; exact hi.symm)
    · obtain ⟨j, hj, hjpos⟩ := blueAt i he
      have h : p j = p 0 := by rw [← hj, hi]; exact B.property.1 y
      exact (Nat.ne_of_gt hjpos) (congrArg Fin.val (p.injective h))
  have hw : w ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases he : i = 0
    · exact hne (calc
        u = B.val w := (B.property.1 u).symm
        _ = v := by rw [← hi, he])
    · obtain ⟨j, hj, _⟩ := blueAt i he
      exact hu ⟨j, by rw [← hj, hi]; exact B.property.1 u⟩
  have hwu : w ≠ u := B.property.2 u
  have hwv : w ≠ v := fun h => hu ⟨0, (B.property.1.injective h).symm⟩
  let c := (unionGraph R B).connectedComponentMk y
  have hpath : Set.range p ⊆ c.supp := path_mem hp
  have hreach (z : V) : z ∈ c.supp ↔ MatchingCyclePartition.Reach R.val B.val y z := by
    rw [show c = (unionGraph R B).connectedComponentMk y from rfl, supp_eq]
    rfl
  have hum : u ∈ c.supp :=
    (hreach u).mpr (((hreach x).mp (hpath ⟨Fin.last _, rfl⟩)).tail (Or.inl rfl))
  have hvm : v ∈ c.supp := (hreach v).mpr (.single (Or.inr rfl))
  have hwm : w ∈ c.supp := (hreach w).mpr (((hreach u).mp hum).tail (Or.inr rfl))
  have hsub : insert w (insert u (insert v (Set.range p))) ⊆ c.supp :=
    Set.insert_subset hwm (Set.insert_subset hum (Set.insert_subset hvm hpath))
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem (by simpa [hwu, hwv] using hw),
    Set.ncard_insert_of_notMem (by simpa [show u ≠ v from hne] using hu),
    Set.ncard_insert_of_notMem hv, Set.ncard_range_of_injective p.injective,
    Nat.card_fin] at hc
  exact ⟨c, by omega⟩

private def appendVertex {k : ℕ} (p : Pins V k) (x : V) (hx : x ∉ Set.range p) :
    Fin (2 * k + 1) ↪ V where
  toFun := fun i => if h : i.val < 2 * k then p ⟨i.val, h⟩ else x
  inj' := by
    intro i j hij
    change (if h : i.val < 2 * k then p ⟨i.val, h⟩ else x) =
      (if h : j.val < 2 * k then p ⟨j.val, h⟩ else x) at hij
    split at hij <;> split at hij
    · exact Fin.ext (congrArg (fun a : Fin (2 * k) => a.val) (p.injective hij))
    · exact (hx ⟨_, hij⟩).elim
    · exact (hx ⟨_, hij.symm⟩).elim
    · apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega

private def shiftedPins {k : ℕ} (p : Fin (2 * k + 1) ↪ V) : Pins V k where
  toFun i := p ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val (p.injective h)
    apply Fin.ext
    change i.val + 1 = j.val + 1 at he
    omega

private theorem appended_alternates {k : ℕ} {R B : Matching V} {p : Pins V k}
    {x : V} {hx : x ∉ Set.range p}
    (hR : Extends R p) (hB : Extends B (shiftedPins (appendVertex p x hx))) :
    Alternates R B (appendVertex p x hx) := by
  intro j hj
  by_cases he : j % 2 = 0
  · have hj' : j + 1 < 2 * k := by omega
    rw [if_pos he]
    change R.val (if h : j < 2 * k then p ⟨j, h⟩ else x) =
      (if h : j + 1 < 2 * k then p ⟨j + 1, h⟩ else x)
    rw [dif_pos hj, dif_pos hj']
    exact hR j hj' he
  · simp only [if_neg he]
    have h := hB (j - 1) (by omega) (by omega)
    change B.val (appendVertex p x hx ⟨j - 1 + 1, _⟩) =
      appendVertex p x hx ⟨j - 1 + 1 + 1, _⟩ at h
    have hidx : j - 1 + 1 = j := by omega
    simpa only [hidx] using h

/-- Covering on the opposite side forces every prescription fiber to contain
at most one supported matching. -/
theorem fiber_unique [Finite V] {k : ℕ} {S T : Set (Matching V)}
    (hT : Covers T k) (hcap : CrossCap S T k) (p : Pins V k)
    {R R' : Matching V} (hRS : R ∈ S) (hR'S : R' ∈ S)
    (hR : Extends R p) (hR' : Extends R' p) : R = R' := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Set.range p
  · obtain ⟨⟨i, hi⟩, rfl⟩ := hx
    by_cases he : i % 2 = 0
    · exact (hR i (by omega) he).trans (hR' i (by omega) he).symm
    · have h := hR (i - 1) (by omega) (by omega)
      have h' := hR' (i - 1) (by omega) (by omega)
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (2 * k)) = ⟨i, hi⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h h'
      have hrev := congrArg R.val h
      have hrev' := congrArg R'.val h'
      rw [R.property.1] at hrev
      rw [R'.property.1] at hrev'
      exact hrev.symm.trans hrev'
  · let w := appendVertex p x hx
    obtain ⟨B, hBT, hB⟩ := hT (shiftedPins w)
    have hlast : w (Fin.last (2 * k)) = x := by
      change (if h : 2 * k < 2 * k then p ⟨2 * k, h⟩ else x) = x
      exact dif_neg (Nat.lt_irrefl _)
    have force (A : Matching V) (hAS : A ∈ S) (hA : Extends A p) :
        A.val x = B.val (w 0) := by
      by_contra hn
      obtain ⟨c, hc⟩ := path_witness w (appended_alternates hA hB)
        (by rwa [hlast])
      have := hcap A hAS B hBT c
      omega
    exact (force R hRS hR).trans (force R' hR'S hR').symm

theorem crossCap_swap {k : ℕ} {S T : Set (Matching V)}
    (hcap : CrossCap S T k) : CrossCap T S k := by
  intro B hBT R hRS c
  have h : unionGraph B R = unionGraph R B := sup_comm _ _
  revert c
  rw [h]
  exact hcap R hRS B hBT

/-- The two covering supports under the cap each have exactly one completion of
every `k`-edge partial matching. -/
theorem unique_completions [Finite V] {k : ℕ} {S T : Set (Matching V)}
    (hS : Covers S k) (hT : Covers T k) (hcap : CrossCap S T k)
    (p : Pins V k) :
    (∃! R, R ∈ S ∧ Extends R p) ∧ (∃! B, B ∈ T ∧ Extends B p) := by
  obtain ⟨R, hRS, hR⟩ := hS p
  obtain ⟨B, hBT, hB⟩ := hT p
  exact ⟨⟨R, ⟨hRS, hR⟩, fun A hA => fiber_unique hT hcap p hA.1 hRS hA.2 hR⟩,
    ⟨B, ⟨hBT, hB⟩, fun A hA => fiber_unique hS (crossCap_swap hcap) p hA.1 hBT hA.2 hB⟩⟩

/-- A path filling the component cap must close with the missing blue edge. -/
theorem odd_path_closes [Finite V] {k : ℕ} {R B : Matching V}
    (p : Fin ((2 * k + 1) + 1) ↪ V) (hp : Alternates R B p)
    (hcap : ∀ c : (unionGraph R B).ConnectedComponent, c.supp.ncard ≤ 2 * k + 2) :
    B.val (p 0) = p (Fin.last (2 * k + 1)) := by
  by_contra hne
  have hout : B.val (p 0) ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases hzero : i = 0
    · exact B.property.2 (p 0) (by rw [hzero] at hi; exact hi.symm)
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hzero (Fin.ext h))
      have hlt : i.val < 2 * k + 1 := by
        have := i.isLt
        have hn : i.val ≠ 2 * k + 1 := by
          intro h
          have he : i = Fin.last (2 * k + 1) := Fin.ext h
          rw [he] at hi
          exact hne hi.symm
        omega
      obtain ⟨j, hj, hjpos⟩ := blue_occupied hp i hpos (Or.inl hlt)
      have he : p j = p 0 := by rw [← hj, hi, B.property.1]
      exact (Nat.ne_of_gt hjpos) (congrArg Fin.val (p.injective he))
  let c := (unionGraph R B).connectedComponentMk (p 0)
  have hm : B.val (p 0) ∈ c.supp := by
    change _ ∈ ((unionGraph R B).connectedComponentMk (p 0)).supp
    rw [supp_eq]
    exact Relation.ReflTransGen.single (Or.inr rfl)
  have hl := Set.ncard_le_ncard (Set.insert_subset hm (path_mem hp))
  rw [Set.ncard_insert_of_notMem hout, Set.ncard_range_of_injective p.injective,
    Nat.card_fin] at hl
  have := hcap c
  omega

/-- Under the cross cap, a supported red pattern on a related cycle forces
realization of the entire blue pattern, by covering its nonclosing edges. -/
theorem align_from_red [Finite V] {k : ℕ} {S T : Set (Matching V)}
    (hT : Covers T k) (hcap : CrossCap S T k) (p : Fin ((2 * k + 1) + 1) ↪ V)
    {R : Matching V} (hRS : R ∈ S)
    (hR : ∀ j : ℕ, ∀ h : j < 2 * k + 1, j % 2 = 0 →
      R.val (p ⟨j, by omega⟩) = p ⟨j + 1, by omega⟩) :
    ∃ B ∈ T, Alternates R B p ∧ B.val (p 0) = p (Fin.last (2 * k + 1)) := by
  let q : Pins V k :=
    { toFun := fun i => p ⟨i.val + 1, by have := i.isLt; omega⟩
      inj' := by
        intro i j h
        have he := congrArg Fin.val (p.injective h)
        apply Fin.ext
        change i.val + 1 = j.val + 1 at he
        omega }
  obtain ⟨B, hBT, hB⟩ := hT q
  have hp : Alternates R B p := by
    intro j hj
    by_cases he : j % 2 = 0
    · simpa only [if_pos he] using hR j hj he
    · simp only [if_neg he]
      have h := hB (j - 1) (by omega) (by omega)
      change B.val (p ⟨j - 1 + 1, _⟩) = p ⟨j - 1 + 1 + 1, _⟩ at h
      have hidx : j - 1 + 1 = j := by omega
      simpa only [hidx] using h
  exact ⟨B, hBT, hp, odd_path_closes p hp (hcap R hRS B hBT)⟩

#print axioms path_witness
#print axioms fiber_unique
#print axioms unique_completions
#print axioms odd_path_closes
#print axioms align_from_red

end HelfgottMatchingPathForcing
