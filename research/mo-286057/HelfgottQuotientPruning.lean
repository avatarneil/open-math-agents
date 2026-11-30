import HelfgottNonbacktrackingCore

namespace HelfgottNonbacktrackingCore

open scoped BigOperators

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] {G : Quotient V E}

/-- Cut formulation of connectedness on the designated vertex set. -/
def Quotient.ConnectedOn (G : Quotient V E) (F : Finset E) (S : Finset V) : Prop :=
  ∀ c : V → Bool, (∀ f ∈ F, c (G.left f) = c (G.right f)) →
    ∀ x ∈ S, ∀ y ∈ S, c x = c y

/-- An edge is a bridge if some cut has it as its only crossing edge. -/
def Quotient.CutBridge (G : Quotient V E) (F : Finset E) (f : E) : Prop :=
  ∃ c : V → Bool, c (G.left f) ≠ c (G.right f) ∧
    ∀ g ∈ F, g ≠ f → c (G.left g) = c (G.right g)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem ends_ne (f : E) : G.left f ≠ G.right f := by
  intro h
  have hc := G.left_old f
  rw [h, G.right_fresh] at hc
  contradiction

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem degree_nonneg (F : Finset E) (x : V) : 0 ≤ G.degree F x := by
  simp [Quotient.degree]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem degree_mono_edges {A F : Finset E} (h : A ⊆ F) (x : V) :
    G.degree A x ≤ G.degree F x := by
  unfold Quotient.degree
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (G.incides x) h)

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem incident_degree_pos {F : Finset E} {x : V} {f : E}
    (hf : f ∈ F) (hx : G.incides x f) : 0 < G.degree F x := by
  unfold Quotient.degree
  exact_mod_cast Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hx⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem degree_zero_of_no_incident {F : Finset E} {x : V}
    (h : ∀ f ∈ F, ¬ G.incides x f) : G.degree F x = 0 := by
  have he : G.incident F x = ∅ := Finset.filter_eq_empty_iff.mpr h
  simp [Quotient.degree, he]

/-- A nonempty edge support with no leaves survives every pruning step.
An edge-simple closed cycle supplies such a support, including a two-edge
cycle formed by parallel edges. -/
def Quotient.CyclicSupport (G : Quotient V E) (F : Finset E) : Prop :=
  ∃ A : Finset E, A.Nonempty ∧ A ⊆ F ∧
    ∀ x, G.degree A x = 0 ∨ 2 ≤ G.degree A x

omit [Fintype V] [Fintype E] in
/-- The support of a closed cycle indexed by a fixed-point-free successor.
Edge injectivity makes the entering and leaving incidences distinct. -/
theorem cyclicSupport_of_cycle {F : Finset E} [Nonempty I]
    (next : Equiv.Perm I) (edge : I → E) (vertex : I → V)
    (hinj : Function.Injective edge) (hnext : ∀ i, next i ≠ i)
    (hF : ∀ i, edge i ∈ F)
    (hends : ∀ i,
      (G.left (edge i) = vertex i ∧ G.right (edge i) = vertex (next i)) ∨
      (G.right (edge i) = vertex i ∧ G.left (edge i) = vertex (next i))) :
    G.CyclicSupport F := by
  classical
  let A := Finset.univ.image edge
  have ha (i : I) : edge i ∈ A := Finset.mem_image_of_mem edge (Finset.mem_univ i)
  have hb (i : I) : G.incides (vertex i) (edge i) := by
    rcases hends i with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hc (i : I) : G.incides (vertex (next i)) (edge i) := by
    rcases hends i with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  refine ⟨A, ⟨edge (Classical.choice ‹Nonempty I›), ha _⟩, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact hF i
  · intro x
    by_cases hv : ∃ i, vertex i = x
    · obtain ⟨i, rfl⟩ := hv
      right
      have hm : edge (next.symm i) ∈ G.incident A (vertex i) :=
        Finset.mem_filter.mpr ⟨ha _, by simpa using hc (next.symm i)⟩
      have hn : edge i ∈ G.incident A (vertex i) := Finset.mem_filter.mpr ⟨ha _, hb _⟩
      have hd : edge (next.symm i) ≠ edge i := by
        intro he
        exact (hnext (next.symm i)) (next.apply_symm_apply i |>.trans (hinj he).symm)
      unfold Quotient.degree
      exact_mod_cast Finset.one_lt_card.mpr ⟨_, hm, _, hn, hd⟩
    · left
      apply degree_zero_of_no_incident
      intro f hf hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      apply hv
      rcases hends i with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
        rcases hx with hx | hx
      · exact ⟨i, hl.symm.trans hx⟩
      · exact ⟨next i, hr.symm.trans hx⟩
      · exact ⟨next i, hl.symm.trans hx⟩
      · exact ⟨i, hr.symm.trans hx⟩

omit [Fintype E] [DecidableEq E] in
private theorem support_eq {F : Finset E} {S : Finset V}
    (hconn : G.ConnectedOn F S) (hends : ∀ f ∈ F, G.left f ∈ S ∧ G.right f ∈ S)
    (hF : F.Nonempty) :
    Finset.univ.filter (fun x => G.degree F x ≠ 0) = S := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hx
    apply h
    apply degree_zero_of_no_incident
    intro f hf hi
    rcases hi with hi | hi
    · exact hx (hi ▸ (hends f hf).1)
    · exact hx (hi ▸ (hends f hf).2)
  · intro hx hzero
    have hi (f : E) (hf : f ∈ F) : ¬ G.incides x f := by
      intro hh
      have := incident_degree_pos hf hh
      omega
    obtain ⟨f, hf⟩ := hF
    have hy : G.left f ≠ x := fun he => hi f hf (Or.inl he)
    let c : V → Bool := fun v => decide (v = x)
    have hs := hconn c (fun g hg => by
      have hl : G.left g ≠ x := fun he => hi g hg (Or.inl he)
      have hr : G.right g ≠ x := fun he => hi g hg (Or.inr he)
      simp [c, hl, hr]) x hx (G.left f) (hends f hf).1
    simp [c, hy] at hs

omit [Fintype E] [DecidableEq E] in
private theorem prune (F : Finset E) (S : Finset V)
    (hconn : G.ConnectedOn F S)
    (hends : ∀ f ∈ F, G.left f ∈ S ∧ G.right f ∈ S)
    (hcycle : G.CyclicSupport F) :
    ∃ C ⊆ F, G.CyclicSupport C ∧
      (∀ x, G.degree C x = 0 ∨ 2 ≤ G.degree C x) ∧
      (C.card : ℤ) - (Finset.univ.filter (fun x => G.degree C x ≠ 0)).card =
        (F.card : ℤ) - S.card ∧
      (∀ f ∈ F, f ∉ C → G.CutBridge F f) ∧
      (C ≠ F → ∃ x, G.degree F x = 1) ∧
      (∀ A ⊆ F, (∀ x, G.degree A x = 0 ∨ 2 ≤ G.degree A x) → A ⊆ C) := by
  classical
  induction F using Finset.strongInduction generalizing S with
  | H F ih =>
    by_cases hleaf : ∃ x, G.degree F x = 1
    · obtain ⟨x, hx⟩ := hleaf
      have hcard : (G.incident F x).card = 1 := by
        unfold Quotient.degree at hx
        exact_mod_cast hx
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
      have hem : e ∈ G.incident F x := he ▸ Finset.mem_singleton_self e
      obtain ⟨heF, hex⟩ := Finset.mem_filter.mp hem
      have unique (f : E) (hf : f ∈ F) (hi : G.incides x f) : f = e := by
        have hm : f ∈ G.incident F x := Finset.mem_filter.mpr ⟨hf, hi⟩
        simpa [he] using hm
      let F' := F.erase e
      let S' := S.erase x
      obtain ⟨y, hey⟩ : ∃ y, (G.left e = x ∧ G.right e = y) ∨
          (G.right e = x ∧ G.left e = y) := by
        rcases hex with hl | hr
        · exact ⟨G.right e, Or.inl ⟨hl, rfl⟩⟩
        · exact ⟨G.left e, Or.inr ⟨hr, rfl⟩⟩
      have hyx : y ≠ x := by
        intro h
        rcases hey with ⟨hl, hr⟩ | ⟨hr, hl⟩
        · exact ends_ne e (hl.trans (hr.trans h).symm)
        · exact ends_ne e ((hl.trans h).trans hr.symm)
      have hxS : x ∈ S := by
        rcases hex with h | h
        · exact h ▸ (hends e heF).1
        · exact h ▸ (hends e heF).2
      have hstay (f : E) (hf : f ∈ F') : G.left f ≠ x ∧ G.right f ≠ x := by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hf
        exact ⟨fun h => hne (unique f hm (Or.inl h)), fun h => hne (unique f hm (Or.inr h))⟩
      have hends' (f : E) (hf : f ∈ F') : G.left f ∈ S' ∧ G.right f ∈ S' := by
        obtain ⟨hl, hr⟩ := hstay f hf
        obtain ⟨hlS, hrS⟩ := hends f (Finset.mem_of_mem_erase hf)
        exact ⟨Finset.mem_erase.mpr ⟨hl, hlS⟩, Finset.mem_erase.mpr ⟨hr, hrS⟩⟩
      let lift (c : V → Bool) (v : V) := if v = x then c y else c v
      have hlift_e (c : V → Bool) : lift c (G.left e) = lift c (G.right e) := by
        have hlx : lift c x = c y := if_pos rfl
        have hly : lift c y = c y := if_neg hyx
        rcases hey with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> rw [hl, hr]
        · exact hlx.trans hly.symm
        · exact hly.trans hlx.symm
      have hlift_other (c : V → Bool) (f : E) (hf : f ∈ F') :
          (lift c (G.left f) = lift c (G.right f)) ↔ c (G.left f) = c (G.right f) := by
        obtain ⟨hl, hr⟩ := hstay f hf
        simp [lift, hl, hr]
      have hconn' : G.ConnectedOn F' S' := by
        intro c hc u hu v hv
        have hh := hconn (lift c) (fun f hf => by
          by_cases h : f = e
          · exact h ▸ hlift_e c
          · exact (hlift_other c f (Finset.mem_erase.mpr ⟨h, hf⟩)).mpr
              (hc f (Finset.mem_erase.mpr ⟨h, hf⟩)))
          u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
        simpa [lift, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hv).1] using hh
      have survives (A : Finset E) (hAF : A ⊆ F)
          (hfloor : ∀ x, G.degree A x = 0 ∨ 2 ≤ G.degree A x) : A ⊆ F' := by
        intro f hf
        refine Finset.mem_erase.mpr ⟨?_, hAF hf⟩
        rintro rfl
        have hp := incident_degree_pos hf hex
        have hm := degree_mono_edges (G := G) hAF x
        rcases hfloor x with h | h <;> omega
      have hcycle' : G.CyclicSupport F' := by
        obtain ⟨A, hA, hAF, hfloor⟩ := hcycle
        exact ⟨A, hA, survives A hAF hfloor, hfloor⟩
      obtain ⟨C, hC, hcyC, hfloor, hexcess, hbridge, _, hmax⟩ :=
        ih F' (Finset.erase_ssubset heF) S' hconn' hends' hcycle'
      refine ⟨C, hC.trans (Finset.erase_subset _ _), hcyC, hfloor, ?_, ?_,
        fun _ => ⟨x, hx⟩, fun A hAF hA => hmax A (survives A hAF hA) hA⟩
      · have hFe := Finset.card_erase_add_one heF
        have hSe := Finset.card_erase_add_one hxS
        change F'.card + 1 = F.card at hFe
        change S'.card + 1 = S.card at hSe
        omega
      · intro f hf hn
        by_cases h : f = e
        · subst f
          refine ⟨fun v => decide (v = x), ?_, ?_⟩
          · rcases hey with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> simp [hl, hr, hyx]
          · intro g hg hne
            obtain ⟨hl, hr⟩ := hstay g (Finset.mem_erase.mpr ⟨hne, hg⟩)
            simp [hl, hr]
        · have hf' : f ∈ F' := Finset.mem_erase.mpr ⟨h, hf⟩
          obtain ⟨c, hc, hu⟩ := hbridge f hf' hn
          refine ⟨lift c, fun hh => hc ((hlift_other c f hf').mp hh), ?_⟩
          intro g hg hgf
          by_cases hge : g = e
          · exact hge ▸ hlift_e c
          · have hg' : g ∈ F' := Finset.mem_erase.mpr ⟨hge, hg⟩
            exact (hlift_other c g hg').mpr (hu g hg' hgf)
    · refine ⟨F, Finset.Subset.rfl, hcycle, ?_, ?_, ?_, fun h => (h rfl).elim, fun _ h _ => h⟩
      · intro x
        have hp : 0 ≤ G.degree F x := degree_nonneg F x
        have hn : G.degree F x ≠ 1 := fun h => hleaf ⟨x, h⟩
        omega
      · obtain ⟨A, hA, hAF, _⟩ := hcycle
        rw [support_eq hconn hends (Finset.Nonempty.mono hAF hA)]
      · intro f hf hn
        exact (hn hf).elim

omit [Fintype V] [DecidableEq V] in
/-- A closed word covering a bridge must use it at least twice. -/
theorem ClosedWord.bridge_multiplicity (W : ClosedWord G I) {f : E}
    (hf : G.CutBridge Finset.univ f) : 2 ≤ W.multiplicity f := by
  classical
  obtain ⟨c, hc, hu⟩ := hf
  let value (v : V) : ℤ := if c v then 1 else 0
  let delta (i : I) : ℤ := value (W.depart (W.next i)) - value (W.depart i)
  have hsum : ∑ i, delta i = 0 := by
    unfold delta
    rw [Finset.sum_sub_distrib, Equiv.sum_comp W.next (fun i => value (W.depart i)), sub_self]
  have hd (i : I) : delta i ≠ 0 ↔ W.edge i = f := by
    have hv (u v : V) : value u = value v ↔ c u = c v := by
      unfold value
      cases c u <;> cases c v <;> simp
    have he : c (G.left (W.edge i)) ≠ c (G.right (W.edge i)) ↔ W.edge i = f := by
      constructor
      · intro h
        by_contra hn
        exact h (hu _ (Finset.mem_univ _) hn)
      · intro h
        simpa only [h] using hc
    change value (W.depart (W.next i)) - value (W.depart i) ≠ 0 ↔ _
    simp only [sub_ne_zero, Ne, hv]
    rcases W.ends i with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rw [← hr, ← hl]
      exact ne_comm.trans he
    · rwa [← hl, ← hr]
  obtain ⟨i, hi⟩ := W.covers f
  have hj : ∃ j, j ≠ i ∧ W.edge j = f := by
    by_contra! h
    rw [Finset.sum_eq_single i] at hsum
    · exact (hd i).mpr hi hsum
    · intro j _ hji
      exact not_ne_iff.mp (fun hn => h j hji ((hd j).mp hn))
    · simp
  obtain ⟨j, hji, hj⟩ := hj
  have hcard : 1 < (Finset.univ.filter (fun k => W.edge k = f)).card :=
    Finset.one_lt_card.mpr
      ⟨j, by simp [hj], i, by simp [hi], hji⟩
  unfold ClosedWord.multiplicity
  rw [← Finset.sum_filter]
  simpa using (show (2 : ℤ) ≤ ((Finset.univ.filter (fun k => W.edge k = f)).card : ℤ) by
    exact_mod_cast hcard)

/-- The actual pruning certificate in the quotient-walk model. Every discarded
edge also comes with a cut witnessing that it was a bridge in the original
quotient. -/
theorem ClosedWord.exists_coreCertificate (W : ClosedWord G I)
    (hconn : G.ConnectedOn Finset.univ Finset.univ)
    (hcycle : G.CyclicSupport Finset.univ) :
    ∃ C : Finset E, CoreCertificate W C ∧ G.CyclicSupport C ∧
      (∀ f ∉ C, G.CutBridge Finset.univ f) ∧
      (∀ A : Finset E, (∀ x, G.degree A x = 0 ∨ 2 ≤ G.degree A x) → A ⊆ C) := by
  obtain ⟨C, _, hcyC, hfloor, hexcess, hbridge, hleaf, hmax⟩ :=
    prune (G := G) Finset.univ Finset.univ hconn (by simp) hcycle
  have hb : ∀ f ∉ C, G.CutBridge Finset.univ f := fun f => hbridge f (Finset.mem_univ f)
  exact ⟨C, ⟨hfloor, by simpa using hexcess, fun f hf => W.bridge_multiplicity (hb f hf),
    hleaf⟩, hcyC, hb, fun A => hmax A (Finset.subset_univ A)⟩

omit [DecidableEq V] [DecidableEq E] [Fintype I] in
/-- A single successor orbit with every quotient vertex represented by a
departure gives the connectedness hypothesis of the pruning theorem. -/
theorem ClosedWord.connectedOn_of_orbit (W : ClosedWord G I)
    (hdepart : Function.Surjective W.depart)
    (horbit : ∀ i j, ∃ n : ℕ, (W.next^[n]) i = j) :
    G.ConnectedOn Finset.univ Finset.univ := by
  intro c hc x hx y hy
  clear hx hy
  obtain ⟨i, rfl⟩ := hdepart x
  obtain ⟨j, rfl⟩ := hdepart y
  have hstep (k : I) : c (W.depart k) = c (W.depart (W.next k)) := by
    have he := hc (W.edge k) (Finset.mem_univ _)
    rcases W.ends k with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · simpa only [hl, hr] using he
    · simpa only [hl, hr] using he.symm
  obtain ⟨n, rfl⟩ := horbit i j
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hstep _)

#print axioms ClosedWord.connectedOn_of_orbit
#print axioms cyclicSupport_of_cycle
#print axioms ClosedWord.bridge_multiplicity
#print axioms ClosedWord.exists_coreCertificate

end HelfgottNonbacktrackingCore
