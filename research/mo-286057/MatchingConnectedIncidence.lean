import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Connected bipartite incidence with prescribed degrees

Edges are a finite index type equipped with two endpoint maps, so
parallel edges can have distinct indices. Edge connectivity means
that any two edges are joined by a chain of edges sharing endpoints.
-/

namespace MatchingConnectedIncidence

open scoped BigOperators Classical

noncomputable def degree {E V : Type} (f : E → V) (v : V) : ℕ :=
  Nat.card {e // f e = v}

def EdgeReach {E L R : Type} (l : E → L) (r : E → R) : E → E → Prop :=
  Relation.ReflTransGen (fun e f => l e = l f ∨ r e = r f)

def Connected {E L R : Type} (l : E → L) (r : E → R) : Prop :=
  ∀ e f, EdgeReach l r e f

def Realizable {L R : Type} (a : L → ℕ) (b : R → ℕ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (l : E → L) (r : E → R),
    (∀ v, degree l v = a v) ∧ (∀ v, degree r v = b v) ∧ Connected l r

private theorem degree_const {E V : Type} (v : V) :
    degree (fun _ : E => v) v = Nat.card E := by
  apply Nat.card_congr
  exact ⟨Subtype.val, fun e => ⟨e, rfl⟩, fun _ => rfl, fun _ => rfl⟩

private theorem degree_injective {E L L' : Type} {f : L → L'}
    (hf : Function.Injective f) (l : E → L) (a : L) :
    degree (f ∘ l) (f a) = degree l a := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun e => hf.eq_iff

theorem degree_nonempty {E V : Type} (f : E → V) (v : V)
    (hp : 0 < degree f v) : ∃ e, f e = v := by
  by_contra! he
  let : IsEmpty {e // f e = v} := ⟨fun x => he x.val x.property⟩
  simp [degree] at hp

private def fiberSumEquiv {E F V : Type} (f : E → V) (g : F → V) (v : V) :
    {e // Sum.elim f g e = v} ≃ ({e // f e = v} ⊕ {e // g e = v}) where
  toFun e := match e with
    | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
    | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
  invFun e := match e with
    | .inl ⟨x, hx⟩ => ⟨.inl x, hx⟩
    | .inr ⟨y, hy⟩ => ⟨.inr y, hy⟩
  left_inv := by rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> rfl

theorem degree_sum {E F V : Type} [Fintype E] [Fintype F]
    (f : E → V) (g : F → V) (v : V) :
    degree (Sum.elim f g) v = degree f v + degree g v := by
  unfold degree
  rw [Nat.card_congr (fiberSumEquiv f g v)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum]

theorem degree_addEdge {E V : Type} [Fintype E] (f : E → V) (new v : V) :
    degree (Sum.elim f (fun _ : Unit => new)) v =
      degree f v + if new = v then 1 else 0 := by
  rw [degree_sum]
  congr 1
  by_cases h : new = v
  · subst v
    simp [degree_const]
  · have : IsEmpty {e : Unit // (fun _ : Unit => new) e = v} :=
      ⟨fun e => h e.property⟩
    simp [degree, h]

private theorem reach_symm {E L R : Type} {l : E → L} {r : E → R} {e f : E}
    (h : EdgeReach l r e f) : EdgeReach l r f e := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
      have h' : EdgeReach l r v u := .single (huv.imp Eq.symm Eq.symm)
      exact h'.trans ih

theorem connected_addEdge {E L R : Type} {l : E → L} {r : E → R}
    (hc : Connected l r) (a : L) (b : R) (h : ∃ e, l e = a ∨ r e = b) :
    Connected (Sum.elim l (fun _ : Unit => a)) (Sum.elim r (fun _ : Unit => b)) := by
  obtain ⟨e₀, he₀⟩ := h
  let l' := Sum.elim l (fun _ : Unit => a)
  let r' := Sum.elim r (fun _ : Unit => b)
  have hold (x y : E) : EdgeReach l' r' (.inl x) (.inl y) :=
    (hc x y).lift (p := fun x y => l' x = l' y ∨ r' x = r' y) Sum.inl
      (fun _ _ h => h)
  have hadd : EdgeReach l' r' (.inl e₀) (.inr ()) := .single he₀
  intro x y
  rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
  · exact hold x y
  · exact (hold x e₀).trans hadd
  · exact (reach_symm hadd).trans (hold e₀ y)
  · exact .refl

theorem Realizable.swap {L R : Type} {a : L → ℕ} {b : R → ℕ}
    (h : Realizable a b) : Realizable b a := by
  obtain ⟨E, hE, l, r, hl, hr, hc⟩ := h
  refine ⟨E, hE, r, l, hr, hl, ?_⟩
  intro x y
  exact Relation.ReflTransGen.mono (r := fun x y => l x = l y ∨ r x = r y)
    (p := fun x y => r x = r y ∨ l x = l y)
    (fun _ _ he => he.symm) x y (hc x y)

private noncomputable def down {V : Type} (d : V → ℕ) (a : V) (v : V) : ℕ :=
  if v = a then d v - 1 else d v

private theorem down_pos {V : Type} {d : V → ℕ} (hp : ∀ v, 0 < d v)
    {a : V} (ha : 1 < d a) : ∀ v, 0 < down d a v := by
  intro v
  by_cases hv : v = a
  · subst v
    simp [down]
    omega
  · simp [down, hv, hp v]

private theorem down_add_indicator {V : Type} {d : V → ℕ} {a : V}
    (ha : 0 < d a) (v : V) : down d a v + (if a = v then 1 else 0) = d v := by
  by_cases hv : v = a
  · subst v
    simp [down]
    omega
  · simp [down, hv, Ne.symm hv]

private theorem sum_down {V : Type} [Fintype V] {d : V → ℕ} {a : V}
    (ha : 0 < d a) : (∑ v, down d a v) + 1 = ∑ v, d v := by
  have h : (∑ v : V, (down d a v + (if a = v then 1 else 0))) = ∑ v : V, d v :=
    Finset.sum_congr rfl (fun v _ => down_add_indicator ha v)
  rw [Finset.sum_add_distrib] at h
  simpa using h

private theorem sum_without {V : Type} [Fintype V] (d : V → ℕ) (a : V) :
    (∑ v : {v // v ≠ a}, d v.val) + d a = ∑ v, d v := by
  rw [← Finset.subtype_univ (fun v : V => v ≠ a), Finset.sum_subtype_eq_sum_filter]
  have hfilter : (Finset.univ.filter (fun v : V => v ≠ a)) = Finset.univ.erase a := by
    ext v
    simp [ne_comm]
  rw [hfilter, Finset.sum_erase_add _ _ (Finset.mem_univ a)]

private theorem card_without {V : Type} [Fintype V] (a : V) :
    Fintype.card {v // v ≠ a} + 1 = Fintype.card V := by
  simpa using sum_without (fun _ : V => (1 : ℕ)) a

private theorem restore_both {L R : Type} {a : L → ℕ} {b : R → ℕ} {i : L} {j : R}
    (hi : 1 < a i) (hj : 1 < b j) (h : Realizable (down a i) (down b j)) :
    Realizable a b := by
  obtain ⟨E, hE, l, r, hl, hr, hc⟩ := h
  have := hE
  refine ⟨E ⊕ Unit, inferInstance, Sum.elim l (fun _ => i), Sum.elim r (fun _ => j),
    ?_, ?_, ?_⟩
  · intro x
    rw [degree_addEdge, hl, down_add_indicator (by omega : 0 < a i)]
  · intro x
    rw [degree_addEdge, hr, down_add_indicator (by omega : 0 < b j)]
  · apply connected_addEdge hc i j
    have hp : 0 < degree l i := by rw [hl]; simp [down]; omega
    obtain ⟨e, he⟩ := degree_nonempty l i hp
    exact ⟨e, Or.inl he⟩

private theorem restore_leaf_left {L R : Type} {a : L → ℕ} {b : R → ℕ} {i : L} {j : R}
    (hi : a i = 1) (hj : 1 < b j)
    (h : Realizable (fun x : {x // x ≠ i} => a x.val) (down b j)) : Realizable a b := by
  obtain ⟨E, hE, l, r, hl, hr, hc⟩ := h
  have := hE
  let l' : E → L := Subtype.val ∘ l
  refine ⟨E ⊕ Unit, inferInstance, Sum.elim l' (fun _ => i), Sum.elim r (fun _ => j),
    ?_, ?_, ?_⟩
  · intro x
    rw [degree_addEdge]
    by_cases hx : x = i
    · subst x
      have : IsEmpty {e // l' e = i} := ⟨fun x => (l x.val).property x.property⟩
      simp [degree, hi]
    · have he : degree l' x = degree l ⟨x, hx⟩ :=
        degree_injective Subtype.val_injective l ⟨x, hx⟩
      rw [he, hl]
      simp [Ne.symm hx]
  · intro x
    rw [degree_addEdge, hr, down_add_indicator (by omega : 0 < b j)]
  · apply connected_addEdge (l := l') (r := r) (a := i) (b := j)
    · intro x y
      exact Relation.ReflTransGen.mono (r := fun x y => l x = l y ∨ r x = r y)
        (p := fun x y => l' x = l' y ∨ r x = r y)
        (fun _ _ he => he.imp (congrArg Subtype.val) id) x y (hc x y)
    · have hp : 0 < degree r j := by rw [hr]; simp [down]; omega
      obtain ⟨e, he⟩ := degree_nonempty r j hp
      exact ⟨e, Or.inr he⟩

private def fstFiberEquiv {R : Type} (b : R → ℕ) (y : R) :
    {x : Σ r : R, Fin (b r) // x.1 = y} ≃ Fin (b y) where
  toFun x := x.property ▸ x.val.2
  invFun j := ⟨⟨y, j⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨r, j⟩, hr⟩
    change r = y at hr
    subst r
    rfl
  right_inv := fun _ => rfl

private theorem realize_star_left {L R : Type} [Fintype L] [Fintype R]
    (a : L → ℕ) (b : R → ℕ) (hc : Fintype.card L = 1)
    (hs : (∑ v, a v) = ∑ v, b v) : Realizable a b := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hc
  let E := Σ j : R, Fin (b j)
  have hcard : Nat.card E = a i := by
    change Nat.card (Σ j : R, Fin (b j)) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← hs]
    have hu : (Finset.univ : Finset L) = {i} := by
      ext v
      simp [hi v]
    rw [hu, Finset.sum_singleton]
  refine ⟨E, inferInstance, fun _ => i, Sigma.fst, ?_, ?_, ?_⟩
  · intro x
    rw [hi x, degree_const, hcard]
  · intro y
    unfold degree
    rw [Nat.card_congr (fstFiberEquiv b y), Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro x y
    exact .single (Or.inl rfl)

private theorem exists_above_one {V : Type} [Fintype V] (d : V → ℕ)
    (hs : Fintype.card V < ∑ v, d v) : ∃ v, 1 < d v := by
  by_contra! h
  have hv : (∑ v, d v) ≤ ∑ _v : V, 1 :=
    Finset.sum_le_sum (fun v _ => h v)
  simp at hv
  omega

private theorem sum_ge_two_mul {V : Type} [Fintype V] (d : V → ℕ)
    (hp : ∀ v, 0 < d v) (hn : ¬ ∃ v, d v = 1) :
    2 * Fintype.card V ≤ ∑ v, d v := by
  have h : (∑ _v : V, 2) ≤ ∑ v, d v := by
    apply Finset.sum_le_sum
    intro v _
    have h1 := hp v
    have h2 := not_exists.mp hn v
    omega
  simpa [Nat.mul_comm] using h

/-- Degree sequences with positive degrees and enough edges admit a
connected incidence realization. -/
theorem realizable (m : ℕ) : ∀ {L R : Type} [Fintype L] [Fintype R],
    ∀ (a : L → ℕ) (b : R → ℕ),
      0 < Fintype.card L → 0 < Fintype.card R →
      (∀ v, 0 < a v) → (∀ v, 0 < b v) →
      (∑ v, a v) = m → (∑ v, b v) = m →
      Fintype.card L + Fintype.card R ≤ m + 1 → Realizable a b := by
  induction m with
  | zero =>
      intro L R _ _ a b hl hr _ _ _ _ hc
      omega
  | succ m ih =>
      intro L R _ _ a b hl hr ha hb hsa hsb hc
      by_cases hL : Fintype.card L = 1
      · exact realize_star_left a b hL (hsa.trans hsb.symm)
      by_cases hR : Fintype.card R = 1
      · exact (realize_star_left b a hR (hsb.trans hsa.symm)).swap
      obtain ⟨i, hi⟩ := exists_above_one a (by omega)
      obtain ⟨j, hj⟩ := exists_above_one b (by omega)
      have hda : (∑ v, down a i v) = m := by
        have h := sum_down (ha i)
        omega
      have hdb : (∑ v, down b j v) = m := by
        have h := sum_down (hb j)
        omega
      by_cases hslack : Fintype.card L + Fintype.card R ≤ m + 1
      · exact restore_both hi hj
          (ih _ _ hl hr (down_pos ha hi) (down_pos hb hj) hda hdb hslack)
      by_cases hleaf : ∃ v, a v = 1
      · obtain ⟨v, hv⟩ := hleaf
        have hcard := card_without v
        have hsum := sum_without a v
        rw [hv] at hsum
        exact restore_leaf_left hv hj
          (ih (fun x : {x // x ≠ v} => a x.val) (down b j) (by omega) hr
            (fun x => ha x.val) (down_pos hb hj) (by omega) hdb (by omega))
      · have hrleaf : ∃ v, b v = 1 := by
          by_contra hn
          have hla := sum_ge_two_mul a ha hleaf
          have hlb := sum_ge_two_mul b hb hn
          omega
        obtain ⟨v, hv⟩ := hrleaf
        have hcard := card_without v
        have hsum := sum_without b v
        rw [hv] at hsum
        exact (restore_leaf_left hv hi
          (ih (fun x : {x // x ≠ v} => b x.val) (down a i) (by omega) hl
            (fun x => hb x.val) (down_pos ha hi) (by omega) hda (by omega))).swap

private theorem card_eq_sum_degree {E V : Type} [Fintype E] [Fintype V] (f : E → V) :
    Fintype.card E = ∑ v, degree f v := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp [degree, Nat.card_eq_fintype_card]

private theorem degree_reindex {E F V : Type} (e : E ≃ F) (f : F → V) (v : V) :
    degree (f ∘ e) v = degree f v := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv e (fun _ => Iff.rfl)

/-- Realize the two degree functions using exactly `m` labeled edges. -/
theorem exists_incidence {m : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (a : L → ℕ) (b : R → ℕ)
    (hl : 0 < Fintype.card L) (hr : 0 < Fintype.card R)
    (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (hsa : (∑ v, a v) = m) (hsb : (∑ v, b v) = m)
    (hc : Fintype.card L + Fintype.card R ≤ m + 1) :
    ∃ (l : Fin m → L) (r : Fin m → R),
      (∀ v, degree l v = a v) ∧ (∀ v, degree r v = b v) ∧ Connected l r := by
  obtain ⟨E, hE, l, r, hdL, hdR, hconn⟩ := realizable m a b hl hr ha hb hsa hsb hc
  have := hE
  have hcard : Fintype.card E = m := by
    rw [card_eq_sum_degree l]
    simpa only [hdL] using hsa
  let e : Fin m ≃ E := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨l ∘ e, r ∘ e, fun v => (degree_reindex e l v).trans (hdL v),
    fun v => (degree_reindex e r v).trans (hdR v), ?_⟩
  intro x y
  have h := (hconn (e x) (e y)).lift
    (p := fun u v : Fin m => l (e u) = l (e v) ∨ r (e u) = r (e v)) e.symm
    (fun _ _ huv => by simpa only [Function.onFun, Equiv.apply_symm_apply] using huv)
  change EdgeReach (l ∘ e) (r ∘ e) (e.symm (e x)) (e.symm (e y)) at h
  simpa only [Equiv.symm_apply_apply] using h

private theorem sum_list_get (l : List ℕ) : (∑ i : Fin l.length, l.get i) = l.sum := by
  induction l with
  | nil => simp
  | cons _ _ _ => simp [Fin.sum_univ_succ]

/-- The list version of the connected incidence criterion. -/
theorem exists_incidence_lists {m : ℕ} (left right : List ℕ) (hm : 0 < m)
    (hl : left.sum = m) (hr : right.sum = m)
    (hposL : ∀ x ∈ left, 0 < x) (hposR : ∀ x ∈ right, 0 < x)
    (hc : left.length + right.length ≤ m + 1) :
    ∃ (l : Fin m → Fin left.length) (r : Fin m → Fin right.length),
      (∀ i, degree l i = left.get i) ∧ (∀ j, degree r j = right.get j) ∧ Connected l r := by
  have hlenL : 0 < left.length := by cases left <;> simp_all
  have hlenR : 0 < right.length := by cases right <;> simp_all
  apply exists_incidence left.get right.get
    (by simpa using hlenL) (by simpa using hlenR)
    (fun i => hposL _ (List.get_mem _ _)) (fun j => hposR _ (List.get_mem _ _))
    ((sum_list_get _).trans hl) ((sum_list_get _).trans hr)
  simpa using hc

end MatchingConnectedIncidence
