import MatchingConcreteSurgery

/-!
# Color-preserving embeddings between disjoint unions of alternating cycles

For a target union of even alternating cycles with `C_j` cycles of half-length `j`,
and a source of `a_j` labelled cycles of half-length `j`, the number of injective
maps preserving both red and blue partners is
`∏_j (C_j).descFactorial a_j * (2*j)^a_j`.

* `rootMap_hom`, `hom_eq_rootMap`, `dvd_of_hom`: a color hom `ZMod L → ZMod L'`
  is `x ↦ v ± x`, determined by the image `v` of the root, and forces `L' ∣ L`.
* `embEquiv`: embeddings `≃ Σ (injective length-preserving assignment), roots`.
* `card_emb`: the count with full lengths, for `Cycles M → Cycles N`.
* `card_emb_half`: the same with half-lengths (`M = 2*s`, `N = 2*w`).
* `Model.card_embeddings`: the count for the actual models on `Fin t × Bool`.
-/

open Classical
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MatchingCycleEmbeddings

open MatchingLocalCover MatchingSurgeryCounts

/-! ### One cycle -/

/-- The affine map `X ↦ V ± X` on the line, with sign given by the parity of `V`. -/
def lineMap (V X : ℤ) : ℤ := if V % 2 = 0 then V + X else V - X

lemma lineMap_zero (V : ℤ) : lineMap V 0 = V := by
  unfold lineMap; split_ifs <;> ring

lemma lineMap_lineP (c : Bool) (V X : ℤ) :
    lineMap V (lineP c X) = lineP c (lineMap V X) := by
  unfold lineMap
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t, V = 2 * t := ⟨V / 2, by omega⟩
    have := lineP_add_two_mul c X t
    rw [ht, show 2 * t + X = X + 2 * t by ring, this]; ring
  · obtain ⟨t, ht⟩ : ∃ t, V = 1 + 2 * t := ⟨V / 2, by omega⟩
    have h1 := lineP_add_two_mul c (1 - X) t
    rw [lineP_one_sub] at h1
    rw [ht, show 1 + 2 * t - X = 1 - X + 2 * t by ring, h1]; ring

lemma natCast_succ_eq_cycP {L : ℕ} [NeZero L] (h2 : 2 ∣ L) (n : ℕ) :
    ((n + 1 : ℕ) : ZMod L) = cycP L (decide ((n : ℤ) % 2 = 0)) (n : ZMod L) := by
  have e : ((n : ℕ) : ZMod L) = ((n : ℤ) : ZMod L) := by simp
  rw [e, cycP_cast h2]
  simp [lineP, step]

/-- Every color hom between two even cycles is given by `lineMap` from its root. -/
lemma hom_formula {L L' : ℕ} [NeZero L] [NeZero L'] (h2 : 2 ∣ L) (h2' : 2 ∣ L')
    (ψ : ZMod L → ZMod L') (hψ : ∀ c x, ψ (cycP L c x) = cycP L' c (ψ x)) (n : ℕ) :
    ψ (n : ZMod L) = ((lineMap ((ψ 0).val : ℤ) n : ℤ) : ZMod L') := by
  induction n with
  | zero => simp [lineMap_zero]
  | succ n ih =>
      rw [natCast_succ_eq_cycP h2, hψ, ih, cycP_cast h2', ← lineMap_lineP]
      congr 2
      simp [lineP, step]

/-- The candidate hom with root image `v`. -/
noncomputable def rootMap {L L' : ℕ} [NeZero L] [NeZero L'] (v : ZMod L') (x : ZMod L) :
    ZMod L' :=
  ((lineMap (v.val : ℤ) (x.val : ℤ) : ℤ) : ZMod L')

lemma lineMap_cast {L' : ℕ} (V X : ℤ) :
    ((lineMap V X : ℤ) : ZMod L') =
      if V % 2 = 0 then (V : ZMod L') + X else (V : ZMod L') - X := by
  unfold lineMap; split_ifs <;> push_cast <;> rfl

lemma rootMap_intCast {L L' : ℕ} [NeZero L] [NeZero L'] (hdvd : L' ∣ L)
    (v : ZMod L') (Y : ℤ) :
    rootMap v (Y : ZMod L) = ((lineMap (v.val : ℤ) Y : ℤ) : ZMod L') := by
  unfold rootMap
  rw [lineMap_cast, lineMap_cast, ZMod.val_intCast]
  have : (((Y % (L : ℤ) : ℤ)) : ZMod L') = (Y : ZMod L') := by
    obtain ⟨d, hd⟩ := hdvd
    rw [Int.emod_def]
    push_cast
    have : ((L : ℕ) : ZMod L') = 0 := by
      rw [hd]; push_cast; simp
    rw [this]; ring
  rw [this]

lemma rootMap_zero {L L' : ℕ} [NeZero L] [NeZero L'] (v : ZMod L') :
    rootMap v (0 : ZMod L) = v := by
  simp [rootMap, lineMap_zero]

lemma rootMap_hom {L L' : ℕ} [NeZero L] [NeZero L'] (h2 : 2 ∣ L) (h2' : 2 ∣ L')
    (hdvd : L' ∣ L) (v : ZMod L') (c : Bool) (x : ZMod L) :
    rootMap v (cycP L c x) = cycP L' c (rootMap v x) := by
  rw [← cast_val L x, cycP_cast h2, rootMap_intCast hdvd, rootMap_intCast hdvd,
    lineMap_lineP, cycP_cast h2']

lemma hom_eq_rootMap {L L' : ℕ} [NeZero L] [NeZero L'] (h2 : 2 ∣ L) (h2' : 2 ∣ L')
    (ψ : ZMod L → ZMod L') (hψ : ∀ c x, ψ (cycP L c x) = cycP L' c (ψ x)) (x : ZMod L) :
    ψ x = rootMap (ψ 0) x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [hom_formula h2 h2' ψ hψ]
  rfl

lemma dvd_of_hom {L L' : ℕ} [NeZero L] [NeZero L'] (h2 : 2 ∣ L) (h2' : 2 ∣ L')
    (ψ : ZMod L → ZMod L') (hψ : ∀ c x, ψ (cycP L c x) = cycP L' c (ψ x)) : L' ∣ L := by
  have h := hom_formula h2 h2' ψ hψ L
  rw [ZMod.natCast_self, lineMap_cast, cast_val] at h
  rw [← ZMod.natCast_eq_zero_iff]
  split_ifs at h
  · push_cast at h
    have := congrArg (· - ψ 0) h
    simpa using this.symm
  · push_cast at h
    have := congrArg (· - ψ 0) h
    simpa using this

lemma rootMap_injective {L L' : ℕ} [NeZero L] [NeZero L'] (h : L' = L) (v : ZMod L') :
    Function.Injective (rootMap v : ZMod L → ZMod L') := by
  intro x y hxy
  unfold rootMap at hxy
  rw [lineMap_cast, lineMap_cast] at hxy
  have e : ((x.val : ℤ) : ZMod L') = ((y.val : ℤ) : ZMod L') := by
    split_ifs at hxy
    · exact add_left_cancel hxy
    · exact sub_right_injective hxy
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff', h,
    Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt (ZMod.val_lt y)] at e
  exact ZMod.val_injective L e

lemma zmod_induction {L : ℕ} [NeZero L] (h2 : 2 ∣ L) (P : ZMod L → Prop) (h0 : P 0)
    (hstep : ∀ c x, P x → P (cycP L c x)) (x : ZMod L) : P x := by
  rw [← ZMod.natCast_zmod_val x]
  induction x.val with
  | zero => simpa using h0
  | succ n ih => rw [natCast_succ_eq_cycP h2]; exact hstep _ _ ih

/-! ### Disjoint unions -/

section Union

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (M : κ → ℕ) (N : ι → ℕ)
  [∀ k, NeZero (M k)] [∀ i, NeZero (N i)]

/-- Maps preserving both the red and the blue partner. -/
def IsColorHom (f : Cycles M → Cycles N) : Prop :=
  ∀ c x, f (sigP M c x) = sigP N c (f x)

/-- Injective color-preserving maps (embeddings of labelled cycle unions). -/
def Emb := {f : Cycles M → Cycles N // Function.Injective f ∧ IsColorHom M N f}

/-- Injective assignments of source cycles to target cycles of the same length. -/
def Assign := {g : κ → ι // Function.Injective g ∧ ∀ k, N (g k) = M k}

noncomputable instance : Fintype (Assign M N) := by unfold Assign; infer_instance

variable {M N}

lemma comp_const (hM : ∀ k, 2 ∣ M k) {f : Cycles M → Cycles N} (hf : IsColorHom M N f)
    (k : κ) (x : ZMod (M k)) : (f ⟨k, x⟩).1 = (f ⟨k, 0⟩).1 := by
  refine zmod_induction (hM k) (fun x => (f ⟨k, x⟩).1 = (f ⟨k, 0⟩).1) rfl ?_ x
  intro c y hy
  change (f (sigP M c ⟨k, y⟩)).1 = _
  rw [hf]; exact hy

/-- The coordinate of the image of the `k`-th source cycle. -/
noncomputable def psi (f : Cycles M → Cycles N) (k : κ) (x : ZMod (M k)) :
    ZMod (N (f ⟨k, 0⟩).1) :=
  coord (f ⟨k, 0⟩).1 (f ⟨k, x⟩)

lemma f_eq (hM : ∀ k, 2 ∣ M k) {f : Cycles M → Cycles N} (hf : IsColorHom M N f)
    (k : κ) (x : ZMod (M k)) : f ⟨k, x⟩ = ⟨(f ⟨k, 0⟩).1, psi f k x⟩ :=
  (mk_coord (comp_const hM hf k x)).symm

lemma psi_hom (hM : ∀ k, 2 ∣ M k) {f : Cycles M → Cycles N} (hf : IsColorHom M N f)
    (k : κ) (c : Bool) (x : ZMod (M k)) :
    psi f k (cycP (M k) c x) = cycP _ c (psi f k x) := by
  unfold psi
  change coord _ (f (sigP M c ⟨k, x⟩)) = _
  rw [hf, coord_sigP (comp_const hM hf k x)]

lemma psi_zero (f : Cycles M → Cycles N) (k : κ) : psi f k 0 = (f ⟨k, 0⟩).2 := by
  simp [psi, coord]

lemma psi_injective (hM : ∀ k, 2 ∣ M k) {f : Cycles M → Cycles N}
    (hfi : Function.Injective f) (hf : IsColorHom M N f) (k : κ) :
    Function.Injective (psi f k) := by
  intro x y hxy
  have := hfi ((f_eq hM hf k x).trans ((congrArg _ hxy).trans (f_eq hM hf k y).symm))
  exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

lemma size_eq (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i) {f : Cycles M → Cycles N}
    (hfi : Function.Injective f) (hf : IsColorHom M N f) (k : κ) :
    N (f ⟨k, 0⟩).1 = M k := by
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
      (dvd_of_hom (hM k) (hN _) _ (psi_hom hM hf k))
  · have := Fintype.card_le_of_injective _ (psi_injective hM hfi hf k)
    simpa [ZMod.card] using this

lemma assign_injective (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i) {f : Cycles M → Cycles N}
    (hfi : Function.Injective f) (hf : IsColorHom M N f) :
    Function.Injective (fun k => (f ⟨k, 0⟩).1) := by
  intro k k' hkk
  simp only at hkk
  have hbij : Function.Bijective (psi f k) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨psi_injective hM hfi hf k, ?_⟩
    simp [ZMod.card, size_eq hM hN hfi hf k]
  obtain ⟨x, hx⟩ := hbij.2 (coord (f ⟨k, 0⟩).1 (f ⟨k', 0⟩))
  have h1 : f ⟨k, x⟩ = f ⟨k', 0⟩ := by
    rw [f_eq hM hf k x, hx]
    exact mk_coord hkk.symm
  exact congrArg Sigma.fst (hfi h1)

variable (M N)

/-- An embedding is an injective length-preserving assignment plus root images. -/
noncomputable def toSigma (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i) (f : Emb M N) :
    Σ g : Assign M N, ∀ k, ZMod (N (g.1 k)) :=
  ⟨⟨fun k => (f.1 ⟨k, 0⟩).1, assign_injective hM hN f.2.1 f.2.2,
    size_eq hM hN f.2.1 f.2.2⟩, fun k => (f.1 ⟨k, 0⟩).2⟩

/-- Root images determine an embedding. -/
noncomputable def ofSigma (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i)
    (p : Σ g : Assign M N, ∀ k, ZMod (N (g.1 k))) : Emb M N := by
  refine ⟨fun x => ⟨p.1.1 x.1, rootMap (p.2 x.1) x.2⟩, ?_, ?_⟩
  · rintro ⟨k, x⟩ ⟨k', x'⟩ h
    have hk : k = k' := p.1.2.1 (congrArg Sigma.fst h)
    subst hk
    have h' : rootMap (p.2 k) x = rootMap (p.2 k) x' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    rw [rootMap_injective (p.1.2.2 k) _ h']
  · rintro c ⟨k, x⟩
    change (⟨p.1.1 k, rootMap (p.2 k) (cycP (M k) c x)⟩ : Cycles N) =
      ⟨p.1.1 k, cycP _ c (rootMap (p.2 k) x)⟩
    rw [rootMap_hom (hM k) (hN _) (by rw [p.1.2.2 k])]

/-- The equivalence: `Emb ≃ Σ (assignment), roots`. -/
noncomputable def embEquiv (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i) :
    Emb M N ≃ Σ g : Assign M N, ∀ k, ZMod (N (g.1 k)) where
  toFun := toSigma M N hM hN
  invFun := ofSigma M N hM hN
  left_inv f := by
    apply Subtype.ext
    funext ⟨k, x⟩
    change (⟨(f.1 ⟨k, 0⟩).1, rootMap (f.1 ⟨k, 0⟩).2 x⟩ : Cycles N) = f.1 ⟨k, x⟩
    rw [f_eq hM f.2.2 k x, hom_eq_rootMap (hM k) (hN _) _ (psi_hom hM f.2.2 k) x,
      psi_zero]
  right_inv p := by
    rcases p with ⟨g, v⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun k => rootMap_zero (v k)))

theorem card_emb_assign (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i) :
    Nat.card (Emb M N) = Nat.card (Assign M N) * ∏ k, M k := by
  rw [Nat.card_congr (embEquiv M N hM hN), Nat.card_sigma]
  have : ∀ g : Assign M N, Nat.card (∀ k, ZMod (N (g.1 k))) = ∏ k, M k := by
    intro g
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl fun k _ => by rw [Nat.card_zmod, g.2.2 k]
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card]

/-! ### Counting assignments fiber by fiber -/

/-- The lengths occurring in the source. -/
noncomputable def lengthSet : Finset ℕ := Finset.univ.image M

/-- The value of an assignment-like family on the fiber of `j`, read from the fiber
of any proof of `M k = j`. -/
lemma fiber_val_indep (F : ∀ j : lengthSet M, {k // M k = j.1} ↪ {i // N i = j.1})
    (k : κ) (j : lengthSet M) (h : M k = j.1) :
    (F j ⟨k, h⟩).1 = (F ⟨M k, Finset.mem_image_of_mem M (Finset.mem_univ k)⟩ ⟨k, rfl⟩).1 := by
  obtain ⟨j, hj⟩ := j
  simp only at h
  subst h
  rfl

/-- Assignments are independent fiberwise embeddings. -/
noncomputable def assignEquiv :
    Assign M N ≃ ∀ j : lengthSet M, ({k // M k = j.1} ↪ {i // N i = j.1}) where
  toFun g j := ⟨fun k => ⟨g.1 k.1, by rw [g.2.2, k.2]⟩,
    fun a b h => Subtype.ext (g.2.1 (congrArg Subtype.val h))⟩
  invFun F := by
    refine ⟨fun k => (F ⟨M k, Finset.mem_image_of_mem M (Finset.mem_univ k)⟩ ⟨k, rfl⟩).1,
      ?_, fun k => (F _ ⟨k, rfl⟩).2⟩
    intro k k' hkk
    have hM : M k' = M k := by
      have h1 := (F ⟨M k, Finset.mem_image_of_mem M (Finset.mem_univ k)⟩ ⟨k, rfl⟩).2
      have h2 := (F ⟨M k', Finset.mem_image_of_mem M (Finset.mem_univ k')⟩ ⟨k', rfl⟩).2
      simp only at hkk h1 h2
      rw [← h1, ← h2, hkk]
    have := fiber_val_indep M N F k' ⟨M k, Finset.mem_image_of_mem M (Finset.mem_univ k)⟩ hM
    simp only at hkk
    rw [← this] at hkk
    have := (F _).injective (Subtype.ext hkk)
    exact (congrArg Subtype.val this)
  left_inv g := rfl
  right_inv F := by
    funext j
    ext k
    exact (fiber_val_indep M N F k.1 j k.2).symm

theorem card_assign :
    Nat.card (Assign M N) = ∏ j ∈ lengthSet M,
      (Nat.card {i // N i = j}).descFactorial (Nat.card {k // M k = j}) := by
  rw [Nat.card_congr (assignEquiv M N), Nat.card_pi]
  rw [← Finset.prod_coe_sort (lengthSet M)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- **Embedding count (full lengths).** `C_j = #{i | N i = j}`, `a_j = #{k | M k = j}`. -/
theorem card_emb (hM : ∀ k, 2 ∣ M k) (hN : ∀ i, 2 ∣ N i) :
    Nat.card (Emb M N) = ∏ j ∈ lengthSet M,
      (Nat.card {i // N i = j}).descFactorial (Nat.card {k // M k = j}) *
        j ^ Nat.card {k // M k = j} := by
  rw [card_emb_assign M N hM hN, card_assign, Finset.prod_mul_distrib]
  congr 1
  rw [show (∏ k, M k) = ∏ k, id (M k) from rfl, Finset.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **Embedding count (half-lengths).** A target with `C_j = #{i | w i = j}` cycles of
half-length `j` and a source of `a_j = #{k | s k = j}` labelled cycles of half-length `j`:
the color-preserving injections number `∏_j C_j.descFactorial a_j * (2j)^a_j`. -/
theorem card_emb_half (s : κ → ℕ) (w : ι → ℕ) [∀ k, NeZero (2 * s k)]
    [∀ i, NeZero (2 * w i)] :
    Nat.card (Emb (fun k => 2 * s k) (fun i => 2 * w i)) = ∏ j ∈ Finset.univ.image s,
      (Nat.card {i // w i = j}).descFactorial (Nat.card {k // s k = j}) *
        (2 * j) ^ Nat.card {k // s k = j} := by
  rw [card_emb _ _ (fun k => dvd_mul_right 2 _) (fun i => dvd_mul_right 2 _), lengthSet,
    show (Finset.univ.image fun k => 2 * s k) = (Finset.univ.image s).image (2 * ·) by
      rw [Finset.image_image]; rfl,
    Finset.prod_image (fun a _ b _ h => by simpa using h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hs : Nat.card {k // 2 * s k = 2 * j} = Nat.card {k // s k = j} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun k => by omega)
  have hw : Nat.card {i // 2 * w i = 2 * j} = Nat.card {i // w i = j} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun i => by omega)
  rw [hs, hw]

end Union

/-! ### Transport along color-preserving equivalences -/

section Transport

variable {V W V' W' : Type*}

/-- Injective maps preserving every colored partner map. -/
def HomEmb (σ : Bool → V → V) (τ : Bool → W → W) :=
  {f : V → W // Function.Injective f ∧ ∀ c x, f (σ c x) = τ c (f x)}

variable {σ : Bool → V → V} {τ : Bool → W → W} {σ' : Bool → V' → V'} {τ' : Bool → W' → W'}

/-- Conjugate an embedding by color-preserving equivalences. -/
def transportFun (e₁ : V ≃ V') (e₂ : W ≃ W') (h₁ : ∀ c x, e₁ (σ c x) = σ' c (e₁ x))
    (h₂ : ∀ c x, e₂ (τ c x) = τ' c (e₂ x)) (f : HomEmb σ τ) : HomEmb σ' τ' := by
  refine ⟨e₂ ∘ f.1 ∘ e₁.symm, e₂.injective.comp (f.2.1.comp e₁.symm.injective), ?_⟩
  intro c x
  have hx : e₁.symm (σ' c x) = σ c (e₁.symm x) := by
    rw [Equiv.symm_apply_eq, h₁, Equiv.apply_symm_apply]
  simp only [Function.comp_apply, hx, f.2.2, h₂]

lemma symm_hom (e₁ : V ≃ V') (h₁ : ∀ c x, e₁ (σ c x) = σ' c (e₁ x)) :
    ∀ c x, e₁.symm (σ' c x) = σ c (e₁.symm x) := by
  intro c x
  rw [Equiv.symm_apply_eq, h₁, Equiv.apply_symm_apply]

/-- Color-preserving equivalences of source and target give an equivalence of
embedding sets. -/
def transport (e₁ : V ≃ V') (e₂ : W ≃ W') (h₁ : ∀ c x, e₁ (σ c x) = σ' c (e₁ x))
    (h₂ : ∀ c x, e₂ (τ c x) = τ' c (e₂ x)) : HomEmb σ τ ≃ HomEmb σ' τ' where
  toFun := transportFun e₁ e₂ h₁ h₂
  invFun := transportFun e₁.symm e₂.symm (symm_hom e₁ h₁) (symm_hom e₂ h₂)
  left_inv f := by
    apply Subtype.ext; funext x; simp [transportFun]
  right_inv f := by
    apply Subtype.ext; funext x; simp [transportFun]

end Transport

/-! ### The actual models on `Fin t × Bool` -/

open MatchingConcreteSurgery in
/-- **Embedding count for the actual overlay models.** Source: a pair of matchings on
`Fin t × Bool` (canonical red, blue `b'`) with model `src`, i.e. `a_j` labelled cycles of
half-length `j`; target: matchings on `Fin m × Bool` with model `tgt`, i.e. `C_j` cycles
of half-length `j`. The injective maps preserving both the red and the blue partner
number `∏_j C_j.descFactorial a_j * (2j)^a_j`. -/
theorem Model.card_embeddings {t m : ℕ} {b' : Vertices t → Vertices t}
    {b : Vertices m → Vertices m} (src : Model b') (tgt : Model b) :
    Nat.card (HomEmb (partner b') (partner b)) = ∏ j ∈ Finset.univ.image src.widths.get,
      (Nat.card {i // tgt.widths.get i = j}).descFactorial
          (Nat.card {k // src.widths.get k = j}) *
        (2 * j) ^ Nat.card {k // src.widths.get k = j} := by
  let := src.evenLength_neZero
  let := tgt.evenLength_neZero
  have e := transport (σ' := sigP src.evenLength) (τ' := sigP tgt.evenLength)
    src.modEquiv.symm tgt.modEquiv.symm
    (by
      intro c x
      rw [Equiv.symm_apply_eq, ← src.modEquiv_partner, Equiv.apply_symm_apply])
    (by
      intro c x
      rw [Equiv.symm_apply_eq, ← tgt.modEquiv_partner, Equiv.apply_symm_apply])
  rw [Nat.card_congr e]
  have : ∀ k, NeZero (2 * src.widths.get k) := src.evenLength_neZero
  have : ∀ i, NeZero (2 * tgt.widths.get i) := tgt.evenLength_neZero
  exact card_emb_half src.widths.get tgt.widths.get

end MatchingCycleEmbeddings
