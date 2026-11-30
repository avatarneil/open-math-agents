import Mathlib

/-! Quadratic invariants of the matching `(0,x) ↔ (1,ωx)`.
The coordinates of a field element are relative to the basis `1, ω`,
with `ω² = ω + 1`. -/

namespace HelfgottHermitian
open scoped BigOperators
open Finset

abbrev F := ZMod 2
abbrev X (r : ℕ) := (Fin r × Fin 2) → F
abbrev V (r : ℕ) := (Option (Fin r × Fin 2)) → F

private theorem bit (a : F) : a = 0 ∨ a = 1 := by decide +revert
private theorem mul_self_bit (a : F) : a * a = a := by
  rcases bit a with h | h <;> simp [h]

def rot {r : ℕ} (x : X r) : X r :=
  fun (i, b) => if b = 0 then x (i, 1) else x (i, 0) + x (i, 1)

private theorem rot3 {r : ℕ} (x : X r) : rot (rot (rot x)) = x := by
  funext ⟨i,b⟩
  fin_cases b <;> simp [rot]
  all_goals generalize x (i,0) = a, x (i,1) = b
  all_goals decide +revert

def vertex {r : ℕ} (y : F) (x : X r) : V r
  | none => y
  | some i => x i

abbrev Mon (ι : Type*) := {s : Finset ι // s.card ≤ 2}

def monomial {ι : Type*} (s : Mon ι) (x : ι → F) : F :=
  ∏ i ∈ s.val, x i

def quadratic (ι : Type*) : Submodule F ((ι → F) → F) :=
  Submodule.span F (Set.range (@monomial ι))

private def mzero {ι : Type*} : Mon ι := ⟨∅, by simp⟩

private def mone {ι : Type*} (i : ι) : Mon ι := ⟨{i}, by simp⟩

private def mtwo {ι : Type*} [DecidableEq ι] (i j : ι) : Mon ι :=
  ⟨{i,j}, by have := card_insert_le i ({j} : Finset ι); simpa using this⟩

@[simp] private theorem mon_zero {ι : Type*} (x : ι → F) :
    monomial mzero x = 1 := by simp [monomial, mzero]

@[simp] private theorem mon_one {ι : Type*} (i : ι) (x : ι → F) :
    monomial (mone i) x = x i := by simp [monomial, mone]

@[simp] private theorem mon_two {ι : Type*} [DecidableEq ι] (i j : ι) (x : ι → F) :
    monomial (mtwo i j) x = x i * x j := by
  by_cases h : i = j
  · subst j
    simp [monomial, mtwo, mul_self_bit]
  · simp [monomial, mtwo, h]

private theorem mon_mem {ι : Type*} (s : Mon ι) : monomial s ∈ quadratic ι :=
  Submodule.subset_span (Set.mem_range_self s)

theorem monomial_independent {ι : Type*} [Fintype ι] :
    LinearIndependent F (@monomial ι) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw s
  have eval (t : Mon ι) : (∑ u : Mon ι, if u.val ⊆ t.val then w u else 0) = 0 := by
    let x : ι → F := fun i => if i ∈ t.val then 1 else 0
    have hm (u : Mon ι) : monomial u x = if u.val ⊆ t.val then 1 else 0 := by
      by_cases h : u.val ⊆ t.val
      · rw [if_pos h]
        exact prod_eq_one fun i hi => if_pos (h hi)
      · rw [if_neg h]
        obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
        exact prod_eq_zero hi (if_neg hit)
    have he := congrFun hw x
    simpa [Pi.smul_apply, smul_eq_mul, hm, mul_ite] using he
  induction hs : s.val.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have he := eval s
    rw [sum_eq_single s] at he
    · simpa using he
    · intro t _ ht
      split_ifs with h
      · exact ih t.val.card (hs ▸ card_lt_card ⟨h, fun h' =>
          ht (Subtype.ext (Subset.antisymm h h'))⟩) t rfl
      · rfl
    · simp

private noncomputable def monEquiv (ι : Type*) :
    Mon ι ≃ ({s : Finset ι // s.card = 0} ⊕ {s : Finset ι // s.card = 1} ⊕
      {s : Finset ι // s.card = 2}) := by
  classical
  refine (Equiv.ofBijective (Sum.elim (fun t => ⟨t.val, by omega⟩)
    (Sum.elim (fun t => ⟨t.val, by omega⟩) (fun t => ⟨t.val, by omega⟩))) ?_).symm
  constructor
  · intro a b h
    have he := congrArg Subtype.val h
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    all_goals
      change _ = _ at he
      first
      | exact congrArg Sum.inl (Subtype.ext he)
      | exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext he)
      | exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext he)
      | have ha := a.prop
        have hb := b.prop
        change a.val = b.val at he
        rw [he] at ha
        omega
  · rintro ⟨s,hs⟩
    have hh : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hh with h | h | h
    · exact ⟨Sum.inl ⟨s,h⟩,rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨s,h⟩),rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨s,h⟩),rfl⟩

theorem quadratic_finrank (ι : Type*) [Fintype ι] :
    Module.finrank F (quadratic ι) = 1 + Fintype.card ι + (Fintype.card ι).choose 2 := by
  classical
  rw [quadratic, finrank_span_eq_card monomial_independent, Fintype.card_congr (monEquiv ι)]
  simp [Fintype.card_finset_len, add_assoc]

abbrev Pair (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
/-- Constant, linear coordinates, diagonal norms, and two cross terms per coordinate pair. -/
abbrev Index (r : ℕ) := Unit ⊕ (Fin r × Fin 2) ⊕ Fin r ⊕ (Pair r × Fin 2)

theorem index_card (r : ℕ) : Fintype.card (Index r) = r^2 + 2*r + 1 := by
  have hp : Fintype.card (Pair r) = r.choose 2 := by
    rw [Fintype.subtype_card]
    simpa only [Fintype.card_fin] using
      (Fintype.card_product_filter_lt (α := Fin r))
  simp [hp]
  have h'' : 2 * r.choose 2 = r * (r-1) := by
    rw [mul_comm 2, Nat.choose_two_right, Nat.div_mul_cancel]
    exact (Nat.even_mul_pred_self r).two_dvd
  cases r <;> simp at *
  all_goals nlinarith

private def key {r : ℕ} : Index r → Mon (Fin r × Fin 2)
  | .inl _ => mzero
  | .inr (.inl i) => mone i
  | .inr (.inr (.inl i)) => mtwo (i,0) (i,1)
  | .inr (.inr (.inr (⟨(i,j),_⟩,b))) =>
      if b = 0 then mtwo (i,1) (j,0) else mtwo (i,0) (j,0)

/-- The extra monomials in each invariant after restricting to `y=0`.
Writing the coordinate pair as `a + bω` and `c + dω`, the norm is `ab+a+b`
and the two cross terms are `bc+ad` and `ac+ad+bd`. -/
private def tail {r : ℕ} : Index r → List (Mon (Fin r × Fin 2))
  | .inl _ => []
  | .inr (.inl _) => []
  | .inr (.inr (.inl i)) => [mone (i,0), mone (i,1)]
  | .inr (.inr (.inr (⟨(i,j),_⟩,b))) =>
      if b = 0 then [mtwo (i,0) (j,1)] else [mtwo (i,0) (j,1), mtwo (i,1) (j,1)]

private def seedX {r : ℕ} (i : Index r) (x : X r) : F :=
  monomial (key i) x + ((tail i).map fun s => monomial s x).sum

/-- The linear coordinates need mixed terms with `y`; the other generators are unchanged. -/
def seed {r : ℕ} (i : Index r) (v : V r) : F :=
  let x : X r := fun j => v (some j)
  seedX i x + match i with
  | .inr (.inl j) => v none * (rot (rot x) j - x j)
  | _ => 0

theorem seed_edge {r : ℕ} (i : Index r) (x : X r) :
    seed i (vertex 0 x) = seed i (vertex 1 (rot x)) := by
  rcases i with _ | (j | (j | ⟨⟨⟨i,j⟩,h⟩, b⟩))
  · simp [seed,seedX,key,tail]
  · simp [seed,seedX,key,tail,vertex,rot3]
  · simp [seed,seedX,key,tail,vertex,rot]
    generalize x (j,0) = a, x (j,1) = b
    decide +revert
  · fin_cases b <;> simp [seed,seedX,key,tail,vertex,rot]
    all_goals generalize x (i,0) = a, x (i,1) = b, x (j,0) = c, x (j,1) = d
    all_goals decide +revert

private theorem mtwo_eq {ι : Type*} [DecidableEq ι] (a b c d : ι) :
    mtwo a b = mtwo c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [mtwo, Subtype.mk.injEq, ← Finset.coe_inj, Finset.coe_insert,
    Finset.coe_singleton, Set.pair_eq_pair_iff]

private theorem key_injective {r : ℕ} : Function.Injective (@key r) := by
  intro i j h
  rcases i with _ | (a | (a | ⟨⟨⟨a,b⟩,hab⟩, u⟩))
  all_goals rcases j with _ | (c | (c | ⟨⟨⟨c,d⟩,hcd⟩, v⟩))
  all_goals first | fin_cases u | skip
  all_goals first | fin_cases v | skip
  all_goals try have hab' : a ≠ b := ne_of_lt hab
  all_goals try have hcd' : c ≠ d := ne_of_lt hcd
  all_goals try rfl
  all_goals
    try
      have he := congrArg (fun s : Mon (Fin r × Fin 2) => s.val.card) h
      simp [key, mzero, mone, mtwo, *] at he
      done
  all_goals simp [key, mtwo_eq, mone, Prod.mk.injEq] at h <;> simp_all <;> grind

private theorem key_not_mem_tail {r : ℕ} (i j : Index r)
    (hdeg : (key i).val.card ≠ 1) : key i ∉ tail j := by
  rcases j with _ | (_ | (c | ⟨⟨⟨c,d⟩,hcd⟩, v⟩))
  · simp [tail]
  · simp [tail]
  · intro hx
    simp [tail] at hx
    rcases hx with hx | hx <;> exact hdeg (by simp [hx,mone])
  · have hcd' : c ≠ d := ne_of_lt hcd
    rcases i with _ | (a | (a | ⟨⟨⟨a,b⟩,hab⟩, u⟩))
    all_goals first | fin_cases u | skip
    all_goals fin_cases v
    all_goals try have hab' : a ≠ b := ne_of_lt hab
    all_goals
      simp [key,tail]
    all_goals try constructor
    all_goals
      intro hh
      try
        have he := congrArg (fun s : Mon (Fin r × Fin 2) => s.val.card) hh
        simp [mzero,mone,mtwo, *] at he
        done
    all_goals simp [mtwo_eq,Prod.mk.injEq] at hh <;> grind

private def coeff {ι : Type*} [DecidableEq ι] (s : Mon ι) : Mon ι → F :=
  fun t => if s = t then 1 else 0

private def seedCoeff {r : ℕ} (i : Index r) : Mon (Fin r × Fin 2) → F :=
  coeff (key i) + ((tail i).map coeff).sum

private theorem sum_monomial_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Mon ι) (x : ι → F) :
    (∑ t, coeff s t * monomial t x) = monomial s x := by
  classical
  simp only [coeff, ite_mul, one_mul, zero_mul, eq_comm]
  simp

private theorem seedX_expansion {r : ℕ} (i : Index r) (x : X r) :
    seedX i x = ∑ t, seedCoeff i t * monomial t x := by
  unfold seedX seedCoeff
  simp only [Pi.add_apply, add_mul, sum_add_distrib, sum_monomial_coeff]
  generalize tail i = l
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,add_mul,sum_add_distrib,
      sum_monomial_coeff]
    rw [add_right_inj] at ih
    rw [ih]

theorem seed_independent (r : ℕ) : LinearIndependent F (@seed r) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have he (t : Mon (Fin r × Fin 2)) : (∑ j, w j * seedCoeff j t) = 0 := by
    refine (Fintype.linearIndependent_iff.mp monomial_independent) (fun t => ∑ j, w j * seedCoeff j t) ?_ t
    ext x
    have hx := congrFun hw (vertex 0 x)
    change (∑ j, w j • seed j) (vertex 0 x) = 0 at hx
    have hv (j : Index r) : seed j (vertex 0 x) = seedX j x := by
      rcases j with _ | (_ | (_ | _)) <;> simp [seed, vertex]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, seedX_expansion] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, ← mul_assoc] at hx
    rw [Finset.sum_comm]
    exact hx
  have htail (j : Index r) (t : Mon (Fin r × Fin 2)) (ht : t ∉ tail j) :
      seedCoeff j t = coeff (key j) t := by
    unfold seedCoeff
    simp only [Pi.add_apply]
    suffices hh : ∀ l : List (Mon (Fin r × Fin 2)), t ∉ l →
        ((l.map coeff).sum) t = 0 from by rw [hh _ ht, add_zero]
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hh
      simp only [List.mem_cons, not_or] at hh
      simp [ih hh.2, coeff, Ne.symm hh.1]
  have hcoeff (i : Index r) (hh : ∀ j, key i ∈ tail j → w j = 0) : w i = 0 := by
    have hi := he (key i)
    calc
      w i = ∑ j : Index r, w j * coeff (key j) (key i) := by
        simp [coeff, key_injective.eq_iff]
      _ = ∑ j : Index r, w j * seedCoeff j (key i) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : key i ∈ tail j
        · simp [hh j h]
        · rw [htail j _ h]
      _ = 0 := hi
  have hhigh (j : Index r) (h : (key j).val.card ≠ 1) : w j = 0 :=
    hcoeff j fun k hk => (key_not_mem_tail j k h hk).elim
  apply hcoeff
  intro j hj
  rcases j with _ | (_ | (j | ⟨⟨⟨a,b⟩,hab⟩,u⟩))
  · simp [tail] at hj
  · simp [tail] at hj
  · apply hhigh
    simp [key,mtwo]
  · apply hhigh
    fin_cases u <;> simp [key,mtwo,hab.ne]

private theorem const_mem {ι : Type*} :
    (fun _ : ι → F => (1 : F)) ∈ quadratic ι := by
  convert mon_mem (ι := ι) mzero using 1
  ext
  simp

private theorem coord_mem {ι : Type*} (i : ι) :
    (fun x : ι → F => x i) ∈ quadratic ι := by
  convert mon_mem (mone i) using 1
  ext
  simp

private theorem prod_mem {ι : Type*} [DecidableEq ι] (i j : ι) :
    (fun x : ι → F => x i * x j) ∈ quadratic ι := by
  convert mon_mem (mtwo i j) using 1
  ext
  simp

theorem seed_mem {r : ℕ} (i : Index r) :
    seed i ∈ quadratic (Option (Fin r × Fin 2)) := by
  let Q := quadratic (Option (Fin r × Fin 2))
  rcases i with _ | (⟨i,b⟩ | (i | ⟨⟨⟨i,j⟩,_⟩,b⟩))
  · convert const_mem using 1
    ext
    simp [seed,seedX,key,tail]
  · fin_cases b
    · have h := Q.add_mem (coord_mem (some (i,0))) (prod_mem none (some (i,1)))
      convert h using 1
      ext v
      simp [seed,seedX,key,tail,rot,add_sub_cancel_left]
    · have h := Q.add_mem (coord_mem (some (i,1)))
        (Q.add_mem (prod_mem none (some (i,0))) (prod_mem none (some (i,1))))
      convert h using 1
      ext v
      simp [seed,seedX,key,tail,rot]
      ring
  · have h := Q.add_mem (prod_mem (some (i,0)) (some (i,1)))
      (Q.add_mem (coord_mem (some (i,0))) (coord_mem (some (i,1))))
    convert h using 1
    ext
    simp [seed,seedX,key,tail]
  · fin_cases b
    · have h := Q.add_mem (prod_mem (some (i,1)) (some (j,0)))
          (prod_mem (some (i,0)) (some (j,1)))
      convert h using 1
      ext
      simp [seed,seedX,key,tail]
    · have h := Q.add_mem (prod_mem (some (i,0)) (some (j,0)))
          (Q.add_mem (prod_mem (some (i,0)) (some (j,1))) (prod_mem (some (i,1)) (some (j,1))))
      convert h using 1
      ext
      simp [seed,seedX,key,tail]

/-- The subspace of quadratic functions constant on every displayed edge. -/
def edgeSpace {r : ℕ} (e : V r → V r) : Submodule F (quadratic (Option (Fin r × Fin 2))) where
  carrier := {f | ∀ x : X r, f.val (e (vertex 0 x)) = f.val (e (vertex 1 (rot x)))}
  zero_mem' := fun _ => rfl
  add_mem' := fun hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := fun c _ hf x => congrArg (c * ·) (hf x)

set_option maxHeartbeats 1000000 in
theorem seed_finrank_lower (r : ℕ) :
    r^2 + 2*r + 1 ≤ Module.finrank F (edgeSpace (r := r) id) := by
  rw [← index_card]
  let f (i : Index r) : edgeSpace (r := r) id := ⟨⟨seed i, seed_mem i⟩, seed_edge i⟩
  have hf : LinearIndependent F f := by
    apply LinearIndependent.of_comp ((quadratic (Option (Fin r × Fin 2))).subtype.comp
      (edgeSpace (r := r) id).subtype)
    exact seed_independent r
  exact hf.fintype_card_le_finrank

theorem ambient_finrank (r : ℕ) :
    Module.finrank F (quadratic (Option (Fin r × Fin 2))) = 2*r^2 + 3*r + 2 := by
  rw [quadratic_finrank]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have h : (r * 2 + 1) * (r * 2) = 2 * (2*r^2 + r) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by decide)]
  ring

private def feature {ι : Type*} (i : Option ι) (v : ι → F) : F :=
  i.elim 1 v

private theorem feature_product_mem {ι : Type*} [DecidableEq ι] (i j : Option ι) :
    (fun v => feature i v * feature j v) ∈ quadratic ι := by
  cases i <;> cases j
  · simpa [feature] using (const_mem (ι := ι))
  · simpa [feature] using coord_mem _
  · simpa [feature] using coord_mem _
  · exact prod_mem _ _

private theorem affine_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (ι → F) ≃ᵃ[F] (ι → F)) (i : ι) (v : ι → F) :
    e v i = ∑ j : Option ι, (j.elim (e 0 i) fun k => e.linear (Pi.single k 1) i) * feature j v := by
  have hv : (∑ k : ι, v k • Pi.single k (1 : F)) = v := by
    ext j
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have he : e v = e.linear v + e 0 := by
    simpa using e.map_vadd (0 : ι → F) v
  have hs := congrArg (fun x : ι → F => e.linear x i) hv
  change e.linear (∑ k : ι, v k • Pi.single k (1 : F)) i = e.linear v i at hs
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  rw [he, Fintype.sum_option]
  simp only [Pi.add_apply, feature, Option.elim_none, Option.elim_some, mul_one, ← hs]
  simp only [mul_comm, add_comm]

private theorem affine_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (ι → F) ≃ᵃ[F] (ι → F)) (i j : ι) :
    (fun v => e v i * e v j) ∈ quadratic ι := by
  let a (k : ι) (u : Option ι) : F := u.elim (e 0 k) fun t => e.linear (Pi.single t 1) k
  have h := (quadratic ι).sum_mem (fun u (_ : u ∈ (univ : Finset (Option ι))) =>
    (quadratic ι).sum_mem (fun w (_ : w ∈ (univ : Finset (Option ι))) =>
      (quadratic ι).smul_mem (a i u * a j w) (feature_product_mem u w)))
  convert h using 1
  ext v
  rw [affine_coord e i v, affine_coord e j v, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  dsimp [a]
  ring

theorem quadratic_affine {ι : Type*} [Fintype ι] (e : (ι → F) ≃ᵃ[F] (ι → F))
    {f : (ι → F) → F} (hf : f ∈ quadratic ι) : f ∘ e ∈ quadratic ι := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨s,hs⟩,rfl⟩ := hg
    have h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases h with h | h | h
    · obtain rfl := card_eq_zero.mp h
      simpa [Function.comp_def,monomial] using (const_mem (ι := ι))
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      have he := affine_product e i i
      simpa [Function.comp_def,monomial,mul_self_bit] using he
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
      simpa [Function.comp_def,monomial,hij] using affine_product e i j
  | zero => exact (quadratic ι).zero_mem
  | add _ _ _ _ hf hg => exact (quadratic ι).add_mem hf hg
  | smul c _ _ hf => exact (quadratic ι).smul_mem c hf

abbrev Q (r : ℕ) := quadratic (Option (Fin r × Fin 2))

private def transport {r : ℕ} (e : V r ≃ᵃ[F] V r) :
    edgeSpace (r := r) id →ₗ[F] edgeSpace (r := r) e where
  toFun f := ⟨⟨f.val.val ∘ e.symm, quadratic_affine e.symm f.val.prop⟩, by
    intro x
    simpa only [Function.comp_apply, AffineEquiv.symm_apply_apply, id_eq] using f.prop x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem conjugate_finrank_lower {r : ℕ} (e : V r ≃ᵃ[F] V r) :
    r^2 + 2*r + 1 ≤ Module.finrank F (edgeSpace (r := r) e) := by
  apply (seed_finrank_lower r).trans
  apply LinearMap.finrank_le_finrank_of_injective (f := transport e)
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  ext x
  have hh := congrArg (fun a : edgeSpace e => a.val.val (e x)) h
  simpa [transport] using hh

theorem common_finrank_lower {r : ℕ} (e₁ e₂ : V r ≃ᵃ[F] V r) :
    r ≤ Module.finrank F (edgeSpace (r := r) e₁ ⊓ edgeSpace (r := r) e₂ : Submodule F (Q r)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (edgeSpace (r := r) e₁) (edgeSpace (r := r) e₂)
  have hsup := Submodule.finrank_le (edgeSpace (r := r) e₁ ⊔ edgeSpace (r := r) e₂)
  rw [ambient_finrank] at hsup
  have h₁ := conjugate_finrank_lower e₁
  have h₂ := conjugate_finrank_lower e₂
  generalize Module.finrank F (↥(edgeSpace (r := r) e₁ ⊓ edgeSpace (r := r) e₂)) = k at h ⊢
  omega

theorem common_nonconstant {r : ℕ} (hr : 2 ≤ r) (e₁ e₂ : V r ≃ᵃ[F] V r) :
    ∃ f : (edgeSpace (r := r) e₁ ⊓ edgeSpace (r := r) e₂ : Submodule F (Q r)),
      ∃ x, f.val.val x ≠ f.val.val 0 := by
  classical
  by_contra! h
  let S : Submodule F (Q r) := edgeSpace (r := r) e₁ ⊓ edgeSpace (r := r) e₂
  let ev : S →ₗ[F] F := ⟨⟨fun f => f.val.val 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hi : Function.Injective ev := by
    intro f g he
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (h f x).trans (he.trans (h g x).symm)
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hc
  have hd := common_finrank_lower e₁ e₂
  change Module.finrank F S ≤ 1 at hc
  change r ≤ Module.finrank F S at hd
  omega

private def second {ι : Type*} (f : (ι → F) → F) (a b x : ι → F) : F :=
  f (x + b + a) - f (x + b) - (f (x + a) - f x)

private theorem second_constant {ι : Type*} (f : (ι → F) → F)
    (hf : f ∈ quadratic ι) (a b x t : ι → F) :
    second f a b x = second f a b t := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨s,hs⟩,rfl⟩ := hg
    have h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases h with h | h | h
    · obtain rfl := card_eq_zero.mp h
      simp [second,monomial]
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [second,monomial]
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
      simp [second,monomial,hij]
      ring
  | zero => simp [second]
  | add p q _ _ hp hq =>
    simp only [second,Pi.add_apply] at *
    linear_combination hp + hq
  | smul c p _ hp =>
    simp only [second,Pi.smul_apply,smul_eq_mul] at *
    linear_combination c * hp

/-- Each fiber of a nonconstant quadratic function contains at least a quarter of the cube. -/
theorem quadratic_fiber_lower {ι : Type*} [Fintype ι] (f : (ι → F) → F)
    (hf : f ∈ quadratic ι) (hn : ∃ a, f a ≠ f 0) (c : F) :
    Nat.card (ι → F) ≤ 4 * Nat.card {x // f x = c} := by
  classical
  obtain ⟨a, ha⟩ := hn
  let d (x : ι → F) := f (x + a) - f x
  have hd : d 0 ≠ 0 := by simpa [d, sub_eq_zero] using ha
  have hs : ∃ b : ι → F, ∀ x, d x ≠ 0 ∨ d (x+b) ≠ 0 := by
    by_cases h : ∀ t, d t = d 0
    · exact ⟨0, fun x => Or.inl (h x ▸ hd)⟩
    · push Not at h
      obtain ⟨b, hb⟩ := h
      refine ⟨b, fun x => ?_⟩
      have he : d (x+b) - d x = d b - d 0 := by
        simpa [d, second] using second_constant f hf a b x 0
      by_contra! hz
      exact hb (sub_eq_zero.mp (by simpa [hz.1,hz.2] using he.symm))
  obtain ⟨b, hb⟩ := hs
  let shifts : Fin 4 → (ι → F) := ![0,a,b,b+a]
  have hit (x : ι → F) : ∃ k, f (x + shifts k) = c := by
    have cover (p q : F) (h : p ≠ q) : p = c ∨ q = c := by
      rcases bit p with hp | hp <;> rcases bit q with hq | hq <;>
        rcases bit c with hc | hc <;> simp_all
    rcases hb x with h | h
    · rcases cover _ _ (Ne.symm (sub_ne_zero.mp h)) with h₀ | h₁
      · exact ⟨0, by simpa [shifts] using h₀⟩
      · exact ⟨1, by simpa [shifts] using h₁⟩
    · rcases cover _ _ (Ne.symm (sub_ne_zero.mp h)) with h₀ | h₁
      · exact ⟨2, by simpa [shifts] using h₀⟩
      · exact ⟨3, by simpa [shifts, add_assoc] using h₁⟩
  let g (x : ι → F) : Fin 4 × {x // f x = c} :=
    ⟨(hit x).choose, ⟨x + shifts (hit x).choose, (hit x).choose_spec⟩⟩
  have hg : Function.Injective g := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun a : Fin 4 × {x // f x = c} => a.2.val) h
    change (hit x).choose = (hit y).choose at h₁
    change x + shifts (hit x).choose = y + shifts (hit y).choose at h₂
    rw [h₁] at h₂
    exact add_right_cancel h₂
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective g hg

/-- The two sets of oriented seed edges. Equivalence closure includes reversal and paths. -/
def twoEdges {r : ℕ} (e₁ e₂ : V r ≃ᵃ[F] V r) (u v : V r) : Prop :=
  (∃ x, u = e₁ (vertex 0 x) ∧ v = e₁ (vertex 1 (rot x))) ∨
  (∃ x, u = e₂ (vertex 0 x) ∧ v = e₂ (vertex 1 (rot x)))

theorem component_bound {r : ℕ} (hr : 2 ≤ r) (e₁ e₂ : V r ≃ᵃ[F] V r) (u : V r) :
    4 * Nat.card {v // Relation.EqvGen (twoEdges e₁ e₂) u v} ≤ 3 * Nat.card (V r) := by
  classical
  obtain ⟨p, hp⟩ := common_nonconstant hr e₁ e₂
  let f : V r → F := p.val.val
  have hf : f ∈ Q r := p.val.prop
  have ⟨h₁, h₂⟩ := Submodule.mem_inf.mp p.prop
  have same {v w : V r} (h : Relation.EqvGen (twoEdges e₁ e₂) v w) : f v = f w := by
    induction h with
    | rel _ _ h =>
      rcases h with ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
      · exact h₁ x
      · exact h₂ x
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hh := quadratic_fiber_lower f hf hp (1 - f u)
  let P (v : V r) : Prop := f v = f u
  have he : {v : V r // ¬ P v} ≃ {v : V r // f v = 1 - f u} :=
    Equiv.subtypeEquivRight fun v => by
      change (f v ≠ f u) ↔ _
      rcases bit (f v) with h | h <;> rcases bit (f u) with h' | h' <;> simp [h,h']
  rw [← Nat.card_congr he] at hh
  have hc : Nat.card {v : V r // Relation.EqvGen (twoEdges e₁ e₂) u v} ≤
      Nat.card {v : V r // P v} :=
    Nat.card_le_card_of_injective
      (fun v => (⟨v.val,(same v.prop).symm⟩ : {v : V r // P v}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {v : V r // P v} => z.val) h))
  simp only [Nat.card_eq_fintype_card] at hh hc ⊢
  rw [Fintype.card_subtype_compl] at hh
  have hP := Fintype.card_subtype_le P
  change Fintype.card (V r) ≤
    4 * (Fintype.card (V r) - Fintype.card {v : V r // P v}) at hh
  omega

end HelfgottHermitian
