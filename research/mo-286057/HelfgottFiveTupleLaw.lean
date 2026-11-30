import MatchingUniformImage
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! The affine seed/translation law on ordered tuples of at most five vertices. -/

namespace HelfgottFiveTupleLaw

open MatchingConfigurationLaw
open scoped BigOperators Classical
open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def mass (w : Matching V → ℚ) (P : Matching V → Prop) : ℚ :=
  ∑ B, if P B then w B else 0

private theorem mass_congr (w : Matching V → ℚ) {P Q : Matching V → Prop}
    (h : ∀ B, P B ↔ Q B) : mass w P = mass w Q := by
  unfold mass
  exact sum_congr rfl fun B _ => by rw [propext (h B)]

private theorem mass_compl_inter (w : Matching V → ℚ) (P Q : Matching V → Prop) :
    mass w (fun B => P B ∧ ¬ Q B) = mass w P - mass w (fun B => P B ∧ Q B) := by
  unfold mass
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun B _ => by by_cases p : P B <;> by_cases q : Q B <;> simp [p,q]

abbrev EdgeEvent (a b : V) (B : Matching V) := B.val a = b

/-- Agreement on the empty, one-edge, and disjoint two-edge events gives agreement
on the full joint law of every pattern on up to five labels. -/
theorem patterns_of_moments (w u : Matching V → ℚ)
    (h₀ : ∑ B, w B = ∑ B, u B)
    (h₁ : ∀ a b : V, a ≠ b → mass w (EdgeEvent a b) = mass u (EdgeEvent a b))
    (h₂ : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      mass w (fun B => EdgeEvent a b B ∧ EdgeEvent c d B) =
      mass u (fun B => EdgeEvent a b B ∧ EdgeEvent c d B))
    {t : ℕ} (ht : t ≤ 5) (x y : Marked V t) (R : Matching V) :
    mass w (fun B => samePattern R B x y) = mass u (fun B => samePattern R B x y) := by
  classical
  let E := {e : Fin t × Fin t // e.1 < e.2}
  let hit (B : Matching V) (e : E) := B.val (y.embedding e.val.1) = y.embedding e.val.2
  have symm (B : Matching V) (a b : V) : B.val a = b ↔ B.val b = a :=
    ⟨fun h => h ▸ B.property.1 a, fun h => h ▸ B.property.1 b⟩
  have clash (B : Matching V) {e f : E} (he : hit B e) (hf : hit B f)
      (s z : Bool) :
      (if s then e.val.1 else e.val.2) = (if z then f.val.1 else f.val.2) →
        e = f ∧ s = z := by
    have h₁ := e.property
    have h₂ := f.property
    have he' := (symm B _ _).mp he
    have hf' := (symm B _ _).mp hf
    cases s <;> cases z <;> simp only [Bool.false_eq_true, if_false, if_true] <;> intro h
    · have k := y.embedding.injective (he'.symm.trans ((congrArg (B.val ∘ y.embedding) h).trans hf'))
      exact ⟨Subtype.ext (Prod.ext k h), trivial⟩
    · have k := y.embedding.injective (he'.symm.trans ((congrArg (B.val ∘ y.embedding) h).trans hf))
      exfalso
      omega
    · have k := y.embedding.injective (he.symm.trans ((congrArg (B.val ∘ y.embedding) h).trans hf'))
      exfalso
      omega
    · have k := y.embedding.injective (he.symm.trans ((congrArg (B.val ∘ y.embedding) h).trans hf))
      exact ⟨Subtype.ext (Prod.ext h k), trivial⟩
  let inc (S : Finset E) (B : Matching V) := ∀ e ∈ S, hit B e
  have incl (S : Finset E) : mass w (inc S) = mass u (inc S) := by
    by_cases h : ∃ B, inc S B
    · obtain ⟨B, hB⟩ := h
      let emb : (↥S × Bool) ↪ Fin t :=
        ⟨fun (e,s) => if s then e.val.val.1 else e.val.val.2, by
          rintro ⟨e,s⟩ ⟨f,z⟩ h
          obtain ⟨h₁,h₂⟩ := clash B (hB e e.property) (hB f f.property) s z h
          exact Prod.ext (Subtype.ext h₁) h₂⟩
      have hc := Fintype.card_le_of_embedding emb
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin] at hc
      have hs : S.card ≤ 2 := by omega
      interval_cases hS : S.card
      · have h := card_eq_zero.mp hS
        simpa [h, inc, mass] using h₀
      · obtain ⟨e, rfl⟩ := card_eq_one.mp hS
        simpa [inc, hit] using h₁ (y.embedding e.val.1) (y.embedding e.val.2)
          (fun h => e.property.ne (y.embedding.injective h))
      · obtain ⟨e, f, hn, rfl⟩ := card_eq_two.mp hS
        have hE := hB e (by simp)
        have hF := hB f (by simp)
        have cross (s z : Bool) :
            y.embedding (if s then e.val.1 else e.val.2) ≠
              y.embedding (if z then f.val.1 else f.val.2) :=
          fun h => hn (clash B hE hF s z (y.embedding.injective h)).1
        simpa [inc, hit] using h₂
          (fun h => e.property.ne (y.embedding.injective h))
          (cross true true) (cross true false) (cross false true) (cross false false)
          (fun h => f.property.ne (y.embedding.injective h))
    · simp [mass, not_exists.mp h]
  have polarized (S T : Finset E) :
      mass w (fun B => inc S B ∧ ∀ e ∈ T, ¬ hit B e) =
      mass u (fun B => inc S B ∧ ∀ e ∈ T, ¬ hit B e) := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa using incl S
    | @insert e T he ih =>
      have split (v : Matching V → ℚ) :
          mass v (fun B => inc S B ∧ ∀ f ∈ insert e T, ¬ hit B f) =
          mass v (fun B => inc S B ∧ ∀ f ∈ T, ¬ hit B f) -
          mass v (fun B => inc (insert e S) B ∧ ∀ f ∈ T, ¬ hit B f) := by
        let P (B : Matching V) := inc S B ∧ ∀ f ∈ T, ¬ hit B f
        have hleft : mass v (fun B => inc S B ∧ ∀ f ∈ insert e T, ¬ hit B f) =
            mass v (fun B => P B ∧ ¬ hit B e) := mass_congr v fun B => by
          simp only [P, forall_mem_insert]
          tauto
        have hright : mass v (fun B => inc (insert e S) B ∧ ∀ f ∈ T, ¬ hit B f) =
            mass v (fun B => P B ∧ hit B e) := mass_congr v fun B => by
          simp only [P, inc, forall_mem_insert]
          tauto
        rw [hleft, hright, mass_compl_inter]
      rw [split, split, ih S, ih (insert e S)]
  let good : E → Prop := fun e => R.val (x.embedding e.val.1) = x.embedding e.val.2
  have eqpat (B : Matching V) :
      samePattern R B x y ↔
      inc (univ.filter good) B ∧ ∀ e ∈ univ.filter (fun e => ¬ good e), ¬ hit B e := by
    simp only [inc, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun e he => (h _ _).mp he, fun e he hf => he ((h _ _).mpr hf)⟩
    · rintro ⟨hpos, hneg⟩ i j
      have aux (i j : Fin t) (h : i < j) :
          R.val (x.embedding i) = x.embedding j ↔ B.val (y.embedding i) = y.embedding j := by
        let e : E := ⟨(i,j), h⟩
        exact ⟨hpos e, fun hb => by by_contra hn; exact hneg e hn hb⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact aux i j h
      · simp [R.property.2, B.property.2]
      · exact (symm R _ _).trans ((aux j i h).trans (symm B _ _))
  rw [mass_congr w eqpat, mass_congr u eqpat]
  exact polarized _ _


private def relabelEquiv (g : Equiv.Perm V) : Equiv.Perm (Matching V) :=
  ⟨fun B => g • B, fun B => g⁻¹ • B, inv_smul_smul g, smul_inv_smul g⟩

omit [Fintype V] [DecidableEq V] in
private theorem edge_relabel (g : Equiv.Perm V) (B : Matching V) (a b : V) :
    EdgeEvent (g a) (g b) (g • B) ↔ EdgeEvent a b B := by
  change g (B.val (g.symm (g a))) = g b ↔ _
  rw [Equiv.symm_apply_apply, g.injective.eq_iff]

omit [DecidableEq V] in
private theorem all_conjugate (R B : Matching V) : ∃ g : Equiv.Perm V, g • R = B := by
  classical
  obtain ⟨e, he⟩ := MatchingUniformImage.pairModel R.property.1 R.property.2
  obtain ⟨f, hf⟩ := MatchingUniformImage.pairModel B.property.1 B.property.2
  have hc : Fintype.card (Quotient (MatchingUniformImage.pairSetoid R.property.1)) =
      Fintype.card (Quotient (MatchingUniformImage.pairSetoid B.property.1)) := by
    have h := Fintype.card_congr (e.trans f.symm)
    simp only [Fintype.card_prod, Fintype.card_bool] at h
    omega
  let k := Fintype.equivOfCardEq hc
  let g := e.symm.trans ((Equiv.prodCongr k (Equiv.refl Bool)).trans f)
  have intertwine (a : V) : g (R.val a) = B.val (g a) := by
    obtain ⟨⟨q,b⟩, rfl⟩ := e.surjective a
    simp [g, ← he, ← hf, MatchingCyclePartition.red]
  refine ⟨g, Subtype.ext (funext fun v => ?_)⟩
  change g (R.val (g.symm v)) = B.val v
  rw [intertwine, g.apply_symm_apply]

/-- Constant single-edge and disjoint-edge-pair moments suffice for the same
transporter law to have uniform marginals at every strength up to five. -/
theorem exact_of_moments (R : Matching V) (w : Matching V → ℚ)
    (hw : ∑ B, w B = 1) (p q : ℚ)
    (h₁ : ∀ a b : V, a ≠ b → mass w (EdgeEvent a b) = p)
    (h₂ : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      mass w (fun B => EdgeEvent a b B ∧ EdgeEvent c d B) = q)
    {t : ℕ} (ht : t ≤ 5) (x y : Marked V t) :
    (∑ g : Equiv.Perm V, if g • x = y then MatchingPermutationLaw.lift R w g else 0) =
      1 / ((Fintype.card V).descFactorial t : ℚ) := by
  classical
  apply exact_tuple R w (fun B _ => all_conjugate R B) hw x y
  intro y z
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair y.embedding z.embedding
    y.embedding.injective z.embedding.injective
  let u (B : Matching V) := w (g • B)
  have mass_u (P : Matching V → Prop) :
      mass u P = mass w (fun B => P (g⁻¹ • B)) := by
    unfold mass
    refine Fintype.sum_equiv (relabelEquiv g) _ _ fun B => ?_
    change (if P B then w (g • B) else 0) = if P (g⁻¹ • (g • B)) then w (g • B) else 0
    rw [inv_smul_smul]
  have hzero : ∑ B, w B = ∑ B, u B :=
    (Fintype.sum_equiv (relabelEquiv g) u w (fun _ => rfl)).symm
  have transport (B : Matching V) (a b : V) :
      EdgeEvent a b (g⁻¹ • B) ↔ EdgeEvent (g a) (g b) B := by
    simpa using (edge_relabel g (g⁻¹ • B) a b).symm
  have h₁' (a b : V) (hab : a ≠ b) : mass w (EdgeEvent a b) = mass u (EdgeEvent a b) := by
    rw [mass_u, mass_congr w (fun B => transport B a b), h₁ _ _ hab, h₁ _ _ (g.injective.ne hab)]
  have h₂' {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      mass w (fun B => EdgeEvent a b B ∧ EdgeEvent c d B) =
        mass u (fun B => EdgeEvent a b B ∧ EdgeEvent c d B) := by
    rw [mass_u, mass_congr w (fun B => (transport B a b).and (transport B c d)),
      h₂ hab hac had hbc hbd hcd, h₂ (g.injective.ne hab) (g.injective.ne hac)
        (g.injective.ne had) (g.injective.ne hbc) (g.injective.ne hbd) (g.injective.ne hcd)]
  change mass w (fun B => samePattern R B x y) = mass w (fun B => samePattern R B x z)
  rw [patterns_of_moments w u hzero h₁' h₂' ht x y R, mass_u]
  apply mass_congr
  intro B
  unfold samePattern
  simp only [transport, hg]


private theorem mass_partition_edge (w : Matching V → ℚ) {a b c : V}
    (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ d ∈ (univ.erase a |>.erase b |>.erase c),
      mass w (fun B => EdgeEvent a b B ∧ EdgeEvent c d B)) = mass w (EdgeEvent a b) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro B _
  by_cases h : EdgeEvent a b B
  · change B.val a = b at h
    have ha : B.val c ≠ a := fun he => hbc (h.symm.trans (he ▸ B.property.1 c))
    have hb : B.val c ≠ b := fun he => hac (B.property.1.injective (h.trans he.symm))
    simp [EdgeEvent, h, ha, hb, B.property.2 c]
  · simp [h]

private theorem edge_sum (w : Matching V → ℚ) (a : V) :
    (∑ b ∈ univ.erase a, mass w (EdgeEvent a b)) = ∑ B, w B := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  exact sum_congr rfl fun B _ => by simp [EdgeEvent, eq_comm (a := B.val a), (B.property.2 a).symm]

section Binary

variable [AddCommGroup V] [Module (ZMod 2) V]
local notation "N" => Fintype.card V
local notation "F" => ZMod 2
local notation "AGL" => V ≃ᵃ[F] V

omit [Fintype V] [DecidableEq V] in
private theorem add_self_zero (x : V) : x + x = 0 := by
  simpa [add_smul] using (show ((1 + 1 : F) • x) = 0 by rw [show (1 + 1 : F) = 0 by decide, zero_smul])

omit [Fintype V] [DecidableEq V] in
private theorem neg_eq_self_binary (x : V) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_zero x)

omit [Fintype V] [DecidableEq V] in
private theorem sub_eq_add_binary (x y : V) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_binary]

omit [Fintype V] [DecidableEq V] in
private theorem affine_difference (g : AGL) (a b : V) :
    g b - g a = g.linear (b - a) :=
  g.toAffineMap.linearMap_vsub b a |>.symm

private noncomputable instance affineFintype : Fintype AGL :=
  Fintype.ofInjective (fun g : AGL => (g : V → V)) (fun _ _ h => AffineEquiv.ext (congrFun h))

private def affineAct (g : AGL) (B : Matching V) : Matching V := g.toEquiv • B

omit [Fintype V] [DecidableEq V] in
private theorem affineAct_mul (g h : AGL) (B : Matching V) :
    affineAct (g * h) B = affineAct g (affineAct h B) := by
  apply Subtype.ext
  rfl

def translation (v : {v : V // v ≠ 0}) : Matching V :=
  ⟨fun x => x + v.val, fun x => by
    change x + v.val + v.val = x
    rw [add_assoc, add_self_zero, add_zero],
    fun x h => v.property (by simpa using add_left_cancel (h.trans (add_zero x).symm))⟩

/-- The two-stage matching sampling law from the Python construction. The affine
part samples group elements, so orbit stabilizers are counted with multiplicity. -/
noncomputable def mixture (S : Matching V) (B : Matching V) : ℚ :=
  (1 / ((N : ℚ) - 3)) *
    (∑ v : {v : V // v ≠ 0}, if translation v = B then 1 else 0) /
      Fintype.card {v : V // v ≠ 0} +
  (1 - 1 / ((N : ℚ) - 3)) *
    (∑ g : AGL, if affineAct g S = B then 1 else 0) / Fintype.card AGL

private theorem mass_mixture (S : Matching V) (P : Matching V → Prop) :
    mass (mixture S) P =
      (1 / ((N : ℚ) - 3)) *
        (∑ v : {v : V // v ≠ 0}, if P (translation v) then 1 else 0) /
          Fintype.card {v : V // v ≠ 0} +
      (1 - 1 / ((N : ℚ) - 3)) *
        (∑ g : AGL, if P (affineAct g S) then 1 else 0) / Fintype.card AGL := by
  classical
  have exchange {I : Type u} [Fintype I] (f : I → Matching V) :
      (∑ B, if P B then ∑ i, (if f i = B then (1 : ℚ) else 0) else 0) =
        ∑ i, if P (f i) then 1 else 0 := by
    calc
      _ = ∑ B, ∑ i, if f i = B then (if P B then (1 : ℚ) else 0) else 0 := by
        apply sum_congr rfl
        intro B _
        by_cases h : P B <;> simp [h]
      _ = _ := by rw [sum_comm]; simp
  have scaled {I : Type u} [Fintype I] (f : I → Matching V) (k n : ℚ) :
      (∑ B, if P B then (k * (∑ i, if f i = B then (1 : ℚ) else 0)) / n else 0) =
        k * (∑ i, if P (f i) then (1 : ℚ) else 0) / n := by
    rw [← exchange f, mul_sum]
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun B _ => by by_cases h : P B <;> simp [h]
  unfold mass mixture
  simp only [ite_add_zero, sum_add_distrib, scaled]

omit [Module F V] in
private theorem translation_card :
    Fintype.card {v : V // v ≠ 0} = N - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem mixture_total (S : Matching V) (hN : 5 ≤ N) : ∑ B, mixture S B = 1 := by
  have h := mass_mixture S (fun _ => True)
  have hc : (Fintype.card {v : V // v ≠ 0} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [translation_card]; omega)
  have hg : (Fintype.card AGL : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  simp only [mass, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [h, mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hg]
  ring

private theorem mixture_nonneg (S : Matching V) (hN : 5 ≤ N) (B : Matching V) :
    0 ≤ mixture S B := by
  have hN' : (5 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hα : 0 ≤ 1 - 1 / ((N : ℚ) - 3) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < (N : ℚ) - 3)).mpr
    linarith
  have hα' : 0 ≤ 1 / ((N : ℚ) - 3) := div_nonneg zero_le_one (by linarith)
  unfold mixture
  exact add_nonneg
    (div_nonneg (mul_nonneg hα' (sum_nonneg fun _ _ => by split <;> norm_num)) (by positivity))
    (div_nonneg (mul_nonneg hα (sum_nonneg fun _ _ => by split <;> norm_num)) (by positivity))

private theorem bit (x : F) : x = 0 ∨ x = 1 := by decide +revert

omit [DecidableEq V] in
private theorem affine_of_independent {ι : Type*} {v w : ι → V}
    (hv : LinearIndependent F v) (hw : LinearIndependent F w) (a b : V) :
    ∃ g : AGL, g a = b ∧ ∀ i, g (a + v i) = b + w i := by
  let e := (Module.Basis.span hv).equiv (Module.Basis.span hw) (Equiv.refl ι)
  obtain ⟨L, hL⟩ := Submodule.exists_linearEquiv_restrict_eq e
  have h (i : ι) : L (v i) = w i := by
    have hi := hL (Module.Basis.span hv i)
    change ↑((Module.Basis.span hv).equiv (Module.Basis.span hw) (Equiv.refl ι)
      (Module.Basis.span hv i)) = L (Module.Basis.span hv i) at hi
    rw [Module.Basis.equiv_apply] at hi
    simpa using hi.symm
  let g := ((AffineEquiv.constVAdd F V (-a)).trans L.toAffineEquiv).trans
    (AffineEquiv.constVAdd F V b)
  refine ⟨g, ?_, fun i => ?_⟩
  · change b + L (-a + a) = b
    simp
  · change b + L (-a + (a + v i)) = b + w i
    rw [← add_assoc, neg_add_cancel, zero_add, h]

omit [DecidableEq V] in
private theorem affine_edge_orbit {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : AGL, g a = c ∧ g b = d := by
  let v (_ : Unit) := b - a
  let w (_ : Unit) := d - c
  have ind (x : V) (hx : x ≠ 0) : LinearIndependent F (fun _ : Unit => x) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq i
    cases i
    exact (smul_eq_zero.mp (by simpa using hq)).resolve_right hx
  obtain ⟨g, hg, h⟩ := affine_of_independent
    (ind (b-a) (sub_ne_zero.mpr hab.symm)) (ind (d-c) (sub_ne_zero.mpr hcd.symm)) a c
  exact ⟨g, hg, by simpa [add_comm a, add_comm c] using h ()⟩

omit [Fintype V] [DecidableEq V] in
private theorem independent_three {x y z : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : x + y ≠ z) :
    LinearIndependent F ![x,y,z] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hf
  rcases bit (f 0) with h₀ | h₀ <;> rcases bit (f 1) with h₁ | h₁ <;>
    rcases bit (f 2) with h₂ | h₂ <;> simp only [h₀,h₁,h₂,zero_smul,one_smul,zero_add,add_zero] at hf
  · intro i
    fin_cases i <;> assumption
  all_goals exfalso
  all_goals first | exact hx hf | exact hy hf | exact hz hf |
    exact hxy (by simpa [neg_eq_self_binary] using eq_neg_of_add_eq_zero_left hf) |
    exact hxz (by simpa [neg_eq_self_binary] using eq_neg_of_add_eq_zero_left hf) |
    exact hyz (by simpa [neg_eq_self_binary] using eq_neg_of_add_eq_zero_left hf) |
    exact hs (by simpa [neg_eq_self_binary] using eq_neg_of_add_eq_zero_left hf)

omit [Fintype V] [DecidableEq V] in
private theorem disjoint_independent {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hne : d - c ≠ b - a) :
    LinearIndependent F ![b-a,c-a,d-a] := by
  refine independent_three (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)
    (sub_ne_zero.mpr had.symm) (fun h => hbc (sub_left_injective h))
    (fun h => hbd (sub_left_injective h)) (fun h => hcd (sub_left_injective h)) ?_
  intro h
  apply hne
  simp only [sub_eq_add_binary] at h ⊢
  have hh : (b + a) + (c + a) = b + c := by
    rw [add_add_add_comm, add_self_zero, add_zero]
  rw [hh] at h
  have h' : d = b + a + c := by
    calc
      d = (d + a) + a := by rw [add_assoc, add_self_zero, add_zero]
      _ = b + a + c := by rw [← h]; abel
  rw [h']
  rw [add_assoc (b+a), add_self_zero, add_zero]

omit [DecidableEq V] in
/-- All ordered quadruples with distinct vertices and unequal edge differences
lie in one affine orbit. -/
theorem affine_nonparallel_orbit {a b c d a' b' c' d' : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hne : d-c ≠ b-a)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
    (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d') (hne' : d'-c' ≠ b'-a') :
    ∃ g : AGL, g a = a' ∧ g b = b' ∧ g c = c' ∧ g d = d' := by
  obtain ⟨g, ha, h⟩ := affine_of_independent
    (disjoint_independent hab hac had hbc hbd hcd hne)
    (disjoint_independent hab' hac' had' hbc' hbd' hcd' hne') a a'
  refine ⟨g, ha, ?_, ?_, ?_⟩
  · simpa [add_comm a, add_comm a'] using h (0 : Fin 3)
  · simpa [add_comm a, add_comm a'] using h (1 : Fin 3)
  · simpa [add_comm a, add_comm a'] using h (2 : Fin 3)

omit [DecidableEq V] in
/-- Parallel disjoint edges also form one orbit of ordered quadruples. -/
theorem affine_parallel_orbit {a b c d a' b' c' d' : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : d-c = b-a)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') (hp' : d'-c' = b'-a') :
    ∃ g : AGL, g a = a' ∧ g b = b' ∧ g c = c' ∧ g d = d' := by
  have ind {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
      LinearIndependent F ![x,y] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    rcases bit (f 0) with h₀ | h₀ <;> rcases bit (f 1) with h₁ | h₁ <;>
      simp only [h₀,h₁,zero_smul,one_smul,zero_add,add_zero] at hf
    · intro i
      fin_cases i <;> assumption
    · exact (hy hf).elim
    · exact (hx hf).elim
    · exact (hxy (by simpa [neg_eq_self_binary] using eq_neg_of_add_eq_zero_left hf)).elim
  obtain ⟨g, ha, h⟩ := affine_of_independent
    (ind (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm) (fun h => hbc (sub_left_injective h)))
    (ind (sub_ne_zero.mpr hab'.symm) (sub_ne_zero.mpr hac'.symm) (fun h => hbc' (sub_left_injective h))) a a'
  have hb : g b = b' := by simpa [add_comm a, add_comm a'] using h (0 : Fin 2)
  have hc : g c = c' := by simpa [add_comm a, add_comm a'] using h (1 : Fin 2)
  refine ⟨g, ha, hb, hc, ?_⟩
  apply (sub_left_injective (b := c'))
  calc
    g d - c' = g.linear (d-c) := by rw [← hc, affine_difference]
    _ = b'-a' := by rw [hp, ← affine_difference, hb, ha]
    _ = d'-c' := hp'.symm

private theorem affine_sum_invariant (S : Matching V) (g : AGL) (P Q : Matching V → Prop)
    (h : ∀ B, P B ↔ Q (affineAct g B)) :
    (∑ f : AGL, if P (affineAct f S) then (1 : ℚ) else 0) =
    ∑ f : AGL, if Q (affineAct f S) then (1 : ℚ) else 0 := by
  classical
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro f
  change (if P (affineAct f S) then (1 : ℚ) else 0) =
    if Q (affineAct (g * f) S) then 1 else 0
  rw [affineAct_mul, propext (h _)]

omit [Fintype V] [DecidableEq V] in
private theorem translation_edge (v : {v : V // v ≠ 0}) (a b : V) :
    EdgeEvent a b (translation v) ↔ v.val = b - a := by
  change a + v.val = b ↔ _
  rw [eq_sub_iff_add_eq, add_comm]

private theorem translation_single_sum {a b : V} (hab : a ≠ b) :
    (∑ v : {v : V // v ≠ 0}, if EdgeEvent a b (translation v) then (1 : ℚ) else 0) = 1 := by
  let u : {v : V // v ≠ 0} := ⟨b-a, sub_ne_zero.mpr hab.symm⟩
  have h (v : {v : V // v ≠ 0}) : EdgeEvent a b (translation v) ↔ v = u :=
    (translation_edge v a b).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp [h]

/-- The seed has a distinct difference for each unordered matching edge. -/
def DistinctDifferences (S : Matching V) : Prop :=
  ∀ a c, a ≠ c → S.val a ≠ c → S.val c - c ≠ S.val a - a

omit [Fintype V] [DecidableEq V] in
private theorem affine_distinct (S : Matching V) (hS : DistinctDifferences S) (g : AGL) :
    DistinctDifferences (affineAct g S) := by
  intro a c hac hsc
  obtain ⟨x, rfl⟩ := g.surjective a
  obtain ⟨y, rfl⟩ := g.surjective c
  have ha : (affineAct g S).val (g x) = g (S.val x) := by
    change g (S.val (g.symm (g x))) = _
    simp
  have hc : (affineAct g S).val (g y) = g (S.val y) := by
    change g (S.val (g.symm (g y))) = _
    simp
  rw [ha] at hsc
  rw [ha, hc, affine_difference, affine_difference]
  exact g.linear.injective.ne (hS x y (fun h => hac (congrArg g h)) (fun h => hsc (congrArg g h)))

theorem edge_moment (S : Matching V) (hN : 5 ≤ N) {a b : V} (hab : a ≠ b) :
    mass (mixture S) (EdgeEvent a b) = 1 / ((N : ℚ) - 1) := by
  have constant (c d : V) (hcd : c ≠ d) :
      mass (mixture S) (EdgeEvent c d) = mass (mixture S) (EdgeEvent a b) := by
    obtain ⟨g, hga, hgb⟩ := affine_edge_orbit hcd hab
    have hinv := affine_sum_invariant S g (EdgeEvent c d) (EdgeEvent a b) (fun B => by
      simpa [affineAct, AffineEquiv.coe_toEquiv, hga, hgb] using (edge_relabel g.toEquiv B c d).symm)
    rw [mass_mixture, mass_mixture]
    have hsingle (x y : V) (hxy : x ≠ y) (v : {v : V // v ≠ 0}) :
        EdgeEvent x y (translation v) ↔ v = (⟨y-x, sub_ne_zero.mpr hxy.symm⟩ : {v : V // v ≠ 0}) :=
      (translation_edge v x y).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [hsingle c d hcd, hsingle a b hab, sum_ite_eq', mem_univ, if_true]
    erw [hinv]
  have h := edge_sum (mixture S) a
  rw [mixture_total S hN] at h
  calc
    _ = (∑ d ∈ univ.erase a, mass (mixture S) (EdgeEvent a d)) /
        ((N - 1 : ℕ) : ℚ) := by
      have he : (∑ d ∈ univ.erase a, mass (mixture S) (EdgeEvent a d)) =
          ((N - 1 : ℕ) : ℚ) * mass (mixture S) (EdgeEvent a b) := by
        rw [sum_congr rfl (fun d hd => constant a d (ne_of_mem_erase hd).symm)]
        simp
      rw [he, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    _ = _ := by rw [h, Nat.cast_sub (by omega)]; norm_num

noncomputable def pairMoment (S : Matching V) (a b c d : V) : ℚ :=
  mass (mixture S) (fun B => EdgeEvent a b B ∧ EdgeEvent c d B)

private theorem parallel_moment (S : Matching V) (hN : 5 ≤ N) (hS : DistinctDifferences S)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : d-c = b-a) :
    pairMoment S a b c d = 1 / (((N : ℚ) - 3) * ((N : ℚ) - 1)) := by
  have ht (v : {v : V // v ≠ 0}) :
      (EdgeEvent a b (translation v) ∧ EdgeEvent c d (translation v)) ↔
        EdgeEvent a b (translation v) := by simp [translation_edge, hp]
  have hs (g : AGL) : ¬ (EdgeEvent a b (affineAct g S) ∧ EdgeEvent c d (affineAct g S)) := by
    rintro ⟨h₁, h₂⟩
    exact affine_distinct S hS g a c hac (h₁.trans_ne hbc) (by rw [h₁, h₂, hp])
  unfold pairMoment
  rw [mass_mixture]
  simp only [ht, hs, if_false, sum_const_zero, mul_zero, zero_div, add_zero,
    translation_single_sum hab, mul_one, translation_card, Nat.cast_sub (by omega : 1 ≤ N),
    Nat.cast_one, div_div]

private theorem nonparallel_moment_const (S : Matching V)
    {a b c d a' b' c' d' : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hn : d-c ≠ b-a)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c') (hbd' : b' ≠ d')
    (hcd' : c' ≠ d') (hn' : d'-c' ≠ b'-a') :
    pairMoment S a b c d = pairMoment S a' b' c' d' := by
  obtain ⟨g, ha, hb, hc, hd⟩ :=
    affine_nonparallel_orbit hab hac had hbc hbd hcd hn hab' hac' had' hbc' hbd' hcd' hn'
  have ht {x y z w : V} (h : w-z ≠ y-x) (v : {v : V // v ≠ 0}) :
      ¬ (EdgeEvent x y (translation v) ∧ EdgeEvent z w (translation v)) := by
    simp only [translation_edge]
    exact fun ⟨h₁,h₂⟩ => h (h₂.symm.trans h₁)
  unfold pairMoment
  rw [mass_mixture, mass_mixture]
  simp only [ht hn, ht hn', if_false, sum_const_zero]
  have hinv := affine_sum_invariant S g
    (fun B => EdgeEvent a b B ∧ EdgeEvent c d B) (fun B => EdgeEvent a' b' B ∧ EdgeEvent c' d' B)
    (fun B => by
      simpa [affineAct, AffineEquiv.coe_toEquiv, ha, hb, hc, hd] using
        ((edge_relabel g.toEquiv B a b).and (edge_relabel g.toEquiv B c d)).symm)
  erw [hinv]

theorem pair_moment (S : Matching V) (hN : 5 ≤ N) (hS : DistinctDifferences S)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pairMoment S a b c d = 1 / (((N : ℚ) - 3) * ((N : ℚ) - 1)) := by
  classical
  by_cases hp : d-c = b-a
  · exact parallel_moment S hN hS hab hac hbc hp
  let e := b-a+c
  have he : e-c = b-a := add_sub_cancel_right _ _
  have hneA : e ≠ a := by
    intro h
    have h' := he
    rw [h, sub_eq_add_binary, sub_eq_add_binary] at h'
    exact hbc (by simpa [add_comm a c] using h'.symm)
  have hneB : e ≠ b := by
    intro h
    have h' := he
    rw [h, sub_eq_add_binary, sub_eq_add_binary] at h'
    exact hac (by simpa using h'.symm)
  have hneC : e ≠ c := by
    intro h
    exact hab (sub_eq_zero.mp (by simpa [h] using he.symm)).symm
  let T := (univ.erase a |>.erase b |>.erase c)
  have heT : e ∈ T := by simp [T, hneA, hneB, hneC]
  have hcT : T.card = N - 3 := by
    simp [T, card_erase_of_mem, Ne.symm hab, Ne.symm hac, Ne.symm hbc, Nat.sub_sub]
  have hcE : (T.erase e).card = N - 4 := by
    rw [card_erase_of_mem heT, hcT]
    omega
  have hsum := mass_partition_edge (mixture S) hac hbc
  change (∑ f ∈ T, pairMoment S a b c f) = _ at hsum
  rw [← sum_erase_add _ _ heT, edge_moment S hN hab] at hsum
  rw [sum_congr rfl (show ∀ f ∈ T.erase e, pairMoment S a b c f = pairMoment S a b c d by
    intro f hf
    obtain ⟨hfe, hfc, hfb, hfa⟩ : f ≠ e ∧ f ≠ c ∧ f ≠ b ∧ f ≠ a := by simpa [T] using hf
    apply nonparallel_moment_const S hab hac hfa.symm hbc hfb.symm hfc.symm _ hab hac had hbc hbd hcd hp
    exact fun h => hfe (sub_left_injective (h.trans he.symm))), sum_const, nsmul_eq_mul, hcE,
    parallel_moment S hN hS hab hac hbc he, Nat.cast_sub (by omega : 4 ≤ N), Nat.cast_ofNat] at hsum
  have hN' : (5 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hh : ((N : ℚ) - 4) * (1 / (((N : ℚ) - 3) * ((N : ℚ) - 1))) +
      1 / (((N : ℚ) - 3) * ((N : ℚ) - 1)) = 1 / ((N : ℚ) - 1) := by
    have h₃ : (N : ℚ) - 3 ≠ 0 := by linarith
    have h₁ : (N : ℚ) - 1 ≠ 0 := by linarith
    field_simp [h₃, h₁]
    ring
  have hc : (N : ℚ) - 4 ≠ 0 := by linarith
  apply mul_left_cancel₀ hc
  exact add_right_cancel (hsum.trans hh.symm)

/-- A seed with distinct edge differences yields one normalized rational law on
permutations, exactly uniform on ordered distinct tuples up to length five. -/
theorem mixture_exact (R S : Matching V) (hN : 5 ≤ N) (hS : DistinctDifferences S)
    {t : ℕ} (ht : t ≤ 5) (x y : Marked V t) :
    (∑ g : Equiv.Perm V, if g • x = y then MatchingPermutationLaw.lift R (mixture S) g else 0) =
      1 / ((N).descFactorial t : ℚ) :=
  exact_of_moments R (mixture S) (mixture_total S hN) _ _
    (fun _ _ => edge_moment S hN) (pair_moment S hN hS) ht x y

theorem lift_mixture_total (R S : Matching V) (hN : 5 ≤ N) :
    ∑ g : Equiv.Perm V, MatchingPermutationLaw.lift R (mixture S) g = 1 :=
  MatchingPermutationLaw.total R (mixture S) (fun B _ => all_conjugate R B) (mixture_total S hN)

theorem lift_mixture_nonneg (R S : Matching V) (hN : 5 ≤ N) (g : Equiv.Perm V) :
    0 ≤ MatchingPermutationLaw.lift R (mixture S) g :=
  MatchingPermutationLaw.nonneg R (mixture S) (mixture_nonneg S hN) g

theorem lift_mixture_image (R S B : Matching V) :
    (∑ g : Equiv.Perm V, if g • R = B then MatchingPermutationLaw.lift R (mixture S) g else 0) =
      mixture S B := by
  have h := MatchingPermutationLaw.pushforward (G := Equiv.Perm V) R (mixture S)
    (fun C _ => all_conjugate R C) B
  refine Eq.trans ?_ h
  exact sum_congr rfl fun g _ => by
    by_cases hg : g • R = B <;> simp only [hg, if_true, if_false]

end Binary


local notation "F" => ZMod 2

abbrev Layer (r : ℕ) := (Fin r → F) × (Fin r → F)
abbrev Vertices (r : ℕ) := F × Layer r

/-- Multiplication by `ω` in the binary coordinates `1,ω` of each copy of F₄. -/
def rotation (r : ℕ) : Equiv.Perm (Layer r) where
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv x := by
    change (x.2 + (x.1 + x.2), x.2) = x
    rw [add_left_comm, add_self_zero, add_zero]
  right_inv x := by
    change (x.1, x.1 + x.2 + x.1) = x
    rw [add_right_comm, add_self_zero, zero_add]

private def seedMap {r : ℕ} (v : Vertices r) : Vertices r :=
  if v.1 = 0 then (1, rotation r v.2) else (0, (rotation r).symm v.2)

@[simp] private theorem seedMap_lower {r : ℕ} (x : Layer r) :
    seedMap (0,x) = (1,rotation r x) := by simp [seedMap]

@[simp] private theorem seedMap_upper {r : ℕ} (x : Layer r) :
    seedMap (1,x) = (0,(rotation r).symm x) := by simp [seedMap]

def seed (r : ℕ) : Matching (Vertices r) :=
  ⟨seedMap, by
    rintro ⟨b,x⟩
    rcases bit b with rfl | rfl <;> simp,
    by
    rintro ⟨b,x⟩
    rcases bit b with rfl | rfl <;> simp⟩

@[simp] theorem seed_lower {r : ℕ} (x : Layer r) :
    (seed r).val (0,x) = (1,rotation r x) := seedMap_lower x

@[simp] theorem seed_upper {r : ℕ} (x : Layer r) :
    (seed r).val (1,x) = (0,(rotation r).symm x) := seedMap_upper x

private theorem seed_diff_lower {r : ℕ} (x : Layer r) :
    (seed r).val (0,x) - (0,x) = (1,(rotation r).symm x) := by
  rw [seed_lower, sub_eq_add_binary]
  change (1 + 0, (x.2 + x.1, (x.1 + x.2) + x.2)) = (1, (x.1 + x.2,x.1))
  rw [add_assoc, add_self_zero, add_zero, add_comm x.2 x.1, add_zero]

private theorem seed_diff_upper {r : ℕ} (x : Layer r) :
    (seed r).val (1,rotation r x) - (1,rotation r x) = (1,(rotation r).symm x) := by
  rw [seed_upper, Equiv.symm_apply_apply, sub_eq_add_binary, add_comm,
    ← sub_eq_add_binary, ← seed_lower]
  exact seed_diff_lower x

theorem seed_distinct (r : ℕ) : DistinctDifferences (seed r) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ hne hpartner h
  rcases bit b with rfl | rfl <;> rcases bit c with rfl | rfl
  · rw [seed_diff_lower, seed_diff_lower] at h
    have hxy := (rotation r).symm.injective (congrArg Prod.snd h)
    exact hne (by rw [hxy])
  · obtain ⟨z, rfl⟩ := (rotation r).surjective y
    rw [seed_diff_upper, seed_diff_lower] at h
    have hzx := (rotation r).symm.injective (congrArg Prod.snd h)
    exact hpartner (by rw [seed_lower, hzx])
  · obtain ⟨z, rfl⟩ := (rotation r).surjective x
    rw [seed_diff_lower, seed_diff_upper] at h
    have hyz := (rotation r).symm.injective (congrArg Prod.snd h)
    exact hpartner (by rw [seed_upper, Equiv.symm_apply_apply, hyz])
  · obtain ⟨z, rfl⟩ := (rotation r).surjective x
    obtain ⟨w, rfl⟩ := (rotation r).surjective y
    rw [seed_diff_upper, seed_diff_upper] at h
    have hwz := (rotation r).symm.injective (congrArg Prod.snd h)
    exact hne (by rw [hwz])

theorem vertices_card (r : ℕ) : Fintype.card (Vertices r) = 2 * 4^r := by
  simp [Vertices, Layer, Fintype.card_pi, ← Nat.mul_pow]

private theorem vertices_card_ge {r : ℕ} (hr : 2 ≤ r) : 5 ≤ Fintype.card (Vertices r) := by
  rw [vertices_card]
  have h : 4^2 ≤ 4^r := Nat.pow_le_pow_right (by decide) hr
  omega

noncomputable def law {r : ℕ} (R : Matching (Vertices r)) (g : Equiv.Perm (Vertices r)) : ℚ :=
  MatchingPermutationLaw.lift R (mixture (seed r)) g

/-- The actual affine seed/translation permutation law for every `r ≥ 2`. -/
theorem law_exact {r t : ℕ} (hr : 2 ≤ r) (ht : t ≤ 5) (R : Matching (Vertices r))
    (x y : Marked (Vertices r) t) :
    (∑ g : Equiv.Perm (Vertices r), if g • x = y then law R g else 0) =
      1 / ((2 * 4^r : ℕ).descFactorial t : ℚ) := by
  rw [← vertices_card r]
  exact mixture_exact R (seed r) (vertices_card_ge hr) (seed_distinct r) ht x y

theorem law_total {r : ℕ} (hr : 2 ≤ r) (R : Matching (Vertices r)) :
    ∑ g : Equiv.Perm (Vertices r), law R g = 1 :=
  lift_mixture_total R (seed r) (vertices_card_ge hr)

theorem law_nonneg {r : ℕ} (hr : 2 ≤ r) (R : Matching (Vertices r))
    (g : Equiv.Perm (Vertices r)) : 0 ≤ law R g :=
  lift_mixture_nonneg R (seed r) (vertices_card_ge hr) g

theorem law_ordered_tuple {r t : ℕ} (hr : 2 ≤ r) (ht : t ≤ 5)
    (R : Matching (Vertices r)) (x y : Fin t ↪ Vertices r) :
    (∑ g : Equiv.Perm (Vertices r), if ∀ i, g (x i) = y i then law R g else 0) =
      1 / ((2 * 4^r : ℕ).descFactorial t : ℚ) := by
  rw [← law_exact hr ht R ⟨x⟩ ⟨y⟩]
  apply sum_congr rfl
  intro g _
  have h : (∀ i, g (x i) = y i) ↔ g • (⟨x⟩ : Marked (Vertices r) t) = ⟨y⟩ := by
    exact ⟨fun h => congrArg Marked.mk (Function.Embedding.ext h),
      fun h i => congrArg (fun z : Marked (Vertices r) t => z.embedding i) h⟩
  simp only [h]

theorem law_matching_image {r : ℕ} (R B : Matching (Vertices r)) :
    (∑ g : Equiv.Perm (Vertices r), if g • R = B then law R g else 0) =
      mixture (seed r) B :=
  lift_mixture_image R (seed r) B

#print axioms law_ordered_tuple
#print axioms law_matching_image
#print axioms law_total
#print axioms law_nonneg

end HelfgottFiveTupleLaw
