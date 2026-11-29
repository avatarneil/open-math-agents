import Mathlib

/-! # A minimal five-endpoint obstruction to compatible graph prefixes -/

namespace Erdos595FiveEndpoints
open SimpleGraph

/-- A test on three ordered endpoints when there is one decision per pair. -/
def Fits {I : Type*} [LinearOrder I] (g : I → I → SimpleGraph I) (a b c : I) : Prop :=
  (g b c).Adj a b ∧ (g b c).Adj a c ∧ (g b c).Adj b c ∧
  (∀ i ≤ b, ∀ j ≤ b, (g a b).Adj i j ↔ (g b c).Adj i j) ∧
  (∀ i ≤ c, ∀ j ≤ c, (g a c).Adj i j ↔ (g b c).Adj i j)

theorem forced_four_clique {I : Type*} [LinearOrder I] (g : I → I → SimpleGraph I)
    {a b c d e : I} (ab : a < b) (bc : b < c) (cd : c < d)
    (abc : Fits g a b c) (acd : Fits g a c d)
    (ade : Fits g a d e) (bde : Fits g b d e) :
    ¬ (g a d).CliqueFree 4 := by
  classical
  have ac := ab.trans bc
  have ad := ac.trans cd
  have bd := bc.trans cd
  have first {i j : I} (hi : i ≤ c) (hj : j ≤ c) (h : (g b c).Adj i j) : (g a d).Adj i j :=
    (acd.2.2.2.2 i (hi.trans cd.le) j (hj.trans cd.le)).mpr
      ((acd.2.2.2.1 i hi j hj).mp ((abc.2.2.2.2 i hi j hj).mpr h))
  have eab := first ac.le bc.le abc.1
  have eac := first ac.le le_rfl abc.2.1
  have ebc := first bc.le le_rfl abc.2.2.1
  have ead := (acd.2.2.2.2 a ad.le d le_rfl).mpr acd.2.1
  have ebd := (ade.2.2.2.1 b bd.le d le_rfl).mpr bde.1
  have ecd := (acd.2.2.2.2 c cd.le d le_rfl).mpr acd.2.2.1
  apply IsNClique.not_cliqueFree (s := insert d {a,b,c})
  apply (is3Clique_triple_iff.mpr ⟨eab,eac,ebc⟩).insert
  intro i h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ead.symm
  · exact ebd.symm
  · exact ecd.symm

abbrev V := Fin 5
def face : Fin 4 → V × V × V := ![(0,1,2), (0,2,3), (0,3,4), (1,3,4)]

/-- Deleting any vertex leaves at most two of the four triples. -/
theorem every_four_sparse (v : V) :
    (Finset.univ.filter (fun i : Fin 4 =>
      v ≠ (face i).1 ∧ v ≠ (face i).2.1 ∧ v ≠ (face i).2.2)).card ≤ 2 := by
  fin_cases v <;> decide

private def colors (omitted : Fin 4) (u v : V) : V → Fin 3 :=
  ![![0,0,1,2,1],
    if v ≤ 2 then ![0,1,2,0,0] else ![0,0,0,1,2],
    if (u = 1 ∧ v = 3) ∨ v = 4 then ![0,0,0,1,2] else ![0,1,2,1,0],
    ![0,1,2,1,2]] omitted

private def graph (f : V → Fin 3) : SimpleGraph V :=
  (⊤ : SimpleGraph (Fin 3)).comap f

private theorem graph_free (f : V → Fin 3) : (graph f).CliqueFree 4 := by
  have hc : (graph f).Colorable 3 :=
    ⟨{ toFun := f, map_rel' := fun h => h }⟩
  exact hc.cliqueFree (by decide)

/-- Deleting any test leaves a model. The local graphs in these witnesses are
complete tripartite graphs, with the colouring specified for each decision. -/
theorem every_deletion_realizable (omitted : Fin 4) :
    ∃ g : V → V → SimpleGraph V, (∀ u v, (g u v).CliqueFree 4) ∧
      ∀ t : Fin 4, t ≠ omitted → Fits g (face t).1 (face t).2.1 (face t).2.2 := by
  refine ⟨fun u v => graph (colors omitted u v), fun _ _ => graph_free _, ?_⟩
  have check : ∀ m t : Fin 4, t ≠ m →
      let a := (face t).1
      let b := (face t).2.1
      let c := (face t).2.2
      colors m a b = colors m b c ∧ colors m a c = colors m b c ∧
        colors m b c a ≠ colors m b c b ∧ colors m b c a ≠ colors m b c c ∧
        colors m b c b ≠ colors m b c c := by decide
  intro t ht
  obtain ⟨s₁,s₂,e₁,e₂,e₃⟩ := check omitted t ht
  exact ⟨e₁,e₂,e₃,
    fun i _ j _ => Iff.of_eq (congrArg (fun f => (graph f).Adj i j) s₁),
    fun i _ j _ => Iff.of_eq (congrArg (fun f => (graph f).Adj i j) s₂)⟩

end Erdos595FiveEndpoints
