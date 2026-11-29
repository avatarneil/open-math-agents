import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

/-! Reconstruction of five squares from the normalized quartic criterion. -/

namespace BuchiPrimitiveDrops

def D (a b c : ℤ) : ℤ := (4*c-b)*a-b*(2*b+c)
def T (a b c : ℤ) : ℤ := (b-c)*a+(2*b+c)*(b+c)
def N (a b c : ℤ) : ℤ := (a-b)*T a b c

def quartic (a b c : ℤ) : ℤ :=
  N a b c ^ 2 - 2*a*b*D a b c ^ 2 - 6*a*b*T a b c*D a b c

theorem recover_windows {a b c g q h : ℤ} (hab : b<a) (hh : h≠0)
    (hd : D a b c=g*h) (hn : N a b c=q*h) (hq : quartic a b c=h^2) :
    (a-b)*(q^2-1-2*g^2*a*b)=6*q*g*a*b ∧
    (b-c)*((q-2*g*b)^2-1-2*g^2*b*c)=6*(q-2*g*b)*g*b*c := by
  have hprod : (a-b)*T a b c=q*h := hn
  dsimp only [quartic] at hq
  rw [hd,hn] at hq
  have hu : (a-b)*(q^2-1-2*g^2*a*b)=6*q*g*a*b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh)
    linear_combination (a-b)*hq+6*a*b*(g*h)*hprod
  refine ⟨hu,?_⟩
  have hr : D a b c*q = g*N a b c := by rw [hd,hn]; ring
  dsimp [D,N,T] at hr
  apply mul_left_cancel₀ (show a-b≠0 by omega)
  linear_combination (b-c)*hu-2*g*b*hr

/-- Reconstruction requires only the quartic and its integer linear tests.
In particular every qualifying H4 tuple yields actual squares. -/
theorem recover_squares {a b c g h q u x : ℤ} (ha : 0<a) (hb : 0<b)
    (hab : b<a) (hh : h≠0)
    (hd : D a b c=g*h) (hn : N a b c=q*h) (hq : quartic a b c=h^2)
    (hu : 2*g*a*u=q^2+2*g*a*q+2*g^2*a^2-1)
    (hx : 2*x+1=(q+2*g*a)*(2*u-(q+2*g*a))) :
    let y := u-(q+2*g*a)
    ∀ i ∈ Finset.range 5, IsSquare ((x+(i:ℕ))^2 + (y^2-x^2)) := by
  obtain ⟨hw,hv⟩ := recover_windows hab hh hd hn hq
  let p := q+2*g*a
  let r := q-2*g*b
  let s := r-2*g*c
  have i₁ : 2*u*(p-q)=p^2+q^2-2 := by dsimp [p]; linear_combination 2*hu
  have i₂ : 2*(u+q)*(q-r)=q^2+r^2-2 := by
    apply mul_left_cancel₀ ha.ne'
    dsimp [p] at i₁
    dsimp [r]
    linear_combination b*i₁-2*hw
  have i₃ : 2*(u+q+r)*(r-s)=r^2+s^2-2 := by
    apply mul_left_cancel₀ hb.ne'
    dsimp [r,s] at *
    linear_combination c*i₂-2*hv
  change 2*x+1=p*(2*u-p) at hx
  change ∀ i ∈ Finset.range 5, IsSquare ((x+(i:ℕ))^2 + ((u-p)^2-x^2))
  intro i hi
  have hi' := Finset.mem_range.mp hi
  interval_cases i
  · exact ⟨u-p,by push_cast; ring⟩
  · exact ⟨u,by push_cast; nlinarith only [hx]⟩
  · exact ⟨u+q,by push_cast; nlinarith only [hx,i₁]⟩
  · exact ⟨u+q+r,by push_cast; nlinarith only [hx,i₁,i₂]⟩
  · exact ⟨u+q+r+s,by push_cast; nlinarith only [hx,i₁,i₂,i₃]⟩

end BuchiPrimitiveDrops

namespace OMA.R_Buchi_buchi_problem_M5_R1_H2_R1

/-- Every surviving tuple yields a counterexample to the large-base five-square statement. -/
theorem remaining_of_parent (parent : OMA.R_Buchi_buchi_problem_M5_R1.H2) : H4 := by
  intro a b c hc hbc hab _ _ _
  dsimp only
  intro hd _ hquart g q u x hg hscale hmiddle _ hs hu hx hlarge hy0 _ hmod
  let d := BuchiPrimitiveDrops.D a b c
  let n := BuchiPrimitiveDrops.N a b c
  let h : ℤ := Int.gcd d n
  let p := q+2*g*a
  let y := u-p
  have hnon : h ≠ 0 := by
    change 0 < d at hd
    change d = g*h at hscale
    intro hz
    rw [hz, mul_zero] at hscale
    omega
  have hsq := BuchiPrimitiveDrops.recover_squares (by omega : 0<a) (by omega : 0<b)
    hab hnon hscale hmiddle hquart hu hx
  change ∀ i ∈ Finset.range 5, IsSquare ((x+(i:ℤ))^2+(y^2-x^2)) at hsq
  have hbpos : 0 < b := by omega
  have hcpos : 0 < c := by omega
  have hbcpos : 0 < 2*g*(b+c) := by positivity
  have ha' : 0 < a := by omega
  have hgapos : 0 < 2*g*a := by positivity
  have hp : 2 ≤ p := by dsimp [p]; omega
  change 0 ≤ y at hy0
  have hbase : 2*x+1=p*(2*y+p) := by
    change 2*x+1=p*(2*u-p) at hx
    dsimp [y]
    linear_combination hx
  have hxy : y < x := by
    nlinarith only [hbase, mul_nonneg (show 0 ≤ p-2 by omega) hy0,
      mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ p+2 by omega), hy0]
  have hneg : y^2-x^2<0 := by
    nlinarith only [mul_pos (show 0 < x-y by omega) (show 0 < x+y by omega)]
  have hxnat : (x.toNat : ℤ)=x := Int.toNat_of_nonneg (by omega)
  have hnat : 10^6 < x.toNat := by omega
  apply parent x.toNat (y^2-x^2) hnat hneg hmod
  · intro i hi
    have h₀ := hsq i (Finset.mem_range.mpr (by omega))
    have h₁ := hsq (i+1) (Finset.mem_range.mpr (by omega))
    have hz : ((x.toNat+i : ℕ) : ℤ)=x+i := by push_cast; rw [hxnat]
    have hz₀ : IsSquare (((x.toNat+i : ℕ) : ℤ)^2 + (y^2-x^2)) := by rwa [hz]
    have hz₁ : IsSquare ((((x.toNat+i : ℕ) : ℤ)+1)^2 + (y^2-x^2)) := by
      rw [hz, add_assoc]
      exact_mod_cast h₁
    have hcomp := (OMA.R_Buchi_buchi_problem_M5_R1.composite hz₀ hz₁ hneg.ne).2
    simpa only [Nat.mul_add] using hcomp
  · simpa only [hxnat] using hsq

/-- Once the three finite or analytic children hold, the residual statement is equivalent
to the original large-base case. -/
theorem remaining_iff_parent (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    H4 ↔ OMA.R_Buchi_buchi_problem_M5_R1.H2 :=
  ⟨main h₁ h₂ h₃, remaining_of_parent⟩

end OMA.R_Buchi_buchi_problem_M5_R1_H2_R1
