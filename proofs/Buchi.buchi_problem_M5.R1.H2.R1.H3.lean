import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
namespace BuchiPrimitiveCertificate

def D (a b c : ℤ) : ℤ := (4*c-b)*a-b*(2*b+c)
def T (a b c : ℤ) : ℤ := (b-c)*a+(2*b+c)*(b+c)
def N (a b c : ℤ) : ℤ := (a-b)*T a b c
def quartic (a b c : ℤ) : ℤ :=
  N a b c ^ 2 - 2*a*b*D a b c ^ 2 - 6*a*b*T a b c*D a b c


/-- Exact test on a bounded normalized shape, including its necessary scale. -/
def shapeTest (a b c : ℕ) : Bool :=
  let a : ℤ := a
  let b : ℤ := b
  let c : ℤ := c
  decide (c < b ∧ b < a ∧ 0 < D a b c ∧
    quartic a b c = (Int.gcd (D a b c) (N a b c) : ℤ)^2)

def checkLast (c : ℕ) : Bool :=
  (List.range (4*c)).all fun b => (List.range (9*b+1)).all fun a => !shapeTest a b c

theorem excluded_of_check {a b c : ℕ} (h : checkLast c = true)
    (hb : b < 4*c) (ha : a ≤ 9*b) : shapeTest a b c = false := by
  simp only [checkLast, List.all_eq_true, List.mem_range] at h
  simpa using h b hb a (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_small : (List.range 7).all checkLast = true := by decide +kernel

theorem exclude_small {a b c : ℕ} (hc : c ≤ 6) (hb : b < 4*c) (ha : a ≤ 9*b) :
    shapeTest a b c = false := by
  apply excluded_of_check _ hb ha
  simpa only [List.all_eq_true, List.mem_range] using
    (List.all_eq_true.mp checked_small c (List.mem_range.mpr (by omega)))

end BuchiPrimitiveCertificate

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3 := by
  intro a b c hc hmax hb ha hab hbc
  dsimp only
  intro hD he
  have hz := BuchiPrimitiveCertificate.exclude_small (a:=a.toNat) (b:=b.toNat) (c:=c.toNat)
    (by omega) (by omega) (by omega)
  have hA : 0 ≤ a := by omega
  have hB : 0 ≤ b := by omega
  have hC : 0 ≤ c := by omega
  simp [BuchiPrimitiveCertificate.shapeTest, Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB,
    Int.toNat_of_nonneg hC, ha,hb,BuchiPrimitiveCertificate.quartic,BuchiPrimitiveCertificate.D,
    BuchiPrimitiveCertificate.N,BuchiPrimitiveCertificate.T,he] at hz
  omega
