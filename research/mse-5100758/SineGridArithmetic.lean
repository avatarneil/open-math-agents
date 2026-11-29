import Mathlib

namespace SineGridArithmetic

open Finset

/-- The sum of the earlier grid sizes is bounded by twice the last grid size. -/
theorem sum_grids (n : ℕ) (hn : 1≤n) :
    ∑ m ∈ range (n+1), m^m ≤ 2*n^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [sum_range_succ]
    have h : 2*n^n ≤ (n+1)^(n+1) := by
      rw [pow_succ]
      simpa [mul_comm] using Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : n≤n+1) n)
        (by omega : 2≤n+1)
    omega

theorem prefix_ratio (n : ℕ) (hn : 2≤n) :
    (∑ m ∈ range n, (m:ℝ)^m) / (n:ℝ)^n ≤ 2/(n:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h₀ := sum_grids k (by omega)
  have h₁ : (∑ m ∈ range (k+1), (m:ℝ)^m) ≤ 2*((k+1:ℕ):ℝ)^k := by
    exact_mod_cast h₀.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : k≤k+1) k))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_succ]
  calc _ ≤ (2*((k+1:ℕ):ℝ)^k)*((k+1:ℕ):ℝ) := by gcongr
       _ = _ := by ring

/-- A pairwise overlap excess at most C*Q_m/(n Q_n) has summably small column totals. -/
theorem column_upper (n : ℕ) (hn : 2≤n) (C : ℝ) (hC : 0≤C) (e : ℕ → ℝ)
    (he : ∀ m<n, e m ≤ C/(n:ℝ)*((m:ℝ)^m/(n:ℝ)^n)) :
    ∑ m ∈ range n, e m ≤ (2*C)/(n:ℝ)^2 := by
  calc
    _ ≤ ∑ m ∈ range n, C/(n:ℝ)*((m:ℝ)^m/(n:ℝ)^n) :=
      sum_le_sum (fun m hm => he m (mem_range.mp hm))
    _ = C/n*((∑ m ∈ range n, (m:ℝ)^m)/(n:ℝ)^n) := by rw [sum_div, mul_sum]
    _ ≤ C/n*(2/n) := mul_le_mul_of_nonneg_left (prefix_ratio n hn) (by positivity)
    _ = _ := by ring

theorem floor_digit (n : ℕ) (hn : 0<n) (x : ℝ) :
    ⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)=⌊(n:ℝ)*Int.fract ((n:ℝ)^n*x)⌋ := by
  let t := (n:ℝ)^n*x
  have he : (n:ℝ)^(n+1)*x=(n:ℝ)*t := by dsimp only [t]; rw [pow_succ]; ring
  rw [he]
  have hsplit : ⌊(n:ℝ)*t⌋ = ⌊(n:ℝ)*Int.fract t⌋ + ↑n * ⌊t⌋ := by
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    simp only [Int.fract]
    ring
  have hpos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hlo : 0 ≤ ⌊(n:ℝ)*Int.fract t⌋ := Int.floor_nonneg.mpr (by positivity)
  have hhi : ⌊(n:ℝ)*Int.fract t⌋ < (n:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one t) hpos
  rw [hsplit, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]

/-- A one-sided hit is exactly a zero digit of the self-power coefficient. -/
theorem digit_zero_iff (n : ℕ) (hn : 0<n) (x : ℝ) :
    ⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)=0 ↔ Int.fract ((n:ℝ)^n*x) < 1/(n:ℝ) := by
  rw [floor_digit n hn x]
  let t := (n:ℝ)^n*x
  have hpos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hlo : 0 ≤ ⌊(n:ℝ)*Int.fract t⌋ := Int.floor_nonneg.mpr (by positivity)
  change ⌊(n:ℝ)*Int.fract t⌋ = 0 ↔ Int.fract t < 1/(n:ℝ)
  rw [lt_div_iff₀ hpos, mul_comm (Int.fract t)]
  constructor
  · intro he
    have h := Int.lt_floor_add_one ((n:ℝ)*Int.fract t)
    rw [he,Int.cast_zero,zero_add] at h
    exact h
  · intro h
    have : ⌊(n:ℝ)*Int.fract t⌋ < 1 := Int.floor_lt.mpr (by simpa using h)
    omega

/-- Coefficients trapped in the middle band have linearly growing endpoint distance. -/
theorem middle_digit_lower (n : ℕ) (hn : 0<n) (x : ℝ)
    (h : Int.fract ((n:ℝ)^n*x) ∈ Set.Icc (1/4:ℝ) (3/4)) :
    let d := ⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)
    (n:ℤ) ≤ 4*(min d ((n:ℤ)-1-d)+1) := by
  rw [floor_digit n hn x]
  let t := Int.fract ((n:ℝ)^n*x)
  let f := ⌊(n:ℝ)*t⌋
  change (n:ℤ) ≤ 4*(min f ((n:ℤ)-1-f)+1)
  have h₁ : (n:ℝ)*(1/4) ≤ n*t := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg n)
  have h₂ : (n:ℝ)*t ≤ n*(3/4) := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg n)
  have lo : (n:ℤ) ≤ 4*(f+1) := by
    have hf : (n:ℝ)*t < (f:ℝ)+1 := Int.lt_floor_add_one _
    exact_mod_cast (show (n:ℝ) ≤ 4*((f:ℝ)+1) by linarith)
  have hi : (n:ℤ) ≤ 4*((n:ℤ)-1-f+1) := by
    have hf : (f:ℝ) ≤ n*t := Int.floor_le _
    exact_mod_cast (show (n:ℝ) ≤ 4*((n:ℝ)-1-(f:ℝ)+1) by linarith)
  omega

end SineGridArithmetic
