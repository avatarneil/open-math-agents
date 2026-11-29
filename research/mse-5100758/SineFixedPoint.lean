import SineCertifiedDigits

namespace SineCertifiedDigits

open Real

/-- The accumulator and the scaled power for the next term, each computed with integer division. -/
def fixed (q S : ℕ) : ℕ → ℤ × ℕ
  | 0 => (0,S/q)
  | i+1 => let p := fixed q S i
           (p.1 + (-1:ℤ)^i * (p.2/(2*i+1):ℕ), p.2/(q*q))

theorem fixed_power (q S i : ℕ) : (fixed q S i).2 = S/q^(2*i+1) := by
  induction i with
  | zero => simp [fixed]
  | succ i ih =>
    simp only [fixed,ih,Nat.div_div_eq_div_mul]
    have h : q^(2*(i+1)+1) = q^(2*i+1)*(q*q) := calc
      _ = q^((2*i+1)+2) := by congr 1
      _ = _ := by rw [pow_add, pow_two]
    rw [h]

theorem term_error (S D : ℕ) :
    |(S:ℝ)/D-((S/D:ℕ):ℝ)| ≤ 1 := by
  have h : ⌊(S:ℝ)/D⌋₊ = S/D := by simp [Nat.floor_div_natCast]
  rw [← h, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
  linarith [Nat.lt_floor_add_one ((S:ℝ)/D)]

theorem fixed_error (q S i : ℕ) :
    |(S:ℝ)*(arctanSum q i:ℝ)-((fixed q S i).1:ℝ)| ≤ i := by
  induction i with
  | zero => simp [arctanSum,fixed]
  | succ i ih =>
    let D := q^(2*i+1)*(2*i+1)
    have ht := term_error S D
    have hp : (fixed q S i).2 / (2*i+1) = S/D := by
      rw [fixed_power,Nat.div_div_eq_div_mul]
    have hs : (S:ℝ)*(arctanSum q (i+1):ℝ)-((fixed q S (i+1)).1:ℝ) =
        ((S:ℝ)*(arctanSum q i:ℝ)-((fixed q S i).1:ℝ))
        + (-1:ℝ)^i*((S:ℝ)/(D:ℝ)-(S/D:ℕ)) := by
      simp only [arctanSum, fixed, hp]
      generalize S / D = t
      dsimp [D]
      push_cast
      ring
    rw [hs]
    apply (abs_add_le ..).trans
    simpa [abs_mul] using add_le_add ih (show |(-1:ℝ)^i*((S:ℝ)/D-(S/D:ℕ))| ≤ 1 by simpa [abs_mul] using ht)

def piLower (S k l : ℕ) : ℤ :=
  16*((fixed 5 S (2*k)).1-(2*k:ℕ))-4*((fixed 239 S (2*l+1)).1+(2*l+1:ℕ))
def piUpper (S k l : ℕ) : ℤ :=
  16*((fixed 5 S (2*k+1)).1+(2*k+1:ℕ))-4*((fixed 239 S (2*l)).1-(2*l:ℕ))

theorem scaled_pi_bounds (S k l : ℕ) :
    (piLower S k l:ℝ) ≤ S*π ∧ S*π ≤ (piUpper S k l:ℝ) := by
  obtain ⟨A,B⟩ := pi_bounds k l
  replace A := mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (α:=ℝ) S)
  replace B := mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (α:=ℝ) S)
  have J := (abs_le.mp (fixed_error 5 S (2*k))).1
  have K := (abs_le.mp (fixed_error 5 S (2*k+1))).2
  have L := (abs_le.mp (fixed_error 239 S (2*l))).1
  have M := (abs_le.mp (fixed_error 239 S (2*l+1))).2
  unfold piLo at A
  unfold piHi at B
  unfold piLower piUpper
  push_cast at *
  constructor <;> nlinarith only [A,B,J,K,L,M]

theorem digit_of_integer_bounds (n S k l : ℕ) (a : ℤ) (ha : 0 ≤ a) (hS : 0 < S)
    (hl : a*(2*piUpper S k l) ≤ (S:ℤ)*n^(n+1))
    (hu : (S:ℤ)*n^(n+1) < (a+1)*(2*piLower S k l)) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = a % (n:ℤ) := by
  obtain ⟨A,B⟩ := scaled_pi_bounds S k l
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hnon : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hl' : (a:ℝ)*(2*(piUpper S k l:ℝ)) ≤ (S:ℝ)*(n:ℝ)^(n+1) := by exact_mod_cast hl
  have hu' : (S:ℝ)*(n:ℝ)^(n+1) < ((a:ℝ)+1)*(2*(piLower S k l:ℝ)) := by exact_mod_cast hu
  have hl'' := mul_le_mul_of_nonneg_left B hnon
  have hu'' := mul_le_mul_of_nonneg_left A (show (0:ℝ) ≤ (a:ℝ)+1 by linarith)
  have hlow : (a:ℝ)*(2*π) ≤ (n:ℝ)^(n+1) := by
    apply le_of_mul_le_mul_left (a := (S:ℝ)) _ hs
    linarith only [show (S:ℝ)*((a:ℝ)*(2*π)) ≤ (S:ℝ)*(n:ℝ)^(n+1) by
      linear_combination 2*hl''+hl']
  have hhigh : (n:ℝ)^(n+1) < ((a:ℝ)+1)*(2*π) := by
    apply lt_of_mul_lt_mul_left (a := (S:ℝ)) _ hs.le
    linear_combination hu'+2*hu''
  rw [Int.floor_eq_iff.mpr ⟨(le_div_iff₀ (by positivity)).mpr hlow,
    (div_lt_iff₀ (by positivity)).mpr hhigh⟩]

/-- When the fixed-point enclosures separate an entire floor interval, only integer arithmetic
is needed to certify the endpoint digit. -/
def verifyDigit (n bits k l d : ℕ) : Bool :=
  let S : ℕ := 2^bits
  let upper := 2*piUpper S k l
  let lower := 2*piLower S k l
  let v : ℤ := (S:ℤ)*n^(n+1)
  let a := v/upper
  decide (0≤a ∧ a*upper≤v ∧ v<(a+1)*lower ∧ a%(n:ℤ)=(d:ℤ))

theorem verifyDigit_sound {n bits k l d : ℕ} (hv : verifyDigit n bits k l d = true) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = (d:ℤ) := by
  simp only [verifyDigit,decide_eq_true_eq] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  exact (digit_of_integer_bounds n (2^bits) k l _ ha (by positivity) hb hc).trans hd

theorem endpoint_913 :
    ⌊(913:ℝ)^(913+1)/(2*π)⌋ % (913:ℤ) = 0 := by
  exact verifyDigit_sound (n:=913) (bits:=9040) (k:=974) (l:=287) (d:=0) (by decide +kernel)

end SineCertifiedDigits
