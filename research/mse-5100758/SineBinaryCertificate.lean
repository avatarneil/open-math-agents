import Mathlib
import SineCertifiedDigits

/-!
# Binary-splitting certificates for the endpoint digits of the self-power sine sequence

`SineCertifiedDigits` encloses `π` by Machin partial sums `arctanSum`, a linear
recurrence over `ℚ`.  Kernel evaluation of that recurrence at tens of thousands of
terms is far too memory hungry.  Here the same partial sums are produced by balanced
binary splitting using only `ℤ` products and sums (`bs`), proved sound once and for
all (`arctanSum_bs`, `arctanSum_bs_succ`).  The final digit is obtained with a single
integer division, and a single Boolean `decide +kernel` check certifies it.
-/

namespace SineBinaryCertificate

open Real Finset SineCertifiedDigits

/-- Balanced binary splitting of `∑ (-1)^i/(q^(2i+1)(2i+1))` on the block
`[a, a+2^d)`, with `q2 = q^2`.  Returns `(P, Q, T)` where
`P/Q = ∏ r(j)` and `T/Q = ∑_i ∏_{j<i} r(j)`, `r(j) = -(2j+1)/(q²(2j+3))`. -/
def bs (q2 : ℤ) : ℕ → ℕ → ℤ × ℤ × ℤ
  | 0, a => (-(2*(a:ℤ)+1), q2*(2*(a:ℤ)+3), q2*(2*(a:ℤ)+3))
  | d+1, a =>
    let x := bs q2 d a
    let y := bs q2 d (a + 2^d)
    (x.1*y.1, x.2.1*y.2.1, x.2.2*y.2.1 + x.1*y.2.2)

/-- Local ratio of consecutive arctan Taylor terms. -/
def ratio (q j : ℕ) : ℚ := -(2*(j:ℚ)+1)/((q:ℚ)^2*(2*(j:ℚ)+3))

theorem bs_spec {q : ℕ} (hq : 0 < q) {q2 : ℤ} (h2 : q2 = (q:ℤ)^2) (d a : ℕ) :
    0 < (bs q2 d a).2.1 ∧
    ((bs q2 d a).1 : ℚ) / (bs q2 d a).2.1 = ∏ j ∈ range (2^d), ratio q (a+j) ∧
    ((bs q2 d a).2.2 : ℚ) / (bs q2 d a).2.1 =
      ∑ i ∈ range (2^d), ∏ j ∈ range i, ratio q (a+j) := by
  have hq2 : 0 < q2 := by rw [h2]; positivity
  have hq2' : (q2:ℚ) = (q:ℚ)^2 := by rw [h2]; push_cast; ring
  induction d generalizing a with
  | zero =>
    simp only [bs, pow_zero, prod_range_one, sum_range_one, prod_range_zero, add_zero]
    refine ⟨by positivity, ?_, ?_⟩
    · push_cast; rw [ratio, hq2']
    · have : ((q2:ℚ)*(2*(a:ℚ)+3)) ≠ 0 := by positivity
      push_cast; exact div_self this
  | succ d ih =>
    obtain ⟨h1, h2', h3⟩ := ih a
    obtain ⟨k1, k2, k3⟩ := ih (a + 2^d)
    simp only [bs]
    set x := bs q2 d a
    set y := bs q2 d (a + 2^d)
    have hx : (x.2.1:ℚ) ≠ 0 := by exact_mod_cast h1.ne'
    have hy : (y.2.1:ℚ) ≠ 0 := by exact_mod_cast k1.ne'
    have e : 2^(d+1) = 2^d + 2^d := by ring
    simp only [add_assoc] at k2 k3
    refine ⟨mul_pos h1 k1, ?_, ?_⟩
    · rw [e, prod_range_add, ← h2', ← k2]
      push_cast; field_simp
    · rw [e, sum_range_add]
      simp only [prod_range_add, ← mul_sum]
      rw [← h2', ← h3, ← k3]
      push_cast; field_simp

theorem term_eq (q : ℕ) (hq : 0 < q) (i : ℕ) :
    (-1:ℚ)^i / ((q:ℚ)^(2*i+1) * (2*i+1)) = (q:ℚ)⁻¹ * ∏ j ∈ range i, ratio q j := by
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, ratio]
    have h1 : (2*(i:ℚ)+1) ≠ 0 := by positivity
    have h3 : (2*(i:ℚ)+3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem arctanSum_eq (q : ℕ) (hq : 0 < q) (K : ℕ) :
    arctanSum q K = (q:ℚ)⁻¹ * ∑ i ∈ range K, ∏ j ∈ range i, ratio q j := by
  induction K with
  | zero => simp [arctanSum]
  | succ K ih =>
    rw [arctanSum, ih, sum_range_succ, term_eq q hq K]
    ring

/-- Soundness: the binary-splitting block from `0` is the `2^d`-term partial sum. -/
theorem arctanSum_bs {q : ℕ} (hq : 0 < q) {q2 : ℤ} (h2 : q2 = (q:ℤ)^2) (d : ℕ) :
    arctanSum q (2^d) = ((bs q2 d 0).2.2 : ℚ) / ((q:ℚ) * (bs q2 d 0).2.1) := by
  obtain ⟨-, -, h3⟩ := bs_spec hq h2 d 0
  simp only [zero_add] at h3
  rw [arctanSum_eq q hq, ← h3, div_mul_eq_div_div_swap, div_eq_mul_inv, mul_comm]
  ring

/-- Soundness: one more term is `P/(qQ)`. -/
theorem arctanSum_bs_succ {q : ℕ} (hq : 0 < q) {q2 : ℤ} (h2 : q2 = (q:ℤ)^2) (d : ℕ) :
    arctanSum q (2^d+1) =
      (((bs q2 d 0).2.2 + (bs q2 d 0).1 : ℤ) : ℚ) / ((q:ℚ) * (bs q2 d 0).2.1) := by
  obtain ⟨-, h2', h3⟩ := bs_spec hq h2 d 0
  simp only [zero_add] at h2' h3
  rw [arctanSum_eq q hq, sum_range_succ, ← h3, ← h2']
  push_cast
  ring

/-- Integer data of the Machin enclosure: `(L, H, D)` with
`piLo = L/D`, `piHi = H/D`, `D > 0`, using `2^(d5+1)` and `2^(d239+1)` terms. -/
def machin (d5 d239 : ℕ) : ℤ × ℤ × ℤ :=
  let u := bs 25 (d5+1) 0
  let v := bs 57121 (d239+1) 0
  let D := 5*u.2.1*(239*v.2.1)
  (16*u.2.2*(239*v.2.1) - 4*(v.2.2+v.1)*(5*u.2.1),
   16*(u.2.2+u.1)*(239*v.2.1) - 4*v.2.2*(5*u.2.1), D)

theorem machin_spec (d5 d239 : ℕ) :
    0 < (machin d5 d239).2.2 ∧
    ((machin d5 d239).1 : ℝ) / (machin d5 d239).2.2 ≤ π ∧
    π ≤ ((machin d5 d239).2.1 : ℝ) / (machin d5 d239).2.2 := by
  have e5 : (25:ℤ) = ((5:ℕ):ℤ)^2 := by norm_num
  have e239 : (57121:ℤ) = ((239:ℕ):ℤ)^2 := by norm_num
  obtain ⟨u1, -, -⟩ := bs_spec (q:=5) (by norm_num) e5 (d5+1) 0
  obtain ⟨v1, -, -⟩ := bs_spec (q:=239) (by norm_num) e239 (d239+1) 0
  have A := arctanSum_bs (q:=5) (by norm_num) e5 (d5+1)
  have B := arctanSum_bs_succ (q:=5) (by norm_num) e5 (d5+1)
  have C := arctanSum_bs (q:=239) (by norm_num) e239 (d239+1)
  have E := arctanSum_bs_succ (q:=239) (by norm_num) e239 (d239+1)
  obtain ⟨lo, hi⟩ := pi_bounds (2^d5) (2^d239)
  have p5 : 2*2^d5 = 2^(d5+1) := by ring
  have p239 : 2*2^d239 = 2^(d239+1) := by ring
  simp only [piLo, piHi, p5, p239, A, B, C, E] at lo hi
  set u := bs 25 (d5+1) 0
  set v := bs 57121 (d239+1) 0
  have hu : (0:ℝ) < u.2.1 := by exact_mod_cast u1
  have hv : (0:ℝ) < v.2.1 := by exact_mod_cast v1
  have hD : (0:ℝ) < 5*u.2.1*(239*v.2.1) := by positivity
  refine ⟨by simp only [machin]; positivity, ?_, ?_⟩
  · simp only [machin]
    rw [div_le_iff₀ (by exact_mod_cast hD)]
    push_cast at lo ⊢
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right lo hD.le)
    field_simp
    ring
  · simp only [machin]
    rw [le_div_iff₀ (by exact_mod_cast hD)]
    push_cast at hi ⊢
    refine le_trans (mul_le_mul_of_nonneg_right hi hD.le) (le_of_eq ?_)
    field_simp
    ring

/-- Logical form of the certificate check (over `ℤ`; not meant for kernel evaluation). -/
def check (n d5 d239 : ℕ) (r : ℤ) : Bool :=
  let m := machin d5 d239
  let N := (n:ℤ)^(n+1) * m.2.2
  let a := N / (2*m.2.1)
  decide (0 < m.1) && decide (N < (a+1)*(2*m.1)) && decide (a % (n:ℤ) = r)

theorem digit_of_check (n d5 d239 : ℕ) (r : ℤ) (h : check n d5 d239 r = true) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = r := by
  obtain ⟨hD, lo, hi⟩ := machin_spec d5 d239
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hL, hup⟩, hr⟩ := h
  set m := machin d5 d239
  set N := (n:ℤ)^(n+1) * m.2.2
  set a := N / (2*m.2.1)
  have hDr : (0:ℝ) < m.2.2 := by exact_mod_cast hD
  have hLr : (0:ℝ) < m.1 := by exact_mod_cast hL
  have hpi : 0 < π := pi_pos
  have hH : 0 < m.2.1 := by
    have : (0:ℝ) < m.2.1 / m.2.2 := lt_of_lt_of_le hpi hi
    exact_mod_cast (div_pos_iff_of_pos_right hDr).mp this
  have hHr : (0:ℝ) < m.2.1 := by exact_mod_cast hH
  have hN : 0 ≤ N := by positivity
  have ha : 0 ≤ a := Int.ediv_nonneg hN (by positivity)
  have hlow : a * (2*m.2.1) ≤ N := Int.ediv_mul_le N (by positivity)
  rw [← hr]
  congr 1
  rw [Int.floor_eq_iff]
  have hlowR : (a:ℝ) * (2*m.2.1) ≤ (n:ℝ)^(n+1) * m.2.2 := by exact_mod_cast hlow
  have hupR : (n:ℝ)^(n+1) * m.2.2 < ((a:ℝ)+1) * (2*m.1) := by exact_mod_cast hup
  have hi' : π * m.2.2 ≤ m.2.1 := (le_div_iff₀ hDr).mp hi
  have lo' : (m.1:ℝ) ≤ π * m.2.2 := (div_le_iff₀ hDr).mp lo
  have haR : (0:ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : (a:ℝ) * (2*π) * m.2.2 ≤ (n:ℝ)^(n+1) * m.2.2 := by
      calc (a:ℝ) * (2*π) * m.2.2 = a * (2 * (π * m.2.2)) := by ring
        _ ≤ (n:ℝ)^(n+1) * m.2.2 := by nlinarith
    exact le_of_mul_le_mul_right this hDr
  · rw [div_lt_iff₀ (by positivity)]
    have : (n:ℝ)^(n+1) * m.2.2 < ((a:ℝ)+1) * (2*π) * m.2.2 := by
      calc (n:ℝ)^(n+1) * m.2.2 < ((a:ℝ)+1) * (2*m.1) := hupR
        _ ≤ ((a:ℝ)+1) * (2*(π * m.2.2)) := by nlinarith
        _ = ((a:ℝ)+1) * (2*π) * m.2.2 := by ring
    exact lt_of_mul_lt_mul_right this hDr.le

/-! ### Kernel-executable form, over `ℕ` only

Blocks start at length `2`, so `P`, `Q`, `T` are all nonnegative; every kernel
operation is then a GMP-accelerated `Nat` primitive whose result is a literal. -/

/-- `bsN q2 d a` computes `bs q2 (d+1) a` (block `[a, a+2^(d+1))`) over `ℕ`. -/
def bsN (q2 : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a => ((2*a+1)*(2*a+3), (q2*(2*a+3))*(q2*(2*a+5)),
      (q2*(2*a+5))*(q2*(2*a+3) - (2*a+1)))
  | d+1, a =>
    let x := bsN q2 d a
    let y := bsN q2 d (a + 2^(d+1))
    (x.1*y.1, x.2.1*y.2.1, x.2.2*y.2.1 + x.1*y.2.2)

theorem bs_eq_bsN {q2 : ℕ} (hq2 : 1 ≤ q2) (d a : ℕ) :
    bs (q2:ℤ) (d+1) a =
      (((bsN q2 d a).1 : ℤ), ((bsN q2 d a).2.1 : ℤ), ((bsN q2 d a).2.2 : ℤ)) := by
  induction d generalizing a with
  | zero =>
    have h : 2*a+1 ≤ q2*(2*a+3) := by nlinarith
    simp only [bs, bsN, pow_zero, Prod.mk.injEq]
    refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
    rw [Nat.cast_mul, Nat.cast_sub h]
    push_cast; ring
  | succ d ih =>
    rw [bs, ih a, ih (a + 2^(d+1)), bsN]
    simp only [Prod.mk.injEq]
    push_cast
    exact ⟨rfl, rfl, rfl⟩

/-- The kernel-executable certificate check. -/
def checkN (n d5 d239 r : ℕ) : Bool :=
  let u := bsN 25 d5 0
  let v := bsN 57121 d239 0
  let Lp := 16*u.2.2*(239*v.2.1)
  let Lm := 4*(v.2.2+v.1)*(5*u.2.1)
  let H := 16*(u.2.2+u.1)*(239*v.2.1) - 4*v.2.2*(5*u.2.1)
  let N := n^(n+1)*(5*u.2.1*(239*v.2.1))
  let a := N / (2*H)
  Nat.blt Lm Lp && Nat.blt N ((a+1)*(2*(Lp-Lm))) && Nat.beq (a % n) r

theorem machin_eq (d5 d239 : ℕ) : machin d5 d239 =
    ((((16*(bsN 25 d5 0).2.2*(239*(bsN 57121 d239 0).2.1) : ℕ) : ℤ) -
        ((4*((bsN 57121 d239 0).2.2+(bsN 57121 d239 0).1)*(5*(bsN 25 d5 0).2.1) : ℕ) : ℤ)),
     (((16*((bsN 25 d5 0).2.2+(bsN 25 d5 0).1)*(239*(bsN 57121 d239 0).2.1) : ℕ) : ℤ) -
        ((4*(bsN 57121 d239 0).2.2*(5*(bsN 25 d5 0).2.1) : ℕ) : ℤ)),
     ((5*(bsN 25 d5 0).2.1*(239*(bsN 57121 d239 0).2.1) : ℕ) : ℤ)) := by
  have e5 := bs_eq_bsN (q2 := 25) (by norm_num) d5 0
  have e239 := bs_eq_bsN (q2 := 57121) (by norm_num) d239 0
  simp only [Nat.cast_ofNat] at e5 e239
  simp only [machin, e5, e239, Prod.mk.injEq]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

theorem check_of_checkN (n d5 d239 r : ℕ) (h : checkN n d5 d239 r = true) :
    check n d5 d239 r = true := by
  obtain ⟨hD, -, hi⟩ := machin_spec d5 d239
  rw [machin_eq] at hD hi
  simp only at hD hi
  simp only [checkN, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  simp only [check, machin_eq, Bool.and_eq_true, decide_eq_true_eq]
  set u := bsN 25 d5 0
  set v := bsN 57121 d239 0
  set Lp := 16*u.2.2*(239*v.2.1)
  set Lm := 4*(v.2.2+v.1)*(5*u.2.1)
  set Hp := 16*(u.2.2+u.1)*(239*v.2.1)
  set Hm := 4*v.2.2*(5*u.2.1)
  set D := 5*u.2.1*(239*v.2.1)
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hD' : (0:ℝ) < ((D:ℤ):ℝ) := by exact_mod_cast hD
  have hH : Hm ≤ Hp := by
    have h0 := (div_pos_iff_of_pos_right hD').mp (lt_of_lt_of_le pi_pos hi)
    have : (0:ℤ) < (Hp:ℤ) - Hm := by exact_mod_cast h0
    omega
  rw [← Nat.cast_sub hH, ← Nat.cast_sub h1.le]
  have ea : ((n:ℤ)^(n+1)*(D:ℤ)) / (2*((Hp-Hm : ℕ):ℤ)) =
      ((n^(n+1)*D / (2*(Hp-Hm)) : ℕ) : ℤ) := by norm_cast
  rw [ea]
  refine ⟨⟨by exact_mod_cast Nat.sub_pos_of_lt h1, by exact_mod_cast h2⟩, by exact_mod_cast h3⟩

/-- Main certificate theorem: one kernel-evaluated Boolean check certifies the digit. -/
theorem digit_of_checkN (n d5 d239 r : ℕ) (h : checkN n d5 d239 r = true) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = r :=
  digit_of_check n d5 d239 r (check_of_checkN n d5 d239 r h)

/-! ### Fast form for the kernel

Identical to `bsN`/`checkN` up to unfolding of the arithmetic instances, but written
with the `Nat` primitives directly; this roughly halves the kernel's bookkeeping per
operation (each `*` otherwise passes through `HMul.hMul → instHMul → instMulNat`). -/

def combF (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (Nat.mul x.1 y.1, Nat.mul x.2.1 y.2.1, Nat.add (Nat.mul x.2.2 y.2.1) (Nat.mul x.1 y.2.2))

def leafF (q2 a : ℕ) : ℕ × ℕ × ℕ :=
  let b := Nat.add (Nat.mul 2 a) 1
  let c := Nat.add (Nat.mul 2 a) 3
  let e := Nat.add (Nat.mul 2 a) 5
  let qc := Nat.mul q2 c
  let qe := Nat.mul q2 e
  (Nat.mul b c, Nat.mul qc qe, Nat.mul qe (Nat.sub qc b))

def bsF (q2 : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a => leafF q2 a
  | d+1, a => combF (bsF q2 d a) (bsF q2 d (Nat.add a (Nat.pow 2 (d+1))))

theorem bsF_eq (q2 d a : ℕ) : bsF q2 d a = bsN q2 d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => rw [bsF, ih, ih, bsN]; rfl

def checkF (n d5 d239 r : ℕ) : Bool :=
  let u := bsF 25 d5 0
  let v := bsF 57121 d239 0
  let Q5 := Nat.mul 5 u.2.1
  let Q239 := Nat.mul 239 v.2.1
  let Lp := Nat.mul (Nat.mul 16 u.2.2) Q239
  let Lm := Nat.mul (Nat.mul 4 (Nat.add v.2.2 v.1)) Q5
  let H := Nat.sub (Nat.mul (Nat.mul 16 (Nat.add u.2.2 u.1)) Q239) (Nat.mul (Nat.mul 4 v.2.2) Q5)
  let N := Nat.mul (Nat.pow n (n+1)) (Nat.mul Q5 Q239)
  let a := Nat.div N (Nat.mul 2 H)
  Nat.blt Lm Lp && Nat.blt N (Nat.mul (Nat.add a 1) (Nat.mul 2 (Nat.sub Lp Lm))) &&
    Nat.beq (Nat.mod a n) r

theorem checkF_eq (n d5 d239 r : ℕ) : checkF n d5 d239 r = checkN n d5 d239 r := by
  simp only [checkF, checkN, bsF_eq]
  rfl

/-- Generic sound certificate: `checkF n d5 d239 r = true` (Machin with `2^(d5+1)` and
`2^(d239+1)` Taylor terms, evaluated by binary splitting) proves the endpoint digit. -/
theorem digit_of_checkF (n d5 d239 r : ℕ) (h : checkF n d5 d239 r = true) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = r :=
  digit_of_checkN n d5 d239 r (by rwa [← checkF_eq])

/-! ### Kernel-certified endpoints -/

theorem endpoint_123 :
    ⌊(123:ℝ)^(123+1)/(2*π)⌋ % (123:ℤ) = 0 :=
  digit_of_checkF 123 7 5 0 (by decide +kernel)

theorem endpoint_13684 :
    ⌊(13684:ℝ)^(13684+1)/(2*π)⌋ % (13684:ℤ) = 13683 :=
  digit_of_checkF 13684 15 13 13683 (by decide +kernel)

/-- `2^18` terms of `arctan(1/5)` and `2^16` of `arctan(1/239)`: `π` to ≈ 311000 digits,
against `60171^60172 ≈ 10^287565`. -/
theorem endpoint_60171 :
    ⌊(60171:ℝ)^(60171+1)/(2*π)⌋ % (60171:ℤ) = 0 :=
  digit_of_checkF 60171 17 15 0 (by decide +kernel)

end SineBinaryCertificate
