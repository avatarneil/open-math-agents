import Mathlib

/-! Rational enclosures for the endpoint digits of the self-power sine sequence. -/

namespace SineCertifiedDigits

open Filter Real Finset
open scoped Topology

def arctanSum (q : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => arctanSum q k + (-1)^k / ((q:ℚ)^(2*k+1) * (2*k+1))

theorem coe_arctanSum (q k : ℕ) :
    (arctanSum q k : ℝ) = ∑ j ∈ range k,
      (-1:ℝ)^j * ((q:ℝ)⁻¹ ^ (2*j+1) / ((2*j+1:ℕ):ℝ)) := by
  induction k with
  | zero => simp [arctanSum]
  | succ k ih =>
    rw [arctanSum, Rat.cast_add, ih, sum_range_succ]
    push_cast
    simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring

theorem arctan_bounds {q : ℕ} (h : 2 ≤ q) (k : ℕ) :
    (arctanSum q (2*k) : ℝ) ≤ arctan (q:ℝ)⁻¹ ∧
      arctan (q:ℝ)⁻¹ ≤ (arctanSum q (2*k+1) : ℝ) := by
  let x := (q:ℝ)⁻¹
  have hq : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have hx : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  let f := fun j : ℕ => x ^ (2*j+1) / ((2*j+1:ℕ):ℝ)
  have hanti : Antitone f := by
    intro i j hij
    have he : 2*i+1 ≤ 2*j+1 := by omega
    dsimp [f]
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx.le hx1.le he)
      (by positivity) (by exact_mod_cast he)
  have hsum : Tendsto (fun k => ∑ i ∈ range k, (-1:ℝ)^i * f i) atTop
      (𝓝 (arctan x)) := by
    have hs := (Real.hasSum_arctan (x:=x) (by rwa [Real.norm_eq_abs, abs_of_pos hx])).tendsto_sum_nat
    simpa only [f,mul_div_assoc] using hs
  simp only [coe_arctanSum]
  exact ⟨hanti.alternating_series_le_tendsto hsum k,
    hanti.tendsto_le_alternating_series hsum k⟩

def piLo (k l : ℕ) : ℚ := 16*arctanSum 5 (2*k) - 4*arctanSum 239 (2*l+1)
def piHi (k l : ℕ) : ℚ := 16*arctanSum 5 (2*k+1) - 4*arctanSum 239 (2*l)

theorem pi_bounds (k l : ℕ) : (piLo k l : ℝ) ≤ π ∧ π ≤ (piHi k l : ℝ) := by
  obtain ⟨A,B⟩ := arctan_bounds (q:=5) (by decide) k
  obtain ⟨C,D⟩ := arctan_bounds (q:=239) (by decide) l
  have E := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num at A B C D
  unfold piLo piHi
  push_cast
  constructor <;> linarith

theorem digit_of_certificate (n k l : ℕ) (a : ℤ)
    (ha : 0≤a)
    (hl : (a:ℚ) * (2*piHi k l) ≤ (n:ℚ)^(n+1))
    (hu : (n:ℚ)^(n+1) < ((a:ℚ)+1)*(2*piLo k l)) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = a % (n:ℤ) := by
  obtain ⟨A,B⟩ := pi_bounds k l
  have hl' : (a:ℝ)*(2*(piHi k l:ℝ)) ≤ (n:ℝ)^(n+1) := by exact_mod_cast hl
  have hu' : (n:ℝ)^(n+1) < ((a:ℝ)+1)*(2*(piLo k l:ℝ)) := by exact_mod_cast hu
  have hnon : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hlow : (a:ℝ)*(2*π) ≤ (n:ℝ)^(n+1) :=
    (mul_le_mul_of_nonneg_left (by linarith only [B]) hnon).trans hl'
  have hhigh : (n:ℝ)^(n+1) < ((a:ℝ)+1)*(2*π) := hu'.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [A]) (by linarith))
  rw [Int.floor_eq_iff.mpr ⟨(le_div_iff₀ (by positivity)).mpr hlow,
    (div_lt_iff₀ (by positivity)).mpr hhigh⟩]

theorem endpoint_17 :
    ⌊(17:ℝ)^(17+1)/(2*π)⌋ % (17:ℤ) = 16 := by
  have e := digit_of_certificate 17 15 6 2238209405665356870752
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact e.trans (by decide +kernel)

theorem endpoint_36 :
    ⌊(36:ℝ)^(36+1)/(2*π)⌋ % (36:ℤ) = 35 := by
  have e := digit_of_certificate 36 30 10 609554665987241289256418637257435900571309234668939714819
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact e.trans (by decide +kernel)

theorem endpoint_37 :
    ⌊(37:ℝ)^(37+1)/(2*π)⌋ % (37:ℤ) = 36 := by
  have e := digit_of_certificate 37 31 11 62156370418921267498899349591361281255873569842301933771050
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact e.trans (by decide +kernel)

theorem endpoint_61 :
    ⌊(61:ℝ)^(61+1)/(2*π)⌋ % (61:ℤ) = 60 := by
  have e := digit_of_certificate 61 47 15 78031490453587090067676848065404755522641382933299023617251554390245205389662909757336206400468283054587703654
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact e.trans (by decide +kernel)

theorem endpoint_123 :
    ⌊(123:ℝ)^(123+1)/(2*π)⌋ % (123:ℤ) = 0 := by
  have e := digit_of_certificate 123 102 31 2238999260436076200110269766867783974781896615122769799492735803740986121014246462757887092057082871207169258767026198109910022306505623622105946192123681187051783298234509714122020896446400286389051463802017575993170011572949428803630270967926933135579209435
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact e.trans (by decide +kernel)

end SineCertifiedDigits
