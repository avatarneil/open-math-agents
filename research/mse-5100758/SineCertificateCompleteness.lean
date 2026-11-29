import SineCertifiedDigits
import OMAReductions.R_mse_5100758_R1

/-! Rational-arithmetic certificates eventually determine each digit for the fixed coefficient. -/

namespace SineCertificateCompleteness

open Real Filter Finset Topology SineCertifiedDigits

theorem sum_limit {q : ℕ} (hq : 2≤q) :
    Tendsto (fun k => (arctanSum q k:ℝ)) atTop (𝓝 (arctan (q:ℝ)⁻¹)) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have h : ‖(q:ℝ)⁻¹‖<1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hq'
  simpa only [coe_arctanSum,mul_div_assoc] using (Real.hasSum_arctan h).tendsto_sum_nat

theorem enclosure_limit :
    Tendsto (fun k => (piLo k k:ℝ)) atTop (𝓝 π) ∧
    Tendsto (fun k => (piHi k k:ℝ)) atTop (𝓝 π) := by
  have A := sum_limit (q:=5) (by decide)
  have B := sum_limit (q:=239) (by decide)
  have even : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n; dsimp; omega
  have odd : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n; dsimp; omega
  have id : 16*arctan (5:ℝ)⁻¹-4*arctan (239:ℝ)⁻¹=π := by
    linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  rw [←id]
  constructor
  · simpa only [piLo,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Nat.cast_ofNat,Function.comp_def] using
      ((A.comp even).const_mul 16).sub ((B.comp odd).const_mul 4)
  · simpa only [piHi,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Nat.cast_ofNat,Function.comp_def] using
      ((A.comp odd).const_mul 16).sub ((B.comp even).const_mul 4)

/-- A verifier using rational partial sums; all operations in the predicate are decidable. -/
def accepts (n k : ℕ) (a : ℤ) : Prop :=
  0≤a ∧ (a:ℚ)*(2*piHi k k) ≤ (n:ℚ)^(n+1) ∧
    (n:ℚ)^(n+1) < ((a:ℚ)+1)*(2*piLo k k)

instance (n k : ℕ) (a : ℤ) : Decidable (accepts n k a) := by unfold accepts; infer_instance

theorem eventually_accepts {n : ℕ} (hn : 0<n) :
    ∀ᶠ k in atTop, accepts n k ⌊(n:ℝ)^(n+1)/(2*π)⌋ := by
  let x := (n:ℝ)^(n+1)/(2*π)
  let a := ⌊x⌋
  have hirr : Irrational x := by
    have h := irrational_pi.ratCast_div (q:=(n:ℚ)^(n+1)/2) (by positivity)
    push_cast at h
    convert h using 1
    dsimp only [x]
    ring
  have hne : x ≠ (a:ℝ) := by simpa using hirr.ne_rational a 1
  have ha : 0≤a := Int.floor_nonneg.mpr (by dsimp [x]; positivity)
  have hlo : (a:ℝ)*(2*π)<(n:ℝ)^(n+1) :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_le_of_ne (Int.floor_le x) hne.symm)
  have hhi : (n:ℝ)^(n+1)<((a:ℝ)+1)*(2*π) := (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one x)
  obtain ⟨L,U⟩ := enclosure_limit
  have low := ((U.const_mul 2).const_mul (a:ℝ)).eventually_lt_const hlo
  have high := ((L.const_mul 2).const_mul ((a:ℝ)+1)).eventually_const_lt hhi
  filter_upwards [low,high] with k hl hu
  change accepts n k a
  refine ⟨ha,?_,?_⟩
  · exact_mod_cast hl.le
  · exact_mod_cast hu

/-- A purely rational characterization of the exact H2 statement. -/
theorem recurrence_iff_certificates :
    OMA.R_mse_5100758_R1.H2 ↔
    ∃ B : ℕ, ∀ N : ℕ, ∃ n k : ℕ, ∃ a : ℤ, N ≤ n ∧ 2 ≤ n ∧ accepts n k a ∧
      min (a%(n:ℤ)) ((n:ℤ)-1-a%(n:ℤ)) ≤ (B:ℤ) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B, fun N => ?_⟩
    obtain ⟨n,hn,h₂,hd⟩ := hB N
    obtain ⟨k,hk⟩ := (eventually_accepts (n:=n) (by omega)).exists
    exact ⟨n,k,_,hn,h₂,hk,hd⟩
  · rintro ⟨B,hB⟩
    refine ⟨B, fun N => ?_⟩
    obtain ⟨n,k,a,hn,h₂,⟨ha,hl,hu⟩,hd⟩ := hB N
    refine ⟨n,hn,h₂,?_⟩
    dsimp only
    rwa [digit_of_certificate n k k a ha hl hu]

end SineCertificateCompleteness
